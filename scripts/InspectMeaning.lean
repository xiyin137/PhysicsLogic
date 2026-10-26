import Lean

/-! Inspect meaning-bearing declaration dependencies, not proof correctness.
This is a conservative syntactic dependency report, not a minimal semantic slice.
External modules are reported as boundaries, never certified by this tool. -/

open Lean
set_option autoImplicit false

namespace MeaningInspection

private def owner (env : Environment) (name : Name) : Name :=
  match env.getModuleIdxFor? name with
  | some index => env.allImportedModuleNames[index.toNat]!
  | none => .anonymous

private def owned (env : Environment) (module name : Name) : Bool :=
  let origin := owner env name
  (`PhysicsLogic).isPrefixOf origin || origin == module

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def body : ConstantInfo → Option Expr
  | .defnInfo value => some value.value
  | .thmInfo value => some value.value
  | .opaqueInfo value => some value.value
  | _ => none

private def sortedNames (names : Array Name) : Array Name :=
  names.qsort (fun left right => left.toString < right.toString)

private def namesJson (names : Array Name) : Json :=
  let unique := names.foldl (fun (set : Std.HashSet Name) name => set.insert name) {}
  toJson (sortedNames unique.toArray |>.map Name.toString)

private def expressionDependencies (expr : Expr) : MetaM (Array Name) := do
  let names ← IO.mkRef (#[] : Array Name)
  expr.forEach fun node => do
    match node with
    | .const name _ => names.modify (·.push name)
    -- Lean's getUsedConstants omits the structure named by a primitive projection.
    | .proj name _ _ => names.modify (·.push name)
    | .lit (.natVal _) => names.modify (·.push `Nat)
    | .lit (.strVal _) => names.modify (·.push `String)
    | _ => pure ()
  names.get

/- Local references use telescope positions, not potentially shadowed printed names. -/
private def partReferences (expr : Expr) (variables : Array Expr) : MetaM Json := do
  let referenced ← IO.mkRef ({} : Std.HashSet FVarId)
  expr.forEach fun node => do
    if let .fvar id := node then referenced.modify (·.insert id)
  let found ← referenced.get
  let available := variables.map Expr.fvarId!
  for id in found.toArray do
    unless available.contains id do throwError "Statement part refers outside its telescope"
  let positions := (List.range variables.size).toArray.filter fun index =>
    found.contains available[index]!
  return Json.mkObj [
    ("declarations", namesJson (← expressionDependencies expr)),
    ("binders", toJson positions)]

private def expressionChildren : Expr → Array Expr
  | .forallE _ domain value _ | .lam _ domain value _ => #[domain, value]
  | .letE _ type value body _ => #[type, value, body]
  | .app fn arg => #[fn, arg]
  | .mdata _ value | .proj _ _ value => #[value]
  | _ => #[]

/- Share exact repeated subterms only within a valid local context. Binder-local
terms are handled after opening their binders, never hoisted across them. -/
private partial def repeatedTerms (expr : Expr) : MetaM (Array Expr) := do
  let counts ← IO.mkRef ({} : Std.HashMap ExprStructEq Nat)
  let order ← IO.mkRef (#[] : Array Expr)
  let rec visit (value : Expr) : MetaM Unit := do
    let key : ExprStructEq := ⟨value⟩
    let count := (← counts.get)[key]?.getD 0
    counts.modify (·.insert key (count + 1))
    if count != 0 then return
    for child in expressionChildren value do visit child
    order.modify (·.push value)
  visit expr
  let counts ← counts.get
  return (← order.get).filter fun value =>
    !value.hasLooseBVars && (value.isApp || value.isProj) &&
      value.sizeWithoutSharing >= 24 && counts[ExprStructEq.mk value]?.getD 0 > 1

private def replaceShared (expr : Expr) (replacements : Std.HashMap ExprStructEq Expr) : MetaM Expr :=
  Core.transform expr (pre := fun value =>
    return match replacements[ExprStructEq.mk value]? with
      | some shared => .done shared
      | none => .continue)

private partial def shareDisplayTerms (expr : Expr) : MetaM Expr := do
  let candidates ← repeatedTerms expr
  let rec bind (position : Nat) (replacements : Std.HashMap ExprStructEq Expr) : MetaM Expr := do
    if position < candidates.size then
      let original := candidates[position]!
      let value ← replaceShared original replacements
      let name := (← getLCtx).getUnusedName `sharedTerm
      Meta.mapLetDecl name (← Meta.inferType value) value fun localValue =>
        bind (position + 1) (replacements.insert ⟨original⟩ localValue)
    else
      let value ← replaceShared expr replacements
      Core.transform value (pre := fun term => do
        match term with
        | .forallE name domain body info =>
          let domain ← shareDisplayTerms domain
          Meta.withLocalDecl name info domain fun localValue => do
            let body ← shareDisplayTerms (body.instantiate1 localValue)
            return .done (← Meta.mkForallFVars #[localValue] body)
        | .lam name domain body info =>
          let domain ← shareDisplayTerms domain
          Meta.withLocalDecl name info domain fun localValue => do
            let body ← shareDisplayTerms (body.instantiate1 localValue)
            return .done (← Meta.mkLambdaFVars #[localValue] body)
        | .letE name type value body nondep =>
          let type ← shareDisplayTerms type
          let value ← shareDisplayTerms value
          let result ← Meta.mapLetDecl name type value (nondep := nondep) fun localValue =>
            shareDisplayTerms (body.instantiate1 localValue)
          return .done result
        | _ => return .continue)
  bind 0 {}

private def expandDisplayLets (expr : Expr) : MetaM Expr :=
  Core.transform expr (pre := fun value =>
    return match value with
      | .letE _ _ rhs body _ => .visit (body.instantiate1 rhs)
      | _ => .continue)

private def display (expr : Expr) (explicit : Bool) (showProofTerms : Bool := true) : MetaM String := do
  let options := (← getOptions)
    |>.setBool `pp.fullNames explicit
    |>.setBool `pp.explicit explicit
    |>.setBool `pp.universes explicit
    |>.setBool `pp.notation (!explicit)
    |>.setBool `pp.proofs (explicit && showProofTerms)
    |>.set `pp.maxDepth (100000 : Nat)
    |>.set `pp.maxSteps (1000000 : Nat)
  -- Additional opens only affect the readable form, never the explicit reference form.
  withTheReader Core.Context (fun context =>
      if explicit then { context with openDecls := [] } else context) <|
    withOptions (fun _ => options) do
      let original := (← Meta.ppExpr expr).pretty
      if !explicit || original.utf8ByteSize <= 16384 then return original
      let shared ← shareDisplayTerms expr
      unless Expr.equal (← expandDisplayLets expr) (← expandDisplayLets shared) do
        throwError "Shared display changed the elaborated expression"
      Meta.checkWithKernel shared
      let compact := (← Meta.ppExpr shared).pretty
      return if compact.utf8ByteSize < original.utf8ByteSize then compact else original

private def bindingName : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instance"

/- Keep every binder in its local context while displaying hypotheses and conclusion. -/
private def binderRecord (argument : Expr) (earlier : Array Expr) : MetaM Json := do
  let declaration ← argument.fvarId!.getDecl
  return Json.mkObj [
    ("name", toJson (← display argument false)),
    ("binding", toJson (bindingName declaration.binderInfo)),
    ("hypothesis", toJson (← Meta.isProp declaration.type)),
    ("type", toJson (← display declaration.type false)),
    ("explicitType", toJson (← display declaration.type true)),
    ("references", ← partReferences declaration.type earlier)]

/- Substitute actual arguments into one project definition only. In particular,
do not recursively simplify, unfold external mathematics, or erase local lets. -/
private def appliedPredicate (module : Name) (expr : Expr) (variables : Array Expr)
    (part : String) : MetaM (Option Json) := do
  unless ← Meta.isProp expr do return none
  let .const name levels := expr.getAppFn | return none
  let env ← getEnv
  unless owned env module name do return none
  let some (.defnInfo definition) := env.checked.get.find? name | return none
  let value := definition.value.instantiateLevelParams definition.levelParams levels
  let expanded := (mkAppN value expr.getAppArgs).headBeta
  let equality ← Meta.mkEq expr expanded
  -- The kernel checks that reflexivity really has this explicitly chosen type.
  Meta.checkWithKernel <| mkApp (mkLambda `checked .default equality (.bvar 0))
    (← Meta.mkEqRefl expr)
  return some <| Json.mkObj [
    ("part", toJson part), ("definition", toJson name.toString),
    ("expression", toJson (← display expanded false)),
    ("explicitExpression", toJson (← display expanded true)),
    ("references", ← partReferences expanded variables),
    ("kernelChecked", toJson true)]

private partial def appliedPredicates (module : Name) (original : Expr) : MetaM Json := do
  let rec visit (type : Expr) (variables : Array Expr) (hasDefinition : Bool) : MetaM Json := do
    match type with
    | .forallE name domain body info =>
      Meta.withLocalDecl name info domain fun argument =>
        visit (body.instantiate1 argument) (variables.push argument) hasDefinition
    | .letE name type value body nondep =>
      Meta.withLetDecl name type value (nondep := nondep) fun argument =>
        visit (body.instantiate1 argument) (variables.push argument) true
    | .mdata _ body => visit body variables hasDefinition
    | conclusion =>
      let mut entries : Array Json := #[]
      for index in [:variables.size] do
        let declaration ← variables[index]!.fvarId!.getDecl
        if let some entry ← appliedPredicate module declaration.type
            (variables.extract 0 index) (toString index) then
          entries := entries.push entry
      if let some entry ← appliedPredicate module conclusion variables "conclusion" then
        entries := entries.push entry
      return Json.mkObj [
        ("scope", toJson (if hasDefinition then "local" else "statement")),
        ("entries", toJson entries)]
  visit original #[] false

private def statementParts (type : Expr) : MetaM Json := do
  Meta.forallTelescope type fun variables conclusion => do
    let mut binders : Array Json := #[]
    for argument in variables do
      binders := binders.push (← binderRecord argument (variables.extract 0 binders.size))
    return Json.mkObj [
      ("binders", toJson binders),
      ("conclusion", toJson (← display conclusion false)),
      ("explicitConclusion", toJson (← display conclusion true)),
      ("conclusionReferences", ← partReferences conclusion variables)]

/- Preserve interleaved forall/let scope, including unused local definitions.
The original statement remains available; this is its contextual decomposition,
not a new collection of independent assumptions. -/
private partial def localStatementContext (original : Expr) : MetaM Json := do
  let rec visit (type : Expr) (variables : Array Expr) (hasDefinition : Bool) : MetaM Json := do
    match type with
    | .forallE name domain body info =>
      Meta.withLocalDecl name info domain fun argument =>
        visit (body.instantiate1 argument) (variables.push argument) hasDefinition
    | .letE name type value body nondep =>
      Meta.withLetDecl name type value (nondep := nondep) fun argument =>
        visit (body.instantiate1 argument) (variables.push argument) true
    | .mdata _ body => visit body variables hasDefinition
    | conclusion =>
      if !hasDefinition then return Json.null
      let reconstructed ← Meta.mkForallFVars variables conclusion
        (usedLetOnly := false) (generalizeNondepLet := false)
      unless Expr.equal (← expandDisplayLets original) (← expandDisplayLets reconstructed) do
        throwError "Local statement context changed the elaborated expression"
      Meta.checkWithKernel reconstructed
      let mut entries : Array Json := #[]
      for argument in variables do
        let earlier := variables.extract 0 entries.size
        let declaration ← argument.fvarId!.getDecl
        let value? := declaration.value? (allowNondep := true)
        let defined := value?.isSome
        let mut fields := [
          ("name", toJson (← display argument false)),
          ("binding", toJson (bindingName declaration.binderInfo)),
          ("defined", toJson defined),
          ("propositionValued", toJson (← Meta.isProp declaration.type)),
          ("type", toJson (← display declaration.type false)),
          ("explicitType", toJson (← display declaration.type true)),
          ("references", ← partReferences declaration.type earlier)]
        if let some value := value? then
          fields := fields ++ [
            ("value", toJson (← display value false)),
            ("explicitValue", toJson (← display value true)),
            ("valueReferences", ← partReferences value earlier)]
        entries := entries.push (Json.mkObj fields)
      return Json.mkObj [
        ("entries", toJson entries),
        ("reconstructionChecked", toJson true),
        ("conclusion", toJson (← display conclusion false)),
        ("explicitConclusion", toJson (← display conclusion true)),
        ("conclusionReferences", ← partReferences conclusion variables)]
  visit original #[] false

/-- Display stored fields under the actual constructor telescope. Projection
metadata ties each local field to its full public projection; no type is
shortened by deleting printed arguments or replacing inherited constraints. -/
private def structureParts (env : Environment) (name : Name)
    (info : StructureInfo) : MetaM (Json × Array Json) := do
  let ctor := getStructureCtor env name
  unless info.fieldNames.size == info.fieldInfo.size && ctor.numFields == info.fieldNames.size do
    throwError "Inconsistent constructor field inventory for {name}"
  Meta.forallTelescope ctor.type fun variables result => do
    unless variables.size == ctor.numParams + ctor.numFields do
      throwError "Inconsistent constructor telescope for {name}"
    let mut parameters : Array Json := #[]
    for argument in variables.extract 0 ctor.numParams do
      parameters := parameters.push (← binderRecord argument (variables.extract 0 parameters.size))
    let mut fields : Array Json := #[]
    for position in [:info.fieldNames.size] do
      let fieldName := info.fieldNames[position]!
      let some field := getFieldInfo? env name fieldName
        | throwError "Missing ordered structure field {name}.{fieldName}"
      let some projection := env.checked.get.find? field.projFn
        | throwError "Missing structure field {field.projFn}"
      let some projectionInfo := env.getProjectionFnInfo? field.projFn
        | throwError "Missing field projection metadata for {field.projFn}"
      unless projectionInfo.ctorName == ctor.name && projectionInfo.numParams == ctor.numParams &&
          projectionInfo.i == position do
        throwError "Constructor and projection positions disagree for {field.projFn}"
      let argument := variables[ctor.numParams + position]!
      let declaration ← argument.fvarId!.getDecl
      unless declaration.binderInfo == field.binderInfo do
        throwError "Constructor and field bindings disagree for {field.projFn}"
      fields := fields.push <| Json.mkObj [
        ("name", toJson field.projFn.toString),
        ("position", toJson position),
        ("binding", toJson (bindingName field.binderInfo)),
        ("subobject", toJson (field.subobject?.map Name.toString)),
        ("type", toJson (← display projection.type false)),
        ("explicitType", toJson (← display projection.type true)),
        ("context", ← binderRecord argument (variables.extract 0 (ctor.numParams + position)))]
    return (Json.mkObj [
      ("constructor", toJson ctor.name.toString),
      ("parameters", toJson parameters),
      ("result", toJson (← display result false)),
      ("explicitResult", toJson (← display result true)),
      ("resultReferences", ← partReferences result variables)], fields)

private structure Inspected where
  json : Json
  meaning : Array Name
  proof : Array Name
  deriving Inhabited

/-- Proof bodies are separate from meanings. Predicate bodies are retained:
the type of a proposition-valued definition is Sort, not a proposition. -/
private def inspectNode (env : Environment) (module name : Name)
    (includeProofReferences : Bool := true) (includeAppliedPredicates : Bool := true) : MetaM Inspected := do
  let some constant := env.checked.get.find? name
    | throwError "Missing elaborated declaration {name}"
  let proofValued ← Meta.isProp constant.type
  let meaningBody := if proofValued then none else body constant
  let mut dependencies ← expressionDependencies constant.type
  if let some value := meaningBody then
    dependencies := dependencies ++ (← expressionDependencies value)
  if let .inductInfo value := constant then
    dependencies := dependencies ++ value.all.toArray ++ value.ctors.toArray
  let mut rules : Array Json := #[]
  if let .recInfo value := constant then
    dependencies := dependencies ++ value.all.toArray
    for rule in value.rules do
      dependencies := dependencies.push rule.ctor ++ (← expressionDependencies rule.rhs)
      rules := rules.push <| Json.mkObj [
        ("constructor", toJson rule.ctor.toString),
        ("rhs", toJson (← display rule.rhs false)),
        ("explicitRhs", toJson (← display rule.rhs true))]
  let mut fields : Array Json := #[]
  let mut parents : Array Json := #[]
  let mut structureContext : Option Json := none
  if let some structureInfo := getStructureInfo? env name then
    let (context, storedFields) ← structureParts env name structureInfo
    structureContext := some context
    fields := storedFields
    for field in structureInfo.fieldInfo do
      dependencies := dependencies.push field.projFn
    for position in [:structureInfo.parentInfo.size] do
      let parent := structureInfo.parentInfo[position]!
      let some projection := env.checked.get.find? parent.projFn
        | throwError "Missing parent projection {parent.projFn}"
      parents := parents.push <| Json.mkObj [
        ("position", toJson position),
        ("structure", toJson parent.structName.toString),
        ("projection", toJson parent.projFn.toString),
        ("embedded", toJson parent.subobject),
        ("type", toJson (← display projection.type false)),
        ("explicitType", toJson (← display projection.type true))]
      dependencies := dependencies.push parent.structName |>.push parent.projFn
  let unique := dependencies.foldl (fun (set : Std.HashSet Name) value => set.insert value) {}
  let orderedDependencies := sortedNames unique.toArray
  let proofDependencies ← match includeProofReferences && proofValued, body constant with
    | true, some value => expressionDependencies value
    | _, _ => pure #[]
  let proofSet := proofDependencies.foldl (fun (set : Std.HashSet Name) value => set.insert value) {}
  let orderedProof := sortedNames proofSet.toArray
  let mut values := [
    ("name", toJson name.toString), ("module", toJson (owner env name).toString),
    ("kind", toJson (kind constant)), ("proofValued", toJson proofValued),
    ("isStructure", toJson (getStructureInfo? env name).isSome),
    ("isClass", toJson (Lean.isClass env name)),
    ("isInstance", toJson (Meta.isInstanceCore env name)),
    ("type", toJson (← display constant.type false)),
    ("explicitType", toJson (← display constant.type true)),
    ("fields", toJson fields), ("parents", toJson parents), ("recursorRules", toJson rules),
    ("dependencies", namesJson orderedDependencies),
    ("proofReferences", namesJson orderedProof)]
  if let some context := structureContext then
    values := values ++ [("structureContext", context)]
  if let .ctorInfo ctor := constant then
    values := values ++ [
      ("constructorInductive", toJson ctor.induct.toString),
      ("constructorParameters", toJson ctor.numParams),
      ("constructorFields", toJson ctor.numFields),
      ("constructorTelescope", ← statementParts ctor.type)]
  if proofValued then
    values := values ++ [("statement", ← statementParts constant.type),
      ("localStatementContext", ← localStatementContext constant.type)]
    if includeAppliedPredicates then
      values := values ++ [("appliedPredicates", ← appliedPredicates module constant.type)]
  if let some ranges ← findDeclarationRanges? name then
    values := values ++ [("sourceLine", toJson ranges.range.pos.line)]
  if let some value := meaningBody then
    values := values ++ [
      ("body", toJson (← display value false)),
      ("explicitBody", toJson (← display value true includeProofReferences))]
  return { json := Json.mkObj values, meaning := orderedDependencies, proof := orderedProof }

def inspect (module displayNamespace : Name) (roots : Array Name) : MetaM Json := do
  let env ← getEnv
  let mut nodes : Std.HashMap Name Inspected := {}
  let mut reports : Array Json := #[]
  let mut boundaries : Std.HashMap Name Json := {}
  for root in roots do
    unless (env.checked.get.find? root).isSome do throwError "Unknown root {root}"
    unless owned env module root do
      throwError "Root {root} is not owned by the selected module or PhysicsLogic"
    let mut values := [("root", toJson root.toString),
      ("axioms", namesJson (← Lean.collectAxioms root))]
    for includeProof in [false, true] do
      let mut pending := #[root]
      let mut visited : Std.HashSet Name := {}
      let mut external : Std.HashSet Name := {}
      while !pending.isEmpty do
        let name := pending.back!
        pending := pending.pop
        if visited.contains name || external.contains name then continue
        unless (env.checked.get.find? name).isSome do throwError "Unknown dependency {name}"
        unless owned env module name do
          external := external.insert name
          if !boundaries.contains name then
            let some constant := env.checked.get.find? name
              | throwError "Unknown external dependency {name}"
            boundaries := boundaries.insert name <| Json.mkObj [
              ("name", toJson name.toString), ("module", toJson (owner env name).toString),
              ("kind", toJson (kind constant)),
              ("type", toJson (← display constant.type false)),
              ("explicitType", toJson (← display constant.type true))]
          continue
        visited := visited.insert name
        let node ← match nodes[name]? with
          | some node => pure node
          | none =>
            let node ← inspectNode env module name
            nodes := nodes.insert name node
            pure node
        pending := pending ++ node.meaning ++ (if includeProof then node.proof else #[])
      values := values ++ [
        ((if includeProof then "proofDeclarations" else "declarations"), namesJson visited.toArray),
        ((if includeProof then "proofExternalBoundaries" else "externalBoundaries"), namesJson external.toArray)]
    reports := reports.push <| Json.mkObj values
  let ordered := sortedNames (nodes.toArray.map Prod.fst)
  return Json.mkObj [
    ("schemaVersion", toJson (7 : Nat)),
    ("module", toJson module.toString),
    ("displayNamespace", toJson displayNamespace.toString),
    ("displayOpenNamespaces", toJson ((← getOpenDecls).toArray.filterMap fun
      | .simple name [] => some name.toString
      | _ => none)),
    ("scope", toJson "Elaborated types, data/predicate bodies, inductive constructors, recursor rules and structure fields; proof-valued bodies excluded."),
    ("humanSemanticApproval", toJson false),
    ("externalDefinitionsExpanded", toJson false),
    ("roots", toJson reports),
    ("externalNodes", toJson ((sortedNames (boundaries.toArray.map Prod.fst)).map
      fun name => boundaries[name]!)),
    ("nodes", toJson (ordered.map fun name => (nodes[name]!).json))]


/-- Discover every declaration owned by the selected semantic modules, including unused
helpers and generated instances. Follow only meaning dependencies, never proof bodies.
The conservative inventory does not claim that declarations are independent choices. -/
def inspectInventory (modules : Array Name) : MetaM Json := do
  let env ← getEnv
  if modules.isEmpty then throwError "An inventory requires at least one semantic module"
  let module := modules[0]!
  let roots := sortedNames <| env.constants.toList.toArray.filterMap fun (name, _) =>
    if modules.contains (owner env name) then some name else none
  if roots.isEmpty then throwError "No declarations found in inventory modules {modules}"
  let mut pending := roots
  let mut nodes : Std.HashMap Name Json := {}
  let mut boundaries : Std.HashMap Name Json := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if nodes.contains name || boundaries.contains name then continue
    let some constant := env.checked.get.find? name
      | throwError "Unknown inventory dependency {name}"
    if !owned env module name && !modules.contains (owner env name) then
      boundaries := boundaries.insert name <| Json.mkObj [
        ("name", toJson name.toString), ("module", toJson (owner env name).toString),
        ("kind", toJson (kind constant)),
        ("type", toJson (← display constant.type false)),
        ("explicitType", toJson (← display constant.type true))]
    else
      let node ← inspectNode env module name false false
      let origin := owner env name
      let role := if origin == Name.str module "SourceMap" then "source-map"
        else if origin == Name.str module "Coverage" then "coverage-interpretation"
        else if origin == Name.str module "Fidelity" then "fidelity-ledger-and-boundaries"
        else if modules.contains origin then "paper-semantics"
        else "shared-project-meaning"
      let mut details := node.json.setObjVal! "sourceRole" (toJson role)
      if let some documentation ← findDocString? env name then
        details := details.setObjVal! "docString" (toJson documentation)
      nodes := nodes.insert name details
      pending := pending ++ node.meaning
      if nodes.size % 250 == 0 then
        IO.eprintln s!"PHYSICSLOGIC_INVENTORY_PROGRESS|{module}: {nodes.size} declarations extracted"
  return Json.mkObj [
    ("schemaVersion", toJson (1 : Nat)),
    ("module", toJson module.toString),
    ("modules", namesJson modules),
    ("scope", toJson "All declarations owned by the paper main module and every helper, source-map, coverage-interpretation and fidelity module, together with transitive project meaning dependencies. Includes unused local definitions, structures, inherited restrictions, constructors, instances, coercions, theorem statements and assumptions, and auxiliary interpretation/provenance choices. Proof bodies are excluded; declaration counts are not counts of independent physical assumptions."),
    ("humanSemanticApproval", toJson false),
    ("externalDefinitionsExpanded", toJson false),
    ("definitionProofTermsElided", toJson true),
    ("roots", namesJson roots),
    ("externalNodes", toJson ((sortedNames (boundaries.toArray.map Prod.fst)).map
      fun name => boundaries[name]!)),
    ("nodes", toJson ((sortedNames (nodes.toArray.map Prod.fst)).map
      fun name => nodes[name]!))]

end MeaningInspection

private def takeDisplayOpens : List String → List Name × List String
  | "--open-namespace" :: name :: rest =>
    let (names, remaining) := takeDisplayOpens rest
    (name.toName :: names, remaining)
  | rest => ([], rest)

unsafe def main (arguments : List String) : IO UInt32 := do
  if let "--inventory-batch" :: moduleNames := arguments then
    if moduleNames.isEmpty then throw <| IO.userError "Usage: --inventory-batch PAPER_MODULE [HELPER_MODULE...]"
    if moduleNames.eraseDups != moduleNames then
      throw <| IO.userError "Duplicate inventory module"
    let modules := moduleNames.toArray.map String.toName
    let mut groups : Std.HashMap String (Array Name) := {}
    for name in moduleNames do
      let parts := name.splitOn "."
      unless parts.length >= 3 && parts.take 2 == ["PhysicsLogic", "Papers"] do
        throw <| IO.userError s!"Not a paper semantic module: {name}"
      let paper := String.intercalate "." (parts.take 3)
      groups := groups.insert paper ((groups[paper]?.getD #[]).push name.toName)
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules (modules.map fun name => { module := name }) {}
      (leakEnv := true) (loadExts := true)
    let papers := groups.toArray.map Prod.fst |>.qsort (· < ·)
    for paper in papers do
      let selected := groups[paper]!
      unless selected.contains paper.toName do
        throw <| IO.userError s!"Missing main paper module: {paper}"
      let ordered := #[paper.toName] ++ selected.filter (· != paper.toName)
      let report ← (MeaningInspection.inspectInventory ordered).run'
        |>.toIO' { fileName := "<meaning-inventory>", fileMap := default,
                   currNamespace := paper.toName, maxRecDepth := 10000, maxHeartbeats := 0 } { env }
      IO.println s!"PHYSICSLOGIC_SEMANTIC_INVENTORY|{report.compress}"
      (← IO.getStdout).flush
    return 0
  if let "--inventory" :: moduleNames := arguments then
    if moduleNames.isEmpty then throw <| IO.userError "Usage: --inventory MODULE [HELPER_MODULE...]"
    if moduleNames.eraseDups != moduleNames then
      throw <| IO.userError "Duplicate inventory module"
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let modules := moduleNames.toArray.map String.toName
    let env ← importModules (modules.map fun name => { module := name }) {}
      (leakEnv := true) (loadExts := true)
    let report ← (MeaningInspection.inspectInventory modules).run'
      |>.toIO' { fileName := "<meaning-inventory>", fileMap := default,
                 currNamespace := modules[0]!, maxRecDepth := 10000, maxHeartbeats := 0 } { env }
    IO.println report.compress
    return 0
  let (requestedNamespace, arguments) := match arguments with
    | "--display-namespace" :: name :: rest => (some name, rest)
    | _ => (none, arguments)
  let (displayOpens, arguments) := takeDisplayOpens arguments
  let (additionalModule, arguments) := match arguments with
    | "--also-import" :: name :: rest => (some name, rest)
    | _ => (none, arguments)
  let module :: roots := arguments
    | throw <| IO.userError "Usage: lake env lean --run scripts/InspectMeaning.lean [--display-namespace NAME] [--open-namespace NAME]... [--also-import MODULE] MODULE DECLARATION..."
  if roots.isEmpty then throw <| IO.userError "At least one declaration is required"
  let displayNamespace := (requestedNamespace.getD module).toName
  initSearchPath (← findSysroot)
  -- Runtime imports execute extensions: use only trusted local build inputs.
  enableInitializersExecution
  let imports : Array Import := #[{ module := module.toName }] ++
    additionalModule.toArray.map (fun name => { module := name.toName })
  let env ← importModules imports {} (leakEnv := true) (loadExts := true)
  if displayOpens.eraseDups != displayOpens then
    throw <| IO.userError "Duplicate display open namespace"
  for name in displayOpens do
    unless env.isNamespace name && !name.isAnonymous do
      throw <| IO.userError s!"Unknown display open namespace: {name}"
  let report ← (MeaningInspection.inspect module.toName displayNamespace (roots.toArray.map String.toName)).run'
    |>.toIO' { fileName := "<meaning-inspection>", fileMap := default, currNamespace := displayNamespace,
               openDecls := displayOpens.map (fun name => .simple name []),
               maxRecDepth := 10000, maxHeartbeats := 0 } { env }
  IO.println report.compress
  return 0
