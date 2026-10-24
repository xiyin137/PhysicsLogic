import Lean.Elab.Command
import Lean.Data.Json
import Lean.Meta.Basic
import Lean.Util.FoldConsts
import PhysicsLogic

/-!
# Elaborated Independent Paper-Fidelity Inventory

Correctness of selected ledger rows is insufficient when a declared route,
paper conclusion, or entire countermodel boundary can be omitted. Inspect the
actual elaborated source-map and fidelity declarations instead of trusting
matching names, comments, or a separate hand-maintained inventory.
This is an automated check of formal ledger coverage and consistency. Neither
the term `fidelity_certificate` nor a matching inventory establishes human
semantic review or the physical faithfulness of the definitions.
-/

open Lean Meta Elab Command
open PhysicsLogic.Logic

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

private structure CatalogRouteDetails where
  identifier : String
  kind : String
  predecessors : Array String
  steps : Array String
  outputs : Array String
deriving FromJson, BEq

private def routeDetailsAgree
    (expected actual : Array CatalogRouteDetails) : Bool :=
  expected == actual

private def checkRouteDetailsComparator : CommandElabM Unit := do
  let route : CatalogRouteDetails := {
    identifier := "conclusion", kind := "interpretation",
    predecessors := #["setup", "calibration"],
    steps := #["compare", "interpret"], outputs := #["result", "qualification"]
  }
  unless routeDetailsAgree #[route] #[route] do
    throwError "Route comparator rejects identical records"
  let mutations : Array CatalogRouteDetails := #[
    { route with identifier := "setup" }, { route with kind := "calculation" },
    { route with predecessors := #["setup", "conclusion"] },
    { route with steps := #["compare", "calibrate"] },
    { route with outputs := #["result", "otherQualification"] },
    { route with predecessors := route.predecessors.reverse },
    { route with steps := route.steps.reverse },
    { route with outputs := route.outputs.reverse }]
  for mutated in mutations do
    if routeDetailsAgree #[route] #[mutated] then
      throwError "Route comparator accepted a field or order mutation"
  if routeDetailsAgree #[route] #[] || routeDetailsAgree #[route] #[route, route] then
    throwError "Route comparator accepted missing or duplicate records"

private structure PaperFidelityInventory where
  claims : Nat
  conclusions : Nat
  reviewedConclusions : Nat
  unreviewedConclusions : Array Name
  diagnosticReviews : Array String
  reviewedClaims : Nat
  routes : Nat
  routeDetails : Array CatalogRouteDetails
  boundaries : Nat
  failures : Array String

private structure CatalogPaperSemanticInventory where
  sourceClaimCount : Nat
  sourceRouteCount : Nat
  fidelityBoundaryCount : Nat
deriving FromJson

private structure CatalogPaperEdition where
  paper : String
  semanticInventory : CatalogPaperSemanticInventory
  routeDetails : Array CatalogRouteDetails
deriving FromJson

private structure CatalogAggregateSemanticInventory where
  activePaperCount : Nat
  papersWithFidelity : Nat
  sourceClaimCount : Nat
  sourceRouteCount : Nat
  fidelityBoundaryCount : Nat
deriving FromJson

private structure PaperEditionCatalog where
  inventory : CatalogAggregateSemanticInventory
  editions : Array CatalogPaperEdition
deriving FromJson

private def loadPaperEditionCatalog : IO PaperEditionCatalog := do
  let source ← IO.FS.readFile "docs/papers/catalog.json"
  let json ←
    match Json.parse source with
    | .ok parsed => pure parsed
    | .error error =>
        throw <| IO.userError s!"Invalid paper-edition source catalog: {error}"
  match fromJson? json with
  | .ok catalog => pure catalog
  | .error error =>
      throw <| IO.userError s!"Invalid paper-edition semantic inventory: {error}"

private partial def elaboratedListElements (value : Expr) : MetaM (Array Expr) := do
  let normalized ← whnf value
  match normalized.getAppFn with
  | .const ``List.nil _ =>
      return #[]
  | .const ``List.cons _ =>
      let arguments := normalized.getAppArgs
      if arguments.size < 3 then
        throwError "Malformed elaborated list constructor: {normalized}"
      let head := arguments[arguments.size - 2]!
      let tail ← elaboratedListElements arguments[arguments.size - 1]!
      return #[head] ++ tail
  | _ =>
      throwError "Expected a concrete elaborated fidelity list: {normalized}"

private def elaboratedConstructorName (value : Expr) : MetaM Name := do
  let normalized ← whnf value
  match normalized.getAppFn with
  | .const name _ =>
      match ← getConstInfo name with
      | .ctorInfo _ => return name
      | _ =>
          throwError "Expected an elaborated constructor, found {name}"
  | _ =>
      throwError "Expected an elaborated constructor: {normalized}"

private def elaboratedLedgerIds
    (entries : Array Expr) (projection : Name) : MetaM NameSet := do
  let mut selected : NameSet := {}
  for entry in entries do
    let identifier ←
      elaboratedConstructorName (← mkAppM projection #[entry])
    selected := selected.insert identifier
  return selected

private def independentClaimReviewDiagnostic
    (module : Name) (argument : Expr) (claim : Name) : MetaM String := do
  let selected ← mkConstWithFreshMVarLevels claim
  let dependencies ←
    elaboratedListElements
      (← mkAppM ``PaperArgument.claimDependencyStepIds #[argument, selected])
  let epistemics ←
    elaboratedListElements
      (← mkAppM ``PaperArgument.claimJustifications #[argument, selected])
  let dependencyNames ← dependencies.mapM fun step =>
    return (← elaboratedConstructorName step).getString!
  let epistemicNames ← epistemics.mapM fun status =>
    return (← elaboratedConstructorName status).getString!
  return s!"FIDELITY_REVIEW|{module}|{claim.getString!}|\
    {String.intercalate "," dependencyNames.toList}|\
    {String.intercalate "," epistemicNames.toList}"

private def auditCountermodelRows
    (module : Name) (boundary : InductiveVal) (matrixName : Name) :
    MetaM (Array String) := do
  let matrix ← mkConstWithFreshMVarLevels matrixName
  forallTelescope (← inferType matrix) fun parameters _ => do
    let mut failures : Array String := #[]
    for constructor in boundary.ctors do
      let selected ← mkConstWithFreshMVarLevels constructor
      let row ← whnf <| mkApp (mkAppN matrix parameters) selected
      unless row.isAppOfArity ``And 2 do
        failures := failures.push
          s!"{module}: boundary {constructor} is not a retained-and-rejected separation"
        continue
      let retained ← whnf row.getAppArgs[0]!
      if retained.isConstOf ``True || retained.isConstOf ``False then
        failures := failures.push
          s!"{module}: boundary {constructor} retains a trivial proposition \
            instead of actual physical content"
      let rejected := row.getAppArgs[1]!
      unless rejected.isAppOfArity ``Not 1 do
        failures := failures.push
          s!"{module}: boundary {constructor} does not reject a stronger proposition"
        continue
      let rejectedValue ← whnf rejected.getAppArgs[0]!
      if rejectedValue.isConstOf ``True || rejectedValue.isConstOf ``False then
        failures := failures.push
          s!"{module}: boundary {constructor} rejects a trivial proposition \
            instead of a stronger physical claim"
    return failures

private def auditPaperFidelityWithRouted
    (module : Name) (routedName : Name) (routed : Expr)
    (diagnose : Bool) :
    MetaM PaperFidelityInventory := do
  let dependenciesName := Name.str module "claimDependencyLedger"
  let epistemicsName := Name.str module "claimEpistemicLedger"
  let routesName := Name.str module "routeDependencyLedger"
  let boundaryName := Name.str module "BoundaryId"
  let matrixName := Name.str module "countermodelMatrix"
  let staticName := Name.str module "static_fidelity_checks_pass"
  let matrixProofName := Name.str module "countermodel_matrix_is_realized"
  let certificateName := Name.str module "fidelity_certificate"
  let environment ← getEnv
  for name in
      #[routedName, dependenciesName, epistemicsName, routesName,
        boundaryName, matrixName, staticName, matrixProofName,
        certificateName] do
    unless environment.contains name do
      throwError "{module}: missing elaborated fidelity declaration {name}"

  let argument ← mkAppM ``RoutedArgument.argument #[routed]
  let claims ←
    elaboratedListElements (← mkAppM ``PaperArgument.claims #[argument])
  let declaredRoutes ←
    elaboratedListElements (← mkAppM ``RoutedArgument.routes #[routed])
  let routeDetails ← declaredRoutes.mapM fun route => do
    let identifier ← elaboratedConstructorName (← mkAppM ``ArgumentRoute.id #[route])
    let kind ← elaboratedConstructorName (← mkAppM ``ArgumentRoute.kind #[route])
    let names := fun projection => do
      let values ← elaboratedListElements (← mkAppM projection #[route])
      values.mapM fun value => return (← elaboratedConstructorName value).getString!
    return ({
      identifier := identifier.getString!
      kind := kind.getString!
      predecessors := ← names ``ArgumentRoute.dependsOn
      steps := ← names ``ArgumentRoute.steps
      outputs := ← names ``ArgumentRoute.outputs
    } : CatalogRouteDetails)
  let dependencies ←
    elaboratedListElements (← mkConstWithFreshMVarLevels dependenciesName)
  let epistemics ←
    elaboratedListElements (← mkConstWithFreshMVarLevels epistemicsName)
  let reviewedRoutes ←
    elaboratedListElements (← mkConstWithFreshMVarLevels routesName)

  let declaredClaimIds ←
    elaboratedLedgerIds claims ``Claim.id
  let declaredRouteIds ←
    elaboratedLedgerIds declaredRoutes ``ArgumentRoute.id
  let dependencyIds ←
    elaboratedLedgerIds dependencies
      ``PaperFidelity.ClaimDependencyExpectation.claim
  let epistemicIds ←
    elaboratedLedgerIds epistemics
      ``PaperFidelity.ClaimEpistemicExpectation.claim
  let reviewedRouteIds ←
    elaboratedLedgerIds reviewedRoutes
      ``PaperFidelity.RouteDependencyExpectation.route
  let mainConclusionExpression ←
    mkAppM ``PaperArgument.mainConclusion #[argument]
  let mainConclusion ←
    elaboratedConstructorName mainConclusionExpression

  let mut conclusions : NameSet := {}
  for claim in claims do
    let role ←
      elaboratedConstructorName (← mkAppM ``Claim.role #[claim])
    if role == ``ClaimRole.mainConclusion then
      conclusions := conclusions.insert
        (← elaboratedConstructorName (← mkAppM ``Claim.id #[claim]))

  let mut failures : Array String := #[]
  let mut diagnosticReviews : Array String := #[]
  if dependencies.isEmpty || epistemics.isEmpty then
    failures := failures.push
      s!"{module}: independent claim ledgers must contain actual reviewed claims"
  if reviewedRoutes.isEmpty || declaredRoutes.isEmpty then
    failures := failures.push
      s!"{module}: source and reviewed route inventories must be nonempty"
  if dependencies.size != dependencyIds.toList.length then
    failures := failures.push
      s!"{module}: independent dependency ledger repeats a claim"
  if epistemics.size != epistemicIds.toList.length then
    failures := failures.push
      s!"{module}: independent epistemic ledger repeats a claim"
  if reviewedRoutes.size != reviewedRouteIds.toList.length then
    failures := failures.push
      s!"{module}: independent route ledger repeats a declared route"
  unless dependencyIds.contains mainConclusion &&
      epistemicIds.contains mainConclusion do
    failures := failures.push
      s!"{module}: selected paper conclusion {mainConclusion} is absent \
        from an independent claim ledger"
  if diagnose then
    for conclusion in conclusions.toList do
      unless dependencyIds.contains conclusion &&
          epistemicIds.contains conclusion do
        diagnosticReviews := diagnosticReviews.push
          (← independentClaimReviewDiagnostic module argument conclusion)
  for conclusion in conclusions.toList do
    unless dependencyIds.contains conclusion &&
        epistemicIds.contains conclusion do
      failures := failures.push
        s!"{module}: public main conclusion {conclusion} lacks independent \
          dependency or epistemic review"
  for identifier in dependencyIds.toList do
    unless declaredClaimIds.contains identifier do
      failures := failures.push
        s!"{module}: dependency ledger reviews nonexistent source claim {identifier}"
    unless epistemicIds.contains identifier do
      failures := failures.push
        s!"{module}: dependency-reviewed claim {identifier} lacks epistemic review"
  for identifier in epistemicIds.toList do
    unless declaredClaimIds.contains identifier do
      failures := failures.push
        s!"{module}: epistemic ledger reviews nonexistent source claim {identifier}"
    unless dependencyIds.contains identifier do
      failures := failures.push
        s!"{module}: epistemically reviewed claim {identifier} lacks dependency review"
  for route in declaredRouteIds.toList do
    unless reviewedRouteIds.contains route do
      failures := failures.push
        s!"{module}: source route {route} lacks independent predecessor review"
  for route in reviewedRouteIds.toList do
    unless declaredRouteIds.contains route do
      failures := failures.push
        s!"{module}: independent ledger reviews nonexistent source route {route}"

  let boundaryInfo ← getConstInfo boundaryName
  let boundaries ←
    match boundaryInfo with
    | .inductInfo boundary =>
        if boundary.ctors.isEmpty then
          failures := failures.push
            s!"{module}: countermodel boundary index has no physical cases"
        failures := failures ++
          (← auditCountermodelRows module boundary matrixName)
        pure boundary.ctors.length
    | _ =>
        throwError "{module}: countermodel boundary is not an inductive type"

  let certificate ← getConstInfo certificateName
  let used := certificate.getUsedConstantsAsSet
  for required in
      #[routedName, dependenciesName, epistemicsName, routesName,
        matrixName, staticName, matrixProofName] do
    unless used.contains required do
      failures := failures.push
        s!"{module}: fidelity certificate does not actually use {required}"

  return {
    claims := claims.size
    conclusions := conclusions.toList.length
    reviewedConclusions :=
      (conclusions.toList.filter fun conclusion =>
        dependencyIds.contains conclusion &&
          epistemicIds.contains conclusion).length
    unreviewedConclusions :=
      (conclusions.toList.filter fun conclusion =>
        !dependencyIds.contains conclusion ||
          !epistemicIds.contains conclusion).toArray
    diagnosticReviews := diagnosticReviews
    reviewedClaims := dependencies.size
    routes := declaredRoutes.size
    routeDetails := routeDetails
    boundaries := boundaries
    failures := failures
  }

private def auditPaperFidelity
    (module : Name) (diagnose : Bool) : MetaM PaperFidelityInventory := do
  let paper := module.getPrefix
  let direct := Name.str paper "routedArgument"
  let sourceMapped :=
    Name.str (Name.str paper "SourceMap") "routedArgument"
  let environment ← getEnv
  let routedName :=
    if environment.contains direct then direct else sourceMapped
  let routed ← mkConstWithFreshMVarLevels routedName
  forallTelescope (← inferType routed) fun parameters _ =>
    auditPaperFidelityWithRouted module routedName (mkAppN routed parameters)
      diagnose

elab "audit_independent_paper_fidelity" : command => do
  checkRouteDetailsComparator
  let environment ← getEnv
  let modules := environment.allImportedModuleNames.filter fun module =>
    let name := module.toString
    name.startsWith "PhysicsLogic.Papers." &&
      name.endsWith ".Fidelity" &&
        (name.splitOn ".").length == 4
  if modules.isEmpty then
    throwError "No independently certified primary-paper modules were imported"
  let catalog ← liftIO loadPaperEditionCatalog
  let mut catalogEntries : Std.HashMap String CatalogPaperSemanticInventory := {}
  let mut catalogRoutes : Std.HashMap String (Array CatalogRouteDetails) := {}
  for edition in catalog.editions do
    if catalogEntries.contains edition.paper then
      throwError "Duplicate paper-edition catalog entry: {edition.paper}"
    catalogEntries := catalogEntries.insert edition.paper edition.semanticInventory
    catalogRoutes := catalogRoutes.insert edition.paper edition.routeDetails
  if catalog.inventory.activePaperCount != modules.size then
    throwError "Paper-edition active census {catalog.inventory.activePaperCount} \
      disagrees with {modules.size} elaborated fidelity modules"
  if catalog.inventory.papersWithFidelity != modules.size then
    throwError "Paper-edition fidelity census {catalog.inventory.papersWithFidelity} \
      disagrees with {modules.size} elaborated fidelity modules"
  if catalogEntries.size != modules.size then
    throwError "Paper-edition catalog contains {catalogEntries.size} entries \
      for {modules.size} elaborated fidelity modules"

  let mut claims : Nat := 0
  let mut conclusions : Nat := 0
  let mut reviewedConclusions : Nat := 0
  let mut reviewedClaims : Nat := 0
  let mut routes : Nat := 0
  let mut boundaries : Nat := 0
  let mut failures : Array String := #[]
  let diagnosticFilter ← liftIO <| IO.getEnv "PHYSICSLOGIC_FIDELITY_DIAGNOSTIC"
  for module in modules do
    let diagnose :=
      match diagnosticFilter with
      | none => false
      | some filter =>
          (filter.splitOn ",").any fun candidate =>
            module.toString.endsWith s!".{candidate}.Fidelity"
    let result ← liftTermElabM <| auditPaperFidelity module diagnose
    let paperName := module.getPrefix.getString!
    unless (catalogRoutes[paperName]?).any (routeDetailsAgree result.routeDetails) do
      failures := failures.push
        s!"{module}: catalog route identifiers, kinds, ordered predecessors, steps or outputs \
          disagree with actual elaborated source routes"
    match catalogEntries[paperName]? with
    | none =>
        failures := failures.push
          s!"{module}: no independent paper-edition catalog entry"
    | some recorded =>
        if result.claims != recorded.sourceClaimCount then
          failures := failures.push
            s!"{module}: elaborated source claim count {result.claims} \
              disagrees with catalog count {recorded.sourceClaimCount}"
        if result.routes != recorded.sourceRouteCount then
          failures := failures.push
            s!"{module}: elaborated route count {result.routes} \
              disagrees with catalog count {recorded.sourceRouteCount}"
        if result.boundaries != recorded.fidelityBoundaryCount then
          failures := failures.push
            s!"{module}: elaborated physical boundary count {result.boundaries} \
              disagrees with catalog count {recorded.fidelityBoundaryCount}"
    claims := claims + result.claims
    conclusions := conclusions + result.conclusions
    reviewedConclusions := reviewedConclusions + result.reviewedConclusions
    reviewedClaims := reviewedClaims + result.reviewedClaims
    routes := routes + result.routes
    boundaries := boundaries + result.boundaries
    failures := failures ++ result.failures
    for diagnostic in result.diagnosticReviews do
      logInfo m!"{diagnostic}"
    unless result.unreviewedConclusions.isEmpty do
      logInfo m!"Independent conclusion-ledger gap: {module}, \
        {result.unreviewedConclusions.size} public claims: \
        {result.unreviewedConclusions.toList}"

  if catalog.inventory.sourceClaimCount != claims then
    failures := failures.push
      s!"Catalog aggregate source claims {catalog.inventory.sourceClaimCount} \
        disagree with {claims} elaborated source claims"
  if catalog.inventory.sourceRouteCount != routes then
    failures := failures.push
      s!"Catalog aggregate routes {catalog.inventory.sourceRouteCount} \
        disagree with {routes} elaborated routes"
  if catalog.inventory.fidelityBoundaryCount != boundaries then
    failures := failures.push
      s!"Catalog aggregate physical boundaries \
        {catalog.inventory.fidelityBoundaryCount} disagree with \
        {boundaries} elaborated countermodel boundaries"

  unless failures.isEmpty do
    throwError "Independent paper-fidelity inventory failed:\n\
      {String.intercalate "\n" failures.toList}"

  logInfo m!"Independent paper-fidelity inventory passed: \
    {modules.size} paper modules with checked fidelity ledgers, \
    {claims} registered source claims, \
    {reviewedConclusions}/{conclusions} public main conclusions covered by both claim ledgers, \
    {reviewedClaims} claims covered by dependency and epistemic ledgers, \
    {routes} source routes checked against predecessor ledgers, and \
    {boundaries} inhabited retained-versus-rejected countermodel boundaries; \
    source-derived catalog claims, routes, and boundaries agree for every paper; \
    all route identifiers, kinds, ordered predecessors, steps and outputs agree \
    with their independent elaborated projections. \
    This automated inventory does not establish physical fidelity or human semantic review."

audit_independent_paper_fidelity
