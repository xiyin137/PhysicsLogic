import Lean.Elab.Command
import Lean.Util.CollectAxioms
import PhysicsLogic

/-!
# Exhaustive Production Proof-Axiom Inventory

The reviewed declaration inventory remains in `CheckFormalLogic.lean`, but
every elaborated declaration owned by a production module is independently
discovered from Lean's environment, including generated and unused declarations.
Source declarations are additionally cross-checked against that environment.
One shared visited set keeps the complete dependency traversal practical.
-/

open Lean Elab Command

private def stripLeanSourceComments (source : String) : String :=
  Id.run do
    let characters := source.toList.toArray
    let mut retained : Array Char := #[]
    let mut index := 0
    let mut commentDepth := 0
    let mut lineComment := false
    let mut quoted := false
    let mut escaped := false
    while index < characters.size do
      let current := characters[index]!
      let next := characters.getD (index + 1) '\n'
      if lineComment then
        if current == '\n' then
          retained := retained.push current
          lineComment := false
        index := index + 1
      else if commentDepth > 0 then
        if current == '/' && next == '-' then
          commentDepth := commentDepth + 1
          index := index + 2
        else if current == '-' && next == '/' then
          commentDepth := commentDepth - 1
          index := index + 2
        else
          if current == '\n' then
            retained := retained.push current
          index := index + 1
      else if quoted then
        if current == '\n' then
          retained := retained.push current
        if escaped then
          escaped := false
        else if current == '\\' then
          escaped := true
        else if current == '"' then
          quoted := false
        index := index + 1
      else if current == '-' && next == '-' then
        lineComment := true
        index := index + 2
      else if current == '/' && next == '-' then
        retained := retained.push ' '
        commentDepth := 1
        index := index + 2
      else if current == '"' then
        retained := retained.push ' '
        quoted := true
        index := index + 1
      else
        retained := retained.push current
        index := index + 1
    return String.ofList retained.toList

private def stripLeanSourceAttributes (source : String) : String :=
  Id.run do
    let characters := source.toList.toArray
    let mut retained : Array Char := #[]
    let mut index := 0
    let mut attributeDepth := 0
    while index < characters.size do
      let current := characters[index]!
      let next := characters.getD (index + 1) '\n'
      if attributeDepth > 0 then
        if current == '[' then
          attributeDepth := attributeDepth + 1
        else if current == ']' then
          attributeDepth := attributeDepth - 1
        retained := retained.push (if current == '\n' then '\n' else ' ')
        index := index + 1
      else if current == '@' && next == '[' then
        retained := retained.push ' ' |>.push ' '
        attributeDepth := 1
        index := index + 2
      else
        retained := retained.push current
        index := index + 1
    return String.ofList retained.toList

private def sourceDeclaredTheoremLeaves (source : String) : Std.HashSet String :=
  Id.run do
    let mut declarations : Std.HashSet String := {}
    let mut awaitingName := false
    for rawLine in (stripLeanSourceAttributes (stripLeanSourceComments source)).splitOn "\n" do
      let line := rawLine.trimAscii.toString
      if line.isEmpty then
        continue
      let words :=
        (line.splitToList fun character => character.isWhitespace).filter
          fun word => !word.isEmpty
      let mut candidate : Option String := none
      if awaitingName then
        if let first :: _ := words then
          candidate := some first
          awaitingName := false
      else
        let declaration := words.dropWhile fun word =>
          word == "private" || word == "protected" ||
            word == "noncomputable" || word == "unsafe" ||
              word == "local" || word == "scoped"
        if let kind :: remaining := declaration then
          if kind == "theorem" || kind == "lemma" then
            if let name :: _ := remaining then
              candidate := some name
            else
              awaitingName := true
      if let some rawName := candidate then
        let withoutType := (rawName.splitOn ":").headD rawName
        let withoutArguments := (withoutType.splitOn "(").headD withoutType
        let leaf := (withoutArguments.splitOn ".").getLastD withoutArguments
        unless leaf.isEmpty do
          declarations := declarations.insert leaf
    return declarations

private def auxiliaryPaperSourceModule (module : Name) : Bool :=
  let source := module.toString
  source.startsWith "PhysicsLogic.Papers." &&
    (source.endsWith ".SourceMap" || source.endsWith ".Coverage") &&
      (source.splitOn ".").length == 4

private def foundationalAxiom (name : Name) : Bool :=
  name == ``propext || name == ``Classical.choice || name == ``Quot.sound

private def nativeDecisionOwner? : Name → Option Name
  | .str (.str owner "_native") "native_decide" => some owner
  | .str parent _ => nativeDecisionOwner? parent
  | .num parent _ => nativeDecisionOwner? parent
  | .anonymous => none

elab "audit_physicslogic_axiom_inventory" : command => do
  let scannerSample :=
    "/- theorem counterfeit : True := by trivial -/\n" ++
    "def text := \"theorem counterfeitString\"\n" ++
    "@[simp] theorem inlineAttribute : True := by trivial\n" ++
    "@[test (nested := [one, two]),\n simp] private lemma hiddenLemma : True := by trivial\n" ++
    "protected theorem\n  Qualified.splitName : True := by trivial\n"
  let scannerLeaves := sourceDeclaredTheoremLeaves scannerSample
  unless scannerLeaves.size == 3 &&
      ["inlineAttribute", "hiddenLemma", "splitName"].all scannerLeaves.contains do
    throwError "Source theorem discovery lost attributed, private, or multiline declarations"
  let environment ← getEnv
  let inventory ← liftIO <| IO.FS.readFile "scripts/CheckFormalLogic.lean"
  let mut declarations : Array Name := #[]
  let mut seen : NameSet := {}
  for line in inventory.splitOn "\n" do
    if let some rawName := line.dropPrefix? "#print axioms " then
      let name := rawName.toString.trimAscii.toString.toName
      if `PhysicsLogic |>.isPrefixOf name then
        unless environment.contains name do
          throwError "Reviewed axiom inventory names missing declaration {name}"
        unless seen.contains name do
          declarations := declarations.push name
          seen := seen.insert name

  let mut sourceTheoremLeaves : Std.HashMap Name (Std.HashSet String) := {}
  let mut sourceNativeDecisionModules : NameSet := {}
  for module in environment.allImportedModuleNames do
    unless `PhysicsLogic |>.isPrefixOf module do
      continue
    let sourcePath : System.FilePath :=
      s!"{module.toString.replace "." "/"}.lean"
    unless ← sourcePath.pathExists do
      throwError "Production module has no inspectable source file {sourcePath}"
    let source ← liftIO <| IO.FS.readFile sourcePath
    if (stripLeanSourceComments source).containsSubstr "native_decide" then
      unless auxiliaryPaperSourceModule module do
        throwError
          "Compiler-trusted native_decide appears in non-auxiliary production module {module}"
      sourceNativeDecisionModules := sourceNativeDecisionModules.insert module
    sourceTheoremLeaves := sourceTheoremLeaves.insert module
      (sourceDeclaredTheoremLeaves source)

  let mut sourceTheorems : Nat := 0
  let mut elaboratedDeclarations : Nat := 0
  let mut elaboratedTheorems : Nat := 0
  let mut discoveredTheorems : Nat := 0
  let mut matchedTheoremLeaves : Std.HashMap Name (Std.HashSet String) := {}
  for (name, constant) in environment.constants do
    let some moduleIndex := environment.getModuleIdxFor? name | continue
    let module := environment.allImportedModuleNames[moduleIndex.toNat]!
    let some leaves := sourceTheoremLeaves[module]? | continue
    elaboratedDeclarations := elaboratedDeclarations + 1
    if let .thmInfo _ := constant then
      elaboratedTheorems := elaboratedTheorems + 1
      if let .str _ leaf := name then
        if leaves.contains leaf then
          sourceTheorems := sourceTheorems + 1
          matchedTheoremLeaves := matchedTheoremLeaves.insert module
            ((matchedTheoremLeaves.getD module {}).insert leaf)
    unless seen.contains name do
      declarations := declarations.push name
      seen := seen.insert name
      if let .thmInfo _ := constant then
        discoveredTheorems := discoveredTheorems + 1

  let mut verifiedElaboratedDeclarations : Nat := 0
  for (name, _) in environment.constants do
    let some moduleIndex := environment.getModuleIdxFor? name | continue
    let module := environment.allImportedModuleNames[moduleIndex.toNat]!
    unless sourceTheoremLeaves.contains module do
      continue
    unless seen.contains name do
      throwError "Elaborated production declaration escaped the proof inventory: {name}"
    verifiedElaboratedDeclarations := verifiedElaboratedDeclarations + 1
  unless verifiedElaboratedDeclarations == elaboratedDeclarations do
    throwError "Elaborated production declaration inventory count is inconsistent"

  let mut unresolvedTheorems : Array String := #[]
  for (module, leaves) in sourceTheoremLeaves do
    let matched := matchedTheoremLeaves.getD module {}
    for leaf in leaves do
      unless matched.contains leaf do
        unresolvedTheorems := unresolvedTheorems.push s!"{module}.{leaf}"
  unless unresolvedTheorems.isEmpty do
    throwError "Source-authored theorems escaped the proof inventory: \
      {String.intercalate ", " unresolvedTheorems.toList}"

  if declarations.isEmpty then
    throwError "Reviewed production axiom inventory is empty"

  let mut kernelFoundedDeclarations : Array Name := #[]
  let mut auxiliaryDeclarations : Array Name := #[]
  for declaration in declarations do
    let some moduleIndex := environment.getModuleIdxFor? declaration
      | throwError "Reviewed production declaration has no source module: {declaration}"
    let module := environment.allImportedModuleNames[moduleIndex.toNat]!
    if auxiliaryPaperSourceModule module then
      auxiliaryDeclarations := auxiliaryDeclarations.push declaration
    else
      kernelFoundedDeclarations := kernelFoundedDeclarations.push declaration

  if kernelFoundedDeclarations.isEmpty then
    throwError "Production axiom inventory has no non-auxiliary declarations"

  let kernelFoundedTraversal : Lean.CollectAxioms.M Unit := do
    for declaration in kernelFoundedDeclarations do
      Lean.CollectAxioms.collect declaration
  let (_, kernelFoundedState) :=
    (kernelFoundedTraversal.run environment).run {}

  for axiomName in kernelFoundedState.axioms do
    unless foundationalAxiom axiomName do
      throwError
        "Non-auxiliary production declaration depends on nonfoundational axiom {axiomName}"

  let auxiliaryTraversal : Lean.CollectAxioms.M Unit := do
    for declaration in auxiliaryDeclarations do
      Lean.CollectAxioms.collect declaration
  let (_, state) :=
    (auxiliaryTraversal.run environment).run kernelFoundedState

  let mut compilerAssisted : Nat := 0
  let mut sourceMapCompilerAssisted : Nat := 0
  let mut semanticCoverageCompilerAssisted : Nat := 0
  for axiomName in state.axioms do
    if foundationalAxiom axiomName then
      continue
    if axiomName.toString.containsSubstr "._native.native_decide." then
      let some moduleIndex := environment.getModuleIdxFor? axiomName
        | throwError "Compiler-assisted axiom has no source module: {axiomName}"
      let moduleName :=
        environment.allImportedModuleNames[moduleIndex.toNat]!
      unless auxiliaryPaperSourceModule moduleName do
        throwError
          "Compiler-assisted axiom {axiomName} originates outside an auxiliary paper module: {moduleName}"
      unless sourceNativeDecisionModules.contains moduleName do
        throwError
          "Compiler-assisted axiom {axiomName} has no explicit native_decide site in source module {moduleName}"
      let some owner := nativeDecisionOwner? axiomName
        | throwError "Compiler-assisted axiom has no named declaration owner: {axiomName}"
      let some (.thmInfo _) := environment.find? owner
        | throwError "Compiler-assisted axiom {axiomName} belongs to non-theorem {owner}"
      unless environment.getModuleIdxFor? owner == some moduleIndex do
        throwError "Compiler-assisted axiom {axiomName} has a different source module from {owner}"
      let .str _ ownerLeaf := owner
        | throwError "Compiler-assisted axiom {axiomName} has an anonymous theorem owner"
      unless (sourceTheoremLeaves.getD moduleName {}).contains ownerLeaf do
        throwError "Compiler-assisted axiom {axiomName} is not owned by a source-authored theorem"
      compilerAssisted := compilerAssisted + 1
      if moduleName.toString.endsWith ".SourceMap" then
        sourceMapCompilerAssisted := sourceMapCompilerAssisted + 1
      else
        semanticCoverageCompilerAssisted := semanticCoverageCompilerAssisted + 1
      continue
    throwError "Production proof inventory depends on unexpected axiom {axiomName}"

  logInfo m!"Exhaustive production axiom inventory passed: \
    {declarations.size} unique declarations, \
    {elaboratedDeclarations} elaborated production declarations, \
    {elaboratedTheorems} elaborated production theorems, \
    {sourceTheorems} source-authored production theorems, \
    {discoveredTheorems} automatically discovered theorem declarations, \
    {kernelFoundedDeclarations.size} compiler-free non-auxiliary declarations, \
    {auxiliaryDeclarations.size} explicitly scoped auxiliary declarations, \
    {state.axioms.size} distinct axioms, \
    {compilerAssisted} compiler-assisted auxiliary axioms \
    ({sourceMapCompilerAssisted} source-map, \
      {semanticCoverageCompilerAssisted} semantic-coverage)."

audit_physicslogic_axiom_inventory
