import Lean

/-! Parse headers only: fixture imports and command bodies are never executed. -/

open Lean
set_option autoImplicit false

private def moduleParts : Name -> List String
  | .anonymous => []
  | .str parent component => moduleParts parent ++ [component]
  | .num parent component => moduleParts parent ++ [toString component]

private structure ParsedImports where
  modules : Array (List String)
  names : Array String
  errors : Array String
deriving ToJson

def main : IO Unit := do
  let input <- (← IO.getStdin).readToEnd
  let json <- IO.ofExcept (Json.parse input)
  let sources : Array String <- IO.ofExcept (fromJson? json)
  let mut results : Array ParsedImports := #[]
  for source in sources do
    let (imports, _, messages) <- Lean.Elab.parseImports source
    let mut errors : Array String := #[]
    for message in messages.toList do
      if message.severity == .error then
        errors := errors.push (← message.toString)
    let namedImports := imports.filter (fun item => !item.module.isAnonymous)
    if namedImports.size != imports.size && errors.isEmpty then
      errors := errors.push "Lean returned an anonymous import without a diagnostic"
    results := results.push {
      modules := namedImports.map (fun item => moduleParts item.module)
      names := namedImports.map (fun item => item.module.toString)
      errors }
  IO.println (toJson results).compress
