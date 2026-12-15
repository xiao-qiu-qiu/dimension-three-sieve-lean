import Audit

open Lean

-- Inspect every declaration attached to each source, including generated auxiliaries.
run_cmd do
  let path ← IO.FS.realPath (← getFileName)
  let some run := path.parent | throwError "Missing run directory"
  let src ← IO.FS.realPath (run / ".." / ".." / "src")
  let mut pending : Std.HashSet String := {}
  for entry in ← src.readDir do
    if entry.fileName.endsWith ".lean" then
      pending := pending.insert (entry.fileName.dropEnd 5).toString
  unless pending.contains "Main" && pending.contains "Audit" do
    throwError "Missing Main or Audit source"
  let upstream := "Conjectures.Goldbach.Landau1900Selberg1954KPrimeFactorsAsymptotic.Mertens"
  pending := pending.insert upstream
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut found : NameSet := {}
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for mod in env.header.moduleNames, contents in env.header.moduleData do
    unless pending.contains mod.toString do continue
    pending := pending.erase mod.toString
    let mut localThms : Nat := 0
    for info in contents.constants do
      if let .axiomInfo _ := info then throwError "Local postulate {info.name}"
      for ax in ← collectAxioms info.name do
        unless allowed.contains ax do throwError "{info.name} uses {ax}"
        found := found.insert ax
      if info.isTheorem then localThms := localThms + 1
    logInfo m!"{mod} {contents.constants.size} declarations, {localThms} theorems"
    if mod.toString != upstream then
      modules := modules + 1
      declarations := declarations + contents.constants.size
      theorems := theorems + localThms
  unless pending.isEmpty do throwError "Unaudited files {pending.toList}"
  for ax in allowed do
    unless found.contains ax do throwError "Expected axiom {ax} missing"
  logInfo m!"Project: {modules} modules, {declarations} declarations, {theorems} theorems"
  logInfo m!"Axiom union {found.toList}"
