import HigherToposTheory

/-!
# Axiom audit

Every declaration from a `HigherToposTheory` module may depend only on the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. `lake --wfail build` elaborates this file as part
of the test library, so a custom axiom or a `sorry` anywhere in the Book fails the build. This
check replaces per-file `#print axioms` commands, whose output is informational and fails nothing.
The audit also fails when a reachable declaration is missing, reporting the declarations that
refer to it directly.

The traversal follows types, definition and proof bodies, and constructors, sharing one visited
set across all roots. The audit sees the modules that `HigherToposTheory` imports, so this file
also checks that the root imports every module under `HigherToposTheory/`. Keep this file a
non-`module` file: only then are the bodies of imported theorems visible.
-/

open Lean Elab Command

namespace HigherToposTheoryTests.AxiomAudit

/-- The axioms a Book declaration may depend on. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

private structure Reachability where
  axioms : NameSet
  /-- The missing name and its immediate caller, if reached through a reference. -/
  missing : Std.HashSet (Name × Option Name)

private def reachable (findDecl : Name → Option ConstantInfo) (roots : Array Name) :
    Reachability := Id.run do
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut missing : Std.HashSet (Name × Option Name) := {}
  let mut stack : Array (Name × Option Name) := roots.map (·, none)
  while h : stack.size > 0 do
    let (n, caller) := stack.back
    stack := stack.pop
    if seen.contains n then continue
    let some ci := findDecl n | do
      missing := missing.insert (n, caller)
      continue
    -- Mark resolved names only, so every direct reference to a missing name is recorded.
    seen := seen.insert n
    let pushName (s : Array (Name × Option Name)) (dep : Name) := s.push (dep, some n)
    let push stack (e : Expr) := e.getUsedConstants.foldl pushName stack
    match ci with
    | .axiomInfo v =>
      axioms := axioms.insert n
      stack := push stack v.type
    | .defnInfo v => stack := push (push stack v.type) v.value
    | .thmInfo v => stack := push (push stack v.type) v.value
    | .opaqueInfo v => stack := push (push stack v.type) v.value
    | .quotInfo _ => pure ()
    | .ctorInfo v => stack := push stack v.type
    | .recInfo v => stack := push stack v.type
    | .inductInfo v => stack := v.ctors.foldl pushName (push stack v.type)
  return ⟨axioms, missing⟩

/-- The resolved axioms reachable from `roots` through types, values and constructors. -/
def reachableAxioms (env : Environment) (roots : Array Name) : NameSet :=
  (reachable (env.find? ·) roots).axioms

private def assertNoMissing (pfx : Name) (result : Reachability) : CommandElabM Unit := do
  unless result.missing.isEmpty do
    let lines := result.missing.toList.map fun (n, caller) =>
      let source := (caller.map (fun c => s!"referenced by {c}")).getD "audit root"
      s!"  {n} ({source})"
    let details := String.intercalate "\n" (lines.mergeSort (· ≤ ·))
    throwError "unresolved reachable declarations from {pfx}:\n{details}"

/-- `#assert_standard_axioms P` checks that every declaration from a module under `P`, and every
declaration of the current file whose name lies under `P`, has a resolved dependency closure
whose only axioms are in `standardAxioms`. -/
elab "#assert_standard_axioms " pfx:ident : command => do
  let pfx := pfx.getId
  let env ← getEnv
  let modules := env.header.moduleNames
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if pfx.isPrefixOf modules[idx.toNat]! then
        roots := roots.push n
  for (n, _) in env.constants.map₂.toList do
    if pfx.isPrefixOf n then
      roots := roots.push n
  if roots.isEmpty then
    throwError "no declarations found under {pfx}"
  let result := reachable (env.find? ·) roots
  assertNoMissing pfx result
  let bad := result.axioms.toList.filter (!standardAxioms.contains ·)
  unless bad.isEmpty do
    let mut culprits : Array Name := #[]
    for r in roots do
      if culprits.size ≥ 10 then break
      if (← Lean.collectAxioms r).any bad.contains then
        culprits := culprits.push r
    throwError "non-standard axioms {bad} are reachable from {pfx}, for example from \
      {culprits.toList}"

namespace Regression

def dependency : Nat := 0
def caller : Nat := dependency
def otherCaller : Nat := dependency
def root : Nat := caller + otherCaller

-- Simulate a missing import for one dependency of these checked definitions.
/--
error: unresolved reachable declarations from Regression:
  HigherToposTheoryTests.AxiomAudit.Regression.dependency (referenced by HigherToposTheoryTests.AxiomAudit.Regression.caller)
  HigherToposTheoryTests.AxiomAudit.Regression.dependency (referenced by HigherToposTheoryTests.AxiomAudit.Regression.otherCaller)
-/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let findDecl n := if n == ``dependency then none else env.find? n
  assertNoMissing `Regression (reachable findDecl #[``root])

end Regression

/-- `#assert_imports_all_modules P` fails unless the current file imports every module whose source
lies under the directory `P/`, found next to the directory of the current file. -/
elab "#assert_imports_all_modules " pfx:ident : command => do
  let pfx := pfx.getId
  let base := ((System.FilePath.mk (← getFileName)).parent >>= (·.parent)).getD "."
  let dir := pfx.components.foldl (fun p c => p / c.toString) base
  unless ← dir.isDir do
    throwError "source directory {dir} not found"
  let imported := (← getEnv).header.moduleNames
  let mut missing : Array Name := #[]
  for file in ← dir.walkDir do
    if file.extension == some "lean" then
      let parts := (file.withExtension "").components.drop base.components.length
      let mod := parts.foldl Name.str .anonymous
      unless imported.contains mod do
        missing := missing.push mod
  unless missing.isEmpty do
    throwError "the root does not import {missing.toList}"

end HigherToposTheoryTests.AxiomAudit

#assert_imports_all_modules HigherToposTheory
#assert_standard_axioms HigherToposTheory
