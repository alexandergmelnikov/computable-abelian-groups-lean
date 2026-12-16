/-
Axiom check for the formalisation. Run from the repository root, after `lake build`:

    lake env lean scripts/CheckAxioms.lean

It scans every constant declared in the `AbelianCC` and `RecTheBasics` modules and reports the
union of the axioms they depend on (expected: `propext`, `Classical.choice`, `Quot.sound`), lists
any constant that uses another axiom (expected: none), and prints the axioms and the statements of
the main theorems.
-/
import AbelianCC.Algebra.Coordinates
import AbelianCC.Algebra.DiagAlgebra
import AbelianCC.Algebra.ExtensionThm
import AbelianCC.Algebra.Kulikov
import AbelianCC.Algebra.PadicModules
import AbelianCC.Algebra.Pairs
import AbelianCC.Algebra.ScalarExt
import AbelianCC.Algebra.SelfSim
import AbelianCC.Algebra.SelfSimModule
import AbelianCC.Algebra.StdFacts
import AbelianCC.Algebra.UlmInvariants
import AbelianCC.BoundedHeights
import AbelianCC.BoundedLength
import AbelianCC.CompGroups
import AbelianCC.CompStructure
import AbelianCC.Defs
import AbelianCC.DefsSanity
import AbelianCC.DiagCert
import AbelianCC.DiagComp
import AbelianCC.DiagConstruction
import AbelianCC.DiagFrame
import AbelianCC.DiagIngr
import AbelianCC.DiagSearch
import AbelianCC.DiagSetup
import AbelianCC.DiagVerify
import AbelianCC.DpComplexity
import AbelianCC.ForthCriterion
import AbelianCC.Foundations.Arithmetical
import AbelianCC.Foundations.BackForth
import AbelianCC.Foundations.ConstsNil
import AbelianCC.Foundations.CopyInvariance
import AbelianCC.Foundations.ETR
import AbelianCC.Foundations.EffectiveBF
import AbelianCC.Foundations.HJump
import AbelianCC.Foundations.KleeneO
import AbelianCC.Foundations.Notations
import AbelianCC.Foundations.Structures
import AbelianCC.GOmega
import AbelianCC.GOmegaComp
import AbelianCC.GroupStr
import AbelianCC.HypBridge
import AbelianCC.HypCat
import AbelianCC.Main
import AbelianCC.RelCompCat
import AbelianCC.SelfQuot
import AbelianCC.SplitCopies
import AbelianCC.Statements
import AbelianCC.TheoremAB
import AbelianCC.TheoremC
import AbelianCC.ThmBounded
import AbelianCC.ThmSplit
import AbelianCC.W
import AbelianCC.WComputable
import AbelianCC.WCons
import AbelianCC.WExtension
import AbelianCC.WQuotient
import RecTheBasics.Part5_RelativeCE

open Lean Elab Command in
/-- Scan every constant declared in a module of the given prefixes: collect, in one pass with a
shared visited set, all axioms that any of them depends on, and list the constants that use an
axiom outside the three standard ones. -/
elab "#scan_axioms " pre:ident : command => do
  let env ← getEnv
  let pfx := pre.getId
  let mut names : Array Name := #[]
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if pfx.isPrefixOf m then
        names := names.push n
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Array Name) := #[]
  let mut all : NameSet := {}
  for n in names do
    let axs ← Lean.collectAxioms n
    for a in axs do
      all := all.insert a
    let nonstd := axs.filter (fun a => !std.contains a)
    if !nonstd.isEmpty then
      bad := bad.push (n, nonstd)
  logInfo m!"{pfx}: {names.size} constants scanned; union of axioms used: {all.toList}; constants using a non-standard axiom: {bad.size}"
  for (n, a) in bad.toList.take 20 do
    logInfo m!"  {n}: {a}"

#scan_axioms AbelianCC
#scan_axioms RecTheBasics

#print axioms AbelianCC.Main.theoremA
#print axioms AbelianCC.Main.theoremB
#print axioms AbelianCC.Main.main
#print axioms AbelianCC.Main.theoremC
#print axioms AbelianCC.Main.theoremC_finiteCompDim
#print axioms AbelianCC.Main.theoremC_turetsky
#print axioms AbelianCC.selfQuotStatement
#print axioms AbelianCC.thmBounded
#print axioms AbelianCC.thmSplit
#print axioms AbelianCC.thmSplit_finiteCompDim
#print axioms AbelianCC.corWcons
#print axioms AbelianCC.GroupW.isRelCompCatOver
#print axioms AbelianCC.GroupGOmega.isRelCompCatOver
#print axioms AbelianCC.GroupW.quotient_torsion_iso

#check @AbelianCC.Main.theoremA
#check @AbelianCC.Main.theoremB
#check @AbelianCC.Main.main
#check @AbelianCC.Main.theoremC
#check @AbelianCC.Main.theoremC_finiteCompDim
#check @AbelianCC.Main.theoremC_turetsky
