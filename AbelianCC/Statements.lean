import AbelianCC.GroupStr
import AbelianCC.Algebra.DiagAlgebra
import AbelianCC.Foundations.Notations
import AbelianCC.Foundations.Arithmetical

/-!
# Statements: the results the paper quotes, `thm:selfquot`, and Theorem B

This file contains only definitions of propositions, no proofs.

The paper's "Status" paragraph lists the results it quotes rather than proves. Those used for
Theorems A–C are stated here as propositions, as in the cited sources, and enter the theorems as
explicit hypotheses (never as axioms):
* `GoncharovInfRank`: Goncharov's theorem `thm:infrank` (an abelian group of infinite rank, with or
  without named constants, has computable dimension `ω`);
* `RankBoundStatement`: the standard fact of hyperarithmetical theory used in the proof of `prop:Dp`
  (b) (a well-founded relation computable in a hyperarithmetical set has rank below `ω₁^CK`), for
  the arithmetical oracles `∅⁽ⁿ⁾`, which covers the case used (the paper takes `Z = ∅⁽³⁾`; the
  formalisation of `prop:Dp` (b) in `TheoremAB.lean` uses `∅⁽⁴⁾`);
* `TuretskyStatement`: Turetsky's theorem `thm:tur` (a) with (b).

Two more quoted results are used for section `sec:split` of the paper (`thm:split` and the Remark
after it, `rem:split`) and for `cor:Wcons`:
* `GoncharovSmithStatement`: the consequence of the Goncharov–Smith classification of computably
  categorical abelian `p`-groups ([Gon80, Theorem 3], [Smi81]) that the paper uses, stated in the
  introduction of section `sec:examples`:
  the reduced part of a computable, computably categorical abelian `p`-group is bounded;
* `GoncharovFinDimStatement`: [Gon80, Corollary 1 to Theorem 3], quoted in the Remark after
  `thm:split`: a computable abelian `p`-group of finite computable dimension is computably
  categorical.

Two results of the paper itself are also stated here, so that later files can use them before they
are proved:
* `SelfQuotStatement`: Theorem `thm:selfquot` with Remark `rem:constSQ` (§4), proved in
  `SelfQuot.lean` (`selfQuotStatement`); `TheoremAB.lean` proves Theorems A and B from it;
* `TheoremBStatement`: Theorem B for structures with constants, proved in `TheoremAB.lean` from the
  propositions above (`theoremBStatement_of`) and used for Theorem C (`TheoremC.lean`).

Conventions (as in the rest of the formalisation): a structure is a `RelStr`
(`Foundations/Structures.lean`); the abelian group `G` with named constants `c̄` is
`withConsts (groupStr G) cs`, and `G` without constants is the case `cs = []`; "computable dimension
`ω`" for a computable structure is "no finite computable dimension"; "relatively `Δ⁰_α`-categorical
for some computable ordinal `α`" is `IsRelHypCat`; computable ordinals are the values `ordO b` of
notations `b ∈ O` (`Foundations/KleeneO.lean`, `Foundations/Notations.lean`).
-/

namespace AbelianCC

open Foundations CETheory KPComplete

/-- **Goncharov's theorem** (`thm:infrank`, quoted from [Gon80]): an abelian group of infinite rank,
with or without named constants, has computable dimension `ω`. For a computable `(G, c̄)`: if `G`
has infinite (torsion-free) rank, then `(G, c̄)` does not have finite computable dimension. -/
def GoncharovInfRank : Prop :=
  ∀ (G : Type) [AddCommGroup G] (cs : List G), IsComputableStr (withConsts (groupStr G) cs) →
    Cardinal.aleph0 ≤ rank G → ¬ HasFiniteCompDim (withConsts (groupStr G) cs)

/-- **Theorem `thm:selfquot` with Remark `rem:constSQ`** (§4 of the paper; proved in
`SelfQuot.lean`): let `G` be a computable abelian group of finite rank and `c̄` a finite tuple of
`G`.
Suppose that for some prime `p` there is `a ∈ T_p(G)` of height exactly `α`, for some ordinal
`α ≥ ω`, and an isomorphism `G/⟨a⟩ → G` sending `c̄ + ⟨a⟩` to `c̄`. Then `(G, c̄)` has infinite
computable dimension. "Height exactly `α`" is `a ∈ p^α T_p ∖ p^{α+1} T_p`, where
`p^{α+1} T_p = p (p^α T_p)` (`pMul`); `T_p` is isotype in `G`, so this is the height in `G`. With
`cs = []` this is `thm:selfquot` itself. -/
def SelfQuotStatement : Prop :=
  ∀ (G : Type) [AddCommGroup G] (cs : List G), IsComputableStr (withConsts (groupStr G) cs) →
    rank G < Cardinal.aleph0 → ∀ (p : ℕ) [Fact p.Prime] (α : Ordinal.{0}), Ordinal.omega0 ≤ α →
      ∀ a ∈ pAlphaTorsion G p α, a ∉ pMul p (pAlphaTorsion G p α) →
        ∀ φ : (G ⧸ AddSubgroup.zmultiples a) ≃+ G,
          (∀ c ∈ cs, φ (c : G ⧸ AddSubgroup.zmultiples a) = c) →
            ¬ HasFiniteCompDim (withConsts (groupStr G) cs)

/-- **The rank bound for well-founded relations** (a standard fact of hyperarithmetical theory,
quoted in the proof of `prop:Dp` (b): "a well-founded tree computable in the hyperarithmetical set
`Z` has rank below `ω₁^Z = ω₁^CK`"), for the arithmetical oracles `∅⁽ⁿ⁾ = jump^[n] ∅`: if a relation
`r` on `ℕ` computable in `∅⁽ⁿ⁾` is well founded, then a computable ordinal bounds the ranks of all
its elements, i.e. they are all below `|b|` for some notation `b ∈ O`. -/
def RankBoundStatement : Prop :=
  ∀ (n : ℕ) (r : ℕ → ℕ → Bool), ComputableIn₂ {chi (jump^[n] (fun _ => false))} r →
    ∀ hwf : WellFounded (fun x y => r x y = true), ∃ b, InO b ∧ ∀ x, (hwf.apply x).rank < ordO b

/-- **Turetsky's theorem** (`thm:tur` (a) with (b), quoted from [Tur, Theorem 2 and Proposition 1]):
there is a computably categorical structure whose Scott rank is not a computable ordinal; by (b) it
is not relatively `Δ⁰_α`-categorical for any computable ordinal `α`. -/
def TuretskyStatement : Prop :=
  ∃ (A : Type) (S : RelStr A), IsCompCat S ∧ ¬ IsRelHypCat S

/-- **Theorem B**, for structures with constants: if `G` is a computable abelian group and `c̄` a
finite tuple of `G` such that `(G, c̄)` has finite computable dimension, then `(G, c̄)` is
relatively `Δ⁰_α`-categorical for some computable ordinal `α`. (The paper's statement also gives
this for `G` itself; see `TheoremAB.main`.) -/
def TheoremBStatement : Prop :=
  ∀ (G : Type) [AddCommGroup G] (cs : List G), HasFiniteCompDim (withConsts (groupStr G) cs) →
    IsRelHypCat (withConsts (groupStr G) cs)

/-- **The Goncharov–Smith classification, in the form the paper uses** ([Gon80, Theorem 3], [Smi81];
the introduction of section `sec:examples`: "a computable abelian `p`-group is c.c. iff it is
isomorphic to `ℤ(p^∞)^l ⊕ E` with `l ≤ ω` and `E` finite, or to `ℤ(p^∞)^n ⊕ E ⊕ (ℤ/p^k)^(ω)` with
`n, k < ω` and `E` finite. In particular the reduced part of a c.c. `p`-group is bounded"): if `A`
is an abelian `p`-group that is computable and computably categorical, then `p^n A ⊆ D(A)` for some
`n`, where `D(A)` is the divisible part of `A`; equivalently, the reduced part `A/D(A)` is
bounded. -/
def GoncharovSmithStatement : Prop :=
  ∀ (A : Type) [AddCommGroup A] (p : ℕ), p.Prime → (∀ x : A, ∃ k : ℕ, p ^ k • x = 0) →
    IsCompCat (groupStr A) → ∃ n : ℕ, ∀ x : A, p ^ n • x ∈ divisiblePart A

/-- **Goncharov: an abelian `p`-group of finite computable dimension is computably categorical**
([Gon80, Corollary 1 to Theorem 3]; for torsion groups in general see [MN, Theorem 1.5]), quoted in
the Remark after `thm:split`: if `A` is an abelian `p`-group that is computable and has finite
computable dimension, then `A` is computably categorical. -/
def GoncharovFinDimStatement : Prop :=
  ∀ (A : Type) [AddCommGroup A] (p : ℕ), p.Prime → (∀ x : A, ∃ k : ℕ, p ^ k • x = 0) →
    HasFiniteCompDim (groupStr A) → IsCompCat (groupStr A)

end AbelianCC
