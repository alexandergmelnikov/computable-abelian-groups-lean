import AbelianCC.TheoremAB
import AbelianCC.TheoremC
import AbelianCC.Foundations.ConstsNil
import AbelianCC.SelfQuot

/-!
# Theorems A, B and C for a group without named constants

Source: the paper, §1.1 (Theorems A, B, C), §5 (`thm:main`) and §6 (the proof of Theorem C).

`TheoremAB.lean` proves `thm:main` and Theorems A and B for the structure
`withConsts (groupStr G) []`, i.e. `G` with the empty list of named constants, and `TheoremC.lean`
proves Theorem C from a statement of Theorem B. Here:
* `main_of`, `theoremB_of`, `theoremA_of`: the same for the group `G` itself (`groupStr G`), through
  `Foundations/ConstsNil.lean`; in `main_of`, `G` and `(G, c̄)` are relatively `Δ⁰_α`-categorical
  for the same `α`;
* `theoremC_of`, `theoremC_finiteCompDim_of`, `theoremC_turetsky_of`: Theorem C with its hypothesis
  `TheoremBStatement` discharged by `theoremBStatement_of`.
All of them assume `thm:selfquot` (`SelfQuotStatement`) and the quoted results (`GoncharovInfRank`,
`RankBoundStatement`, and for the last one `TuretskyStatement`). The last section states them
without `SelfQuotStatement`, which `SelfQuot.lean` proves (`selfQuotStatement`): `main`,
`theoremB`, `theoremA`, `theoremC`, `theoremC_finiteCompDim`, `theoremC_turetsky`, with only the
quoted results as hypotheses.

Two remarks on the reading of the statements. A computable copy is a bijection `ℕ ≃ G`, so a finite
group has no computable copy and the theorems are about infinite groups (for a finite group the
paper's statements are trivial).
`IsRelCatAt S a` asks for isomorphisms computable in `H(a)` relative to the copy, and `H(1)` is the
copy's diagram itself (`hjump X 1 = X`, `ordO 1 = 0`): at a notation `a` with `|a| = n` finite this
is relative `Δ⁰_{n+1}`-categoricity, and at `|a| = α ≥ ω` relative `Δ⁰_α`-categoricity, the usual
convention. This does not matter for statements of the form "for some computable ordinal".
-/

namespace AbelianCC

namespace Main

open Foundations

variable {G : Type} [AddCommGroup G]

/-- **`thm:main`** for `G` itself: if `(G, c̄)` has finite computable dimension, then `G` has finite
rank, and `G` and `(G, c̄)` are relatively `Δ⁰_α`-categorical for one computable ordinal `α` (at
notations `a`, `c ∈ O` with `|a| = |c| = α`). -/
theorem main_of (hinf : GoncharovInfRank) (hsq : SelfQuotStatement) (hrb : RankBoundStatement)
    (cs : List G) (hfd : HasFiniteCompDim (withConsts (groupStr G) cs)) :
    rank G < Cardinal.aleph0 ∧ ∃ a c, InO a ∧ InO c ∧ ordO a = ordO c ∧
      IsRelCatAt (groupStr G) a ∧ IsRelCatAt (withConsts (groupStr G) cs) c := by
  obtain ⟨hrk, a, c, ha, hc, hac, hrel, hrel'⟩ := AbelianCC.main hinf hsq hrb cs hfd
  exact ⟨hrk, a, c, ha, hc, hac, (isRelCatAt_withConsts_nil_iff (groupStr G) ha).1 hrel, hrel'⟩

/-- **Theorem B** for `G`: a computable abelian group of finite computable dimension is relatively
`Δ⁰_α`-categorical for some computable ordinal `α`. -/
theorem theoremB_of (hinf : GoncharovInfRank) (hsq : SelfQuotStatement) (hrb : RankBoundStatement)
    (h : HasFiniteCompDim (groupStr G)) : IsRelHypCat (groupStr G) := by
  have h' : HasFiniteCompDim (withConsts (groupStr G) ([] : List G)) :=
    (hasFiniteCompDim_withConsts_nil_iff (groupStr G)).2 h
  exact (isRelHypCat_withConsts_nil_iff (groupStr G)).1 (AbelianCC.theoremB hinf hsq hrb h')

/-- **Theorem A** for `G`: a computably categorical abelian group is relatively `Δ⁰_α`-categorical
for some computable ordinal `α`. -/
theorem theoremA_of (hinf : GoncharovInfRank) (hsq : SelfQuotStatement) (hrb : RankBoundStatement)
    (h : IsCompCat (groupStr G)) : IsRelHypCat (groupStr G) := by
  exact theoremB_of hinf hsq hrb h.hasFiniteCompDim

/-- **Theorem C** (with Theorem B proved): no map `Φ`, on a class `K` of structures containing a
computably categorical structure `S` that is not relatively hyperarithmetically categorical,
satisfies (i)–(iii). -/
theorem theoremC_of (hinf : GoncharovInfRank) (hsq : SelfQuotStatement) (hrb : RankBoundStatement)
    {A : Type} {S : RelStr A} (hcc : IsCompCat S) (hS : ¬ IsRelHypCat S) (K : Set AnyStr)
    (hSK : (⟨A, S⟩ : AnyStr) ∈ K) (Φ : K → AbGroupWithConsts)
    (hi : ∀ X : K, IsComputableStr (Φ X).str) (hii : ∀ X : K, IsCompCat X.1.2 → IsCompCat (Φ X).str)
    (hiii : ∀ X : K, IsRelHypCat (Φ X).str → IsRelHypCat X.1.2) : False := by
  exact AbelianCC.theoremC (AbelianCC.theoremBStatement_of hinf hsq hrb) hcc hS K hSK Φ hi hii hiii

/-- **Theorem C** (with Theorem B proved), with (ii) replaced by: `Φ(𝒜)` has finite computable
dimension whenever `𝒜` has. -/
theorem theoremC_finiteCompDim_of (hinf : GoncharovInfRank) (hsq : SelfQuotStatement)
    (hrb : RankBoundStatement) {A : Type} {S : RelStr A} (hcc : IsCompCat S) (hS : ¬ IsRelHypCat S)
    (K : Set AnyStr) (hSK : (⟨A, S⟩ : AnyStr) ∈ K) (Φ : K → AbGroupWithConsts)
    (hi : ∀ X : K, IsComputableStr (Φ X).str) (hii : ∀ X : K, HasFiniteCompDim X.1.2 →
    HasFiniteCompDim (Φ X).str) (hiii : ∀ X : K, IsRelHypCat (Φ X).str → IsRelHypCat X.1.2) :
    False := by
  exact AbelianCC.theoremC_finiteCompDim (AbelianCC.theoremBStatement_of hinf hsq hrb) hcc hS K hSK
      Φ hi hii hiii

/-- **Theorem C** as in the paper (with Theorem B proved, and Turetsky's theorem): there is a
computably categorical structure `S`, not relatively hyperarithmetically categorical, such that no
`Φ` on a class containing `S` satisfies (i)–(iii), nor (i), the finite-dimension form of (ii), and
(iii). -/
theorem theoremC_turetsky_of (hinf : GoncharovInfRank) (hsq : SelfQuotStatement)
    (hrb : RankBoundStatement) (hT : TuretskyStatement) :
    ∃ (A : Type) (S : RelStr A), IsCompCat S ∧ ¬ IsRelHypCat S ∧
      ∀ (K : Set AnyStr), (⟨A, S⟩ : AnyStr) ∈ K → ∀ Φ : K → AbGroupWithConsts,
        ¬ ((∀ X : K, IsComputableStr (Φ X).str) ∧ (∀ X : K, IsCompCat X.1.2 → IsCompCat (Φ X).str) ∧
            (∀ X : K, IsRelHypCat (Φ X).str → IsRelHypCat X.1.2)) ∧
        ¬ ((∀ X : K, IsComputableStr (Φ X).str) ∧
            (∀ X : K, HasFiniteCompDim X.1.2 → HasFiniteCompDim (Φ X).str) ∧
            (∀ X : K, IsRelHypCat (Φ X).str → IsRelHypCat X.1.2)) := by
  exact AbelianCC.theoremC_turetsky (AbelianCC.theoremBStatement_of hinf hsq hrb) hT

/-! ### The theorems with only the quoted results as hypotheses

`thm:selfquot` is proved in `SelfQuot.lean` (`selfQuotStatement`). -/

/-- **`thm:main`** for `G`: if `(G, c̄)` has finite computable dimension, then `G` has finite rank,
and `G` and `(G, c̄)` are relatively `Δ⁰_α`-categorical for one computable ordinal `α` (at notations
`a`, `c ∈ O` with `|a| = |c|`). The hypotheses are the quoted results: Goncharov's theorem on
infinite rank and the rank bound for well-founded relations. -/
theorem main (hinf : GoncharovInfRank) (hrb : RankBoundStatement) (cs : List G)
    (hfd : HasFiniteCompDim (withConsts (groupStr G) cs)) :
    rank G < Cardinal.aleph0 ∧ ∃ a c, InO a ∧ InO c ∧ ordO a = ordO c ∧
      IsRelCatAt (groupStr G) a ∧ IsRelCatAt (withConsts (groupStr G) cs) c := by
  exact main_of hinf selfQuotStatement hrb cs hfd

/-- **Theorem B**: a computable abelian group of finite computable dimension is relatively
`Δ⁰_α`-categorical for some computable ordinal `α`. -/
theorem theoremB (hinf : GoncharovInfRank) (hrb : RankBoundStatement)
    (h : HasFiniteCompDim (groupStr G)) : IsRelHypCat (groupStr G) := by
  exact theoremB_of hinf selfQuotStatement hrb h

/-- **Theorem A**: a computably categorical abelian group is relatively `Δ⁰_α`-categorical for some
computable ordinal `α`. -/
theorem theoremA (hinf : GoncharovInfRank) (hrb : RankBoundStatement) (h : IsCompCat (groupStr G)) :
    IsRelHypCat (groupStr G) := by
  exact theoremA_of hinf selfQuotStatement hrb h

/-- **Theorem C**: no map `Φ`, on a class `K` of structures containing a computably categorical
structure `S` that is not relatively hyperarithmetically categorical, satisfies (i)–(iii). -/
theorem theoremC (hinf : GoncharovInfRank) (hrb : RankBoundStatement) {A : Type} {S : RelStr A}
    (hcc : IsCompCat S) (hS : ¬ IsRelHypCat S) (K : Set AnyStr) (hSK : (⟨A, S⟩ : AnyStr) ∈ K)
    (Φ : K → AbGroupWithConsts) (hi : ∀ X : K, IsComputableStr (Φ X).str)
    (hii : ∀ X : K, IsCompCat X.1.2 → IsCompCat (Φ X).str) (hiii : ∀ X : K, IsRelHypCat (Φ X).str →
    IsRelHypCat X.1.2) : False := by
  exact theoremC_of hinf selfQuotStatement hrb hcc hS K hSK Φ hi hii
    hiii

/-- **Theorem C**, with (ii) replaced by: `Φ(𝒜)` has finite computable dimension whenever `𝒜`
has. -/
theorem theoremC_finiteCompDim (hinf : GoncharovInfRank) (hrb : RankBoundStatement) {A : Type}
    {S : RelStr A} (hcc : IsCompCat S) (hS : ¬ IsRelHypCat S) (K : Set AnyStr)
    (hSK : (⟨A, S⟩ : AnyStr) ∈ K) (Φ : K → AbGroupWithConsts)
    (hi : ∀ X : K, IsComputableStr (Φ X).str) (hii : ∀ X : K, HasFiniteCompDim X.1.2 →
    HasFiniteCompDim (Φ X).str) (hiii : ∀ X : K, IsRelHypCat (Φ X).str → IsRelHypCat X.1.2) :
    False := by
  exact theoremC_finiteCompDim_of hinf selfQuotStatement hrb hcc hS K hSK Φ hi hii
    hiii

/-- **Theorem C** as in the paper (with Turetsky's theorem): there is a computably categorical
structure `S`, not relatively hyperarithmetically categorical, such that no `Φ` on a class
containing `S` satisfies (i)–(iii), nor (i), the finite-dimension form of (ii), and (iii). -/
theorem theoremC_turetsky (hinf : GoncharovInfRank) (hrb : RankBoundStatement)
    (hT : TuretskyStatement) : ∃ (A : Type) (S : RelStr A), IsCompCat S ∧ ¬ IsRelHypCat S ∧
      ∀ (K : Set AnyStr), (⟨A, S⟩ : AnyStr) ∈ K → ∀ Φ : K → AbGroupWithConsts,
        ¬ ((∀ X : K, IsComputableStr (Φ X).str) ∧ (∀ X : K, IsCompCat X.1.2 → IsCompCat (Φ X).str) ∧
            (∀ X : K, IsRelHypCat (Φ X).str → IsRelHypCat X.1.2)) ∧
        ¬ ((∀ X : K, IsComputableStr (Φ X).str) ∧
            (∀ X : K, HasFiniteCompDim X.1.2 → HasFiniteCompDim (Φ X).str) ∧
            (∀ X : K, IsRelHypCat (Φ X).str → IsRelHypCat X.1.2)) := by
  exact theoremC_turetsky_of hinf selfQuotStatement hrb hT

end Main

end AbelianCC
