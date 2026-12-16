import AbelianCC.Statements

/-!
# Theorem C: abelian groups are not universal

Source: the paper, §1.1 (Theorem C) and §6 (`thm:tur`, the proof of Theorem C):

*Theorem C. Let `𝒮` be Turetsky's computably categorical structure of non-computable Scott rank.
There is no map `Φ`, defined on a class of computable structures containing `𝒮`, such that (i) each
`Φ(𝒜)` is a computable abelian group, possibly with finitely many named constants; (ii) `Φ(𝒜)` is
computably categorical whenever `𝒜` is; and (iii) if `Φ(𝒜)` is relatively `Δ⁰_α`-categorical for
some computable ordinal `α`, then `𝒜` is relatively `Δ⁰_β`-categorical for some computable ordinal
`β`. The same is true if (ii) is replaced by: `Φ(𝒜)` has finite computable dimension whenever `𝒜`
has finite computable dimension.*

*Proof. Suppose `Φ` satisfies (i)–(iii) and is defined at `𝒮`. By (ii), `Φ(𝒮)` is computably
categorical. By Theorem `thm:main`, `Φ(𝒮)` is relatively `Δ⁰_α`-categorical for some computable `α`.
By (iii) so is `𝒮`, contradicting Theorem `thm:tur` (a), (b). The variant of (ii) for finite
computable dimension is proved in the same way, since `𝒮` has computable dimension `1`.*

Formalisation. Structures are `RelStr`s on a carrier in `Type` (`Foundations/Structures.lean`); a
class of structures is a set of pairs `⟨A, S⟩` (`AnyStr`); the values of `Φ` are groups with a list
of named constants (`AbGroupWithConsts`, no constants being the empty list). Theorem `thm:main`
enters through `TheoremBStatement` (`Statements.lean`; proved in `TheoremAB.lean` and,
unconditionally up to the quoted results, in `Main.lean`).
`theoremC` and `theoremC_finiteCompDim` hold for every computably categorical structure `S` that is
not relatively hyperarithmetically categorical; Turetsky's theorem (`TuretskyStatement`) says that
such an `S` exists (`theoremC_turetsky`). Condition (i) is not needed by the proof; it is kept as a
hypothesis to match the paper.
Corollary `cor:biconst` (effective bi-interpretability) is not formalised: it needs a formalism of
effective bi-interpretations.
-/

namespace AbelianCC

open Foundations

/-- A group with finitely many named constants: the possible values `Φ(𝒜)` in Theorem C ("an abelian
group, possibly with finitely many named constants"; no constants is `consts = []`). -/
structure AbGroupWithConsts where
  /-- The group. -/
  carrier : Type
  /-- Its group structure. -/
  [inst : AddCommGroup carrier]
  /-- The named constants. -/
  consts : List carrier

attribute [instance] AbGroupWithConsts.inst

/-- The structure `(G, c̄)` as a `RelStr`. -/
def AbGroupWithConsts.str (X : AbGroupWithConsts) : RelStr X.carrier :=
  withConsts (groupStr X.carrier) X.consts

/-- A structure in a relational language with carrier in `Type`: the domain of the map `Φ` of
Theorem C is a class (a set) of these. -/
abbrev AnyStr : Type 1 := Σ A : Type, RelStr A

namespace TheoremCAux

theorem key (hB : TheoremBStatement) {A : Type} {S : RelStr A} (hS : ¬ IsRelHypCat S)
    (K : Set AnyStr) (hSK : (⟨A, S⟩ : AnyStr) ∈ K) (Φ : K → AbGroupWithConsts)
    (hiii : ∀ X : K, IsRelHypCat (Φ X).str → IsRelHypCat X.1.2)
    (hfin : HasFiniteCompDim (Φ ⟨⟨A, S⟩, hSK⟩).str) : False := by
  refine hS (hiii ⟨⟨A, S⟩, hSK⟩ ?_)
  exact hB (Φ ⟨⟨A, S⟩, hSK⟩).carrier (Φ ⟨⟨A, S⟩, hSK⟩).consts hfin

end TheoremCAux

/-- **Theorem C** (from Theorem B, `hB`): no map `Φ`, defined on a class `K` of structures
containing a computably categorical structure `S` that is not relatively hyperarithmetically
categorical, satisfies (i) every `Φ(𝒜)` is a computable abelian group with finitely many named
constants, (ii) `Φ(𝒜)` is computably categorical whenever `𝒜` is, (iii) if `Φ(𝒜)` is relatively
hyperarithmetically categorical, so is `𝒜`. -/
theorem theoremC (hB : TheoremBStatement) {A : Type} {S : RelStr A} (hcc : IsCompCat S)
    (hS : ¬ IsRelHypCat S) (K : Set AnyStr) (hSK : (⟨A, S⟩ : AnyStr) ∈ K)
    (Φ : K → AbGroupWithConsts) (hi : ∀ X : K, IsComputableStr (Φ X).str)
    (hii : ∀ X : K, IsCompCat X.1.2 → IsCompCat (Φ X).str)
    (hiii : ∀ X : K, IsRelHypCat (Φ X).str → IsRelHypCat X.1.2) : False := by
  exact TheoremCAux.key hB hS K hSK Φ hiii (hii ⟨⟨A, S⟩, hSK⟩ hcc).hasFiniteCompDim

/-- **Theorem C**, with (ii) replaced by: `Φ(𝒜)` has finite computable dimension whenever `𝒜`
has. -/
theorem theoremC_finiteCompDim (hB : TheoremBStatement) {A : Type} {S : RelStr A}
    (hcc : IsCompCat S) (hS : ¬ IsRelHypCat S) (K : Set AnyStr) (hSK : (⟨A, S⟩ : AnyStr) ∈ K)
    (Φ : K → AbGroupWithConsts) (hi : ∀ X : K, IsComputableStr (Φ X).str)
    (hii : ∀ X : K, HasFiniteCompDim X.1.2 → HasFiniteCompDim (Φ X).str)
    (hiii : ∀ X : K, IsRelHypCat (Φ X).str → IsRelHypCat X.1.2) : False := by
  exact TheoremCAux.key hB hS K hSK Φ hiii (hii ⟨⟨A, S⟩, hSK⟩ hcc.hasFiniteCompDim)

/-- **Theorem C** for Turetsky's structure (`TuretskyStatement`, `thm:tur` (a), (b)): there is a
computably categorical structure `S`, not relatively hyperarithmetically categorical, such that no
`Φ` on a class containing `S` satisfies (i)–(iii), nor (i), the finite-dimension form of (ii), and
(iii). -/
theorem theoremC_turetsky (hB : TheoremBStatement) (hT : TuretskyStatement) :
    ∃ (A : Type) (S : RelStr A), IsCompCat S ∧ ¬ IsRelHypCat S ∧
      ∀ (K : Set AnyStr), (⟨A, S⟩ : AnyStr) ∈ K → ∀ Φ : K → AbGroupWithConsts,
        ¬ ((∀ X : K, IsComputableStr (Φ X).str) ∧ (∀ X : K, IsCompCat X.1.2 → IsCompCat (Φ X).str) ∧
            (∀ X : K, IsRelHypCat (Φ X).str → IsRelHypCat X.1.2)) ∧
        ¬ ((∀ X : K, IsComputableStr (Φ X).str) ∧
            (∀ X : K, HasFiniteCompDim X.1.2 → HasFiniteCompDim (Φ X).str) ∧
            (∀ X : K, IsRelHypCat (Φ X).str → IsRelHypCat X.1.2)) := by
  obtain ⟨A, S, hcc, hS⟩ := hT
  refine ⟨A, S, hcc, hS, fun K hSK Φ => ⟨?_, ?_⟩⟩
  · rintro ⟨hi, hii, hiii⟩
    exact theoremC hB hcc hS K hSK Φ hi hii hiii
  · rintro ⟨hi, hii, hiii⟩
    exact theoremC_finiteCompDim hB hcc hS K hSK Φ hi hii hiii

end AbelianCC
