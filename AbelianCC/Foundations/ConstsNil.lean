import AbelianCC.Foundations.Structures
import AbelianCC.Foundations.ETR
import AbelianCC.Foundations.Arithmetical

/-!
# A structure with an empty list of named constants

Written for `Main.lean`, where Theorems A and B are stated for an abelian group `G` without
constants (`groupStr G`), while the proofs work with `(G, c̄) = withConsts (groupStr G) cs` and
`cs = []`.

`withConsts S []` is `S` with every odd-numbered relation symbol interpreted as the empty relation
(symbol `2i` is `S i`).
Its computable copies, automorphisms, computable isomorphisms, computable categoricity, computable
dimension and relative `Δ⁰_a`-categoricity (for notations `a ∈ O`) are those of `S`. For the last
one: the two atomic diagrams of a copy compute each other, so their jumps along `a` do
(`hjump_congr`, `Foundations/ETR.lean`).

Reusable machinery with no abelian groups (namespace `Foundations`).
-/

namespace Foundations

universe u

variable {A : Type u}

namespace ConstsNilAux

open KPComplete

theorem diag_nil (S : RelStr A) (e : ℕ ≃ A) (k : ℕ) :
    diag (withConsts S []) e k =
      if k.unpair.1 % 2 = 0 then diag S e (Nat.pair (k.unpair.1 / 2) k.unpair.2) else false := by
  by_cases h : k.unpair.1 % 2 = 0
  · simp only [h, ↓reduceIte]
    unfold diag
    simp only [Nat.unpair_pair]
    generalize Encodable.decode (α := List ℕ) k.unpair.2 = o
    cases o with
    | none => simp
    | some l =>
      simp only [Option.elim_some]
      exact decide_eq_decide.2 (by simp [withConsts, h, Nat.unpair_pair])
  · simp only [h, ↓reduceIte]
    unfold diag
    generalize Encodable.decode (α := List ℕ) k.unpair.2 = o
    cases o <;> simp [withConsts, h]

theorem diag_eq_nil (S : RelStr A) (e : ℕ ≃ A) (k : ℕ) :
    diag S e k = diag (withConsts S []) e (Nat.pair (2 * k.unpair.1) k.unpair.2) := by
  rw [diag_nil]
  simp [Nat.unpair_pair]

theorem ci_turingReducible {f X : ℕ → Bool} (h : ComputableIn {chi X} f) :
    TuringReducible (chi f) (chi X) := by
  unfold ComputableIn RecursiveIn at h
  refine RecursiveIn.iff_nat.mpr (Nat.RecursiveIn.of_eq h fun n => ?_)
  cases hn : f n <;> simp [chi, bitNat, hn]

theorem ci_reindex (D : ℕ → Bool) {g : ℕ → ℕ} (hg : Computable g) :
    ComputableIn {chi D} (fun k => D (g k)) :=
  ArithmeticalAux.ci_comp (ArithmeticalAux.ci_query D) hg.computableIn

theorem prim_g1 : Primrec (fun k : ℕ => Nat.pair (2 * k.unpair.1) k.unpair.2) :=
  Primrec₂.natPair.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.unpair))
    (Primrec.snd.comp Primrec.unpair)

theorem prim_g2 : Primrec (fun k : ℕ => Nat.pair (k.unpair.1 / 2) k.unpair.2) :=
  Primrec₂.natPair.comp (Primrec.nat_div.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
    (Primrec.snd.comp Primrec.unpair)

theorem prim_c : Primrec (fun k : ℕ => decide (k.unpair.1 % 2 = 0)) :=
  (Primrec.eq.decide : Primrec₂ (fun a b : ℕ => decide (a = b))).comp
    (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2)) (Primrec.const 0)

theorem diag_nil_and (S : RelStr A) (e : ℕ ≃ A) (k : ℕ) :
    diag (withConsts S []) e k =
      (decide (k.unpair.1 % 2 = 0) && diag S e (Nat.pair (k.unpair.1 / 2) k.unpair.2)) := by
  rw [diag_nil]
  by_cases h : k.unpair.1 % 2 = 0 <;> simp [h]

theorem computable_diag_nil_iff (S : RelStr A) (e : ℕ ≃ A) :
    Computable (diag (withConsts S []) e) ↔ Computable (diag S e) := by
  constructor
  · intro h
    have := h.comp prim_g1.to_comp
    refine this.of_eq fun k => ?_
    exact (diag_eq_nil S e k).symm
  · intro h
    have hc := Computable.cond prim_c.to_comp (h.comp prim_g2.to_comp) (Computable.const false)
    refine hc.of_eq fun k => ?_
    rw [diag_nil]
    by_cases hk : k.unpair.1 % 2 = 0 <;> simp [hk]

theorem turingEquivalent_diag (S : RelStr A) (e : ℕ ≃ A) :
    TuringEquivalent (chi (diag (withConsts S []) e)) (chi (diag S e)) := by
  constructor
  · refine ci_turingReducible ?_
    have h1 : ComputableIn {chi (diag S e)} (fun k : ℕ => decide (k.unpair.1 % 2 = 0)) :=
      prim_c.to_comp.computableIn
    have h2 := ci_reindex (diag S e) prim_g2.to_comp
    have h3 := ArithmeticalAux.ci_comp (f := fun p : Bool × Bool => p.1 && p.2)
      (Primrec₂.computableIn₂ Primrec.and) (ArithmeticalAux.ci_pair h1 h2)
    have : diag (withConsts S []) e = fun k => (decide (k.unpair.1 % 2 = 0) &&
        diag S e (Nat.pair (k.unpair.1 / 2) k.unpair.2)) := funext (diag_nil_and S e)
    rw [this]
    exact h3
  · refine ci_turingReducible ?_
    have h2 := ci_reindex (diag (withConsts S []) e) prim_g1.to_comp
    have : diag S e = fun k => diag (withConsts S []) e (Nat.pair (2 * k.unpair.1) k.unpair.2) :=
      funext (diag_eq_nil S e)
    rw [this]
    exact h2

end ConstsNilAux

theorem isComputableCopy_withConsts_nil_iff (S : RelStr A) (e : ℕ ≃ A) :
    IsComputableCopy (withConsts S []) e ↔ IsComputableCopy S e := by
  exact ConstsNilAux.computable_diag_nil_iff S e

theorem isComputableStr_withConsts_nil_iff (S : RelStr A) :
    IsComputableStr (withConsts S []) ↔ IsComputableStr S := by
  exact exists_congr fun e => isComputableCopy_withConsts_nil_iff S e

theorem isAut_withConsts_nil_iff (S : RelStr A) (σ : A ≃ A) : IsAut (withConsts S []) σ ↔
    IsAut S σ := by
  simp [isAut_withConsts_iff]

theorem compIso_withConsts_nil_iff (S : RelStr A) (e₁ e₂ : ℕ ≃ A) :
    CompIso (withConsts S []) e₁ e₂ ↔ CompIso S e₁ e₂ := by
  simp only [CompIso, isAut_withConsts_nil_iff]

theorem isCompCat_withConsts_nil_iff (S : RelStr A) : IsCompCat (withConsts S []) ↔
    IsCompCat S := by
  simp only [IsCompCat, isComputableStr_withConsts_nil_iff, isComputableCopy_withConsts_nil_iff,
    compIso_withConsts_nil_iff]

theorem hasCompDimLE_withConsts_nil_iff (S : RelStr A) (n : ℕ) :
    HasCompDimLE (withConsts S []) n ↔ HasCompDimLE S n := by
  simp only [HasCompDimLE, isComputableCopy_withConsts_nil_iff, compIso_withConsts_nil_iff]

theorem hasFiniteCompDim_withConsts_nil_iff (S : RelStr A) :
    HasFiniteCompDim (withConsts S []) ↔ HasFiniteCompDim S := by
  simp only [HasFiniteCompDim, isComputableStr_withConsts_nil_iff, hasCompDimLE_withConsts_nil_iff]

theorem isRelCatAt_withConsts_nil_iff (S : RelStr A) {a : ℕ} (ha : InO a) :
    IsRelCatAt (withConsts S []) a ↔ IsRelCatAt S a := by
  have h := fun e => hjump_congr (ConstsNilAux.turingEquivalent_diag S e) ha
  refine exists_congr fun e₀ => and_congr (isComputableCopy_withConsts_nil_iff S e₀)
    (forall_congr' fun e => exists_congr fun σ => and_congr (isAut_withConsts_nil_iff S σ) ?_)
  exact ⟨computableIn_of_turingReducible' (h e).1, computableIn_of_turingReducible' (h e).2⟩

theorem isRelHypCat_withConsts_nil_iff (S : RelStr A) :
    IsRelHypCat (withConsts S []) ↔ IsRelHypCat S := by
  exact exists_congr fun _ => and_congr_right fun ha => isRelCatAt_withConsts_nil_iff S ha

end Foundations
