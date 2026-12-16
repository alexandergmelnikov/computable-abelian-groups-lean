import AbelianCC.Foundations.KleeneO
import RecTheBasics.Part4_CETheory

/-!
# Jumps along notations

General foundations; this file imports only Mathlib,
RecTheBasics and `KleeneO.lean`.

The jump `X^(a)` of a set `X ⊆ ℕ` along a notation `a ∈ O` (Kleene's `H`-sets relativised to `X`;
Ash–Knight §5.1), built on the jump of RecTheBasics (`CETheory.jump X = {e : φ_e^X(e)↓}`, with
`CETheory.jump_spec`):
* `X^(1) = X`;
* `X^(2^a) = (X^(a))'`;
* `X^(3·5^e) = {⟨u, v⟩ : u <_O 3·5^e and v ∈ X^(u)}`, where `⟨u, v⟩ = Nat.pair u v`.
Sets are `ℕ → Bool`, as in RecTheBasics. For a computable ordinal `α` with notation `a`, the paper's
`X^(α)` is `hjump X a`; finite levels are the iterated jumps (`hjump_natNotation`).

The definition uses well-founded recursion on `<_O` (`ltO_wellFounded`); `hjump_one`, `hjump_succ`
and `hjump_lim` are its defining equations on notations.
-/

namespace Foundations

open CETheory KPComplete

/-- `hjump X a`: the jump of `X` along the notation `a` (`X^(|a|)`). Meaningful for `a ∈ O`. -/
noncomputable def hjump (X : ℕ → Bool) : ℕ → ℕ → Bool := by
  classical
  exact ltO_wellFounded.fix fun a IH =>
    if a = 1 then X
    else if h : ∃ c, a = 2 ^ c ∧ LtO c a then jump (IH h.choose h.choose_spec.2)
    else fun k => if hk : LtO k.unpair.1 a then IH k.unpair.1 hk k.unpair.2 else false

open Classical in
theorem hjump_eq (X : ℕ → Bool) (a : ℕ) :
    hjump X a =
      if a = 1 then X
      else if h : ∃ c, a = 2 ^ c ∧ LtO c a then jump (hjump X h.choose)
      else fun k => if LtO k.unpair.1 a then hjump X k.unpair.1 k.unpair.2 else false := by
  conv_lhs => unfold hjump; rw [WellFounded.fix_eq]
  by_cases h1 : a = 1
  · simp [h1]
  · by_cases h2 : ∃ c, a = 2 ^ c ∧ LtO c a
    · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
      rfl
    · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
      funext k
      by_cases h3 : LtO k.unpair.1 a
      · simp only [h3, ↓reduceDIte, ↓reduceIte]; rfl
      · simp only [h3, ↓reduceDIte, ↓reduceIte]

theorem hjump_one (X : ℕ → Bool) : hjump X 1 = X := by
  rw [hjump_eq]; simp

theorem hjump_succ (X : ℕ → Bool) {a : ℕ} (ha : InO a) : hjump X (2 ^ a) = jump (hjump X a) := by
  have h1 : (2 ^ a : ℕ) ≠ 1 := by
    intro h
    have : a = 0 := by simpa using h
    exact not_inO_zero (this ▸ ha)
  have h2 : ∃ c, (2 ^ a : ℕ) = 2 ^ c ∧ LtO c (2 ^ a) := ⟨a, rfl, LtO.succ ha⟩
  rw [hjump_eq]
  simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
  have hc : h2.choose = a := (Nat.pow_right_injective (le_refl 2) h2.choose_spec.1).symm
  rw [hc]

theorem hjump_lim (X : ℕ → Bool) {e : ℕ} (h : InO (3 * 5 ^ e)) (k : ℕ) :
    hjump X (3 * 5 ^ e) k = true ↔
      LtO k.unpair.1 (3 * 5 ^ e) ∧ hjump X k.unpair.1 k.unpair.2 = true := by
  have h1 : (3 * 5 ^ e : ℕ) ≠ 1 := by
    have : 0 < 5 ^ e := by positivity
    omega
  have h2 : ¬ ∃ c, (3 * 5 ^ e : ℕ) = 2 ^ c ∧ LtO c (3 * 5 ^ e) := by
    rintro ⟨c, hc, -⟩
    have h3 : 3 ∣ 2 ^ c := ⟨5 ^ e, hc.symm⟩
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
    omega
  have _ := h
  rw [hjump_eq]
  simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
  by_cases h3 : LtO k.unpair.1 (3 * 5 ^ e) <;> simp [h3]

/-- Finite levels are the iterated jumps. -/
theorem hjump_natNotation (X : ℕ → Bool) (n : ℕ) : hjump X (natNotation n) = jump^[n] X := by
  induction n with
  | zero => exact hjump_one X
  | succ n ih =>
    rw [natNotation, hjump_succ X (inO_natNotation n), ih, Function.iterate_succ_apply']

/-- Jumps along `<_O` increase in Turing degree: `b <_O a ⇒ X^(b) ≤_T X^(a)`. -/
theorem hjump_le_of_ltO (X : ℕ → Bool) {a b : ℕ} (h : LtO b a) :
    TuringReducible (chi (hjump X b)) (chi (hjump X a)) := by
  induction a using ltO_wellFounded.induction generalizing b with
  | _ a ih =>
    rcases ltO_inv h with ⟨c, rfl, hc, hb⟩ | ⟨e, f, rfl, hf, hm, n, -⟩
    · rw [hjump_succ X hc]
      rcases hb with rfl | hb
      · exact le_jump _
      · exact (ih c (LtO.succ hc) hb).trans (le_jump _)
    · have hk : Computable (fun k : ℕ => Nat.pair b k) :=
        (Primrec₂.natPair.comp (Primrec.const b) Primrec.id).to_comp
      refine turing_of_map hk id fun k => ?_
      apply Bool.eq_iff_iff.mpr
      have := hjump_lim X h.inO_right (Nat.pair b k)
      simp only [Nat.unpair_pair, h, true_and] at this
      simpa using this.symm

theorem le_hjump (X : ℕ → Bool) {a : ℕ} (ha : InO a) :
    TuringReducible (chi X) (chi (hjump X a)) := by
  by_cases h : a = 1
  · subst h
    rw [hjump_one]
    exact TuringReducible.refl _
  · have := hjump_le_of_ltO X (one_ltO ha h)
    rwa [hjump_one] at this

end Foundations
