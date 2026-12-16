import Mathlib

/-!
# Kleene's system of notations `O`

General foundations; this file imports only Mathlib.

Kleene's `O` and its order `<_O` (Ash–Knight, *Computable Structures and the Hyperarithmetical
Hierarchy*, §4.1; Sacks, *Higher Recursion Theory*, I.5) are defined simultaneously as the least set
and the least relation such that
* `1 ∈ O` (the notation for the ordinal `0`);
* if `a ∈ O`, then `2^a ∈ O` (a notation for the successor of the ordinal denoted by `a`) and
  `a <_O 2^a`;
* if `φ_e` is total and `φ_e(n) <_O φ_e(n+1)` for every `n`, then `3·5^e ∈ O` (a notation for the
  limit of the ordinals denoted by `φ_e(0), φ_e(1), …`) and `φ_e(n) <_O 3·5^e` for every `n`;
* `<_O` is transitive.
Here `φ_e = phi e` is the partial computable function with code `e`, i.e.
`Nat.Partrec.Code.eval (Code.ofNatCode e)`, the numbering used by RecTheBasics. The ordinals that
have a notation are exactly the computable ordinals.
-/

namespace Foundations

open Nat.Partrec

/-- `φ_e`: the partial computable function with code `e`. -/
def phi (e : ℕ) : ℕ →. ℕ := (Code.ofNatCode e).eval

mutual
/-- `InO a`: `a ∈ O`, Kleene's set of notations. -/
inductive InO : ℕ → Prop
  | one : InO 1
  | succ {a : ℕ} : InO a → InO (2 ^ a)
  | lim {e : ℕ} (f : ℕ → ℕ) : (∀ n, f n ∈ phi e n) → (∀ n, LtO (f n) (f (n + 1))) →
      InO (3 * 5 ^ e)

/-- `LtO b a`: `b <_O a`. -/
inductive LtO : ℕ → ℕ → Prop
  | succ {a : ℕ} : InO a → LtO a (2 ^ a)
  | lim {e : ℕ} (f : ℕ → ℕ) : (∀ n, f n ∈ phi e n) → (∀ n, LtO (f n) (f (n + 1))) →
      ∀ n, LtO (f n) (3 * 5 ^ e)
  | trans {a b c : ℕ} : LtO a b → LtO b c → LtO a c
end

/-- The notation `natNotation n` of the natural number `n`: `1, 2^1, 2^(2^1), …`. -/
def natNotation : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ natNotation n

theorem LtO.inO_both {a b : ℕ} (h : LtO a b) : InO a ∧ InO b :=
  LtO.rec (motive_1 := fun _ _ => True) (motive_2 := fun a b _ => InO a ∧ InO b)
    trivial (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun ha _ => ⟨ha, InO.succ ha⟩)
    (fun f hf hm n ih => ⟨(ih n).1, InO.lim f hf hm⟩)
    (fun _ _ iha ihb => ⟨iha.1, ihb.2⟩) h

theorem LtO.inO_left {a b : ℕ} (h : LtO a b) : InO a :=
  h.inO_both.1

theorem LtO.inO_right {a b : ℕ} (h : LtO a b) : InO b :=
  h.inO_both.2

/-- `0` is not a notation. -/
theorem not_inO_zero : ¬ InO 0 := by
  have : ∀ x, InO x → x ≠ 0 := by
    intro x hx
    cases hx with
    | one => omega
    | succ _ => positivity
    | lim f _ _ => positivity
  exact fun h => this 0 h rfl

/-- Inversion for `<_O`. -/
theorem ltO_inv {a b : ℕ} (h : LtO b a) :
    (∃ c, a = 2 ^ c ∧ InO c ∧ (b = c ∨ LtO b c)) ∨
    (∃ (e : ℕ) (f : ℕ → ℕ), a = 3 * 5 ^ e ∧ (∀ n, f n ∈ phi e n) ∧ (∀ n, LtO (f n) (f (n + 1))) ∧
      ∃ n, b = f n ∨ LtO b (f n)) :=
  LtO.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun b a _ =>
      (∃ c, a = 2 ^ c ∧ InO c ∧ (b = c ∨ LtO b c)) ∨
      (∃ (e : ℕ) (f : ℕ → ℕ), a = 3 * 5 ^ e ∧ (∀ n, f n ∈ phi e n) ∧ (∀ n, LtO (f n) (f (n + 1))) ∧
        ∃ n, b = f n ∨ LtO b (f n)))
    trivial (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun ha _ => Or.inl ⟨_, rfl, ha, Or.inl rfl⟩)
    (fun f hf hm n _ => Or.inr ⟨_, f, rfl, hf, hm, n, Or.inl rfl⟩)
    (fun {a b c} hab _ _ ihbc => by
      rcases ihbc with ⟨d, rfl, hd, hb | hb⟩ | ⟨e, f, rfl, hf, hm, n, hb | hb⟩
      · subst hb
        exact Or.inl ⟨_, rfl, hd, Or.inr hab⟩
      · exact Or.inl ⟨_, rfl, hd, Or.inr (LtO.trans hab hb)⟩
      · subst hb
        exact Or.inr ⟨e, f, rfl, hf, hm, n, Or.inr hab⟩
      · exact Or.inr ⟨e, f, rfl, hf, hm, n, Or.inr (LtO.trans hab hb)⟩) h

theorem not_ltO_one_aux (b : ℕ) : ¬ LtO b 1 := by
  intro h
  rcases ltO_inv h with ⟨c, hc, hic, -⟩ | ⟨e, f, hc, -⟩
  · have : c = 0 := by
      have : (2:ℕ) ^ c = 1 := hc.symm
      simpa using this
    subst this
    exact not_inO_zero hic
  · have : 0 < 5 ^ e := by positivity
    omega

theorem ltO_two_pow_iff_aux {a b : ℕ} (ha : InO a) : LtO b (2 ^ a) ↔ b = a ∨ LtO b a := by
  constructor
  · intro h
    rcases ltO_inv h with ⟨c, hc, -, hb⟩ | ⟨e, f, hc, -⟩
    · have : c = a := Nat.pow_right_injective (le_refl 2) hc.symm
      subst this; exact hb
    · exfalso
      have h3 : 3 ∣ 2 ^ a := ⟨5 ^ e, hc⟩
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
      omega
  · rintro (rfl | h)
    · exact LtO.succ ha
    · exact LtO.trans h (LtO.succ ha)

theorem ltO_lim_iff_aux {e : ℕ} (f : ℕ → ℕ) (hf : ∀ n, f n ∈ phi e n)
    (hmono : ∀ n, LtO (f n) (f (n + 1))) {b : ℕ} :
    LtO b (3 * 5 ^ e) ↔ ∃ n, LtO b (f n) := by
  constructor
  · intro h
    rcases ltO_inv h with ⟨c, hc, -⟩ | ⟨e', f', hc, hf', -, n, hb⟩
    · exfalso
      have h3 : 3 ∣ 2 ^ c := ⟨5 ^ e, hc.symm⟩
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
      omega
    · have h5 : 5 ^ e' = 5 ^ e := by omega
      have he : e' = e := Nat.pow_right_injective (by norm_num : 2 ≤ 5) h5
      subst he
      have hff : f' = f := funext fun n => Part.mem_unique (hf' n) (hf n)
      subst hff
      rcases hb with rfl | hb
      · exact ⟨n + 1, hmono n⟩
      · exact ⟨n, hb⟩
  · rintro ⟨n, hn⟩
    exact LtO.trans hn (LtO.lim f hf hmono n)

private theorem acc_of_inO (a : ℕ) (ha : InO a) : Acc LtO a :=
  InO.rec (motive_1 := fun a _ => Acc LtO a) (motive_2 := fun a _ _ => Acc LtO a)
    (Acc.intro _ fun b hb => absurd hb (not_ltO_one_aux b))
    (fun {a} ha iha => by
      refine Acc.intro _ fun b hb => ?_
      rcases (ltO_two_pow_iff_aux ha).1 hb with rfl | hb
      · exact iha
      · exact iha.inv hb)
    (fun f hf hm ih => by
      refine Acc.intro _ fun b hb => ?_
      obtain ⟨n, hn⟩ := (ltO_lim_iff_aux f hf hm).1 hb
      exact (ih n).inv hn)
    (fun _ iha => iha)
    (fun _ _ _ n ih => ih n)
    (fun _ _ iha _ => iha) ha

/-- `<_O` is well founded (on all of `ℕ`; only notations have predecessors). -/
theorem ltO_wellFounded : WellFounded LtO := by
  refine ⟨fun a => ?_⟩
  by_cases ha : InO a
  · exact acc_of_inO a ha
  · exact Acc.intro _ fun b hb => (ha hb.inO_right).elim

theorem ltO_irrefl (a : ℕ) : ¬ LtO a a :=
  ltO_wellFounded.irrefl.irrefl a

theorem not_ltO_one (b : ℕ) : ¬ LtO b 1 :=
  not_ltO_one_aux b

/-- The predecessors of a successor notation. -/
theorem ltO_two_pow_iff {a b : ℕ} (ha : InO a) : LtO b (2 ^ a) ↔ b = a ∨ LtO b a :=
  ltO_two_pow_iff_aux ha

/-- The predecessors of a limit notation `3·5^e`: those below some `φ_e(n)`. -/
theorem ltO_lim_iff {e : ℕ} (f : ℕ → ℕ) (hf : ∀ n, f n ∈ phi e n)
    (hmono : ∀ n, LtO (f n) (f (n + 1))) {b : ℕ} :
    LtO b (3 * 5 ^ e) ↔ ∃ n, LtO b (f n) :=
  ltO_lim_iff_aux f hf hmono

/-- `1` is the least notation. -/
theorem one_ltO {a : ℕ} (ha : InO a) (h : a ≠ 1) : LtO 1 a := by
  have key : ∀ a, InO a → (a = 1 ∨ LtO 1 a) :=
    fun a ha => InO.rec (motive_1 := fun a _ => a = 1 ∨ LtO 1 a)
      (motive_2 := fun a _ _ => a = 1 ∨ LtO 1 a)
      (Or.inl rfl)
      (fun {a} ha iha => Or.inr (by
        rcases iha with rfl | h
        · exact LtO.succ InO.one
        · exact LtO.trans h (LtO.succ ha)))
      (fun f hf hm ih => Or.inr (by
        rcases ih 0 with h | h
        · rw [← h]
          exact LtO.lim f hf hm 0
        · exact LtO.trans h (LtO.lim f hf hm 0)))
      (fun _ iha => iha)
      (fun _ _ _ n ih => ih n)
      (fun _ _ iha _ => iha) ha
  exact (key a ha).resolve_left h

theorem inO_natNotation (n : ℕ) : InO (natNotation n) := by
  induction n with
  | zero => exact InO.one
  | succ n ih => exact InO.succ ih

theorem ltO_natNotation {m n : ℕ} (h : m < n) : LtO (natNotation m) (natNotation n) := by
  induction n, h using Nat.le_induction with
  | base => exact LtO.succ (inO_natNotation m)
  | succ n _ ih => exact LtO.trans ih (LtO.succ (inO_natNotation n))

theorem ltO_natNotation_inv {b : ℕ} {n : ℕ} (h : LtO b (natNotation n)) :
    ∃ m, m < n ∧ b = natNotation m := by
  induction n with
  | zero => exact absurd h (not_ltO_one _)
  | succ n ih =>
    rcases (ltO_two_pow_iff (inO_natNotation n)).1 h with rfl | h
    · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := ih h
      exact ⟨m, hm.trans (Nat.lt_succ_self n), rfl⟩

theorem primrec_natNotation : Primrec natNotation := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h : Primrec (fun n : ℕ => n.rec (motive := fun _ => ℕ) 1 fun _ x => 2 ^ x) :=
    Primrec.nat_rec' (f := fun n : ℕ => n) (g := fun _ : ℕ => (1 : ℕ))
      (h := fun (_ : ℕ) (p : ℕ × ℕ) => 2 ^ p.2) Primrec.id (Primrec.const 1)
      (hpow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
  have : natNotation = fun n : ℕ => n.rec (motive := fun _ => ℕ) 1 fun _ x => 2 ^ x := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => simp [natNotation, ih]
  rw [this]
  exact h

/-- `ω` has a notation: a limit notation whose predecessors are exactly the notations of the natural
numbers. -/
theorem exists_omega_notation :
    ∃ w, InO w ∧ (∀ n, LtO (natNotation n) w) ∧ ∀ b, LtO b w → ∃ n, b = natNotation n := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp
    (Partrec.nat_iff.mp (Primrec.to_comp primrec_natNotation).partrec)
  have hf : ∀ n, natNotation n ∈ phi (Encodable.encode c) n := by
    intro n
    have : phi (Encodable.encode c) = fun n => (natNotation n : Part ℕ) := by
      unfold phi
      rw [← Code.ofNatCode_eq, Denumerable.ofNat_encode, hc]
      rfl
    rw [this]
    exact Part.mem_some _
  have hm : ∀ n, LtO (natNotation n) (natNotation (n + 1)) := fun n => LtO.succ (inO_natNotation n)
  refine ⟨_, InO.lim natNotation hf hm, fun n => LtO.lim natNotation hf hm n, fun b hb => ?_⟩
  obtain ⟨n, hn⟩ := (ltO_lim_iff natNotation hf hm).1 hb
  obtain ⟨m, -, rfl⟩ := ltO_natNotation_inv hn
  exact ⟨m, rfl⟩

end Foundations
