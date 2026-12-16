import AbelianCC.WExtension
import AbelianCC.CompStructure

/-!
# Normal forms, and `W` is a computable group

Source: the paper, Theorem `thm:W`(a) and the first paragraph of its proof: every element of
`W` has a unique normal form `k b + Σ_i c_i y_i` with `0 ≤ c_i < p^{2i}` (finitely many
`c_i ≠ 0`), and normal forms are added effectively, so `W` is a computable group.

Indexing: `y i` is the paper's `y_{i+1}`, so the coefficient of `y i` in a normal form lies in
`[0, p^(2(i+1)))`.

## Generic part (namespace `AbelianCC.NormalForm`, also used for `G_ω` in `GOmegaComp.lean`)

A finitely supported sequence of such coefficients is coded by one natural number `m`, written
in the mixed radix with radices `p^(2(i+1))` and place values
`p^(i(i+1)) = ∏_{l<i} p^(2(l+1))`; `digit p m i` is digit `i` of `m`.
* `nfY p Y m = Σ_i digit p m i • Y i` is the `y`-part of the normal form with code `m`, in any
  group `H` and for any elements `Y i` of `H`.
* `addDigits`, `carryB`, `carryA`: two codes are added digit by digit modulo the radices. In a
  group where `p^(2(i+1)) • Y i = p^(i+1) • B + A` (`A = 0` for `W`, `A = a` for `G_ω`), a carry
  out of digit `i` turns into `p^(i+1) • B + A`, not into a carry to the next digit: `nfY_add`.
* `exists_nfY`: every integer combination of the `Y i` is a normal form plus integer multiples
  of `B` and `A`.
* Integers are coded by natural numbers through `Equiv.intEquivNat`; `addZ` adds two coded
  integers and a natural number.
* All the code-level functions are primitive recursive.

## `W` (namespace `AbelianCC.GroupW`)

`exists_copy_coords` gives a computable copy `e₀ : ℕ ≃ W p` together with computable
coordinates of each of its elements (`k = k⁺ - k⁻` on `b`, and natural coefficients on the
`y i`), in the form the forth criterion `AbelianCC.isRelCompCatOver_of_forth` asks for.
`isComputableGroup` is the claim of the paper.
-/

namespace AbelianCC.NormalForm

section Defs

variable (p : ℕ)

/-- Digit `i` of the code `m`, in the mixed radix with radices `p ^ (2 * (i + 1))` and place
values `p ^ (i * (i + 1))`. -/
def digit (m i : ℕ) : ℕ := m / p ^ (i * (i + 1)) % p ^ (2 * (i + 1))

/-- The `y`-part of the normal form with code `m`: `Σ_{i<m} digit p m i • Y i` (digit `i` of
`m` is `0` once `i ≥ m`, see `digit_eq_zero`). -/
def nfY {H : Type*} [AddCommGroup H] (Y : ℕ → H) (m : ℕ) : H :=
  ∑ i ∈ Finset.range m, digit p m i • Y i

/-- The digitwise sum of two codes, modulo the radices. -/
def addDigits (m n : ℕ) : ℕ :=
  ((List.range (m + n)).map fun i =>
    (digit p m i + digit p n i) % p ^ (2 * (i + 1)) * p ^ (i * (i + 1))).sum

/-- The carries of `addDigits`, each weighted by the multiple `p ^ (i + 1)` of `B` that a carry
out of digit `i` produces. -/
def carryB (m n : ℕ) : ℕ :=
  ((List.range (m + n)).map fun i =>
    (digit p m i + digit p n i) / p ^ (2 * (i + 1)) * p ^ (i + 1)).sum

/-- The number of carries of `addDigits` (each produces one `A`). -/
def carryA (m n : ℕ) : ℕ :=
  ((List.range (m + n)).map fun i => (digit p m i + digit p n i) / p ^ (2 * (i + 1))).sum

end Defs

/-- Integers are coded by `Equiv.intEquivNat`; `addZ z₁ z₂ c` is the code of the sum of the
integers coded by `z₁` and `z₂` and the natural number `c`. -/
def addZ (z₁ z₂ c : ℕ) : ℕ :=
  Equiv.intEquivNat (Equiv.intEquivNat.symm z₁ + Equiv.intEquivNat.symm z₂ + c)

variable {p : ℕ} [Fact p.Prime]

private theorem hp1 : 1 < p := (Fact.out : p.Prime).one_lt

private theorem R_pos (i : ℕ) : 0 < p ^ (i * (i + 1)) := pow_pos (Fact.out : p.Prime).pos _

private theorem r_pos (i : ℕ) : 0 < p ^ (2 * (i + 1)) := pow_pos (Fact.out : p.Prime).pos _

omit [Fact p.Prime] in
private theorem R_succ (i : ℕ) :
    p ^ ((i + 1) * (i + 1 + 1)) = p ^ (i * (i + 1)) * p ^ (2 * (i + 1)) := by
  rw [← pow_add]; congr 1; ring

private theorem R_mono {i j : ℕ} (h : i ≤ j) : p ^ (i * (i + 1)) ≤ p ^ (j * (j + 1)) :=
  Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul h (by omega))

private theorem lt_R {m i : ℕ} (h : m ≤ i) : m < p ^ (i * (i + 1)) := by
  calc m ≤ i := h
    _ < p ^ i := Nat.lt_pow_self (hp1 (p := p))
    _ ≤ p ^ (i * (i + 1)) :=
      Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_mul_of_pos_right _ (by omega))

theorem digit_lt (m i : ℕ) : digit p m i < p ^ (2 * (i + 1)) := by
  exact Nat.mod_lt _ (r_pos i)

omit [Fact p.Prime] in
private theorem digit_of_lt {m j : ℕ} (h : m < p ^ (j * (j + 1))) : digit p m j = 0 := by
  simp [digit, Nat.div_eq_of_lt h]

theorem digit_eq_zero {m i : ℕ} (h : m ≤ i) : digit p m i = 0 := by
  exact digit_of_lt (lt_R h)

omit [Fact p.Prime] in
/-- The decomposition of `m` into its first `N` digits and the remaining quotient. -/
private theorem sum_digits_add (m N : ℕ) :
    ∑ i ∈ Finset.range N, digit p m i * p ^ (i * (i + 1)) + m / p ^ (N * (N + 1)) *
      p ^ (N * (N + 1)) = m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, R_succ]
    have h1 : m / (p ^ (N * (N + 1)) * p ^ (2 * (N + 1))) =
        m / p ^ (N * (N + 1)) / p ^ (2 * (N + 1)) := (Nat.div_div_eq_div_mul _ _ _).symm
    rw [h1]
    have h2 := Nat.mod_add_div (m / p ^ (N * (N + 1))) (p ^ (2 * (N + 1)))
    conv_rhs => rw [← ih]
    rw [add_assoc]
    congr 1
    unfold digit
    conv_rhs => rw [← h2]
    ring

private theorem eq_sum_digits {m N : ℕ} (h : m ≤ N) :
    m = ∑ i ∈ Finset.range N, digit p m i * p ^ (i * (i + 1)) := by
  have := sum_digits_add (p := p) m N
  rw [Nat.div_eq_of_lt (lt_R h)] at this
  simpa using this.symm

omit [Fact p.Prime] in
/-- A sum with admissible digits is below the next place value. -/
private theorem sum_lt (N : ℕ) (c : ℕ → ℕ) (hc : ∀ i < N, c i < p ^ (2 * (i + 1))) :
    ∑ i ∈ Finset.range N, c i * p ^ (i * (i + 1)) < p ^ (N * (N + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, R_succ]
    have h1 := ih (fun i hi => hc i (by omega))
    have h2 : c N + 1 ≤ p ^ (2 * (N + 1)) := hc N (by omega)
    calc _ < p ^ (N * (N + 1)) + c N * p ^ (N * (N + 1)) := by omega
      _ = (c N + 1) * p ^ (N * (N + 1)) := by ring
      _ ≤ p ^ (2 * (N + 1)) * p ^ (N * (N + 1)) := Nat.mul_le_mul_right _ h2
      _ = _ := by ring

private theorem digit_add_mul {a j N q : ℕ} (h : j < N) :
    digit p (a + p ^ (N * (N + 1)) * q) j = digit p a j := by
  obtain ⟨t, ht⟩ : p ^ (j * (j + 1)) * p ^ (2 * (j + 1)) ∣ p ^ (N * (N + 1)) := by
    rw [← R_succ]
    exact pow_dvd_pow _ (Nat.mul_le_mul h (by omega))
  unfold digit
  have : a + p ^ (N * (N + 1)) * q =
      a + p ^ (j * (j + 1)) * (p ^ (2 * (j + 1)) * t * q) := by
    rw [ht]; ring
  rw [this, Nat.add_mul_div_left _ _ (R_pos j), mul_assoc, Nat.add_mul_mod_self_left]

/-- The digits of a mixed-radix sum `Σ_{i<N} c i * p ^ (i * (i + 1))` with admissible digits
`c i < p ^ (2 * (i + 1))` are the `c i`. -/
theorem digit_sum (N : ℕ) (c : ℕ → ℕ) (hc : ∀ i < N, c i < p ^ (2 * (i + 1))) (j : ℕ) :
    digit p (∑ i ∈ Finset.range N, c i * p ^ (i * (i + 1))) j = if j < N then c j else 0 := by
  induction N generalizing j with
  | zero => simp [digit]
  | succ N ih =>
    have hS := sum_lt (p := p) (N + 1) c hc
    rcases lt_trichotomy j N with hj | rfl | hj
    · rw [Finset.sum_range_succ, mul_comm (c N), digit_add_mul hj,
        ih (fun i hi => hc i (by omega)) j]
      simp [hj, show j < N + 1 by omega]
    · rw [Finset.sum_range_succ]
      have hlt := sum_lt (p := p) j c (fun i hi => hc i (by omega))
      have hcj := hc j (by omega)
      simp only [digit, Nat.lt_succ_self, ite_true]
      rw [Nat.add_mul_div_right _ _ (R_pos j), Nat.div_eq_of_lt hlt, zero_add,
        Nat.mod_eq_of_lt hcj]
    · rw [digit_of_lt (lt_of_lt_of_le hS (R_mono (by omega)))]
      simp [show ¬ j < N + 1 by omega]

/-- A code is determined by its digits. -/
theorem eq_of_digit_eq {m n : ℕ} (h : ∀ i, digit p m i = digit p n i) : m = n := by
  calc m = ∑ i ∈ Finset.range (m + n), digit p m i * p ^ (i * (i + 1)) :=
        eq_sum_digits (Nat.le_add_right m n)
    _ = ∑ i ∈ Finset.range (m + n), digit p n i * p ^ (i * (i + 1)) := by simp [h]
    _ = n := (eq_sum_digits (Nat.le_add_left n m)).symm

private theorem list_sum_range (f : ℕ → ℕ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

private theorem digit_add_lt (m n i : ℕ) (hi : m + n ≤ i) :
    (digit p m i + digit p n i) % p ^ (2 * (i + 1)) = 0 := by
  rw [digit_eq_zero (by omega), digit_eq_zero (by omega)]; simp

omit [Fact p.Prime] in
private theorem addDigits_eq (m n : ℕ) : addDigits p m n =
    ∑ i ∈ Finset.range (m + n), (digit p m i + digit p n i) % p ^ (2 * (i + 1)) *
      p ^ (i * (i + 1)) := by
  unfold addDigits
  exact list_sum_range _ _

theorem digit_addDigits (m n i : ℕ) :
    digit p (addDigits p m n) i = (digit p m i + digit p n i) % p ^ (2 * (i + 1)) := by
  rw [addDigits_eq, digit_sum _ _ (fun i _ => Nat.mod_lt _ (r_pos i))]
  split_ifs with h
  · rfl
  · rw [digit_add_lt m n i (by omega)]

private theorem nfY_eq_sum {H : Type*} [AddCommGroup H] (Y : ℕ → H) (m N : ℕ)
    (h : ∀ i, N ≤ i → digit p m i = 0) :
    nfY p Y m = ∑ i ∈ Finset.range N, digit p m i • Y i := by
  unfold nfY
  refine (Finset.sum_subset (Finset.range_subset_range.2 (Nat.le_add_right m N))
      (f := fun i => digit p m i • Y i) (fun i _ hi => ?_)).trans
    (Finset.sum_subset (Finset.range_subset_range.2 (Nat.le_add_left N m))
      (f := fun i => digit p m i • Y i) (fun i _ hi => ?_)).symm
  · simp only [Finset.mem_range, not_lt] at hi
    simp [digit_eq_zero (by omega : m ≤ i)]
  · simp only [Finset.mem_range, not_lt] at hi
    simp [h i (by omega)]

/-- Reading off a digit with a homomorphism that picks out `Y l`. -/
theorem map_nfY_digit {H : Type*} [AddCommGroup H] (Y : ℕ → H) (l : ℕ)
    (f : H →+ ZMod (p ^ (2 * (l + 1)))) (hl : f (Y l) = 1) (hne : ∀ i, i ≠ l → f (Y i) = 0)
    (m : ℕ) : f (nfY p Y m) = (digit p m l : ZMod (p ^ (2 * (l + 1)))) := by
  unfold nfY
  rw [map_sum, Finset.sum_eq_single l]
  · simp [hl]
  · intro i _ hi; simp [hne i hi]
  · intro hl'
    simp only [Finset.mem_range, not_lt] at hl'
    simp [digit_eq_zero hl']

omit [Fact p.Prime] in
private theorem carryB_eq (m n : ℕ) : carryB p m n =
    ∑ i ∈ Finset.range (m + n),
      (digit p m i + digit p n i) / p ^ (2 * (i + 1)) * p ^ (i + 1) := by
  unfold carryB
  exact list_sum_range _ _

omit [Fact p.Prime] in
private theorem carryA_eq (m n : ℕ) : carryA p m n =
    ∑ i ∈ Finset.range (m + n), (digit p m i + digit p n i) / p ^ (2 * (i + 1)) := by
  unfold carryA
  exact list_sum_range _ _

private theorem digit_addDigits_zero (m n i : ℕ) (hi : m + n ≤ i) :
    digit p (addDigits p m n) i = 0 := by
  rw [digit_addDigits, digit_add_lt m n i hi]

/-- Adding the `y`-parts of two normal forms: the digitwise sum plus the carries. -/
theorem nfY_add {H : Type*} [AddCommGroup H] (B A : H) (Y : ℕ → H)
    (hY : ∀ i, p ^ (2 * (i + 1)) • Y i = p ^ (i + 1) • B + A) (m n : ℕ) :
    nfY p Y m + nfY p Y n = nfY p Y (addDigits p m n) + carryB p m n • B + carryA p m n • A := by
  rw [nfY_eq_sum Y m (m + n) (fun i hi => digit_eq_zero (by omega)),
    nfY_eq_sum Y n (m + n) (fun i hi => digit_eq_zero (by omega)),
    nfY_eq_sum Y (addDigits p m n) (m + n) (fun i hi => digit_addDigits_zero m n i hi),
    carryB_eq, carryA_eq, ← Finset.sum_add_distrib, Finset.sum_smul, Finset.sum_smul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [digit_addDigits, ← add_smul]
  have e : ∀ (s r q : ℕ) (y : H), (s + r * q) • y = s • y + q • (r • y) := by
    intro s r q y
    rw [add_smul, smul_smul, mul_comm q r]
  have hd := Nat.mod_add_div (digit p m i + digit p n i) (p ^ (2 * (i + 1)))
  rw [← hd, e, hY i, smul_add, smul_smul, add_assoc, hd]

/-- Every integer combination of the `Y i` is a normal form plus integer multiples of `B` and
`A`. -/
theorem exists_nfY {H : Type*} [AddCommGroup H] (B A : H) (Y : ℕ → H)
    (hY : ∀ i, p ^ (2 * (i + 1)) • Y i = p ^ (i + 1) • B + A) (c : ℕ →₀ ℤ) :
    ∃ (m : ℕ) (u v : ℤ), c.sum (fun l n => n • Y l) = nfY p Y m + u • B + v • A := by
  set N := c.support.sup id + 1 with hN
  have hsupp : c.support ⊆ Finset.range N := fun l hl => by
    have : l ≤ c.support.sup id := Finset.le_sup (f := id) hl
    simp only [Finset.mem_range]; omega
  have hr : ∀ l, (0 : ℤ) < ((p ^ (2 * (l + 1)) : ℕ) : ℤ) := fun l => by exact_mod_cast r_pos l
  set c' : ℕ → ℕ := fun l => (c l % ((p ^ (2 * (l + 1)) : ℕ) : ℤ)).toNat with hc'
  have hc'lt : ∀ i < N, c' i < p ^ (2 * (i + 1)) := fun i _ => by
    have h1 := Int.emod_nonneg (c i) (hr i).ne'
    have h2 := Int.emod_lt_of_pos (c i) (hr i)
    have h3 : ((c' i : ℕ) : ℤ) = c i % ((p ^ (2 * (i + 1)) : ℕ) : ℤ) := Int.toNat_of_nonneg h1
    have : ((c' i : ℕ) : ℤ) < ((p ^ (2 * (i + 1)) : ℕ) : ℤ) := by rw [h3]; exact h2
    exact_mod_cast this
  refine ⟨∑ i ∈ Finset.range N, c' i * p ^ (i * (i + 1)),
    ∑ l ∈ Finset.range N, c l / ((p ^ (2 * (l + 1)) : ℕ) : ℤ) * ((p ^ (l + 1) : ℕ) : ℤ),
    ∑ l ∈ Finset.range N, c l / ((p ^ (2 * (l + 1)) : ℕ) : ℤ), ?_⟩
  have hnf : nfY p Y (∑ i ∈ Finset.range N, c' i * p ^ (i * (i + 1))) =
      ∑ l ∈ Finset.range N, c' l • Y l := by
    rw [nfY_eq_sum Y _ N (fun i hi => by rw [digit_sum _ _ hc'lt]; simp [show ¬ i < N by omega])]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [digit_sum _ _ hc'lt, Finset.mem_range.1 hi]
  rw [hnf, Finsupp.sum_of_support_subset c hsupp (fun l n => n • Y l) (fun l _ => zero_smul _ _),
    Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hd := Int.emod_add_mul_ediv (c l) ((p ^ (2 * (l + 1)) : ℕ) : ℤ)
  have hrY : (((p ^ (2 * (l + 1)) : ℕ) : ℤ)) • Y l = ((p ^ (l + 1) : ℕ) : ℤ) • B + A := by
    rw [natCast_zsmul, natCast_zsmul, hY l]
  have h3 : ((c' l : ℕ) : ℤ) = c l % ((p ^ (2 * (l + 1)) : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg (c l) (hr l).ne')
  have e : ∀ (s r q : ℤ) (y : H), (s + r * q) • y = s • y + q • (r • y) := by
    intro s r q y
    rw [add_smul, smul_smul, mul_comm q r]
  conv_lhs => rw [← hd]
  have h4 : c' l • Y l = ((c' l : ℕ) : ℤ) • Y l := (natCast_zsmul _ _).symm
  rw [e, hrY, h4, h3, smul_add, smul_smul]
  simp only [add_assoc]

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

omit [Fact p.Prime] in
private theorem primrec_R : Primrec fun i : ℕ => p ^ (i * (i + 1)) :=
  primrec_pow.comp (Primrec.const p)
    (Primrec.nat_mul.comp Primrec.id (Primrec.succ.comp Primrec.id))

omit [Fact p.Prime] in
private theorem primrec_r : Primrec fun i : ℕ => p ^ (2 * (i + 1)) :=
  primrec_pow.comp (Primrec.const p)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp Primrec.id))

omit [Fact p.Prime] in
private theorem primrec_pow1 : Primrec fun i : ℕ => p ^ (i + 1) :=
  primrec_pow.comp (Primrec.const p) (Primrec.succ.comp Primrec.id)

theorem primrec_digit : Primrec₂ (digit p) := by
  have _ := hp1 (p := p)
  unfold digit
  exact Primrec.nat_mod.comp
    (Primrec.nat_div.comp Primrec.fst (primrec_R.comp Primrec.snd))
    (primrec_r.comp Primrec.snd)

/-- The summand functions of `addDigits`, `carryB`, `carryA` are primitive recursive in
`(m, n)` and `i`. -/
private theorem primrec_digits_sum :
    Primrec₂ fun (a : ℕ × ℕ) (i : ℕ) => digit p a.1 i + digit p a.2 i :=
  Primrec.nat_add.comp
    (primrec_digit.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (primrec_digit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private theorem primrec_range_sum (g : ℕ → ℕ → ℕ → ℕ)
    (hg : Primrec₂ fun (a : ℕ × ℕ) (i : ℕ) => g a.1 a.2 i) :
    Primrec₂ fun m n => ((List.range (m + n)).map (g m n)).sum := by
  refine Primrec.list_sum (Primrec.list_map (Primrec.list_range.comp
    (Primrec.nat_add.comp Primrec.fst Primrec.snd)) ?_)
  exact hg

theorem primrec_addDigits : Primrec₂ (addDigits p) := by
  unfold addDigits
  refine primrec_range_sum (fun m n i => (digit p m i + digit p n i) % p ^ (2 * (i + 1)) *
    p ^ (i * (i + 1))) ?_
  exact Primrec.nat_mul.comp
    (Primrec.nat_mod.comp primrec_digits_sum (primrec_r.comp Primrec.snd))
    (primrec_R.comp Primrec.snd)

theorem primrec_carryB : Primrec₂ (carryB p) := by
  unfold carryB
  refine primrec_range_sum (fun m n i => (digit p m i + digit p n i) / p ^ (2 * (i + 1)) *
    p ^ (i + 1)) ?_
  exact Primrec.nat_mul.comp
    (Primrec.nat_div.comp primrec_digits_sum (primrec_r.comp Primrec.snd))
    (primrec_pow1.comp Primrec.snd)

theorem primrec_carryA : Primrec₂ (carryA p) := by
  unfold carryA
  refine primrec_range_sum (fun m n i => (digit p m i + digit p n i) / p ^ (2 * (i + 1))) ?_
  exact Primrec.nat_div.comp primrec_digits_sum (primrec_r.comp Primrec.snd)

private theorem intEquivNat_ofNat (k : ℕ) : Equiv.intEquivNat (k : ℤ) = 2 * k := by
  rfl

private theorem intEquivNat_negSucc (k : ℕ) : Equiv.intEquivNat (Int.negSucc k) = 2 * k + 1 := by
  rfl

/-- The natural number coding the positive part of the integer coded by `z`. -/
private def intP (z : ℕ) : ℕ := if z % 2 = 0 then z / 2 else 0

/-- The natural number coding the negative part of the integer coded by `z`. -/
private def intN (z : ℕ) : ℕ := if z % 2 = 0 then 0 else z / 2 + 1

private theorem intEquivNat_symm (z : ℕ) :
    Equiv.intEquivNat.symm z = (intP z : ℤ) - (intN z : ℤ) := by
  rw [Equiv.symm_apply_eq]
  unfold intP intN
  rcases Nat.even_or_odd' z with ⟨k, rfl | rfl⟩
  · have h : (2 * k) % 2 = 0 := by omega
    have h2 : 2 * k / 2 = k := by omega
    simp [h, h2, intEquivNat_ofNat]
  · have h : (2 * k + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp only [h, h2, ite_false]
    have : ((0 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = Int.negSucc k := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [this, intEquivNat_negSucc]

private theorem primrec_intP : Primrec intP :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
    (Primrec.const 0)) (Primrec.nat_div.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)

private theorem primrec_intN : Primrec intN :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
    (Primrec.const 0)) (Primrec.const 0)
    (Primrec.succ.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))

private theorem intEquivNat_sub (s t : ℕ) :
    Equiv.intEquivNat ((s : ℤ) - (t : ℤ)) = if t ≤ s then 2 * (s - t) else 2 * (t - s) - 1 := by
  split_ifs with h
  · have : (s : ℤ) - (t : ℤ) = ((s - t : ℕ) : ℤ) := by omega
    rw [this, intEquivNat_ofNat]
  · have : (s : ℤ) - (t : ℤ) = Int.negSucc (t - s - 1) := by
      rw [Int.negSucc_eq]; omega
    rw [this, intEquivNat_negSucc]
    omega

theorem primrec_addZ : Primrec fun t : ℕ × ℕ × ℕ => addZ t.1 t.2.1 t.2.2 := by
  have hs : Primrec fun t : ℕ × ℕ × ℕ => intP t.1 + intP t.2.1 + t.2.2 :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (primrec_intP.comp Primrec.fst)
        (primrec_intP.comp (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)
  have ht : Primrec fun t : ℕ × ℕ × ℕ => intN t.1 + intN t.2.1 :=
    Primrec.nat_add.comp (primrec_intN.comp Primrec.fst)
      (primrec_intN.comp (Primrec.fst.comp Primrec.snd))
  refine (Primrec.ite (Primrec.nat_le.comp ht hs)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hs ht))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp ht hs))
      (Primrec.const 1))).of_eq fun t => ?_
  obtain ⟨z₁, z₂, c⟩ := t
  have : Equiv.intEquivNat.symm z₁ + Equiv.intEquivNat.symm z₂ + (c : ℤ) =
      ((intP z₁ + intP z₂ + c : ℕ) : ℤ) - ((intN z₁ + intN z₂ : ℕ) : ℤ) := by
    rw [intEquivNat_symm, intEquivNat_symm]; push_cast; ring
  simp only [addZ, this, intEquivNat_sub]

theorem primrec_intPos : Primrec fun z : ℕ => (Equiv.intEquivNat.symm z).toNat := by
  refine primrec_intP.of_eq fun z => ?_
  rw [intEquivNat_symm]
  unfold intP intN
  split_ifs <;> generalize z / 2 = k <;> omega

theorem primrec_intNeg : Primrec fun z : ℕ => (-Equiv.intEquivNat.symm z).toNat := by
  refine primrec_intN.of_eq fun z => ?_
  rw [intEquivNat_symm]
  unfold intP intN
  split_ifs <;> generalize z / 2 = k <;> omega

end AbelianCC.NormalForm

namespace AbelianCC.GroupW

variable (p : ℕ) [Fact p.Prime]


open AbelianCC NormalForm

/-- The candidate copy: the code `Nat.pair z m` stands for `z • b + nfY m`, with `z` an integer
coded by `Equiv.intEquivNat`. -/
private noncomputable def e0fun (n : ℕ) : W p :=
  (Equiv.intEquivNat.symm n.unpair.1) • b p + nfY p (y p) n.unpair.2

private theorem e0fun_injective : Function.Injective (e0fun p) := by
  intro n n' h
  have hdig : ∀ l, digit p n.unpair.2 l = digit p n'.unpair.2 l := by
    intro l
    have h1 := congrArg (coeff p l) h
    simp only [e0fun, map_add, map_zsmul, coeff_b, smul_zero, zero_add] at h1
    rw [map_nfY_digit (y p) l (coeff p l) (coeff_y_self p l) (fun i hi => coeff_y_ne p hi),
      map_nfY_digit (y p) l (coeff p l) (coeff_y_self p l) (fun i hi => coeff_y_ne p hi)] at h1
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (digit_lt _ _),
      Nat.mod_eq_of_lt (digit_lt _ _)] at h2
  have hm := eq_of_digit_eq hdig
  have h3 : (Equiv.intEquivNat.symm n.unpair.1 - Equiv.intEquivNat.symm n'.unpair.1) • b p = 0 := by
    rw [sub_smul]
    simp only [e0fun, hm] at h
    exact sub_eq_zero.2 (add_right_cancel h)
  have h4 := b_infinite_order p _ h3
  have h5 : n.unpair.1 = n'.unpair.1 :=
    Equiv.intEquivNat.symm.injective (sub_eq_zero.1 h4)
  rw [← Nat.pair_unpair n, ← Nat.pair_unpair n', h5, hm]

private theorem e0fun_surjective : Function.Surjective (e0fun p) := by
  intro x
  obtain ⟨z, c, rfl⟩ := exists_repr p x
  obtain ⟨m, u, v, h⟩ := exists_nfY (p := p) (b p) 0 (y p)
    (fun i => by simpa using relation p i) c
  refine ⟨Nat.pair (Equiv.intEquivNat (z + u)) m, ?_⟩
  simp only [e0fun, Nat.unpair_pair, Equiv.symm_apply_apply]
  rw [h, smul_zero, add_zero, add_zsmul]
  abel

/-- The addition of two codes. -/
private theorem e0fun_add (n n' : ℕ) :
    e0fun p n + e0fun p n' = e0fun p (Nat.pair
      (addZ n.unpair.1 n'.unpair.1 (carryB p n.unpair.2 n'.unpair.2))
      (addDigits p n.unpair.2 n'.unpair.2)) := by
  have := nfY_add (p := p) (b p) 0 (y p) (fun i => by simpa using relation p i) n.unpair.2
    n'.unpair.2
  simp only [e0fun, Nat.unpair_pair, addZ, Equiv.symm_apply_apply, smul_zero, add_zero] at this ⊢
  rw [add_zsmul, add_zsmul, natCast_zsmul]
  calc _ = (Equiv.intEquivNat.symm n.unpair.1 • b p + Equiv.intEquivNat.symm n'.unpair.1 • b p) +
        (nfY p (y p) n.unpair.2 + nfY p (y p) n'.unpair.2) := by abel
    _ = _ := by rw [this]; abel

private theorem linN_range {H : Type*} [AddCommGroup H] (m : ℕ) :
    ∀ (f : ℕ → ℕ) (Y : ℕ → H),
      linN ((List.range m).map f) ((List.range m).map Y) = ∑ i ∈ Finset.range m, f i • Y i := by
  induction m with
  | zero => intro f Y; simp
  | succ m ih =>
    intro f Y
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, linN_cons_cons, List.map_map,
      List.map_map, Finset.sum_range_succ' _ m]
    have := ih (f ∘ Nat.succ) (Y ∘ Nat.succ)
    simp only [Function.comp_def] at this ⊢
    rw [this, add_comm]

/-- A computable copy of `W` with computable coordinates. -/
theorem exists_copy_coords :
    ∃ (e₀ : ℕ ≃ W p) (pcp pcn gc : ℕ → List ℕ), IsComputableCopy e₀ ∧
      Computable pcp ∧ Computable pcn ∧ Computable gc ∧
      ∀ n, e₀ n = linN (pcp n) [b p] - linN (pcn n) [b p] +
        linN (gc n) ((List.range (gc n).length).map (y p)) := by
  let e₀ : ℕ ≃ W p := Equiv.ofBijective (e0fun p) ⟨e0fun_injective p, e0fun_surjective p⟩
  have he : ∀ n, e₀ n = e0fun p n := fun n => rfl
  have hadd : addTable e₀ = fun a b => Nat.pair
      (addZ a.unpair.1 b.unpair.1 (carryB p a.unpair.2 b.unpair.2))
      (addDigits p a.unpair.2 b.unpair.2) := by
    funext a b
    unfold addTable
    rw [Equiv.symm_apply_eq, he, he, he, e0fun_add]
  have hu : Primrec fun n : ℕ => n.unpair := Primrec.unpair
  refine ⟨e₀, fun n => [(Equiv.intEquivNat.symm n.unpair.1).toNat],
    fun n => [(-Equiv.intEquivNat.symm n.unpair.1).toNat],
    fun n => (List.range n.unpair.2).map (digit p n.unpair.2), ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsComputableCopy
    rw [hadd]
    have hA : Primrec fun q : ℕ × ℕ => q.1.unpair.1 := Primrec.fst.comp (hu.comp Primrec.fst)
    have hB : Primrec fun q : ℕ × ℕ => q.2.unpair.1 := Primrec.fst.comp (hu.comp Primrec.snd)
    have hC : Primrec fun q : ℕ × ℕ => q.1.unpair.2 := Primrec.snd.comp (hu.comp Primrec.fst)
    have hD : Primrec fun q : ℕ × ℕ => q.2.unpair.2 := Primrec.snd.comp (hu.comp Primrec.snd)
    have hcB : Primrec fun q : ℕ × ℕ => carryB p q.1.unpair.2 q.2.unpair.2 :=
      primrec_carryB.comp hC hD
    have hZ := primrec_addZ.comp (hA.pair (hB.pair hcB))
    exact Primrec.to_comp (Primrec₂.natPair.comp hZ (primrec_addDigits.comp hC hD))
  · refine Primrec.to_comp (Primrec.list_cons.comp (primrec_intPos.comp
      (Primrec.fst.comp hu)) (Primrec.const []))
  · refine Primrec.to_comp (Primrec.list_cons.comp (primrec_intNeg.comp
      (Primrec.fst.comp hu)) (Primrec.const []))
  · refine Primrec.to_comp (Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp hu))
      (primrec_digit.comp (Primrec.snd.comp (hu.comp Primrec.fst)) Primrec.snd))
  · intro n
    rw [he, List.length_map, List.length_range, linN_range]
    unfold e0fun nfY
    simp only [linN_cons_cons, linN_nil_left, add_zero]
    rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul]
    congr 2
    omega

/-- `W` is a computable group (Theorem `thm:W`(a)). -/
theorem isComputableGroup : IsComputableGroup (W p) := by
  obtain ⟨e₀, -, -, -, h, -⟩ := exists_copy_coords p
  exact ⟨e₀, h⟩

end AbelianCC.GroupW
