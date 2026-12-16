import AbelianCC.Defs

/-!
# Sanity checks for `AbelianCC.Defs`

Small examples showing that the definitions are not vacuous and compute what the paper means.
Nothing here is used elsewhere.
-/

namespace AbelianCC

/-- In `ℤ`, the `2`-height of `4` is `2`. -/
example : pHeight 2 (4 : ℤ) = ((2 : ℕ) : ℕ∞) := by
  rw [pHeight_eq_coe_iff, mem_pPow, mem_pPow]
  refine ⟨⟨1, by norm_num⟩, ?_⟩
  rintro ⟨y, hy⟩
  rw [nsmul_eq_mul] at hy
  push_cast at hy
  omega

/-- The same height, as an ordinal. -/
example : HasUlmHeight 2 (4 : ℤ) (2 : ℕ) := by
  rw [hasUlmHeight_natCast_iff, pHeight_eq_coe_iff, mem_pPow, mem_pPow]
  refine ⟨⟨1, by norm_num⟩, ?_⟩
  rintro ⟨y, hy⟩
  rw [nsmul_eq_mul] at hy
  push_cast at hy
  omega

/-- In `ℤ`, only `0` has infinite `2`-height. -/
example : pOmega ℤ 2 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [AddSubgroup.mem_bot]
  obtain ⟨y, hy⟩ := mem_pPow.1 (mem_pOmega.1 hx x.natAbs)
  rw [nsmul_eq_mul] at hy
  have hlt : x.natAbs < 2 ^ x.natAbs := Nat.lt_two_pow_self
  by_contra hx0
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
    exact hx0 hy.symm
  have h1 : 2 ^ x.natAbs * y.natAbs = x.natAbs := by
    have := congrArg Int.natAbs hy
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
  have hy1 : 1 ≤ y.natAbs := Int.natAbs_pos.2 hy0
  have h2 : 2 ^ x.natAbs ≤ 2 ^ x.natAbs * y.natAbs := Nat.le_mul_of_pos_right _ hy1
  omega

/-- Every element of `ZMod 4` lies in the `2`-primary component. -/
example : primary (ZMod 4) 2 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_primary]
  refine ⟨2, ?_⟩
  rw [nsmul_eq_mul]
  have h : ((2 ^ 2 : ℕ) : ZMod 4) = 0 := by decide
  rw [h, zero_mul]

/-- `ZMod 4` is torsion; `ℤ` is torsion-free. -/
example (x : ZMod 4) : x ∈ torsion (ZMod 4) :=
  mem_torsion.2 ⟨4, by norm_num, by rw [nsmul_eq_mul]; rw [show ((4 : ℕ) : ZMod 4) = 0 by decide,
    zero_mul]⟩

example (x : ℤ) (hx : x ∈ torsion ℤ) : x = 0 := by
  obtain ⟨n, hn, h⟩ := mem_torsion.1 hx
  rw [nsmul_eq_mul] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (by exact_mod_cast h) hn.ne'
  · exact h

/-- `ℤ` has rank `1`. -/
example : rank ℤ = 1 := by
  refine rank_eq_one (b := (1 : ℤ)) ?_ ?_
  · intro n hn
    simpa using hn
  · intro x
    refine ⟨1, one_ne_zero, ?_⟩
    rw [Int.mem_zmultiples_iff]
    exact one_dvd _

/-- `ℤ` is reduced: it has no nonzero divisible subgroup. -/
example : IsReduced ℤ := by
  rw [isReduced_iff]
  intro K hK
  rw [eq_bot_iff]
  intro x hx
  rw [AddSubgroup.mem_bot]
  by_contra hx0
  obtain ⟨y, _, hy⟩ := hK x hx (2 * x.natAbs) (by omega)
  rw [nsmul_eq_mul] at hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
    exact hx0 hy.symm
  have h1 : 2 * x.natAbs * y.natAbs = x.natAbs := by
    have := congrArg Int.natAbs hy
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
  have hy1 : 1 ≤ y.natAbs := Int.natAbs_pos.2 hy0
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.2 hx0
  have h2 : 2 * x.natAbs ≤ 2 * x.natAbs * y.natAbs := Nat.le_mul_of_pos_right _ hy1
  omega

/-- `ℚ` is divisible, so its divisible part is everything. -/
example : divisiblePart ℚ = ⊤ := by
  rw [eq_top_iff]
  refine le_divisiblePart ?_
  intro x _ n hn
  refine ⟨x / n, AddSubgroup.mem_top _, ?_⟩
  rw [nsmul_eq_mul]
  field_simp

end AbelianCC
