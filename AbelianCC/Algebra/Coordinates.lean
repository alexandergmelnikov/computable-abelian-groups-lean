import AbelianCC.Defs

/-!
# The coordinate map of a rational basis; the localization `G_(p)`

Imports only `Defs.lean`, hence Mathlib. Used by `Algebra/Pairs.lean` (the pair `(P, χ)`,
`lem:pullback`, `lem:locglob`). Source: the paper, §3.1 ("The pair `(P, χ)`") and `lem:locglob`.

* **The coordinate map** (§3.1). *Let `G` have finite rank `r`, and fix a rational basis `b̄` and
  `F = ⟨b̄⟩`. For `g ∈ G` there are `n ≥ 1` and `m ∈ ℤ^r` with `n g = m · b̄`; put
  `q(g) = m/n ∈ ℚ^r`. Then `q : G → ℚ^r` is a homomorphism with kernel `T(G)` and `q(bᵢ) = eᵢ`.*
  Here a rational basis is `b : Fin r → G` with `IsRationalBasis b` (`Defs.lean`). `coordFun` makes
  the choice of `n, m` (`exists_coord`); `coordFun_spec` says that every representation
  `n • g = ∑ mᵢ • bᵢ` (`n ≠ 0`) gives the same value `m/n`; `coord` is the homomorphism, with
  `coord_spec`, `coord_basis` (`q(bᵢ) = eᵢ`) and `coord_eq_zero_iff` (kernel `T(G)`).
* **The localization** `G_(p) = ℤ_(p) ⊗ G` (`lem:locglob`): Mathlib's `LocalizedModule` of the
  `ℤ`-module `G` at the submonoid `primeToP p` of integers prime to `p` (the complement of the prime
  ideal `(p)`, as in Mathlib's `Localization.AtPrime`). The map `x ↦ x/1` is
  `LocalizedModule.mk x 1`.

Proof hints: well-definedness of `q` uses linear independence of `b̄` (`n' • m = n • m'` after
multiplying out);
additivity: if `n g = m·b̄` and `n' h = m'·b̄` then `n n' (g + h) = (n' m + n m')·b̄`. Kernel:
`q g = 0` iff the chosen `m = 0` iff `n • g = 0`.
-/

namespace AbelianCC

universe u

section Coord

variable {G : Type u} [AddCommGroup G] {r : ℕ} {b : Fin r → G}

/-- Every element has a nonzero multiple in `F = ⟨b̄⟩`, written in coordinates. -/
theorem exists_coord (hb : IsRationalBasis b) (g : G) :
    ∃ (n : ℕ) (m : Fin r → ℤ), n ≠ 0 ∧ n • g = ∑ i, m i • b i := by
  obtain ⟨n, hn, hg⟩ := hb.2 g
  have : n • g ∈ Submodule.span ℤ (Set.range b) := by
    rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure]; exact hg
  obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 this
  exact ⟨n, m, hn, hm.symm⟩

/-- The coordinates `q(g) = m/n` of `g`, for the `n ≠ 0` and `m` chosen by `exists_coord`. -/
noncomputable def coordFun (hb : IsRationalBasis b) (g : G) : Fin r → ℚ :=
  ((exists_coord hb g).choose : ℚ)⁻¹ • fun i => ((exists_coord hb g).choose_spec.choose i : ℚ)

/-- `q(g) = m/n` for every representation `n • g = ∑ mᵢ • bᵢ` with `n ≠ 0`. -/
theorem coordFun_spec (hb : IsRationalBasis b) {g : G} {n : ℕ} {m : Fin r → ℤ} (hn : n ≠ 0)
    (h : n • g = ∑ i, m i • b i) : coordFun hb g = (n : ℚ)⁻¹ • fun i => (m i : ℚ) := by
  have aux : ∀ (n' : ℕ) (m' : Fin r → ℤ), n' ≠ 0 → n' • g = ∑ i, m' i • b i →
      (n' : ℚ)⁻¹ • (fun i => (m' i : ℚ)) = (n : ℚ)⁻¹ • fun i => (m i : ℚ) := by
    intro n' m' hn' hm'
    have key : ∑ i, ((n' : ℤ) * m i - n * m' i) • b i = 0 := by
      have e1 : n' • (n • g) = n • (n' • g) := by rw [smul_comm]
      rw [h, hm', Finset.smul_sum, Finset.smul_sum] at e1
      simp only [← Nat.cast_smul_eq_nsmul ℤ, smul_smul] at e1
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      simpa [mul_comm] using e1
    have hind := (Fintype.linearIndependent_iff.1 hb.1) _ key
    funext i
    have h1 : (n' : ℤ) * m i = n * m' i := sub_eq_zero.1 (hind i)
    have h2 : (n' : ℚ) * m i = n * m' i := by exact_mod_cast h1
    have hn1 : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    have hn2 : (n' : ℚ) ≠ 0 := by exact_mod_cast hn'
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linarith
  obtain ⟨hn', hm'⟩ := (exists_coord hb g).choose_spec.choose_spec
  exact aux _ _ hn' hm'

theorem coordFun_zero (hb : IsRationalBasis b) : coordFun hb 0 = 0 := by
  rw [coordFun_spec hb (n := 1) (m := 0) one_ne_zero (by simp)]
  funext i; simp

theorem coordFun_add (hb : IsRationalBasis b) (g h : G) :
    coordFun hb (g + h) = coordFun hb g + coordFun hb h := by
  obtain ⟨n, m, hn, hg⟩ := exists_coord hb g
  obtain ⟨n', m', hn', hh⟩ := exists_coord hb h
  have hgh : (n * n') • (g + h) = ∑ i, ((n' : ℤ) * m i + n * m' i) • b i := by
    have e1 : (n * n') • g = n' • (n • g) := by rw [smul_smul, mul_comm]
    have e2 : (n * n') • h = n • (n' • h) := by rw [smul_smul]
    rw [smul_add, e1, e2, hg, hh, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_smul, mul_smul, mul_smul]
    simp only [← Nat.cast_smul_eq_nsmul ℤ, smul_smul]
  rw [coordFun_spec hb (mul_ne_zero hn hn') hgh, coordFun_spec hb hn hg, coordFun_spec hb hn' hh]
  funext i
  have hn1 : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hn2 : (n' : ℚ) ≠ 0 := by exact_mod_cast hn'
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  push_cast
  field_simp

/-- The coordinate map `q : G → ℚ^r` of the rational basis `b̄` (paper, §3.1). -/
noncomputable def coord (hb : IsRationalBasis b) : G →+ (Fin r → ℚ) where
  toFun := coordFun hb
  map_zero' := coordFun_zero hb
  map_add' := coordFun_add hb

theorem coord_apply (hb : IsRationalBasis b) (g : G) : coord hb g = coordFun hb g :=
  rfl

/-- `q(g) = m/n` whenever `n • g = ∑ mᵢ • bᵢ` with `n ≠ 0`. -/
theorem coord_spec (hb : IsRationalBasis b) {g : G} {n : ℕ} {m : Fin r → ℤ} (hn : n ≠ 0)
    (h : n • g = ∑ i, m i • b i) : coord hb g = (n : ℚ)⁻¹ • fun i => (m i : ℚ) :=
  coordFun_spec hb hn h

/-- `q(bᵢ) = eᵢ`. -/
theorem coord_basis (hb : IsRationalBasis b) (i : Fin r) : coord hb (b i) = Pi.single i 1 := by
  have h : (1 : ℕ) • b i = ∑ j, ((Pi.single i (1 : ℤ) : Fin r → ℤ) j) • b j := by
    simp [Pi.single_apply]
  rw [coord_spec hb one_ne_zero h]
  funext j
  by_cases hj : j = i <;> simp [Pi.single_apply, hj]

/-- The kernel of `q` is `T(G)`. -/
theorem coord_eq_zero_iff (hb : IsRationalBasis b) (g : G) : coord hb g = 0 ↔ g ∈ torsion G := by
  constructor
  · intro h
    obtain ⟨n, m, hn, hg⟩ := exists_coord hb g
    rw [coord_spec hb hn hg] at h
    have hn1 : (n : ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn)
    have hm : ∀ i, m i = 0 := fun i => by
      have := congrFun h i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, hn1, false_or] at this
      exact_mod_cast this
    rw [mem_torsion]
    exact ⟨n, Nat.pos_of_ne_zero hn, by rw [hg]; simp [hm]⟩
  · intro h
    obtain ⟨n, hn, hg⟩ := mem_torsion.1 h
    rw [coord_spec hb hn.ne' (m := 0) (by simp [hg])]
    funext i; simp

end Coord

section Localization

/-- `(p)` is a prime ideal of `ℤ`. -/
instance isPrime_span_prime (p : ℕ) [hp : Fact p.Prime] : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp.out)

/-- The integers prime to `p`: the complement of the prime ideal `(p)` of `ℤ`. -/
abbrev primeToP (p : ℕ) [Fact p.Prime] : Submonoid ℤ := (Ideal.span {(p : ℤ)}).primeCompl

theorem mem_primeToP {p : ℕ} [Fact p.Prime] {n : ℤ} : n ∈ primeToP p ↔ ¬ (p : ℤ) ∣ n := by
  rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]

/-- `G_(p) = ℤ_(p) ⊗ G`, the localization of `G` at `p` (paper, `lem:locglob`). -/
abbrev Loc (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] : Type u :=
    LocalizedModule (primeToP p) G

end Localization

end AbelianCC
