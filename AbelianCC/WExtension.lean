import AbelianCC.W

/-!
# Rigidity and extension for `W`

Source: the paper, proof of Theorem `thm:W`(d), steps "Rigidity" and "Extension": if
`w_1, …, w_j` are admissible of indices `1, …, j` (in the pair `(P, χ)` of `(W, b)`), then
`ȳ_i ↦ w_i` (`i ≤ j`), `ȳ_l ↦ ȳ_l` (`l > j`) defines an automorphism of `(P, χ)`.

By Lemma `lem:pullback`, automorphisms of `(P, χ)` are the same as automorphisms of `W` fixing
`b`, and the admissible elements of index `i` of `P` are the images of the elements `w ∈ W` with
`p^{2i} w = p^i b` (each admissible element has exactly one such lift). So the statement,
transported to `W`, is `extension` below: any elements `w_i` with `p^{2i} w_i = p^i b`
(`i ≤ j`) are the images of `y_1, …, y_j` under an automorphism of `W` that fixes `b` and the
other generators.

The rigidity step is `rigidity`, stated with the coordinate maps `coeff l : W → ℤ/p^{2(l+1)}`
(the coefficient of `ȳ_l` in `P = W/⟨b⟩ = ⊕_k ℤ/p^{2(k+1)} ȳ_k`): the `y_i`-coefficient of such
a `w` is `1` modulo `p`, and its `y_l`-coefficient is divisible by `p^{2(l-i)}` for `l > i`.

Indexing: `y i` is the paper's `y_{i+1}`, so the condition reads `p^{2(i+1)} w = p^{i+1} b`.
-/

namespace AbelianCC.GroupW

variable (p : ℕ)

/-- The `y l`-coordinate: the homomorphism `W → ℤ/p^{2(l+1)}` with `b ↦ 0`, `y l ↦ 1` and
`y k ↦ 0` for `k ≠ l`; it is the coefficient of `ȳ_l` in `P = W/⟨b⟩`. -/
noncomputable def coeff (l : ℕ) : W p →+ ZMod (p ^ (2 * (l + 1))) :=
  lift p 0 (fun k => if k = l then 1 else 0) (by
    intro k
    split_ifs with h
    · subst h
      rw [smul_zero, nsmul_eq_mul, mul_one]
      exact ZMod.natCast_self _
    · simp)


@[simp] theorem coeff_b (l : ℕ) : coeff p l (b p) = 0 := by simp [coeff]

@[simp] theorem coeff_y_self (l : ℕ) : coeff p l (y p l) = 1 := by simp [coeff]

theorem coeff_y_ne {k l : ℕ} (h : k ≠ l) : coeff p l (y p k) = 0 := by simp [coeff, h]

/-- Every element of `W` is `z • b + Σ c l • y l` for a finitely supported `c`. -/
theorem exists_repr (x : W p) :
    ∃ (z : ℤ) (c : ℕ →₀ ℤ), x = z • b p + c.sum (fun l n => n • y p l) := by
  refine induction (P := fun x => ∃ (z : ℤ) (c : ℕ →₀ ℤ), x = z • b p +
      c.sum (fun l n => n • y p l))
    p x ⟨0, 0, by simp⟩ (fun n => ⟨n, 0, by simp⟩)
    (fun i n => ⟨0, Finsupp.single i n, by simp⟩) ?_
  rintro x x' ⟨z, c, rfl⟩ ⟨z', c', rfl⟩
  refine ⟨z + z', c + c', ?_⟩
  rw [Finsupp.sum_add_index' (h := fun l n => n • y p l) (fun a => zero_smul _ _)
      (fun a m n => add_smul _ _ _), add_smul]
  abel

theorem coeff_repr (z : ℤ) (c : ℕ →₀ ℤ) (k : ℕ) :
    coeff p k (z • b p + c.sum (fun l n => n • y p l)) = (c k : ZMod (p ^ (2 * (k + 1)))) := by
  rw [map_add, map_zsmul, coeff_b, Finsupp.sum, map_sum]
  have : ∀ (l : ℕ) (n : ℤ), coeff p k (n • y p l) = if k =
      l then (n : ZMod (p ^ (2 * (k + 1)))) else 0 := by
    intro l n
    rw [map_zsmul]
    by_cases h : k = l
    · subst h; simp
    · rw [coeff_y_ne p (Ne.symm h)]; simp [h]
  simp only [this]
  rw [smul_zero, zero_add]
  rw [Finset.sum_ite_eq]
  by_cases h : k ∈ c.support
  · simp [h]
  · simp only [h, if_false]
    rw [Finsupp.mem_support_iff, not_not] at h
    simp [h]

variable [Fact p.Prime]
theorem q_repr (z : ℤ) (c : ℕ →₀ ℤ) :
    q p (z • b p + c.sum (fun l n => n • y p l)) =
      z + c.sum (fun l n => (n : ℚ) * (1 / (p : ℚ) ^ (l + 1))) := by
  rw [map_add, map_zsmul, q_b, Finsupp.sum, map_sum]
  simp [q_y, Finsupp.sum]

/-- The divisibility part of rigidity, in terms of the integer coefficients. -/
theorem rigidity_dvd (i : ℕ) (z : ℤ) (c : ℕ →₀ ℤ)
    (hw : p ^ (2 * (i + 1)) • (z • b p + c.sum (fun l n => n • y p l)) = p ^ (i + 1) • b p)
    (l : ℕ) (hl : i < l) : (p : ℤ) ^ (2 * (l - i)) ∣ c l := by
  have h := congrArg (coeff p l) hw
  rw [map_nsmul, map_nsmul, coeff_repr, coeff_b, smul_zero, nsmul_eq_mul] at h
  have h2 : ((p ^ (2 * (i + 1)) * c l : ℤ) : ZMod (p ^ (2 * (l + 1)))) = 0 := by
    push_cast; simpa using h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  have e : 2 * (l + 1) = 2 * (i + 1) + 2 * (l - i) := by omega
  push_cast at h2
  rw [e, pow_add] at h2
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))).1 h2


/-- The rational computation behind the first part of rigidity. -/
theorem rigidity_term (i : ℕ) (c : ℕ →₀ ℤ)
    (hd : ∀ l, i < l → (p : ℤ) ^ (2 * (l - i)) ∣ c l) (l : ℕ) :
    ∃ e : ℤ, (c l : ℚ) * (1 / (p : ℚ) ^ (l + 1)) * (p : ℚ) ^ (i + 1) =
      (if l = i then (c l : ℚ) else 0) + p * e := by
  have hp := p_ne_zero_rat p
  rcases lt_trichotomy l i with h | h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    refine ⟨c l * p ^ k, ?_⟩
    rw [if_neg (by omega)]
    push_cast
    field_simp
    ring
  · subst h
    refine ⟨0, ?_⟩
    simp only [if_true]
    field_simp
    simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    obtain ⟨m, hm⟩ := hd _ h
    refine ⟨p ^ k * m, ?_⟩
    rw [if_neg (by omega)]
    have e : 2 * (i + k + 1 - i) = 2 * (k + 1) := by omega
    rw [e] at hm
    rw [hm]
    push_cast
    field_simp
    ring

/-- Rigidity, integer form. -/
theorem rigidity_int (i : ℕ) (z : ℤ) (c : ℕ →₀ ℤ)
    (hw : p ^ (2 * (i + 1)) • (z • b p + c.sum (fun l n => n • y p l)) = p ^ (i + 1) • b p) :
    (p : ℤ) ∣ c i - 1 := by
  have hp := p_ne_zero_rat p
  have hd := rigidity_dvd p i z c hw
  have hq := congrArg (q p) hw
  rw [map_nsmul, map_nsmul, q_b, q_repr] at hq
  choose e he using rigidity_term p i c hd
  have hq2 : (z : ℚ) * (p : ℚ) ^ (i + 1) +
      c.sum (fun l n => (n : ℚ) * (1 / (p : ℚ) ^ (l + 1)) * (p : ℚ) ^ (i + 1)) = 1 := by
    have e2 : (p : ℚ) ^ (2 * (i + 1)) = (p : ℚ) ^ (i + 1) * (p : ℚ) ^ (i + 1) := by
      rw [two_mul, pow_add]
    have hpi : (p : ℚ) ^ (i + 1) ≠ 0 := pow_ne_zero _ hp
    rw [nsmul_eq_mul, nsmul_eq_mul, mul_one, Finsupp.sum] at hq
    push_cast at hq
    simp only [mul_one_div] at hq
    rw [e2] at hq
    have h1 : ((z : ℚ) + ∑ x ∈ c.support, (c x : ℚ) / (p : ℚ) ^ (x + 1)) * (p : ℚ) ^ (i + 1) =
        1 := by
      apply mul_left_cancel₀ hpi
      linear_combination hq
    rw [Finsupp.sum]
    simp only [mul_one_div, ← Finset.sum_mul]
    rw [← h1]
    ring
  have hs : c.sum (fun l n => (n : ℚ) * (1 / (p : ℚ) ^ (l + 1)) * (p : ℚ) ^ (i + 1)) =
      (c i : ℚ) + p * ∑ l ∈ c.support, (e l : ℚ) := by
    rw [Finsupp.sum]
    simp only [he]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
    by_cases h : i ∈ c.support
    · simp [h]
    · rw [Finsupp.mem_support_iff, not_not] at h
      simp [h]
  rw [hs] at hq2
  have hz : (z * (p : ℤ) ^ (i + 1) + (c i + p * ∑ l ∈ c.support, e l) : ℤ) = 1 := by
    have := hq2
    push_cast
    exact_mod_cast this
  refine ⟨-(z * (p : ℤ) ^ i + ∑ l ∈ c.support, e l), ?_⟩
  rw [pow_succ] at hz
  linarith

/-- Rigidity (paper, proof of Theorem `thm:W`(d)): if `p^{2(i+1)} • w = p^{i+1} • b`, the
`y_i`-coordinate of `w` is `1` modulo `p`, and for `l > i` its `y_l`-coordinate is divisible by
`p^{2(l-i)}`. -/
theorem rigidity (i : ℕ) (w : W p) (hw : p ^ (2 * (i + 1)) • w = p ^ (i + 1) • b p) :
    ZMod.castHom (dvd_pow_self p (by omega : 2 * (i + 1) ≠ 0)) (ZMod p) (coeff p i w) = 1 ∧
      ∀ l, i < l → ∃ μ : ZMod (p ^ (2 * (l + 1))),
        coeff p l w = (p : ZMod (p ^ (2 * (l + 1)))) ^ (2 * (l - i)) * μ := by
  obtain ⟨z, c, rfl⟩ := exists_repr p w
  refine ⟨?_, fun l hl => ?_⟩
  · rw [coeff_repr, map_intCast, ← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact rigidity_int p i z c hw
  · obtain ⟨m, hm⟩ := rigidity_dvd p i z c hw l hl
    refine ⟨(m : ZMod (p ^ (2 * (l + 1)))), ?_⟩
    rw [coeff_repr, hm]
    push_cast
    rfl

theorem isUnit_of_castHom_eq_one (n : ℕ) (hn : n ≠ 0) (u : ZMod (p ^ n))
    (h : ZMod.castHom (dvd_pow_self p hn) (ZMod p) u = 1) : IsUnit u := by
  have hp := (Fact.out : p.Prime)
  rw [← ZMod.natCast_zmod_val u] at h ⊢
  rw [map_natCast] at h
  rw [ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  rw [← ZMod.natCast_eq_zero_iff] at hd
  rw [h] at hd
  exact one_ne_zero hd

/-- The single step of `extension`. -/
theorem extension_step (i : ℕ) (w : W p) (hw : p ^ (2 * (i + 1)) • w = p ^ (i + 1) • b p) :
    ∃ τ : W p ≃+ W p, τ (b p) = b p ∧ τ (y p i) = w ∧ ∀ k, k ≠ i → τ (y p k) = y p k := by
  obtain ⟨hr1, -⟩ := rigidity p i w hw
  set t : W p := w - y p i with ht
  have htN : (p ^ (2 * (i + 1))) • t = 0 := by rw [ht, nsmul_sub, hw, relation, sub_self]
  let θ : ZMod (p ^ (2 * (i + 1))) →+ W p :=
      ZMod.lift (p ^ (2 * (i + 1))) ⟨zmultiplesHom (W p) t, by
    rw [zmultiplesHom_apply, natCast_zsmul]; exact htN⟩
  have hθ1 : θ 1 = t := by
    have := ZMod.lift_coe (p ^ (2 * (i + 1))) ⟨zmultiplesHom (W p) t, by
      rw [zmultiplesHom_apply, natCast_zsmul]; exact htN⟩ 1
    simpa using this
  have hθval : ∀ a : ZMod (p ^ (2 * (i + 1))), θ a = a.val • t := by
    intro a
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← nsmul_one, map_nsmul, hθ1]
  set δ : W p →+ W p := θ.comp (coeff p i) with hδ
  have hδ_apply : ∀ x, δ x = θ (coeff p i x) := fun x => rfl
  set L : ZMod (p ^ (2 * (i + 1))) := coeff p i t with hL
  have hθc : ∀ a : ZMod (p ^ (2 * (i + 1))), coeff p i (θ a) = a * L := by
    intro a
    rw [hθval, map_nsmul, ← hL, nsmul_eq_mul, ZMod.natCast_zmod_val]
  have hδδ : ∀ x, δ (δ x) = L.val • δ x := by
    intro x
    rw [hδ_apply, hδ_apply x, hθc]
    have : coeff p i x * L = L.val • coeff p i x := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]; exact mul_comm _ _
    rw [this, map_nsmul]
  have hδN : ∀ x, (p ^ (2 * (i + 1))) • δ x = 0 := by
    intro x
    rw [hδ_apply, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  have hcw : coeff p i w = L + 1 := by
    rw [hL, ht, map_sub, coeff_y_self]; ring
  have hunit : IsUnit (coeff p i w) :=
    isUnit_of_castHom_eq_one p _ (by omega) _ hr1
  obtain ⟨v, hv⟩ := hunit.exists_right_inv
  have hkey : ∀ x, (1 + (-v).val * (1 + L.val)) • δ x = 0 := by
    intro x
    have h0 : (((1 + (-v).val * (1 + L.val) : ℕ)) : ZMod (p ^ (2 * (i + 1)))) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hcw] at hv
      linear_combination (-1 : ZMod (p ^ (2 * (i + 1)))) * hv
    rw [ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    rw [hm, mul_smul, smul_comm, hδN, smul_zero]
  have hδb : δ (b p) = 0 := by rw [hδ_apply, coeff_b, map_zero]
  have hδy : ∀ k, k ≠ i → δ (y p k) = 0 := by
    intro k hk; rw [hδ_apply, coeff_y_ne p hk, map_zero]
  have hδyi : δ (y p i) = t := by rw [hδ_apply, coeff_y_self, hθ1]
  refine ⟨{ toFun := fun x => x + δ x, invFun := fun x => x + (-v).val • δ x,
            left_inv := ?_, right_inv := ?_, map_add' := ?_ }, ?_, ?_, ?_⟩
  · intro x
    have := hkey x
    simp only [map_add, hδδ, map_nsmul]
    have e : x + δ x + (-v).val • (δ x + L.val • δ x) = x + (1 + (-v).val * (1 + L.val)) • δ x := by
      module
    rw [e, this, add_zero]
  · intro x
    have := hkey x
    simp only [map_add, hδδ, map_nsmul]
    have e : x + (-v).val • δ x + (δ x + (-v).val • L.val • δ x) =
        x + (1 + (-v).val * (1 + L.val)) • δ x := by
      module
    rw [e, this, add_zero]
  · intro x z
    simp only [map_add]
    abel
  · simp [hδb]
  · simp [hδyi, ht]
  · intro k hk
    simp [hδy k hk]


/-- Extension property of `W`: for `w 0, …, w (j-1)` with `p^{2(i+1)} • w i = p^{i+1} • b`,
there is an automorphism of `W` fixing `b`, sending `y i ↦ w i` for `i < j`, and fixing `y l`
for `l ≥ j`. -/
theorem extension (j : ℕ) (w : ℕ → W p)
    (hw : ∀ i < j, p ^ (2 * (i + 1)) • w i = p ^ (i + 1) • b p) :
    ∃ σ : W p ≃+ W p, σ (b p) = b p ∧ (∀ i < j, σ (y p i) = w i) ∧
      ∀ l, j ≤ l → σ (y p l) = y p l := by
  induction j with
  | zero => exact ⟨AddEquiv.refl _, rfl, fun i hi => absurd hi (by omega), fun l _ => rfl⟩
  | succ j ih =>
    obtain ⟨σ', hb, hy, hl⟩ := ih (fun i hi => hw i (by omega))
    have hv : p ^ (2 * (j + 1)) • σ'.symm (w j) = p ^ (j + 1) • b p := by
      apply σ'.injective
      rw [map_nsmul, map_nsmul, hb, AddEquiv.apply_symm_apply, hw j (by omega)]
    obtain ⟨τ, τb, τy, τk⟩ := extension_step p j _ hv
    refine ⟨τ.trans σ', ?_, ?_, ?_⟩
    · rw [AddEquiv.trans_apply, τb, hb]
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · rw [AddEquiv.trans_apply, τk _ (by omega), hy i h]
      · subst h
        rw [AddEquiv.trans_apply, τy, AddEquiv.apply_symm_apply]
    · intro l hjl
      rw [AddEquiv.trans_apply, τk _ (by omega), hl l (by omega)]

end AbelianCC.GroupW
