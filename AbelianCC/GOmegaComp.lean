import AbelianCC.GOmega
import AbelianCC.WComputable

/-!
# `G_ω`: extension property and computable copy

Source: the paper, Theorem `thm:Gomega` and its proof.
* "For relative computable categoricity call `w ∈ P` admissible of index `i` if
  `p^{2i} w = a` and `χ(w) = p^{-i} + ℤ`. For admissible `w_1, …, w_j` the assignment
  `ȳ_i ↦ w_i` (`i ≤ j`), `ȳ_l ↦ ȳ_l` (`l > j`), `a ↦ a` … is an automorphism." Transported to
  `G_ω` by Lemma `lem:pullback` (as for `W`, see `AbelianCC/WExtension.lean`), admissible of
  index `i` means `p^{2i} w = p^i b + a`, and the automorphism fixes `b` and `a`: this is
  `extension`. (The paper proves it from the case of `W` by the five lemma; any proof will do.)
* "Normal forms give a computable presentation": every element of `G_ω` is uniquely
  `k b + ε a + Σ_i c_i y_i` with `0 ≤ ε < p` and `0 ≤ c_i < p^{2i}`. `exists_copy_coords` gives
  a computable copy `e₀ : ℕ ≃ Gω p` with computable coordinates of each element on `b`, `a` and
  the `y i`, in the form the forth criterion `AbelianCC.isRelCompCatOver_of_forth` asks for;
  `isComputableGroup` is the claim that `G_ω` is a computable group. The coding of the
  `y`-part and its arithmetic are in the namespace `AbelianCC.NormalForm` of
  `AbelianCC/WComputable.lean` (there with `A = a`).

Indexing: `y i` is the paper's `y_{i+1}`.
-/

namespace AbelianCC.GroupGOmega

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
/-- Every element of `G_ω` is `z • b + e • a + Σ c l • y l`. -/
theorem exists_repr (x : Gω p) :
    ∃ (z e : ℤ) (c : ℕ →₀ ℤ), x = z • b p + e • a p + c.sum (fun l n => n • y p l) := by
  refine induction (P := fun x => ∃ (z e : ℤ) (c : ℕ →₀ ℤ),
    x = z • b p + e • a p + c.sum (fun l n => n • y p l)) p x ⟨0, 0, 0, by simp⟩
    (fun n => ⟨n, 0, 0, by simp⟩) (fun n => ⟨0, n, 0, by simp⟩)
    (fun i n => ⟨0, 0, Finsupp.single i n, by simp⟩) ?_
  rintro x x' ⟨z, e, c, rfl⟩ ⟨z', e', c', rfl⟩
  refine ⟨z + z', e + e', c + c', ?_⟩
  rw [Finsupp.sum_add_index' (h := fun l n => n • y p l) (fun a => zero_smul _ _)
    (fun a m n => add_smul _ _ _), add_smul, add_smul]
  abel

/-- Reducing the coefficient of `a` modulo `p`. -/
theorem zsmul_a_eq (n : ℤ) : n • a p = (n % p).toNat • a p := by
  have h0 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h1 : (((n % p).toNat : ℕ) : ℤ) = n % p := Int.toNat_of_nonneg h0
  rw [← natCast_zsmul, h1]
  conv_lhs => rw [← Int.emod_add_mul_ediv n p]
  rw [add_smul, mul_comm, mul_smul, natCast_zsmul, relation_a, smul_zero, add_zero]

omit [Fact p.Prime] in
theorem nsmul_mod_a (n : ℕ) : (n % p) • a p = n • a p := by
  conv_rhs =>
    rw [← Nat.mod_add_div n p, add_smul, mul_smul, smul_comm, relation_a, smul_zero, add_zero]

/-- Existence of normal forms. -/
theorem exists_normal (x : Gω p) :
    ∃ (k : ℤ) (ε m : ℕ), ε < p ∧ x = k • b p + ε • a p + NormalForm.nfY p (y p) m := by
  obtain ⟨z, e, c, rfl⟩ := exists_repr p x
  obtain ⟨m, u, v, hm⟩ := NormalForm.exists_nfY (p := p) (b p) (a p) (y p) (relation_y p) c
  refine ⟨z + u, (e + v) % p |>.toNat, m, ?_, ?_⟩
  · have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have := Int.emod_lt_of_pos (e + v) hp
    have h0 := Int.emod_nonneg (e + v) hp.ne'
    omega
  · rw [hm, ← zsmul_a_eq, add_smul, add_smul]
    abel

/-- Uniqueness of normal forms. -/
theorem normal_unique {k k' : ℤ} {ε ε' m m' : ℕ} (hε : ε < p) (hε' : ε' < p)
    (h : k • b p + ε • a p + NormalForm.nfY p (y p) m =
      k' • b p + ε' • a p + NormalForm.nfY p (y p) m') :
    k = k' ∧ ε = ε' ∧ m = m' := by
  have hm : m = m' := by
    refine NormalForm.eq_of_digit_eq (p := p) fun l => ?_
    set κ : Gω p →+ ZMod (p ^ (2 * (l + 1))) := (GroupW.coeff p l).comp (π p) with hκ
    have hκb : κ (b p) = 0 := by simp [hκ]
    have hκa : κ (a p) = 0 := by simp [hκ]
    have hdig := NormalForm.map_nfY_digit (p := p) (y p) l κ (by simp [hκ])
      (fun i hi => by simp [hκ, GroupW.coeff_y_ne p hi])
    have h1 := congrArg κ h
    simp only [map_add, map_zsmul, map_nsmul, hκb, hκa, smul_zero, zero_add, hdig] at h1
    have hl1 := NormalForm.digit_lt (p := p) m l
    have hl2 := NormalForm.digit_lt (p := p) m' l
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
    rwa [Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at this
  subst hm
  have h2 : k • b p + ε • a p = k' • b p + ε' • a p := add_right_cancel h
  have hk : k = k' := by
    have h3 := congrArg (π p) h2
    simp only [map_add, map_zsmul, map_nsmul, π_b, π_a, smul_zero, add_zero] at h3
    have : (k - k') • GroupW.b p = 0 := by rw [sub_smul, h3, sub_self]
    have := GroupW.b_infinite_order p _ this
    omega
  subst hk
  refine ⟨rfl, ?_, rfl⟩
  have h4 : ε • a p = ε' • a p := add_left_cancel h2
  have := (nsmul_eq_nsmul_iff_modEq (x := a p)).1 h4
  rw [addOrderOf_a] at this
  exact Nat.ModEq.eq_of_lt_of_lt this hε hε'

/-- The single step of `extension`. -/
theorem extension_step (i : ℕ) (w : Gω p)
    (hw : p ^ (2 * (i + 1)) • w = p ^ (i + 1) • b p + a p) :
    ∃ τ : Gω p ≃+ Gω p, τ (b p) = b p ∧ τ (a p) = a p ∧ τ (y p i) = w ∧
      ∀ k, k ≠ i → τ (y p k) = y p k := by
  have hπw : p ^ (2 * (i + 1)) • π p w = p ^ (i + 1) • GroupW.b p := by
    have := congrArg (π p) hw
    simpa [map_nsmul] using this
  obtain ⟨hr1, -⟩ := GroupW.rigidity p i (π p w) hπw
  set κ : Gω p →+ ZMod (p ^ (2 * (i + 1))) := (GroupW.coeff p i).comp (π p) with hκ
  have hκ_apply : ∀ x, κ x = GroupW.coeff p i (π p x) := fun x => rfl
  set t : Gω p := w - y p i with ht
  have htN : (p ^ (2 * (i + 1))) • t = 0 := by rw [ht, nsmul_sub, hw, relation_y, sub_self]
  let θ : ZMod (p ^ (2 * (i + 1))) →+ Gω p :=
    ZMod.lift (p ^ (2 * (i + 1))) ⟨zmultiplesHom (Gω p) t, by
    rw [zmultiplesHom_apply, natCast_zsmul]; exact htN⟩
  have hθ1 : θ 1 = t := by
    have := ZMod.lift_coe (p ^ (2 * (i + 1))) ⟨zmultiplesHom (Gω p) t, by
      rw [zmultiplesHom_apply, natCast_zsmul]; exact htN⟩ 1
    simpa using this
  have hθval : ∀ a : ZMod (p ^ (2 * (i + 1))), θ a = a.val • t := by
    intro a
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← nsmul_one, map_nsmul, hθ1]
  set δ : Gω p →+ Gω p := θ.comp κ with hδ
  have hδ_apply : ∀ x, δ x = θ (κ x) := fun x => rfl
  set L : ZMod (p ^ (2 * (i + 1))) := κ t with hL
  have hθc : ∀ a : ZMod (p ^ (2 * (i + 1))), κ (θ a) = a * L := by
    intro a
    rw [hθval, map_nsmul, ← hL, nsmul_eq_mul, ZMod.natCast_zmod_val]
  have hδδ : ∀ x, δ (δ x) = L.val • δ x := by
    intro x
    rw [hδ_apply, hδ_apply x, hθc]
    have : κ x * L = L.val • κ x := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]; exact mul_comm _ _
    rw [this, map_nsmul]
  have hδN : ∀ x, (p ^ (2 * (i + 1))) • δ x = 0 := by
    intro x
    rw [hδ_apply, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  have hκb : κ (b p) = 0 := by simp [hκ_apply]
  have hκa : κ (a p) = 0 := by simp [hκ_apply]
  have hκyi : κ (y p i) = 1 := by simp [hκ_apply]
  have hκy : ∀ k, k ≠ i → κ (y p k) = 0 := by
    intro k hk; simp [hκ_apply, GroupW.coeff_y_ne p hk]
  have hcw : κ w = L + 1 := by
    rw [hL, ht, map_sub, hκyi]; ring
  have hunit : IsUnit (κ w) :=
    GroupW.isUnit_of_castHom_eq_one p _ (by omega) _ hr1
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
  have hδb : δ (b p) = 0 := by rw [hδ_apply, hκb, map_zero]
  have hδa : δ (a p) = 0 := by rw [hδ_apply, hκa, map_zero]
  have hδy : ∀ k, k ≠ i → δ (y p k) = 0 := by
    intro k hk; rw [hδ_apply, hκy k hk, map_zero]
  have hδyi : δ (y p i) = t := by rw [hδ_apply, hκyi, hθ1]
  refine ⟨{ toFun := fun x => x + δ x, invFun := fun x => x + (-v).val • δ x,
            left_inv := ?_, right_inv := ?_, map_add' := ?_ }, ?_, ?_, ?_, ?_⟩
  · intro x
    have := hkey x
    simp only [map_add, hδδ]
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
  · simp [hδa]
  · simp [hδyi, ht]
  · intro k hk
    simp [hδy k hk]

/-- Extension property of `G_ω`: for `w 0, …, w (j-1)` with
`p^{2(i+1)} • w i = p^{i+1} • b + a`, there is an automorphism of `G_ω` fixing `b` and `a`,
sending `y i ↦ w i` for `i < j`, and fixing `y l` for `l ≥ j`. -/
theorem extension (j : ℕ) (w : ℕ → Gω p)
    (hw : ∀ i < j, p ^ (2 * (i + 1)) • w i = p ^ (i + 1) • b p + a p) :
    ∃ σ : Gω p ≃+ Gω p, σ (b p) = b p ∧ σ (a p) = a p ∧ (∀ i < j, σ (y p i) = w i) ∧
      ∀ l, j ≤ l → σ (y p l) = y p l := by
  induction j with
  | zero => exact ⟨AddEquiv.refl _, rfl, rfl, fun i hi => absurd hi (by omega), fun l _ => rfl⟩
  | succ j ih =>
    obtain ⟨σ', hb, ha, hy, hl⟩ := ih (fun i hi => hw i (by omega))
    have hv : p ^ (2 * (j + 1)) • σ'.symm (w j) = p ^ (j + 1) • b p + a p := by
      apply σ'.injective
      rw [map_add, map_nsmul, map_nsmul, hb, ha, AddEquiv.apply_symm_apply, hw j (by omega)]
    obtain ⟨τ, τb, τa, τy, τk⟩ := extension_step p j _ hv
    refine ⟨τ.trans σ', ?_, ?_, ?_, ?_⟩
    · rw [AddEquiv.trans_apply, τb, hb]
    · rw [AddEquiv.trans_apply, τa, ha]
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · rw [AddEquiv.trans_apply, τk _ (by omega), hy i h]
      · subst h
        rw [AddEquiv.trans_apply, τy, AddEquiv.apply_symm_apply]
    · intro l hjl
      rw [AddEquiv.trans_apply, τk _ (by omega), hl l (by omega)]

theorem linN_append {H : Type*} [AddCommGroup H] (cs ds : List ℕ) (gs hs : List H)
    (h : cs.length = gs.length) : linN (cs ++ ds) (gs ++ hs) = linN cs gs + linN ds hs := by
  simp [linN, List.zipWith_append h]

/-- Converting a `List.range` combination into a `Finset.range` sum. -/
theorem linN_range_map {H : Type*} [AddCommGroup H] (c : ℕ → ℕ) (Y : ℕ → H) (m : ℕ) :
    linN ((List.range m).map c) ((List.range m).map Y) = ∑ i ∈ Finset.range m, c i • Y i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_append, Finset.sum_range_succ, ← ih,
      linN_append _ _ _ _ (by simp)]
    simp

/-- The element of `G_ω` coded by `n`: `k • b + ε • a + nfY m`, where `k` is the integer coded
by the first component of `n` and `s = ε + p * m` is its second component. -/
noncomputable def e0f (n : ℕ) : Gω p :=
  (Equiv.intEquivNat.symm n.unpair.1) • b p + (n.unpair.2 % p) • a p +
    NormalForm.nfY p (y p) (n.unpair.2 / p)

theorem e0f_bijective : Function.Bijective (e0f p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  constructor
  · intro n n' h
    obtain ⟨h1, h2, h3⟩ := normal_unique p (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) h
    have hz : n.unpair.1 = n'.unpair.1 := Equiv.intEquivNat.symm.injective h1
    have hs : n.unpair.2 = n'.unpair.2 := by
      rw [← Nat.mod_add_div n.unpair.2 p, ← Nat.mod_add_div n'.unpair.2 p, h2, h3]
    rw [← Nat.pair_unpair n, ← Nat.pair_unpair n', hz, hs]
  · intro x
    obtain ⟨k, ε, m, hε, rfl⟩ := exists_normal p x
    refine ⟨Nat.pair (Equiv.intEquivNat k) (ε + p * m), ?_⟩
    have h1 : (ε + p * m) % p = ε := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hε]
    have h2 : (ε + p * m) / p = m := by
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hε, zero_add]
    simp [e0f, h1, h2]

/-- The code of the sum of the elements coded by `n₁` and `n₂`. -/
def addCode (n₁ n₂ : ℕ) : ℕ :=
  Nat.pair (NormalForm.addZ n₁.unpair.1 n₂.unpair.1
      (NormalForm.carryB p (n₁.unpair.2 / p) (n₂.unpair.2 / p)))
    ((n₁.unpair.2 % p + n₂.unpair.2 % p +
        NormalForm.carryA p (n₁.unpair.2 / p) (n₂.unpair.2 / p)) % p +
      p * NormalForm.addDigits p (n₁.unpair.2 / p) (n₂.unpair.2 / p))

theorem e0f_add (n₁ n₂ : ℕ) : e0f p n₁ + e0f p n₂ = e0f p (addCode p n₁ n₂) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hY := NormalForm.nfY_add (p := p) (b p) (a p) (y p) (relation_y p)
    (n₁.unpair.2 / p) (n₂.unpair.2 / p)
  set C := NormalForm.carryA p (n₁.unpair.2 / p) (n₂.unpair.2 / p) with hC
  set D := NormalForm.addDigits p (n₁.unpair.2 / p) (n₂.unpair.2 / p) with hD
  set r := (n₁.unpair.2 % p + n₂.unpair.2 % p + C) % p with hr
  have hrp : r < p := Nat.mod_lt _ hp
  have h1 : (r + p * D) % p = r := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrp]
  have h2 : (r + p * D) / p = D := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hrp, zero_add]
  have h3 : r • a p = (n₁.unpair.2 % p + n₂.unpair.2 % p + C) • a p := nsmul_mod_a p _
  unfold e0f
  simp only [addCode, Nat.unpair_pair, NormalForm.addZ, Equiv.symm_apply_apply]
  rw [h1, h2, h3, add_smul, add_smul, natCast_zsmul, add_smul, add_smul]
  have e : NormalForm.nfY p (y p) (n₂.unpair.2 / p) =
      NormalForm.nfY p (y p) D +
        NormalForm.carryB p (n₁.unpair.2 / p) (n₂.unpair.2 / p) • b p + C • a p -
          NormalForm.nfY p (y p) (n₁.unpair.2 / p) := by
    rw [← hY]; abel
  rw [e]
  abel

theorem primrec_addCode : Primrec₂ (addCode p) := by
  have hu1 : Primrec fun t : ℕ × ℕ => t.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have hu2 : Primrec fun t : ℕ × ℕ => t.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hs1 : Primrec fun t : ℕ × ℕ => t.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have hs2 : Primrec fun t : ℕ × ℕ => t.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hm1 : Primrec fun t : ℕ × ℕ => t.1.unpair.2 / p :=
    Primrec.nat_div.comp hs1 (Primrec.const p)
  have hm2 : Primrec fun t : ℕ × ℕ => t.2.unpair.2 / p :=
    Primrec.nat_div.comp hs2 (Primrec.const p)
  have he1 : Primrec fun t : ℕ × ℕ => t.1.unpair.2 % p :=
    Primrec.nat_mod.comp hs1 (Primrec.const p)
  have he2 : Primrec fun t : ℕ × ℕ => t.2.unpair.2 % p :=
    Primrec.nat_mod.comp hs2 (Primrec.const p)
  have hcB : Primrec fun t : ℕ × ℕ =>
      NormalForm.carryB p (t.1.unpair.2 / p) (t.2.unpair.2 / p) :=
    (NormalForm.primrec_carryB (p := p)).comp hm1 hm2
  have hcA : Primrec fun t : ℕ × ℕ =>
      NormalForm.carryA p (t.1.unpair.2 / p) (t.2.unpair.2 / p) :=
    (NormalForm.primrec_carryA (p := p)).comp hm1 hm2
  have hD : Primrec fun t : ℕ × ℕ =>
      NormalForm.addDigits p (t.1.unpair.2 / p) (t.2.unpair.2 / p) :=
    (NormalForm.primrec_addDigits (p := p)).comp hm1 hm2
  have hz := NormalForm.primrec_addZ.comp (hu1.pair (hu2.pair hcB))
  have hr : Primrec fun t : ℕ × ℕ =>
      (t.1.unpair.2 % p + t.2.unpair.2 % p +
        NormalForm.carryA p (t.1.unpair.2 / p) (t.2.unpair.2 / p)) % p :=
    Primrec.nat_mod.comp (Primrec.nat_add.comp (Primrec.nat_add.comp he1 he2) hcA)
      (Primrec.const p)
  have hs : Primrec fun t : ℕ × ℕ =>
      (t.1.unpair.2 % p + t.2.unpair.2 % p +
        NormalForm.carryA p (t.1.unpair.2 / p) (t.2.unpair.2 / p)) % p +
        p * NormalForm.addDigits p (t.1.unpair.2 / p) (t.2.unpair.2 / p) :=
    Primrec.nat_add.comp hr (Primrec.nat_mul.comp (Primrec.const p) hD)
  exact Primrec₂.natPair.comp hz hs

/-- A computable copy of `G_ω` with computable coordinates. -/
theorem exists_copy_coords :
    ∃ (e₀ : ℕ ≃ Gω p) (pcp pcn gc : ℕ → List ℕ), IsComputableCopy e₀ ∧
      Computable pcp ∧ Computable pcn ∧ Computable gc ∧
      ∀ n, e₀ n = linN (pcp n) [b p, a p] - linN (pcn n) [b p, a p] +
        linN (gc n) ((List.range (gc n).length).map (y p)) := by
  have hz : Primrec fun n : ℕ => n.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hs : Primrec fun n : ℕ => n.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hm : Primrec fun n : ℕ => n.unpair.2 / p := Primrec.nat_div.comp hs (Primrec.const p)
  have he : Primrec fun n : ℕ => n.unpair.2 % p := Primrec.nat_mod.comp hs (Primrec.const p)
  have hpos := NormalForm.primrec_intPos.comp hz
  have hneg := NormalForm.primrec_intNeg.comp hz
  refine ⟨Equiv.ofBijective (e0f p) (e0f_bijective p),
    fun n => [(Equiv.intEquivNat.symm n.unpair.1).toNat, n.unpair.2 % p],
    fun n => [(-Equiv.intEquivNat.symm n.unpair.1).toNat, 0],
    fun n => (List.range (n.unpair.2 / p)).map (NormalForm.digit p (n.unpair.2 / p)),
    ?_, ?_, ?_, ?_, ?_⟩
  · have : addTable (Equiv.ofBijective (e0f p) (e0f_bijective p)) = addCode p := by
      funext n₁ n₂
      rw [addTable, Equiv.symm_apply_eq]
      exact e0f_add p n₁ n₂
    unfold IsComputableCopy
    rw [this]
    exact (primrec_addCode p).to_comp
  · exact (Primrec.list_cons.comp hpos (Primrec.list_cons.comp he
      (Primrec.const []))).to_comp
  · exact (Primrec.list_cons.comp hneg (Primrec.list_cons.comp (Primrec.const 0)
      (Primrec.const []))).to_comp
  · have hg : Primrec₂ fun (n i : ℕ) => NormalForm.digit p (n.unpair.2 / p) i :=
      (NormalForm.primrec_digit (p := p)).comp (hm.comp Primrec.fst) Primrec.snd
    exact (Primrec.list_map (Primrec.list_range.comp hm) hg).to_comp
  · intro n
    simp only [Equiv.ofBijective_apply, e0f, linN_cons_cons, linN_nil_left, List.length_map,
      List.length_range, linN_range_map]
    set k := Equiv.intEquivNat.symm n.unpair.1 with hk
    have : k • b p = k.toNat • b p - (-k).toNat • b p := by
      rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg]
    rw [this]
    simp only [zero_smul, add_zero, NormalForm.nfY]
    abel

/-- `G_ω` is a computable group (Theorem `thm:Gomega`). -/
theorem isComputableGroup : IsComputableGroup (Gω p) := by
  obtain ⟨e₀, -, -, -, he₀, -⟩ := exists_copy_coords p
  exact ⟨e₀, he₀⟩

end AbelianCC.GroupGOmega
