import AbelianCC.ThmSplit
import AbelianCC.WQuotient
import AbelianCC.WComputable

/-!
# `cor:Wcons`: a primary component of a computably categorical group need not be computably
categorical

Source: the paper, §7, Corollary `cor:Wcons` (after Theorem `thm:W`):

*(a) A primary component of a computably categorical group of finite rank need not be computably
categorical, and its reduced part need not be bounded: `T_p(W) = T(W) ≅ ⊕_i ℤ/p^{2i-1}` is not c.c.,
while `W` is.
(b) Computable categoricity of `G` is not determined by the pair `(T(G), G/T(G))`: the group
`T(W) ⊕ ℤ[1/p]` has the same torsion subgroup and the same torsion-free quotient as `W`, and it is
not c.c. (Theorem `thm:split`).*

Formalised as `corWcons`, for the group `W = GroupW.W p` of `thm:W` (`W.lean`) and
`ℤ[1/p] = GroupW.zInvP p` (`WQuotient.lean`). The group `T(W) ⊕ ℤ[1/p]` is the product
`↥(torsion (W p)) × ↥(zInvP p)`; the paper's `⊕_{i≥1} ℤ/p^{2i-1}` is written `⊕_{i≥0} ℤ/p^{2i+1}`
(`GroupW.torsion_iso`). The only hypothesis is the quoted result `GoncharovSmithStatement`
(`Statements.lean`): `T(W)` is not computably categorical because it is reduced and unbounded, and
(b) follows from `thmSplit` (`ThmSplit.lean`), since the primary components of `T(W) ⊕ ℤ[1/p]` are
direct summands and its `p`-component, a copy of `T(W)`, is reduced and unbounded.
-/

namespace AbelianCC

open Foundations CETheory KPComplete

variable (p : ℕ) [Fact p.Prime]

namespace WConsAux

variable (p : ℕ) [Fact p.Prime]

/-- `T(W)`. -/
abbrev TW : Type := ↥(torsion (GroupW.W p))

/-- `ℤ[1/p]`. -/
abbrev ZP : Type := ↥(GroupW.zInvP p)

/-- `T(W) ⊕ ℤ[1/p]`. -/
abbrev PP : Type := TW p × ZP p

theorem tw_pgroup (x : TW p) : ∃ k : ℕ, p ^ k • x = 0 := by
  have hx : (x : GroupW.W p) ∈ primary (GroupW.W p) p := by
    rw [GroupW.primary_eq_torsion]; exact x.2
  obtain ⟨k, hk⟩ := mem_primary.1 hx
  exact ⟨k, Subtype.ext (by simpa using hk)⟩

theorem tw_unbounded (n : ℕ) : ∃ x : TW p, p ^ n • x ≠ 0 := by
  obtain ⟨t, ht, h⟩ := GroupW.torsion_unbounded p (p ^ n) (pow_pos (Fact.out : p.Prime).pos n)
  exact ⟨⟨t, ht⟩, fun h' => h (by simpa using congrArg Subtype.val h')⟩

theorem tw_infinite : Infinite (TW p) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite (TW p)
  obtain ⟨t, ht, h⟩ := GroupW.torsion_unbounded p (Fintype.card (TW p)) Fintype.card_pos
  have h0 : Fintype.card (TW p) • (⟨t, ht⟩ : TW p) = 0 := card_nsmul_eq_zero
  exact h (congrArg Subtype.val h0)

theorem exists_copy_W : ∃ e : ℕ ≃ GroupW.W p, AbelianCC.IsComputableCopy e ∧
    ∃ (r : ℕ) (b : Fin r → GroupW.W p), IsRationalBasis b := by
  obtain ⟨e, he⟩ := GroupW.isComputableGroup p
  refine ⟨e, he, exists_rationalBasis (G := GroupW.W p) ?_⟩
  rw [GroupW.rank_W p]
  exact Cardinal.one_lt_aleph0

theorem exists_copy_tw : ∃ a : ℕ ≃ TW p, AbelianCC.IsComputableCopy a := by
  obtain ⟨e, he, r, b, hb⟩ := exists_copy_W p
  obtain ⟨a, ha, -⟩ := exists_computable_subgroup he (computablePred_mem_torsion he hb)
      (tw_infinite p)
  exact ⟨a, ha⟩

theorem exists_copy_zp : ∃ c : ℕ ≃ ZP p, AbelianCC.IsComputableCopy c := by
  obtain ⟨e, he, r, b, hb⟩ := exists_copy_W p
  obtain ⟨φ⟩ := GroupW.quotient_torsion_iso p
  have hinf : Infinite (GroupW.W p ⧸ torsion (GroupW.W p)) := by
    have : Infinite (ZP p) := Infinite.of_injective (Int.cast : ℤ → ZP p) Int.cast_injective
    exact φ.toEquiv.infinite_iff.2 this
  obtain ⟨eQ, heQ, -⟩ := exists_computable_quotient he (computablePred_mem_torsion he hb) hinf
  exact ⟨eQ.trans φ.toEquiv, isComputableCopy_trans heQ φ⟩

omit [Fact p.Prime] in
theorem zp_nsmul_eq_zero {m : ℕ} (hm : m ≠ 0) {z : ZP p} (h : m • z = 0) : z = 0 :=
  (smul_eq_zero.1 h).resolve_left hm

omit [Fact p.Prime] in
/-- The embedding `t ↦ (t, 0)`. -/
theorem range_inl_eq_torsion : (AddMonoidHom.inl (TW p) (ZP p)).range = torsion (PP p) := by
  ext ⟨t, z⟩
  constructor
  · rintro ⟨t', ht'⟩
    have h1 : t' = t := by simpa using congrArg Prod.fst ht'
    have h2 : (0 : ZP p) = z := by simpa using congrArg Prod.snd ht'
    subst h1; subst h2
    obtain ⟨m, hm, hmt⟩ := mem_torsion.1 t'.2
    refine mem_torsion.2 ⟨m, hm, ?_⟩
    refine Prod.ext ?_ (by simp)
    exact Subtype.ext (by simpa using hmt)
  · intro h
    obtain ⟨m, hm, hmz⟩ := mem_torsion.1 h
    have hz : z = 0 := zp_nsmul_eq_zero p hm.ne' (by simpa using congrArg Prod.snd hmz)
    exact ⟨t, by simp [hz]⟩

omit [Fact p.Prime] in
theorem torsion_pp_iso : Nonempty (↥(torsion (PP p)) ≃+ TW p) :=
  ⟨(AddEquiv.addSubgroupCongr (range_inl_eq_torsion p).symm).trans
    (AddMonoidHom.ofInjective (f := AddMonoidHom.inl (TW p) (ZP p))
        (fun x y h => by simpa using congrArg Prod.fst h)).symm⟩

theorem quotient_pp_iso :
    Nonempty (PP p ⧸ torsion (PP p) ≃+ GroupW.W p ⧸ torsion (GroupW.W p)) := by
  obtain ⟨φ⟩ := GroupW.quotient_torsion_iso p
  have hker : (AddMonoidHom.snd (TW p) (ZP p)).ker = torsion (PP p) := by
    rw [← range_inl_eq_torsion]
    ext ⟨t, z⟩
    simp [AddSubgroup.mem_prod, eq_comm]
  have hsurj : Function.Surjective (AddMonoidHom.snd (TW p) (ZP p)) := fun z => ⟨(0, z), rfl⟩
  exact ⟨((QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj)).trans φ.symm⟩

theorem isComputableStr_pp : IsComputableStr (groupStr (PP p)) := by
  obtain ⟨a, ha⟩ := exists_copy_tw p
  obtain ⟨c, hc⟩ := exists_copy_zp p
  exact ⟨_, (isComputableCopy_groupStr_iff _).2 (isComputableCopy_prod ha hc)⟩

theorem rank_pp : rank (PP p) = 1 := by
  refine rank_eq_one (b := ((0 : TW p), (1 : ZP p))) ?_ ?_
  · intro n hn
    have h2 := congrArg Prod.snd hn
    simpa using h2
  · rintro ⟨t, z⟩
    obtain ⟨m, hm, hmt⟩ := mem_torsion.1 t.2
    obtain ⟨k, j, hz⟩ := GroupW.mem_zInvP_aux p z.2
    refine ⟨m * p ^ j, mul_ne_zero hm.ne' (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), ?_⟩
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨m * k, Prod.ext ?_ ?_⟩
    · have : m • t = 0 := Subtype.ext hmt
      have h3 : (m * p ^ j) • t = 0 := by
        rw [mul_nsmul, this, smul_zero]
      simp [h3]
    · have hp0 : (p : ℚ) ≠ 0 := GroupW.p_ne_zero_rat p
      apply Subtype.ext
      simp [hz]
      field_simp

omit [Fact p.Prime] in
theorem mem_primary_pp {q : ℕ} (hq : q.Prime) (t : TW p) (z : ZP p) :
    (t, z) ∈ primary (PP p) q ↔ z = 0 ∧ ∃ k : ℕ, q ^ k • t = 0 := by
  rw [mem_primary]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨zp_nsmul_eq_zero p (pow_ne_zero _ hq.ne_zero) (by simpa using congrArg Prod.snd hk),
      k, by simpa using congrArg Prod.fst hk⟩
  · rintro ⟨rfl, k, hk⟩
    exact ⟨k, Prod.ext (by simpa using hk) (by simp)⟩

theorem primary_pp_self : primary (PP p) p = (⊤ : AddSubgroup (TW p)).prod ⊥ := by
  ext ⟨t, z⟩
  rw [mem_primary_pp p (Fact.out : p.Prime)]
  simp only [AddSubgroup.mem_prod, AddSubgroup.mem_top, AddSubgroup.mem_bot, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, tw_pgroup p t⟩⟩

theorem primary_pp_ne {q : ℕ} (hq : q.Prime) (hne : q ≠ p) : primary (PP p) q = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨t, z⟩ h
  obtain ⟨rfl, k, hk⟩ := (mem_primary_pp p hq t z).1 h
  obtain ⟨j, hj⟩ := tw_pgroup p t
  have hcop : Nat.Coprime (p ^ j) (q ^ k) :=
    Nat.Coprime.pow j k ((Nat.coprime_primes (Fact.out : p.Prime) hq).2 (Ne.symm hne))
  have h1 : addOrderOf t ∣ p ^ j := addOrderOf_dvd_of_nsmul_eq_zero hj
  have h2 : addOrderOf t ∣ q ^ k := addOrderOf_dvd_of_nsmul_eq_zero hk
  have h3 : addOrderOf t = 1 := Nat.dvd_one.1 (hcop ▸ Nat.dvd_gcd h1 h2)
  rw [AddMonoid.addOrderOf_eq_one_iff] at h3
  simp [h3]

theorem hsplit_pp : ∀ q : ℕ, q.Prime → ∃ C : AddSubgroup (PP p), IsCompl (primary (PP p) q) C := by
  intro q hq
  by_cases hqp : q = p
  · subst hqp
    refine ⟨(⊥ : AddSubgroup (TW q)).prod ⊤, ?_⟩
    rw [primary_pp_self]
    refine IsCompl.of_eq ?_ ?_
    · ext ⟨t, z⟩
      simp [AddSubgroup.mem_inf, AddSubgroup.mem_prod, and_comm]
    · ext ⟨t, z⟩
      simp only [AddSubgroup.mem_top, iff_true]
      exact AddSubgroup.mem_sup.2 ⟨(t, 0), by simp [AddSubgroup.mem_prod], (0, z), by
          simp [AddSubgroup.mem_prod],
        by simp⟩
  · exact ⟨⊤, by rw [primary_pp_ne p hq hqp]; exact isCompl_bot_top⟩

theorem dp_pp : Dp (PP p) p = ⊥ := by
  have hD : IsDivisible (Dp (PP p) p) := isDivisible_divisiblePartIn _
  have hle : Dp (PP p) p ≤ primary (PP p) p := Dp_le_primary _
  let K : AddSubgroup (TW p) := (Dp (PP p) p).map (AddMonoidHom.fst _ _)
  have hK : IsDivisible K := by
    rintro _ ⟨d, hd, rfl⟩ m hm
    obtain ⟨y, hy, hyd⟩ := hD d hd m hm
    exact ⟨_, ⟨y, hy, rfl⟩, by simp [← hyd]⟩
  have hKbot : K = ⊥ := isReduced_iff.1 (GroupW.torsion_isReduced p) K hK
  rw [eq_bot_iff]
  rintro ⟨t, z⟩ hd
  have hz : z = 0 := ((mem_primary_pp p (Fact.out : p.Prime) t z).1 (hle hd)).1
  have ht : t ∈ K := ⟨(t, z), hd, rfl⟩
  rw [hKbot, AddSubgroup.mem_bot] at ht
  simp [ht, hz]

theorem not_isCompCat_pp (hGS : GoncharovSmithStatement) : ¬ IsCompCat (groupStr (PP p)) := by
  intro hcc
  have hrank : rank (PP p) < Cardinal.aleph0 := by
    rw [rank_pp p]; exact Cardinal.one_lt_aleph0
  obtain ⟨-, h2, -⟩ := thmSplit hGS hcc hrank (hsplit_pp p)
  obtain ⟨n, hn⟩ := h2 p (Fact.out : p.Prime)
  obtain ⟨x, hx⟩ := tw_unbounded p n
  have hmem : ((x, 0) : PP p) ∈ primary (PP p) p :=
    (mem_primary_pp p (Fact.out : p.Prime) x 0).2 ⟨rfl, tw_pgroup p x⟩
  have := hn _ hmem
  rw [dp_pp, AddSubgroup.mem_bot] at this
  exact hx (by simpa using congrArg Prod.fst this)

theorem not_isCompCat_tw (hGS : GoncharovSmithStatement) : ¬ IsCompCat (groupStr (TW p)) := by
  intro hcc
  obtain ⟨n, hn⟩ := hGS (TW p) p (Fact.out : p.Prime) (tw_pgroup p) hcc
  obtain ⟨x, hx⟩ := tw_unbounded p n
  have := hn x
  rw [show divisiblePart (TW p) = ⊥ from GroupW.torsion_isReduced p, AddSubgroup.mem_bot] at this
  exact hx this

end WConsAux

/-- **`cor:Wcons`**. (a) `W` is computably categorical and has rank `1`; its `p`-component is its
torsion subgroup `T(W) ≅ ⊕_{i≥0} ℤ/p^{2i+1}`, which is reduced, unbounded (`p^n T(W) ≠ 0` for every
`n`), computable, and not computably categorical. (b) The group `T(W) × ℤ[1/p]` is computable, its
torsion subgroup is isomorphic to `T(W)`, its quotient by the torsion subgroup is isomorphic to
`W/T(W)`, and it is not computably categorical. The Goncharov–Smith classification enters as the
hypothesis `GoncharovSmithStatement`. -/
theorem corWcons (hGS : GoncharovSmithStatement) :
    (IsCompCat (groupStr (GroupW.W p)) ∧ rank (GroupW.W p) = 1 ∧
        primary (GroupW.W p) p = torsion (GroupW.W p) ∧
        Nonempty (↥(torsion (GroupW.W p)) ≃+ DirectSum ℕ (fun i : ℕ => ZMod (p ^ (2 * i + 1)))) ∧
        IsReduced ↥(torsion (GroupW.W p)) ∧
        (∀ n : ℕ, ∃ x : ↥(torsion (GroupW.W p)), p ^ n • x ≠ 0) ∧
        IsComputableStr (groupStr ↥(torsion (GroupW.W p))) ∧
        ¬ IsCompCat (groupStr ↥(torsion (GroupW.W p)))) ∧
      (IsComputableStr (groupStr (↥(torsion (GroupW.W p)) × ↥(GroupW.zInvP p))) ∧
        Nonempty (↥(torsion (↥(torsion (GroupW.W p)) × ↥(GroupW.zInvP p))) ≃+
        ↥(torsion (GroupW.W p))) ∧ Nonempty ((↥(torsion (GroupW.W p)) × ↥(GroupW.zInvP p)) ⧸
            torsion (↥(torsion (GroupW.W p)) × ↥(GroupW.zInvP p)) ≃+
          GroupW.W p ⧸ torsion (GroupW.W p)) ∧
        ¬ IsCompCat (groupStr (↥(torsion (GroupW.W p)) × ↥(GroupW.zInvP p)))) := by
  refine ⟨⟨?_, GroupW.rank_W p, GroupW.primary_eq_torsion p, GroupW.torsion_iso p,
      GroupW.torsion_isReduced p,
    WConsAux.tw_unbounded p, ?_, WConsAux.not_isCompCat_tw p hGS⟩,
    ⟨WConsAux.isComputableStr_pp p, WConsAux.torsion_pp_iso p, WConsAux.quotient_pp_iso p,
      WConsAux.not_isCompCat_pp p hGS⟩⟩
  · exact (isCompCat_withConsts_nil_iff _).1 (GroupW.isCompCatOver p).2
  · obtain ⟨a, ha⟩ := WConsAux.exists_copy_tw p
    exact ⟨a, (isComputableCopy_groupStr_iff a).2 ha⟩

end AbelianCC
