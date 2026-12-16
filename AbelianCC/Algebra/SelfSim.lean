import AbelianCC.Algebra.SelfSimModule
import AbelianCC.Algebra.ScalarExt
import AbelianCC.Algebra.Pairs
import AbelianCC.Algebra.DiagAlgebra

/-!
# Self-similar finite quotients of groups (`prop:selfsim`, `lem:greatest`)

Source: the paper, §3.2.4 "Self-similar finite quotients": Proposition `prop:selfsim` and Lemma
`lem:greatest`. The `ℤ_p`-module core of `prop:selfsim` is `exists_selfSim_module`
(`Algebra/SelfSimModule.lean`); this file does the descent from `M_p(G)` to the group `G` and
proves `lem:greatest`.

*`prop:selfsim`. Let `G` be a countable abelian group of finite rank, `p` a prime, `α ≥ ω` a limit
ordinal and `n < ω`. If `u_{α+n}(T_p)` is infinite, then there is `a ∈ T_p` of order `p^{n+1}` and
of height exactly `α` such that `G/⟨a⟩ ≅ G`. Moreover, for any given finite tuple `c̄` of `G` the
element `a` can be chosen so that there is an isomorphism `G/⟨a⟩ → G` sending `c̄ + ⟨a⟩` to `c̄`.*

*`lem:greatest`. Let `G` be an abelian group and `p` a prime such that `u_γ(T_p)` is finite for
every ordinal `γ ≥ ω`. Then for `a ∈ p^ω T_p`: `G/⟨a⟩ ≅ G ⟺ a ∈ D_p`.*

## Formalisation

* Finite rank is given by a rational basis `b : Fin r → G` (`IsRationalBasis`, `Defs.lean`); `T_p`
  is `primary G p`, `u_ξ(T_p)` is `ulmInv (primary G p) p ξ` (`Algebra/UlmInvariants.lean`), `D_p`
  is `Dp G p` (`Defs.lean`).
* As in `Algebra/DiagAlgebra.lean`, `U = p^α T_p(G)` is
  `pAlphaTorsion G p α = p^α G ∩ T_p(G)`, and "height exactly `α`" is `a ∈ U ∖ pU`: this is the form
  in which `thm:selfquot` takes its hypothesis.
  `pAlphaTorsion G p ω` is `p^ω T_p`.
* `⟨a⟩` is `AddSubgroup.zmultiples a`; the tuple `c̄` is `c : Fin m → G`.
* `lem:greatest` is split into its two directions; `⇐` holds for every `a ∈ D_p`, without the
  finiteness hypothesis.
  `Dp_le_pAlphaTorsion` records `D_p ⊆ p^α T_p` (used together with `lem:greatest` in `prop:Dp`).

## Proof hints

`exists_selfSim` (the paper's proof, paragraph "Conclusion"). Let `M = ScalarExt p G`,
`ι = scalarIota p G`, and `S` the `ℤ_p`-span of `ι` of the entries of `c` and of `b`: `S.FG`, and
`M/S` is torsion by `isTorsion_quotient`. `M` is countably generated
(`exists_countable_span_eq_top`). By `exists_primaryEquiv` (`T_p(G) ≅ T(M)` via `ι`) the Ulm
invariants of `torsion M` are those of `primary G p`; this needs the invariance of `pUlm` and
`ulmInv` under additive isomorphisms (prove it, for instance from `map_pUlm_le` in both directions).
Apply `exists_selfSim_module` to get `a' ∈ M` and `Φ : M/⟨a'⟩ ≃ M` fixing `S`. Write `a' = ι a` with
`a ∈ primary G p` (`torsion_scalarExt`), and transfer the height conditions with `pUlm_inf_torsion`,
`pUlm_inf_primary` (or `pAlphaTorsion_eq_map`) and the isomorphism, and the order (`ι` is injective
on `primary G p`). Let `A = ⟨a⟩`. The `ℤ_p`-span of `ι(A)` is `ℤ_p·a'`, so `exists_quotientEquiv`
gives `M_p(G/A) ≅ M/⟨a'⟩`, and with `Φ` an isomorphism `Ψ : M_p(G/A) ≃ M_p(G)` with
`Ψ(ι(g + A)) = ι(g)` for `g ∈ S` (the entries of `b` and `c`). `b + A` is a rational basis of `G/A`
(`A` is finite and `⟨b⟩ ∩ T(G) = 0`). `exists_locEquiv` (`lem:scalar` (d)) turns `Ψ` into
`(G/A)_(p) ≃ G_(p)` sending `b_i + A` to `b_i`;
for primes `q ≠ p` the quotient map induces `G_(q) ≃ (G/A)_(q)` (`A` is a finite `p`-group, so it
dies in `G_(q)`):
take its inverse. `exists_unique_of_loc` (`lem:locglob`, `Algebra/Pairs.lean`) gives `φ : G/A ≃+ G`
with `φ(b_i + A) = b_i`, compatible with these local maps, and `eq_of_forall_loc` gives
`φ(c_j + A) = c_j` (at `p` through `locEmb_injective` and `Ψ`, at `q ≠ p` by construction).

`lem:greatest`, `⇐`: for `0 ≠ a ∈ D_p` choose `a₀ = a` and `p • a_{k+1} = a_k` inside `D_p`
(divisibility); then `C = ⋃ₖ ⟨a_k⟩` is a divisible subgroup (a copy of `ℤ(p^∞)`), so `G = C ⊕ G₁`
(`IsDivisible.exists_isCompl`); if `a` has order `p^k`, the map that is multiplication by `p^k` on
`C` and the identity on `G₁` is onto with kernel `C[p^k] = ⟨a⟩`. `⇒` (the paper's proof): write
`T_p = D_p ⊕ R` and `a = d + r`; if `r ≠ 0`, the reduced part of `T_p(G/⟨a⟩)` is `R/⟨r⟩` with
`⟨r⟩ ⊆ p^ω R`; with `γ` the largest height in `R` of a nonzero element of `⟨r⟩` (`ω ≤ γ`;
finitely many values; `R` is reduced), `u_γ(R/⟨r⟩) = u_γ(R) − 1` (`pUlm_quotient_of_finite`);
`u_γ(R) = u_γ(T_p)` is finite, so `R/⟨r⟩ ≇ R`, while `G/⟨a⟩ ≅ G` makes the reduced parts of the
`p`-components isomorphic.
-/

namespace AbelianCC

universe u

namespace SelfSimGroupAux

section Equiv

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]

theorem mem_pUlm_equiv (e : G ≃+ H) (p : ℕ) (ξ : Ordinal.{u}) (x : G) :
    e x ∈ pUlm H p ξ ↔ x ∈ pUlm G p ξ := by
  constructor
  · intro h
    have := map_pUlm_le e.symm.toAddMonoidHom p ξ ⟨e x, h, rfl⟩
    simp at this
    exact this
  · intro h
    exact map_pUlm_le e.toAddMonoidHom p ξ ⟨x, h, rfl⟩

theorem mem_socleAt_equiv (e : G ≃+ H) (p : ℕ) (ξ : Ordinal.{u}) (x : G) :
    e x ∈ socleAt H p ξ ↔ x ∈ socleAt G p ξ := by
  rw [mem_socleAt, mem_socleAt, mem_pUlm_equiv, ← map_nsmul, map_eq_zero_iff _ e.injective]

theorem ulmInv_equiv (e : G ≃+ H) (p : ℕ) [Fact p.Prime] (ξ : Ordinal.{u}) :
    ulmInv G p ξ = ulmInv H p ξ := by
  refine SelfSimAux.fpDim_congr_of_hom (G := G) (G' := H) (p := p) _ _ _ _
    (pMul_socleAt_le p ξ _) (pMul_socleAt_le p ξ _)
    { toFun := fun x => ⟨e x, (mem_socleAt_equiv e p ξ x).2 x.2⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp } ?_ ?_
  · intro y
    refine ⟨⟨e.symm y, ?_⟩, ?_⟩
    · have := (mem_socleAt_equiv e p ξ (e.symm y)).1 (by simp)
      exact this
    · simp
  · intro x
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact mem_socleAt_equiv e p (ξ + 1) x

end Equiv


section Greatest

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [AddCommGroup G]

theorem le_pUlm_of_isDivisible {D : AddSubgroup G} (hD : IsDivisible D) (α : Ordinal.{u}) :
    D ≤ pUlm G p α := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro x hx
    rw [mem_pUlm]
    intro β hβ
    obtain ⟨y, hy, hxy⟩ := hD x hx p hp.out.ne_zero
    exact mem_pMul.2 ⟨y, ih β hβ hy, hxy⟩

theorem addOrderOf_eq_of_nsmul_eq {a y : G} {m k : ℕ} (hm : 1 ≤ m) (ha : addOrderOf a = p ^ m)
    (hy : a = p ^ k • y) : addOrderOf y = p ^ (m + k) := by
  have h1 : p ^ (m + k) • y = 0 := by
    rw [pow_add, mul_smul, ← hy, ← ha]
    exact addOrderOf_nsmul_eq_zero a
  obtain ⟨j, hj, hjo⟩ := (Nat.dvd_prime_pow hp.out).1 (addOrderOf_dvd_of_nsmul_eq_zero h1)
  rw [hjo]
  by_contra hne
  have hj' : j ≤ m + k - 1 := by
    have : j ≠ m + k := fun h => hne (by rw [h])
    omega
  have h2 : p ^ (m + k - 1) • y = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hjo]
    exact pow_dvd_pow p hj'
  have h3 : p ^ (m - 1) • a = 0 := by
    rw [hy, smul_smul, ← pow_add]
    have : m - 1 + k = m + k - 1 := by omega
    rw [this]; exact h2
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, ha] at h3
  have := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).1 h3
  omega


theorem exists_chain {a : G} (ha : a ∈ Dp G p) :
    ∃ r : ℕ → G, r 0 = a ∧ (∀ k, p • r (k + 1) = r k) ∧ ∀ k, r k ∈ Dp G p := by
  have h : ∀ x : Dp G p, ∃ y : Dp G p, p • y = x := by
    intro x
    have hdiv : IsDivisible (Dp G p) := isDivisible_divisiblePartIn _
    obtain ⟨y, hy, hyx⟩ := hdiv x x.2 p hp.out.ne_zero
    exact ⟨⟨y, hy⟩, Subtype.ext (by simpa using hyx)⟩
  choose f hf using h
  refine ⟨fun k => ((f^[k] ⟨a, ha⟩ : Dp G p) : G), rfl, fun k => ?_, fun k => (f^[k] ⟨a, ha⟩).2⟩
  simp only [Function.iterate_succ_apply']
  exact congrArg Subtype.val (hf _)

omit hp in
theorem chain_pow {r : ℕ → G} (hr : ∀ k, p • r (k + 1) = r k) (k d : ℕ) : p ^ d • r (k + d) =
    r k := by
  induction d with
  | zero => simp
  | succ d ih =>
    have : r (k + (d + 1)) = r (k + d + 1) := rfl
    rw [← ih, pow_succ, mul_smul, this, hr (k + d)]

/-- The union `C` of the cyclic groups `⟨r k⟩`. -/
def chainSub (r : ℕ → G) (hr : ∀ k, p • r (k + 1) = r k) : AddSubgroup G where
  carrier := {x | ∃ k : ℕ, ∃ s : ℤ, x = s • r k}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨k₁, s₁, rfl⟩ ⟨k₂, s₂, rfl⟩
    refine ⟨k₁ + k₂, s₁ * (p ^ k₂ : ℕ) + s₂ * (p ^ k₁ : ℕ), ?_⟩
    have e1 : r k₁ = p ^ k₂ • r (k₁ + k₂) := (chain_pow hr k₁ k₂).symm
    have e2 : r k₂ = p ^ k₁ • r (k₂ + k₁) := (chain_pow hr k₂ k₁).symm
    rw [Nat.add_comm k₂ k₁] at e2
    rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, ← e1, ← e2]
  neg_mem' := by
    rintro _ ⟨k, s, rfl⟩
    exact ⟨k, -s, by simp⟩

theorem isDivisible_chainSub {r : ℕ → G} (hr : ∀ k, p • r (k + 1) = r k)
    (hr' : ∀ k, r k ∈ primary G p) : IsDivisible (chainSub r hr) := by
  rintro _ ⟨k, s, rfl⟩ n hn
  obtain ⟨j, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.one_lt.ne'
  have hy0 : s • r (k + j) ∈ chainSub r hr := ⟨k + j, s, rfl⟩
  have hy0p : s • r (k + j) ∈ primary G p := zsmul_mem (hr' _) s
  obtain ⟨i, hi⟩ := mem_primary.1 hy0p
  obtain ⟨u, hu⟩ := exists_zsmul_mul_eq p hi hpm
  refine ⟨u • (s • r (k + j)), zsmul_mem hy0 u, ?_⟩
  have h1 : m • (u • (s • r (k + j))) = s • r (k + j) := by
    rw [smul_comm, ← natCast_zsmul, ← mul_smul, hu]
  rw [hnm, mul_smul, h1, smul_comm, chain_pow hr]


theorem nonempty_quotientEquiv_of_mem_Dp' {a : G} (ha : a ∈ Dp G p) :
    Nonempty ((G ⧸ AddSubgroup.zmultiples a) ≃+ G) := by
  obtain ⟨j, hj⟩ := mem_primary.1 (Dp_le_primary p ha)
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).1 (addOrderOf_dvd_of_nsmul_eq_zero hj)
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · have ha0 : a = 0 := by
      rw [← AddMonoid.addOrderOf_eq_one_iff, hm]; rfl
    have : AddSubgroup.zmultiples a = ⊥ := by rw [ha0]; exact AddSubgroup.zmultiples_zero_eq_bot
    exact ⟨(QuotientAddGroup.quotientAddEquivOfEq this).trans (QuotientAddGroup.quotientBot)⟩
  obtain ⟨r, hr0, hr, hrD⟩ := exists_chain ha
  have hrp : ∀ k, r k ∈ primary G p := fun k => Dp_le_primary p (hrD k)
  set C := chainSub r hr with hC
  have hCdiv : IsDivisible C := isDivisible_chainSub hr hrp
  obtain ⟨K, hK⟩ := IsDivisible.exists_isCompl hCdiv
  obtain ⟨P, hPC, hPK⟩ := SelfSimAux.exists_proj K C hK.symm.disjoint (fun x => by
    have : x ∈ C ⊔ K := by rw [hK.sup_eq_top]; exact AddSubgroup.mem_top x
    obtain ⟨c, hc, k, hk, hck⟩ := AddSubgroup.mem_sup.1 this
    exact ⟨k, hk, c, hc, by rw [← hck]; abel⟩)
  have hdisj : ∀ x, x ∈ C → x ∈ K → x = 0 := fun x h1 h2 => by
    have := hK.disjoint.le_bot ⟨h1, h2⟩
    simpa using this
  have hP1 : ∀ x ∈ C, P x = x := fun x hx => by
    have := hdisj (x - P x) (sub_mem hx (hPC x)) (hPK x)
    exact (sub_eq_zero.1 this).symm
  have hP2 : ∀ x ∈ K, P x = 0 := fun x hx => by
    have : P x ∈ K := by
      have := sub_mem hx (hPK x)
      simpa using this
    exact hdisj _ (hPC x) this
  let f : G →+ G :=
    { toFun := fun x => p ^ m • P x + (x - P x)
      map_zero' := by simp
      map_add' := fun x y => by simp only [map_add, smul_add]; abel }
  have hf : ∀ x, f x = p ^ m • P x + (x - P x) := fun x => rfl
  have hfsurj : Function.Surjective f := by
    intro y
    obtain ⟨c, hc, hcy⟩ := hCdiv (P y) (hPC y) (p ^ m) (pow_ne_zero _ hp.out.ne_zero)
    refine ⟨c + (y - P y), ?_⟩
    have hP : P (c + (y - P y)) = c := by rw [map_add, hP1 c hc, hP2 _ (hPK y), add_zero]
    rw [hf, hP, hcy]
    abel
  have hker : f.ker = AddSubgroup.zmultiples a := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_zmultiples_iff]
    constructor
    · intro hx
      rw [hf] at hx
      have h1 : p ^ m • P x ∈ C := nsmul_mem (hPC x) _
      have h2 : p ^ m • P x ∈ K := by
        have : p ^ m • P x = -(x - P x) := eq_neg_of_add_eq_zero_left hx
        rw [this]; exact neg_mem (hPK x)
      have h3 : p ^ m • P x = 0 := hdisj _ h1 h2
      have h4 : x = P x := by
        rw [h3, zero_add] at hx
        exact sub_eq_zero.1 hx
      have hxC : x ∈ C := by rw [h4]; exact hPC x
      have hxm : p ^ m • x = 0 := by rw [h4]; exact h3
      obtain ⟨k, s, rfl⟩ := hxC
      have hord : addOrderOf (r k) = p ^ (m + k) := by
        refine addOrderOf_eq_of_nsmul_eq hm1 (by rw [hm]) ?_
        have := chain_pow hr 0 k
        rw [Nat.zero_add, hr0] at this
        exact this.symm
      have hz : (((p ^ m : ℕ) : ℤ) * s) • r k = 0 := by
        rw [mul_smul, natCast_zsmul]; exact hxm
      have hdvd := addOrderOf_dvd_iff_zsmul_eq_zero.2 hz
      rw [hord, pow_add, Nat.cast_mul] at hdvd
      have hne : ((p ^ m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero m hp.out.ne_zero
      obtain ⟨q, hq⟩ := (mul_dvd_mul_iff_left hne).1 hdvd
      refine ⟨q, ?_⟩
      have ha' : a = p ^ k • r k := by
        have := chain_pow hr 0 k
        rw [Nat.zero_add, hr0] at this
        exact this.symm
      rw [hq, mul_smul, smul_comm, natCast_zsmul, ← ha']
    · rintro ⟨z, rfl⟩
      have hzC : z • a ∈ C := ⟨0, z, by rw [hr0]⟩
      rw [hf, hP1 _ hzC]
      simp only [sub_self, add_zero]
      rw [smul_comm, ← hm]
      simp
  exact ⟨((QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hfsurj))⟩

end Greatest
section DropInv

variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [AddCommGroup R]

omit hp in
theorem exists_gamma (B : AddSubgroup R) (hB : (B : Set R).Finite) (hne : B ≠ ⊥)
    (hBω : B ≤ pUlm R p Ordinal.omega0) (hinf : ∀ x ∈ B, x ∈ pInfty R p → x = 0) :
    ∃ γ : Ordinal.{u}, Ordinal.omega0 ≤ γ ∧ B ⊓ pUlm R p (γ + 1) = ⊥ ∧ B ⊓ pUlm R p γ ≠ ⊥ := by
  obtain ⟨α, hα⟩ := exists_pUlm_eq_pInfty R p
  let S : Set Ordinal.{u} := {ξ | B ⊓ pUlm R p ξ = ⊥}
  have hαS : α ∈ S := by
    show B ⊓ pUlm R p α = ⊥
    rw [hα, AddSubgroup.eq_bot_iff_forall]
    intro x hx
    exact hinf x (AddSubgroup.mem_inf.1 hx).1 (AddSubgroup.mem_inf.1 hx).2
  have hν : sInf S ∈ S := csInf_mem ⟨α, hαS⟩
  have hlt : ∀ ξ < sInf S, B ⊓ pUlm R p ξ ≠ ⊥ := fun ξ hξ h =>
      absurd (csInf_le' (show ξ ∈ S from h)) (not_le.2 hξ)
  set ν := sInf S with hνdef
  have hωlt : Ordinal.omega0 < ν := by
    by_contra h
    rw [not_lt] at h
    have : B ⊓ pUlm R p ν = B := inf_eq_left.2 (hBω.trans (pUlm_anti R p h))
    exact hne (this ▸ hν)
  rcases Ordinal.zero_or_succ_or_isSuccLimit ν with h0 | ⟨γ, hγ⟩ | hlim
  · exact absurd h0 (ne_of_gt (lt_of_le_of_lt (zero_le) hωlt))
  · have hγlt : γ < ν := by rw [← hγ]; exact Order.lt_succ γ
    refine ⟨γ, ?_, ?_, hlt γ hγlt⟩
    · have : Ordinal.omega0 < Order.succ γ := hγ ▸ hωlt
      exact Order.lt_succ_iff.1 this
    · have := hν
      rw [← hγ] at this
      exact this
  · exfalso
    have hfin : ∀ ξ : Set.Iio ν, ({x | x ∈ B ⊓ pUlm R p ξ.1 ∧ x ≠ 0} : Set R) ⊆ B := fun ξ x hx =>
        hx.1.1
    have hanti : Antitone (fun ξ : Set.Iio ν => ({x | x ∈ B ⊓ pUlm R p ξ.1 ∧ x ≠ 0} : Set R)) := by
      intro ξ ξ' h x hx
      exact ⟨AddSubgroup.mem_inf.2 ⟨(AddSubgroup.mem_inf.1 hx.1).1,
        pUlm_anti R p (show ξ.1 ≤ ξ'.1 from h) (AddSubgroup.mem_inf.1 hx.1).2⟩, hx.2⟩
    have hne' : ∀ ξ : Set.Iio ν, ({x | x ∈ B ⊓ pUlm R p ξ.1 ∧ x ≠ 0} : Set R).Nonempty := by
      intro ξ
      by_contra hcon
      apply hlt ξ.1 ξ.2
      rw [AddSubgroup.eq_bot_iff_forall]
      intro x hx
      by_contra hx0
      exact hcon ⟨x, hx, hx0⟩
    obtain ⟨x, hxB, hx⟩ := exists_mem_forall_of_antitone_finite (A := (B : Set R)) hB (zero_mem B)
      _ hfin hanti hne'
    have hx1 : x ∈ B ⊓ pUlm R p ν := by
      refine AddSubgroup.mem_inf.2 ⟨hxB, ?_⟩
      rw [pUlm_of_isSuccLimit R p hlim]
      simp only [AddSubgroup.mem_iInf]
      intro β hβ
      exact (AddSubgroup.mem_inf.1 (hx ⟨β, hβ⟩).1).2
    have h0 : (0 : Ordinal.{u}) < ν := lt_of_le_of_lt zero_le hωlt
    have hx0 : x ≠ 0 := (hx ⟨0, h0⟩).2
    rw [hν] at hx1
    exact hx0 ((AddSubgroup.mem_bot).1 hx1)


theorem fpDim_pos {V' K : AddSubgroup R} (hK : pMul p K ≤ V') {z : R} (hz : z ∈ K) (hz' : z ∉ V') :
    0 < fpDim p K V' := by
  rw [fpDim, rank_pos_iff_exists_ne_zero]
  refine ⟨QuotientAddGroup.mk ⟨z, hz⟩, fun h => hz' ?_⟩
  rw [QuotientAddGroup.eq_zero_iff, mem_sup_pMul_iff p K V' hK] at h
  exact h

theorem lt_of_add_pos {x y : Cardinal.{u}} (hy : 0 < y) (hu : x + y < Cardinal.aleph0) : x < x +
    y := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (lt_of_le_of_lt (self_le_add_right x y) hu)
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (lt_of_le_of_lt (self_le_add_left y x) hu)
  subst hn hm
  have : 0 < m := by exact_mod_cast hy
  rw [← Nat.cast_add]
  exact_mod_cast (by omega : n < n + m)

/-- A finite subgroup `B` of `p^ω R`, meeting `p^∞ R` trivially, strictly lowers some finite Ulm
invariant. -/
theorem exists_ulmInv_quot_lt (B : AddSubgroup R) (hB : (B : Set R).Finite) (hne : B ≠ ⊥)
    (hBω : B ≤ pUlm R p Ordinal.omega0) (hinf : ∀ x ∈ B, x ∈ pInfty R p → x = 0) :
    ∃ γ : Ordinal.{u}, Ordinal.omega0 ≤ γ ∧
      (ulmInv R p γ < Cardinal.aleph0 → ulmInv (R ⧸ B) p γ < ulmInv R p γ) := by
  obtain ⟨γ, hγ, hB1, hB0⟩ := exists_gamma B hB hne hBω hinf
  refine ⟨γ, hγ, fun hfin => ?_⟩
  have hp0 : ∀ b ∈ B, b ∈ pUlm R p γ → p • b = 0 := by
    intro b hb hbγ
    have h1 : p • b ∈ B ⊓ pUlm R p (γ + 1) :=
      AddSubgroup.mem_inf.2 ⟨nsmul_mem hb p, by rw [pUlm_add_one]; exact mem_pMul.2 ⟨b, hbγ, rfl⟩⟩
    rw [hB1] at h1
    exact (AddSubgroup.mem_bot).1 h1
  have hanti : socleAt R p (γ + 1) ≤ socleAt R p γ := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_socleAt.1 hx
    exact mem_socleAt.2 ⟨pUlm_anti R p le_self_add h1, h2⟩
  set Z : AddSubgroup R := socleAt R p γ ⊓ B with hZ
  have hZfin : (Z : Set R).Finite := hB.subset fun z hz => (AddSubgroup.mem_inf.1 hz).2
  have hq := SelfSimAux.ulmInv_quot_eq (p := p) B hB γ (socleAt R p (γ + 1) ⊔ Z) ?_ ?_
  · rw [hq]
    have h₁ : socleAt R p (γ + 1) ≤ socleAt R p (γ + 1) ⊔ Z := le_sup_left
    have h₂ : socleAt R p (γ + 1) ⊔ Z ≤ socleAt R p γ := sup_le hanti inf_le_left
    have hadd : ulmInv R p γ = fpDim p (socleAt R p γ) (socleAt R p (γ + 1) ⊔ Z) +
        fpDim p (socleAt R p (γ + 1) ⊔ Z) (socleAt R p (γ + 1)) :=
      fpDim_add p h₁ h₂ (pMul_socleAt_le p γ _)
    have hpos : 0 < fpDim p (socleAt R p (γ + 1) ⊔ Z) (socleAt R p (γ + 1)) := by
      obtain ⟨b, hb⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.1 hB0
      obtain ⟨hbB, hbγ⟩ := AddSubgroup.mem_inf.1 b.2
      refine fpDim_pos (pMul_le_of_le_torsionBy ?_ _) (z := (b : R)) (AddSubgroup.mem_sup_right
        (AddSubgroup.mem_inf.2 ⟨mem_socleAt.2 ⟨hbγ, hp0 b hbB hbγ⟩, hbB⟩)) ?_
      · intro x hx
        obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.1 hx
        exact mem_torsionBy.2 (by
          rw [smul_add, (mem_socleAt.1 hu).2, (mem_socleAt.1 (AddSubgroup.mem_inf.1 hv).1).2,
              add_zero])
      · intro hmem
        have h1 : (b : R) ∈ B ⊓ pUlm R p (γ + 1) :=
            AddSubgroup.mem_inf.2 ⟨hbB, (mem_socleAt.1 hmem).1⟩
        rw [hB1] at h1
        exact hb (Subtype.ext (AddSubgroup.mem_bot.1 h1))
    rw [hadd] at hfin ⊢
    exact lt_of_add_pos hpos hfin
  · intro x hx hpx
    have hpx0 : p • x = 0 := by
      have h1 : p • x ∈ B ⊓ pUlm R p (γ + 1) :=
        AddSubgroup.mem_inf.2 ⟨hpx, by rw [pUlm_add_one]; exact mem_pMul.2 ⟨x, hx, rfl⟩⟩
      rw [hB1] at h1
      exact (AddSubgroup.mem_bot).1 h1
    exact ⟨x, mem_socleAt.2 ⟨hx, hpx0⟩, 0, zero_mem _, by simp⟩
  · intro x hx
    obtain ⟨hxγ, hpx⟩ := mem_socleAt.1 hx
    constructor
    · rintro ⟨x', hx', hxx'⟩
      have hb : x - x' ∈ pUlm R p γ := sub_mem hxγ (pUlm_anti R p le_self_add hx')
      have hpb := hp0 _ hxx' hb
      have hpx' : p • x' = 0 := by
        have : x' = x - (x - x') := by abel
        rw [this, smul_sub, hpx, hpb, sub_zero]
      refine AddSubgroup.mem_sup.2 ⟨x', mem_socleAt.2 ⟨hx', hpx'⟩, x - x', ?_, by abel⟩
      exact AddSubgroup.mem_inf.2 ⟨mem_socleAt.2 ⟨hb, hpb⟩, hxx'⟩
    · intro hxK
      obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.1 hxK
      exact ⟨u, (mem_socleAt.1 hu).1, by simpa using (AddSubgroup.mem_inf.1 hv).2⟩


omit hp in
theorem mem_pUlm_quot_of_le_pInfty {D : AddSubgroup R} (hD : D ≤ pInfty R p) (ξ : Ordinal.{u})
    (x : R) : (x : R ⧸ D) ∈ pUlm (R ⧸ D) p ξ ↔ x ∈ pUlm R p ξ := by
  constructor
  · induction ξ using WellFoundedLT.induction generalizing x with
    | _ ξ ih =>
      intro hx
      rw [mem_pUlm] at hx ⊢
      intro β hβ
      obtain ⟨y', hy', hyx⟩ := mem_pMul.1 (hx β hβ)
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y'
      have hy := ih β hβ y hy'
      have hdx : -(p • y) + x ∈ D := by
        have : ((p • y : R) : R ⧸ D) = (x : R ⧸ D) := by rw [QuotientAddGroup.mk_nsmul]; exact hyx
        exact QuotientAddGroup.eq.1 this
      have hdβ : -(p • y) + x ∈ pMul p (pUlm R p β) := by
        have := mem_pInfty.1 (hD hdx) (β + 1)
        rwa [pUlm_add_one] at this
      have : x = p • y + (-(p • y) + x) := by abel
      rw [this]
      exact add_mem (mem_pMul.2 ⟨y, hy, rfl⟩) hdβ
  · intro hx
    exact map_pUlm_le (QuotientAddGroup.mk' D) p ξ ⟨x, hx, rfl⟩

omit hp in
theorem pInfty_quot_pInfty (x : R) (hx : (x : R ⧸ pInfty R p) ∈ pInfty (R ⧸ pInfty R p) p) :
    (x : R ⧸ pInfty R p) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff]
  exact mem_pInfty.2 fun ξ => (mem_pUlm_quot_of_le_pInfty le_rfl ξ x).1 (mem_pInfty.1 hx ξ)

omit hp in
theorem ulmInv_quot_pInfty (ξ : Ordinal.{u}) : ulmInv (R ⧸ pInfty R p) p ξ = ulmInv R p ξ := by
  symm
  refine SelfSimAux.fpDim_congr_of_hom (G := R) (G' := R ⧸ pInfty R p) (p := p) _ _ _ _
    (pMul_socleAt_le p ξ _) (pMul_socleAt_le p ξ _)
    { toFun := fun x => ⟨(x : R ⧸ pInfty R p), mem_socleAt.2 ⟨
        (mem_pUlm_quot_of_le_pInfty le_rfl ξ (x : R)).2 (mem_socleAt.1 x.2).1, by
          rw [← QuotientAddGroup.mk_nsmul, (mem_socleAt.1 x.2).2]; rfl⟩⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl } ?_ ?_
  · intro y
    obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective (y : R ⧸ pInfty R p)
    obtain ⟨hy1, hy2⟩ := mem_socleAt.1 y.2
    rw [← hx₀] at hy1 hy2
    have hx₀' := (mem_pUlm_quot_of_le_pInfty le_rfl ξ x₀).1 hy1
    have hpx : p • x₀ ∈ pInfty R p := by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy2
      exact hy2
    rw [← pMul_pInfty R p] at hpx
    obtain ⟨d, hd, hdx⟩ := mem_pMul.1 hpx
    refine ⟨⟨x₀ - d, mem_socleAt.2 ⟨sub_mem hx₀' (mem_pInfty.1 hd ξ), ?_⟩⟩, ?_⟩
    · rw [smul_sub, hdx, sub_self]
    · show (y : R ⧸ pInfty R p) - ((x₀ - d : R) : R ⧸ pInfty R p) ∈ socleAt (R ⧸ pInfty R p) p
        (ξ + 1)
      rw [← hx₀, ← QuotientAddGroup.mk_sub, sub_sub_cancel,
        (QuotientAddGroup.eq_zero_iff d).2 hd]
      exact zero_mem _
  · intro x
    show (x : R ⧸ pInfty R p) ∈ socleAt (R ⧸ pInfty R p) p (ξ + 1) ↔ _
    have hpx : p • (x : R ⧸ pInfty R p) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, (mem_socleAt.1 x.2).2]; rfl
    rw [mem_socleAt, mem_socleAt, mem_pUlm_quot_of_le_pInfty le_rfl (ξ + 1) (x : R),
        (mem_socleAt.1 x.2).2]
    simp [hpx]


theorem exists_equiv_of_ker_eq {T X Y : Type u} [AddCommGroup T] [AddCommGroup X] [AddCommGroup Y]
    (χ : T →+ X) (ψ : T →+ Y) (hχ : Function.Surjective χ) (hψ : Function.Surjective ψ)
    (hk : ∀ x, χ x = 0 ↔ ψ x = 0) : Nonempty (X ≃+ Y) := by
  have : χ.ker = ψ.ker := by
    ext x; simp only [AddMonoidHom.mem_ker]; exact hk x
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective χ hχ).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq this).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ))⟩

/-- The core of `lem:greatest`, `⇒`, at the level of one group `T`. -/
theorem mem_pInfty_of_quotientEquiv {T : Type u} [AddCommGroup T]
    (hfin : ∀ γ : Ordinal.{u}, Ordinal.omega0 ≤ γ → ulmInv T p γ < Cardinal.aleph0)
    {a : T} (hord : IsOfFinAddOrder a) (ha : a ∈ pUlm T p Ordinal.omega0)
    (e : (T ⧸ AddSubgroup.zmultiples a) ≃+ T) : a ∈ pInfty T p := by
  by_contra hna
  set D : AddSubgroup T := pInfty T p with hD
  set A : AddSubgroup T := AddSubgroup.zmultiples a with hA
  have hAfin : (A : Set T).Finite := hord.finite_zmultiples
  let B : AddSubgroup (T ⧸ D) := A.map (QuotientAddGroup.mk' D)
  have hBfin : (B : Set (T ⧸ D)).Finite := by
    have := hAfin.image (QuotientAddGroup.mk' D)
    exact this
  have hne : B ≠ ⊥ := by
    intro h
    apply hna
    have : (a : T ⧸ D) ∈ B := ⟨a, AddSubgroup.mem_zmultiples a, rfl⟩
    rw [h, AddSubgroup.mem_bot, QuotientAddGroup.eq_zero_iff] at this
    exact this
  have hBω : B ≤ pUlm (T ⧸ D) p Ordinal.omega0 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    exact (mem_pUlm_quot_of_le_pInfty le_rfl _ _).2 (zsmul_mem ha n)
  have hinf : ∀ x ∈ B, x ∈ pInfty (T ⧸ D) p → x = 0 := by
    rintro _ ⟨z, hz, rfl⟩ hx
    exact pInfty_quot_pInfty z hx
  obtain ⟨γ, hγ, hlt⟩ := exists_ulmInv_quot_lt B hBfin hne hBω hinf
  have hfinR : ulmInv (T ⧸ D) p γ < Cardinal.aleph0 := by
    rw [ulmInv_quot_pInfty]; exact hfin γ hγ
  have hlt' := hlt hfinR
  -- the isomorphism `(T/D)/B ≃ T/D`
  have hpe : ∀ x : T ⧸ A, e x ∈ pInfty T p ↔ x ∈ pInfty (T ⧸ A) p := by
    intro x
    simp only [mem_pInfty, mem_pUlm_equiv]
  have hΘ : Nonempty (((T ⧸ D) ⧸ B) ≃+ (T ⧸ D)) := by
    refine exists_equiv_of_ker_eq ((QuotientAddGroup.mk' B).comp (QuotientAddGroup.mk' D))
      ((QuotientAddGroup.mk' D).comp (e.toAddMonoidHom.comp (QuotientAddGroup.mk' A)))
      (fun y => ?_) (fun y => ?_) (fun x => ?_)
    · obtain ⟨y', rfl⟩ := QuotientAddGroup.mk_surjective y
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y'
      exact ⟨x, rfl⟩
    · obtain ⟨y', rfl⟩ := QuotientAddGroup.mk_surjective y
      obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (e.symm y')
      refine ⟨x, ?_⟩
      show ((e (x : T ⧸ A) : T) : T ⧸ D) = y'
      rw [hx]; simp
    · have h1 : ((QuotientAddGroup.mk' B).comp (QuotientAddGroup.mk' D)) x = 0 ↔ ∃ z ∈ A, -z + x ∈
        D := by
        show ((x : T ⧸ D) : (T ⧸ D) ⧸ B) = 0 ↔ _
        rw [QuotientAddGroup.eq_zero_iff]
        constructor
        · rintro ⟨z, hz, hzx⟩
          exact ⟨z, hz, QuotientAddGroup.eq.1 hzx⟩
        · rintro ⟨z, hz, hzx⟩
          exact ⟨z, hz, QuotientAddGroup.eq.2 hzx⟩
      have h2 : ((QuotientAddGroup.mk' D).comp (e.toAddMonoidHom.comp (QuotientAddGroup.mk' A))) x =
          0 ↔
          ∃ d ∈ D, -d + x ∈ A := by
        show ((e ((x : T ⧸ A)) : T) : T ⧸ D) = 0 ↔ _
        rw [QuotientAddGroup.eq_zero_iff, hpe, pInfty_quotient_of_finite p A hAfin]
        constructor
        · rintro ⟨d, hd, hdx⟩
          exact ⟨d, hd, QuotientAddGroup.eq.1 hdx⟩
        · rintro ⟨d, hd, hdx⟩
          exact ⟨d, hd, QuotientAddGroup.eq.2 hdx⟩
      rw [h1, h2]
      constructor
      · rintro ⟨z, hz, hzx⟩
        refine ⟨-z + x, hzx, ?_⟩
        simpa using hz
      · rintro ⟨d, hd, hdx⟩
        refine ⟨-d + x, hdx, ?_⟩
        simpa using hd
  obtain ⟨Θ⟩ := hΘ
  rw [ulmInv_equiv Θ] at hlt'
  exact lt_irrefl _ hlt'


end DropInv

section Primary

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [AddCommGroup G]

omit hp in
/-- Descent of an isomorphism `G/⟨a⟩ ≃ G` to `T_p(G)/⟨a⟩ ≃ T_p(G)`, for `a ∈ T_p`. -/
theorem exists_primaryQuotientEquiv {a : G} (ha : a ∈ primary G p)
    (e : (G ⧸ AddSubgroup.zmultiples a) ≃+ G) :
    Nonempty ((primary G p ⧸ AddSubgroup.zmultiples (⟨a, ha⟩ : primary G p)) ≃+ primary G p) := by
  obtain ⟨j, hj⟩ := mem_primary.1 ha
  have hmem : ∀ x : primary G p, e (x : G ⧸ AddSubgroup.zmultiples a) ∈ primary G p := by
    intro x
    obtain ⟨k, hk⟩ := mem_primary.1 x.2
    refine mem_primary.2 ⟨k, ?_⟩
    rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, hk]
    simp
  let g : primary G p →+ primary G p :=
    { toFun := fun x => ⟨e (x : G ⧸ AddSubgroup.zmultiples a), hmem x⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  have hg : ∀ x, ((g x : primary G p) : G) = e (x : G ⧸ AddSubgroup.zmultiples a) := fun x => rfl
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (e.symm (y : G))
    obtain ⟨k, hk⟩ := mem_primary.1 y.2
    have hk' : p ^ k • (y : G) = 0 := hk
    have h1 : ((p ^ k • z : G) : G ⧸ AddSubgroup.zmultiples a) = 0 := by
      rw [QuotientAddGroup.mk_nsmul, hz, ← map_nsmul, hk', map_zero]
    obtain ⟨s, hs⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h1)
    have hzp : z ∈ primary G p := by
      refine mem_primary.2 ⟨j + k, ?_⟩
      rw [pow_add, mul_smul, ← hs, smul_comm, hj, smul_zero]
    refine ⟨⟨z, hzp⟩, Subtype.ext ?_⟩
    rw [hg]
    show e (z : G ⧸ AddSubgroup.zmultiples a) = y
    rw [hz]; simp
  have hker : g.ker = AddSubgroup.zmultiples (⟨a, ha⟩ : primary G p) := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_zmultiples_iff]
    have : g x = 0 ↔ ((x : G) : G ⧸ AddSubgroup.zmultiples a) = 0 := by
      rw [Subtype.ext_iff, hg]
      simp
    rw [this, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨s, Subtype.ext (by simpa using hs)⟩
    · rintro ⟨s, hs⟩
      exact ⟨s, by simpa using congrArg Subtype.val hs⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective g hsurj)⟩

end Primary

section Descent

variable {G : Type u} [AddCommGroup G]

theorem isRationalBasis_quotient {r : ℕ} {b : Fin r → G} (hb : IsRationalBasis b) {a : G} {N : ℕ}
    (hN : N ≠ 0) (haN : N • a = 0) :
    IsRationalBasis (fun i => (b i : G ⧸ AddSubgroup.zmultiples a)) := by
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ((∑ i, g i • b i : G) : G ⧸ AddSubgroup.zmultiples a) = 0 := by
      rw [QuotientAddGroup.mk_sum]
      simpa using hg
    obtain ⟨s, hs⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h1)
    have h2 : ∑ i, ((N : ℤ) * g i) • b i = 0 := by
      have : ∑ i, ((N : ℤ) * g i) • b i = N • ∑ i, g i • b i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_smul, natCast_zsmul]
      rw [this, ← hs, smul_comm, haN, smul_zero]
    intro i
    have := (Fintype.linearIndependent_iff.1 hb.1) _ h2 i
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (by exact_mod_cast h) hN
    · exact h
  · intro x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨n, hn, hy⟩ := hb.2 y
    refine ⟨n, hn, ?_⟩
    have : (n • y : G) ∈ AddSubgroup.closure (Set.range b) := hy
    have h2 := AddSubgroup.mem_map_of_mem (QuotientAddGroup.mk' (AddSubgroup.zmultiples a)) this
    rw [AddMonoidHom.map_closure, ← Set.range_comp] at h2
    simp only [QuotientAddGroup.mk'_apply, map_nsmul] at h2
    exact h2


theorem exists_locEquiv_of_ne {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hne : q ≠ p)
    {A : AddSubgroup G} {k : ℕ} (hA : ∀ x ∈ A, p ^ k • x = 0) :
    ∃ gq : Loc q (G ⧸ A) ≃+ Loc q G,
      ∀ g : G, gq (LocalizedModule.mk (g : G ⧸ A) 1) = LocalizedModule.mk g 1 := by
  let h : Loc q G →+ Loc q (G ⧸ A) :=
    { toFun := fun x => LocalizedModule.liftOn x (fun y => LocalizedModule.mk (y.1 : G ⧸ A) y.2) (by
        rintro ⟨g, s⟩ ⟨g', s'⟩ ⟨u, hu⟩
        refine LocalizedModule.mk_eq.2 ⟨u, ?_⟩
        simp only [Submonoid.smul_def] at hu ⊢
        rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul,
          ← QuotientAddGroup.mk_zsmul, hu])
      map_zero' := by
        rw [← LocalizedModule.zero_mk (1 : primeToP q), LocalizedModule.liftOn_mk]
        simp
      map_add' := by
        intro x y
        induction x using LocalizedModule.induction_on with
        | h g s =>
          induction y using LocalizedModule.induction_on with
          | h g' s' =>
            rw [LocalizedModule.mk_add_mk]
            simp only [LocalizedModule.liftOn_mk]
            rw [LocalizedModule.mk_add_mk]
            simp [Submonoid.smul_def] }
  have hmk : ∀ (g : G) (s : primeToP q), h (LocalizedModule.mk g s) =
      LocalizedModule.mk (g : G ⧸ A) s :=
    fun g s => by
      simp only [h, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [LocalizedModule.liftOn_mk]
  have hbij : Function.Bijective h := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      induction x using LocalizedModule.induction_on with
      | h g s =>
        rw [hmk, ← LocalizedModule.zero_mk s, LocalizedModule.mk_eq] at hx
        obtain ⟨u, hu⟩ := hx
        simp only [Submonoid.smul_def, smul_zero] at hu
        have hu' : ((u : ℤ) • (s : ℤ) • g : G) ∈ A := by
          rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_zsmul, QuotientAddGroup.mk_zsmul]
          exact hu
        rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
        refine ⟨u * ⟨(p : ℤ) ^ k, PairsAux.pow_mem_primeToP hne k⟩, ?_⟩
        simp only [Submonoid.smul_def, smul_zero, Submonoid.coe_mul]
        have h3 : ((p : ℕ) ^ k) • ((u : ℤ) • (s : ℤ) • g) = 0 := hA _ hu'
        rw [← natCast_zsmul] at h3
        rw [← h3]
        simp only [smul_smul]
        congr 1
        push_cast
        ring
    · intro y
      induction y using LocalizedModule.induction_on with
      | h y s =>
        obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective y
        exact ⟨LocalizedModule.mk g s, hmk g s⟩
  refine ⟨(AddEquiv.ofBijective h hbij).symm, fun g => ?_⟩
  rw [AddEquiv.symm_apply_eq]
  show LocalizedModule.mk (g : G ⧸ A) 1 = h (LocalizedModule.mk g 1)
  rw [hmk]


theorem mem_pAlphaTorsion_iff {p : ℕ} [Fact p.Prime] {a : G} (ha : a ∈ primary G p)
    (α : Ordinal.{u}) : a ∈ pAlphaTorsion G p α ↔ scalarIota p G a ∈ pUlm (ScalarExt p G) p α := by
  obtain ⟨eP, heP⟩ := exists_primaryEquiv p G
  have h1 : a ∈ AddSubgroup.map (primary G p).subtype (pUlm (primary G p) p α) ↔
      (⟨a, ha⟩ : primary G p) ∈ pUlm (primary G p) p α := by
    constructor
    · rintro ⟨y, hy, hya⟩
      have : y = ⟨a, ha⟩ := Subtype.ext hya
      rwa [this] at hy
    · intro h
      exact ⟨⟨a, ha⟩, h, rfl⟩
  rw [pAlphaTorsion_eq_map, h1, ← mem_pUlm_equiv eP, mem_pUlm_torsion_iff, heP]

end Descent

section Main

variable {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]

theorem exists_selfSim' [Countable G] {r : ℕ} {b : Fin r → G} (hb : IsRationalBasis b)
    {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) (hlim : Order.IsSuccLimit α) (n : ℕ)
    (hu : Cardinal.aleph0 ≤ ulmInv (primary G p) p (α + n)) {m : ℕ} (c : Fin m → G) :
    ∃ a : G, a ∈ pAlphaTorsion G p α ∧ a ∉ pMul p (pAlphaTorsion G p α) ∧ addOrderOf a = p ^
    (n + 1) ∧
      ∃ φ : (G ⧸ AddSubgroup.zmultiples a) ≃+ G, ∀ j, φ (c j : G ⧸ AddSubgroup.zmultiples a) =
      c j := by
  let ι := scalarIota p G
  let S : Submodule ℤ_[p] (ScalarExt p G) :=
    Submodule.span ℤ_[p] (Set.range (fun i => ι (b i)) ∪ Set.range (fun j => ι (c j)))
  have hSfg : S.FG := Submodule.fg_span ((Set.finite_range _).union (Set.finite_range _))
  have hSb : ∀ i, ι (b i) ∈ S := fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hSc : ∀ j, ι (c j) ∈ S := fun j => Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  have hST := isTorsion_quotient p hb hSb
  obtain ⟨eP, heP⟩ := exists_primaryEquiv p G
  have hu' : Cardinal.aleph0 ≤ ulmInv (torsion (ScalarExt p G)) p (α + n) := by
    rwa [← ulmInv_equiv eP]
  obtain ⟨a', ha'U, ha'not, ha'ord, Φ, hΦ⟩ :=
    exists_selfSim_module (exists_countable_span_eq_top p G) hα hlim n hu' hSfg hST
  have ha'T : a' ∈ torsion (ScalarExt p G) := (AddSubgroup.mem_inf.1 ha'U).2
  rw [torsion_scalarExt, AddSubgroup.mem_map] at ha'T
  obtain ⟨a, haP, rfl⟩ := ha'T
  have hU : a ∈ pAlphaTorsion G p α :=
      (mem_pAlphaTorsion_iff haP α).2 (AddSubgroup.mem_inf.1 ha'U).1
  have hnot : a ∉ pMul p (pAlphaTorsion G p α) := by
    intro hmem
    obtain ⟨u, hu1, hua⟩ := mem_pMul.1 hmem
    apply ha'not
    refine mem_pMul.2 ⟨ι u, AddSubgroup.mem_inf.2 ⟨?_, ?_⟩, by rw [← hua, map_nsmul]⟩
    · exact (mem_pAlphaTorsion_iff (AddSubgroup.mem_inf.1 hu1).2 α).1 hu1
    · rw [torsion_scalarExt]
      exact AddSubgroup.mem_map.2 ⟨u, (AddSubgroup.mem_inf.1 hu1).2, rfl⟩
  have hord : addOrderOf a = p ^ (n + 1) := by
    rw [← ha'ord]
    have h1 := addOrderOf_injective ((torsion (ScalarExt p G)).subtype.comp eP.toAddMonoidHom)
      (Subtype.val_injective.comp eP.injective) (⟨a, haP⟩ : primary G p)
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype,
        AddEquiv.coe_toAddMonoidHom,
      heP] at h1
    rw [h1]
    exact AddSubgroup.addOrderOf_coe (⟨a, haP⟩ : primary G p)
  have hAn : ∀ x ∈ AddSubgroup.zmultiples a, p ^ (n + 1) • x = 0 := by
    intro x hx
    obtain ⟨s, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
    rw [smul_comm, ← hord]
    simp
  have hbQ := isRationalBasis_quotient hb (a := a) (N := p ^ (n + 1))
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (hAn a (AddSubgroup.mem_zmultiples a))
  -- the module isomorphism
  obtain ⟨e₁, he₁⟩ := exists_quotientEquiv p G (AddSubgroup.zmultiples a)
  have hspan : Submodule.span ℤ_[p] (ι '' (AddSubgroup.zmultiples a : Set G)) =
      Submodule.span ℤ_[p] {ι a} := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨s, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      rw [scalarExt_iota_zsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rintro _ rfl
      exact ⟨a, AddSubgroup.mem_zmultiples a, rfl⟩
  let Ψ : ScalarExt p (G ⧸ AddSubgroup.zmultiples a) ≃ₗ[ℤ_[p]] ScalarExt p G :=
    (e₁.trans (Submodule.quotEquivOfEq _ _ hspan)).trans Φ
  have hΨ : ∀ g : G, ι g ∈ S →
      Ψ (scalarIota p (G ⧸ AddSubgroup.zmultiples a) (g : G ⧸ AddSubgroup.zmultiples a)) = ι g := by
    intro g hg
    show Φ (Submodule.quotEquivOfEq _ _ hspan (e₁ _)) = ι g
    rw [he₁]
    exact hΦ _ hg
  obtain ⟨gp, hgp⟩ := exists_locEquiv p hbQ hb Ψ (fun i => hΨ (b i) (hSb i))
  have key : ∀ (q : ℕ) [Fact q.Prime], ∃ gq : Loc q (G ⧸ AddSubgroup.zmultiples a) ≃+ Loc q G,
      ∀ x : G, ι x ∈ S → gq (LocalizedModule.mk (x : G ⧸ AddSubgroup.zmultiples a) 1) =
          LocalizedModule.mk x 1 := by
    intro q _
    by_cases hqp : q = p
    · subst hqp
      refine ⟨gp, fun x hx => ?_⟩
      apply locEmb_injective q G
      rw [hgp, locEmb_mk_one, locEmb_mk_one]
      exact hΨ x hx
    · obtain ⟨gq, hgq⟩ := exists_locEquiv_of_ne hqp hAn
      exact ⟨gq, fun x _ => hgq x⟩
  choose g hg using key
  obtain ⟨φ, -, hφ, -⟩ := exists_unique_of_loc hbQ hb g (fun q _ i => hg q (b i) (hSb i))
  refine ⟨a, hU, hnot, hord, φ, fun j => eq_of_forall_loc fun q _ => ?_⟩
  rw [hφ, hg q (c j) (hSc j)]

end Main

end SelfSimGroupAux

section SelfSim

variable {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]

/-- `prop:selfsim`: if `u_{α+n}(T_p)` is infinite (`α ≥ ω` a limit), there is `a ∈ T_p` of order
`p^{n+1}` and height exactly `α` (`a ∈ U ∖ pU` with `U = p^α T_p(G)`), and an isomorphism
`G/⟨a⟩ → G` sending `c̄ + ⟨a⟩` to `c̄`, for any given tuple `c̄`. Finite rank: `G` has a rational
basis `b : Fin r → G`. -/
theorem exists_selfSim [Countable G] {r : ℕ} {b : Fin r → G} (hb : IsRationalBasis b)
    {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) (hlim : Order.IsSuccLimit α) (n : ℕ)
    (hu : Cardinal.aleph0 ≤ ulmInv (primary G p) p (α + n)) {m : ℕ} (c : Fin m → G) :
    ∃ a : G, a ∈ pAlphaTorsion G p α ∧ a ∉ pMul p (pAlphaTorsion G p α) ∧ addOrderOf a = p ^
    (n + 1) ∧
      ∃ φ : (G ⧸ AddSubgroup.zmultiples a) ≃+ G, ∀ j, φ (c j : G ⧸ AddSubgroup.zmultiples a) =
      c j :=
  SelfSimGroupAux.exists_selfSim' hb hα hlim n hu c

/-- `D_p ⊆ p^α T_p` for every ordinal `α` (a divisible subgroup lies in every `p^α G`). -/
theorem Dp_le_pAlphaTorsion (α : Ordinal.{u}) : Dp G p ≤ pAlphaTorsion G p α :=
  le_inf (SelfSimGroupAux.le_pUlm_of_isDivisible (isDivisible_divisiblePartIn _) α)
    (Dp_le_primary p)

/-- `lem:greatest`, `⇐`: `G/⟨a⟩ ≅ G` for every `a ∈ D_p`. -/
theorem nonempty_quotientEquiv_of_mem_Dp {a : G} (ha : a ∈ Dp G p) :
    Nonempty ((G ⧸ AddSubgroup.zmultiples a) ≃+ G) :=
  SelfSimGroupAux.nonempty_quotientEquiv_of_mem_Dp' ha

/-- `lem:greatest`, `⇒`: if `u_γ(T_p)` is finite for every `γ ≥ ω`, `a ∈ p^ω T_p` and `G/⟨a⟩ ≅ G`,
then `a ∈ D_p`. -/
theorem mem_Dp_of_quotientEquiv
    (hfin : ∀ γ : Ordinal.{u}, Ordinal.omega0 ≤ γ → ulmInv (primary G p) p γ < Cardinal.aleph0)
    {a : G} (ha : a ∈ pAlphaTorsion G p Ordinal.omega0) (e : (G ⧸ AddSubgroup.zmultiples a) ≃+ G) :
    a ∈ Dp G p := by
  obtain ⟨hapU, hap⟩ := AddSubgroup.mem_inf.1 ha
  obtain ⟨e'⟩ := SelfSimGroupAux.exists_primaryQuotientEquiv hap e
  have ha' : (⟨a, hap⟩ : primary G p) ∈ pUlm (primary G p) p Ordinal.omega0 := by
    have h := ha
    rw [pAlphaTorsion_eq_map] at h
    obtain ⟨y, hy, hya⟩ := AddSubgroup.mem_map.1 h
    have : y = ⟨a, hap⟩ := Subtype.ext hya
    rwa [this] at hy
  have hord : IsOfFinAddOrder (⟨a, hap⟩ : primary G p) := by
    obtain ⟨k, hk⟩ := mem_primary.1 hap
    refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨p ^ k, pow_pos (Fact.out : p.Prime).pos k, ?_⟩
    exact Subtype.ext hk
  have hmem := SelfSimGroupAux.mem_pInfty_of_quotientEquiv hfin hord ha' e'
  have hT : primary (primary G p) p = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨k, hk⟩ := mem_primary.1 x.2
    exact mem_primary.2 ⟨k, Subtype.ext hk⟩
  rw [pInfty_eq_divisiblePart p hT] at hmem
  refine le_divisiblePartIn (K := (divisiblePart (primary G p)).map (primary G p).subtype)
    (fun x hx => ?_) ?_ ⟨_, hmem, rfl⟩
  · obtain ⟨y, -, rfl⟩ := AddSubgroup.mem_map.1 hx
    exact y.2
  · rintro _ ⟨d, hd, rfl⟩ n hn
    obtain ⟨y, hy, hyd⟩ := isDivisible_divisiblePart d hd n hn
    exact ⟨y, ⟨y, hy, rfl⟩, by rw [← hyd]; rfl⟩

/-- `lem:greatest`: if `u_γ(T_p)` is finite for every `γ ≥ ω`, then for `a ∈ p^ω T_p`, `G/⟨a⟩ ≅ G`
iff `a ∈ D_p`. -/
theorem nonempty_quotientEquiv_iff_mem_Dp
    (hfin : ∀ γ : Ordinal.{u}, Ordinal.omega0 ≤ γ → ulmInv (primary G p) p γ < Cardinal.aleph0)
    {a : G} (ha : a ∈ pAlphaTorsion G p Ordinal.omega0) :
    Nonempty ((G ⧸ AddSubgroup.zmultiples a) ≃+ G) ↔ a ∈ Dp G p :=
  ⟨fun ⟨e⟩ => mem_Dp_of_quotientEquiv hfin ha e, nonempty_quotientEquiv_of_mem_Dp⟩

end SelfSim

end AbelianCC
