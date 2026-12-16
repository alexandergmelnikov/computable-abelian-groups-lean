import AbelianCC.Algebra.Coordinates
import AbelianCC.Algebra.PadicModules

/-!
# Scalar extension to the `p`-adic integers (paper, §3.2.1: Lemma `lem:scalar`)

Imports only `Algebra/` files, hence `Defs.lean` and Mathlib.
Source: the paper, §3.2.1. Throughout `p` is a prime and `O = ℤ_p` (Mathlib's `ℤ_[p]`; the
paper's `J_p`). The paper defines `M_p(G)` explicitly, by coordinates, and shows in Proposition
`prop:tensor` (Appendix B) that its module is `ℤ_p ⊗_ℤ G`; here `M_p(G)` is defined as the tensor
product.

*For a group `G` of finite rank `r` with rational basis `b̄` let `M = M_p(G) = ℤ_p ⊗_ℤ G`,
`ι : G → M`, `ι(g) = 1 ⊗ g`. `M` is a countably generated `O`-module.*

**Lemma `lem:scalar`.**
*(a) The kernel of `ι` is `⊕_{q ≠ p} T_q(G)`, and `ι` induces an embedding of `G_(p)` into `M`. We
identify `G_(p)` with its image.*
*(b) The torsion submodule of `M` is `T(M) = ι(T_p(G)) ≅ T_p(G)`.*
*(c) `OF := ∑ᵢ O bᵢ` is a free `O`-module with basis `b̄`, and `M/OF ≅ (G/F)_p` is a `p`-group. The
map `id ⊗ q` is an `O`-homomorphism `q_M : M → ℚ_p^r` with kernel `T(M)`, extending `q` on `G_(p)`.*
*(d) (Descent.) `G_(p) = {x ∈ M : q_M(x) ∈ ℚ^r}`. Consequently, if `(G', b̄')` is another group with
a rational basis and `Φ : M_p(G) → M_p(G')` is an `O`-isomorphism with `Φ(b̄) = b̄'`, then `Φ`
restricts to an isomorphism `G_(p) → G'_(p)`.*

Formalisation.
* `ScalarExt p G = ℤ_[p] ⊗[ℤ] G` with its `ℤ_[p]`-module structure;
  `scalarIota p G : G →+ ScalarExt p G` is `g ↦ 1 ⊗ g`. "Countably generated":
  `exists_countable_span_eq_top` (the form `thm:ext` uses); `M` is spanned by `ι(G)`
  (`span_range_scalarIota`).
* (a) `scalarIota_eq_zero_iff` (`ι g = 0` iff `g` has finite order prime to `p`) and
  `ker_scalarIota` (the paper's form, `⊕_{q ≠ p} T_q(G)` as the supremum of the primary components
  `primary G q`, `q ≠ p` prime). The induced embedding of `G_(p)` (`Loc p G`, `Coordinates.lean`) is
  `locEmb p G`, the unique additive map with `s • locEmb (g/s) = ι g` (`exists_locEmb`,
  `smul_locEmb_mk`, `locEmb_mk_one`); it is injective (`locEmb_injective`). "`G_(p)` identified with
  its image" is the range of `locEmb p G`.
* (b) `torsion_scalarExt`: `T(M)` (the torsion subgroup `torsion M`, which is the `O`-torsion by
  `PadicModules.lean`) is the image of `T_p(G)` (`primary G p`); `exists_primaryEquiv`: `ι`
  restricts to an isomorphism `T_p(G) ≅ T(M)`.
* (c) `linearIndependent_scalarIota` (`ι b̄` is `O`-linearly independent, so `OF` is free with basis
  `b̄`), `nonempty_quotient_span_equiv` (`M/OF ≅ (G/F)_p` as groups, `F = ⟨b̄⟩`),
  `exists_pow_smul_mem_span` (`M/OF` is a `p`-group), and the consequence used later: `M/S` is a
  torsion `O`-module whenever `S` contains `ι b̄` (`isTorsion_quotient`). `q_M = id ⊗ q` is
  `scalarCoord p hb`, the `O`-linear map `M → ℚ_p^r` with `q_M(ι g) = q(g)` (`exists_scalarCoord`,
  `scalarCoord_iota`; unique since `ι(G)` spans `M`); its kernel is `T(M)`
  (`scalarCoord_eq_zero_iff`) and it extends `q` on `G_(p)` (`scalarCoord_locEmb`:
  `q_M(g/s) = q(g)/s`).
* (d) `range_locEmb`: `G_(p) = {x : q_M(x) ∈ ℚ^r}`; `exists_locEquiv`: an `O`-isomorphism
  `Φ : M_p(G) ≃ M_p(G')` with `Φ(ι bᵢ) = ι' b'ᵢ` restricts to an isomorphism `G_(p) ≃ G'_(p)`
  (compatible with `locEmb`).

Two further facts about `M_p` used later (`lem:types`, `prop:selfsim`):
* (e) Flatness (`lem:types`, "by flatness, tensoring `0 → Rel_ℤ(ā) → ℤ^m → G` with `ℤ_p` shows that
  `Rel_p(ā)` is the `ℤ_p`-span of the integer relations of `ā`"):
  `ker_linearCombination_scalarIota`.
* (f) Right exactness (`prop:selfsim`, "`M/A = M_p(G/A)` by right exactness of the tensor product"):
  `exists_quotientEquiv`: `M_p(G/H) ≅ M_p(G)/O·ι(H)`, compatible with `ι`.

Proof hints (the paper's proof): `ℤ_p` is torsion-free, hence flat over `ℤ` (a PID);
`ℤ_p ⊗ ℤ/q^n = 0` for primes `q ≠ p`, `ℤ_p ⊗ ℤ/p^n = ℤ/p^n`; so `ℤ_p ⊗ A = A_p` for every torsion
group `A`. Tensoring `0 → T(G) → G → G/T(G) → 0` gives `0 → T_p(G) → M → ℤ_p ⊗ G/T(G) → 0`, and
`ℤ_p ⊗ G/T(G)` embeds in `ℤ_p ⊗ ℚ^r = ℚ_p^r` through `id ⊗ q`.
Integers prime to `p` are units of `O`, so `ι` extends to `G_(p)` (`LocalizedModule.lift` or
`IsLocalizedModule.lift`). Tensoring `0 → F → G → G/F → 0` gives (c). (d) If `q_M(x) ∈ ℚ^r`, write
`x = k + f` with `k ∈ G_(p)` and `f = ∑ cᵢ bᵢ ∈ OF` (by (c)); then
`c = q_M(x) − q(k) ∈ ℚ^r ∩ ℤ_p^r = ℤ_(p)^r`, so `f ∈ F_(p)` and `x ∈ G_(p)`. For the consequence,
`q_{M'} ∘ Φ = q_M` (both are `O`-linear and agree on `ι b̄`, and `M/OF` is torsion while `ℚ_p^r` is
torsion-free). Mathlib: `TensorProduct`, `Module.Flat`, `LinearMap.lTensor`/`rTensor` exactness,
`TensorProduct.mk`, `LocalizedModule`, `PadicInt`, `Padic`.
-/

namespace AbelianCC

open scoped TensorProduct

universe u

/-- `M_p(G) = ℤ_p ⊗_ℤ G`, a `ℤ_p`-module. -/
abbrev ScalarExt (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] : Type u := ℤ_[p] ⊗[ℤ] G

section Basic

variable (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G]

/-- `ι : G → M_p(G)`, `g ↦ 1 ⊗ g`. -/
noncomputable def scalarIota : G →+ ScalarExt p G :=
  (TensorProduct.mk ℤ ℤ_[p] G 1).toAddMonoidHom

theorem scalarIota_apply (g : G) : scalarIota p G g = (1 : ℤ_[p]) ⊗ₜ[ℤ] g :=
  rfl


/-! #### Helpers -/

theorem scalarExt_isUnit_natCast {n : ℕ} (hn : ¬ p ∣ n) : IsUnit ((n : ℕ) : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hn

theorem scalarExt_isUnit_intCast {s : ℤ} (hs : s ∈ primeToP p) : IsUnit ((s : ℤ) : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_intCast_eq_one_iff]
  rw [mem_primeToP] at hs
  exact ((Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).irreducible.coprime_iff_not_dvd.2
      hs).symm

theorem scalarExt_iota_nsmul (n : ℕ) (g : G) :
    scalarIota p G (n • g) = (n : ℤ_[p]) • scalarIota p G g := by
  rw [map_nsmul, Nat.cast_smul_eq_nsmul]

theorem scalarExt_iota_zsmul (n : ℤ) (g : G) :
    scalarIota p G (n • g) = (n : ℤ_[p]) • scalarIota p G g := by
  rw [map_zsmul, Int.cast_smul_eq_zsmul]

/-- If `p ^ k` kills `N`, then `ι : N → ℤ_p ⊗ N` is bijective. -/
theorem scalarExt_iota_bijective {N : Type u} [AddCommGroup N] (k : ℕ)
    (hN : ∀ x : N, (p ^ k) • x = 0) : Function.Bijective (scalarIota p N) := by
  let _ : Module (ZMod (p ^ k)) N := AddCommGroup.zmodModule hN
  let B : ℤ_[p] →ₗ[ℤ] N →ₗ[ℤ] N :=
    LinearMap.mk₂ ℤ (fun c x => (PadicInt.toZModPow k c) • x)
      (fun c c' x => by rw [map_add, add_smul])
      (fun m c x => by rw [map_zsmul, smul_assoc])
      (fun c x x' => by rw [smul_add])
      (fun m c x => by rw [smul_comm])
  let ρ : ScalarExt p N →ₗ[ℤ] N := TensorProduct.lift B
  have hρ : ∀ x, ρ (scalarIota p N x) = x := fun x => by
    rw [scalarIota_apply]
    show (TensorProduct.lift B) _ = x
    rw [TensorProduct.lift.tmul]
    show (PadicInt.toZModPow k (1 : ℤ_[p])) • x = x
    rw [map_one, one_smul]
  refine ⟨Function.LeftInverse.injective hρ, ?_⟩
  intro y
  refine TensorProduct.inductionOn y ?_ ?_
  · intro c x
    have h1 := PadicInt.appr_spec k c
    rw [Ideal.mem_span_singleton'] at h1
    obtain ⟨d, hd⟩ := h1
    refine ⟨(c.appr k) • x, ?_⟩
    rw [map_nsmul, scalarIota_apply]
    have hc : c = ((c.appr k : ℕ) : ℤ_[p]) + d * ((p ^ k : ℕ) : ℤ_[p]) := by
      push_cast; rw [hd]; ring
    conv_rhs => rw [hc, TensorProduct.add_tmul]
    have e1 : ((c.appr k : ℕ) : ℤ_[p]) ⊗ₜ[ℤ] x = (c.appr k) • ((1 : ℤ_[p]) ⊗ₜ[ℤ] x) := by
      rw [TensorProduct.smul_tmul', nsmul_eq_mul, mul_one]
    have e2 : (d * ((p ^ k : ℕ) : ℤ_[p])) ⊗ₜ[ℤ] x = 0 := by
      rw [← nsmul_eq_mul', TensorProduct.smul_tmul, hN, TensorProduct.tmul_zero]
    rw [e1, e2, add_zero]
  · rintro y z ⟨y', rfl⟩ ⟨z', rfl⟩
    exact ⟨y' + z', map_add _ _ _⟩

theorem scalarExt_exists_of_pow_smul_eq_zero (k : ℕ) (x : ScalarExt p G) (hx : (p ^ k) • x = 0) :
    ∃ a : G, (p ^ k) • a = 0 ∧ x = scalarIota p G a := by
  let N := torsionBy G (p ^ k)
  let i : N →ₗ[ℤ] G := N.subtype.toIntLinearMap
  let m : G →ₗ[ℤ] G := ((p ^ k : ℕ) : ℤ) • LinearMap.id
  have hmapp : ∀ y : G, m y = (p ^ k) • y := fun y => by
    simp only [m, LinearMap.smul_apply, LinearMap.id_apply, natCast_zsmul]
  have hex : Function.Exact i m := by
    intro y; constructor
    · intro h
      refine ⟨⟨y, ?_⟩, rfl⟩
      rw [mem_torsionBy, ← hmapp]; exact h
    · rintro ⟨⟨z, hz⟩, rfl⟩
      rw [hmapp]; exact mem_torsionBy.1 hz
  have hex' := Module.Flat.lTensor_exact ℤ_[p] hex
  have hm : ∀ y, (m.lTensor ℤ_[p]) y = (p ^ k) • y := by
    intro y
    have : m = ((p ^ k : ℕ) : ℤ) • (LinearMap.id : G →ₗ[ℤ] G) := rfl
    rw [this, LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply,
        LinearMap.id_apply,
      natCast_zsmul]
  obtain ⟨y, hy⟩ := (hex' x).1 (by rw [hm]; exact hx)
  have hN : ∀ z : N, (p ^ k) • z = 0 := fun z => Subtype.ext (mem_torsionBy.1 z.2)
  obtain ⟨n, rfl⟩ := (scalarExt_iota_bijective p k hN).2 y
  exact ⟨n, mem_torsionBy.1 n.2, by rw [← hy]; rfl⟩

theorem scalarExt_eq_zero_of_pow_smul_eq_zero (k : ℕ) (a : G) (hk : (p ^ k) • a = 0)
    (h : scalarIota p G a = 0) : a = 0 := by
  let N := torsionBy G (p ^ k)
  let i : N →ₗ[ℤ] G := N.subtype.toIntLinearMap
  have hinj : Function.Injective (i.lTensor ℤ_[p]) :=
    Module.Flat.lTensor_preserves_injective_linearMap i Subtype.val_injective
  have hN : ∀ z : N, (p ^ k) • z = 0 := fun z => Subtype.ext (mem_torsionBy.1 z.2)
  let a' : N := ⟨a, mem_torsionBy.2 hk⟩
  have h1 : scalarIota p N a' = 0 := by
    apply hinj
    rw [map_zero]
    exact h
  have h2 := (scalarExt_iota_bijective p k hN).1 (h1.trans (map_zero _).symm)
  exact congrArg Subtype.val h2

theorem scalarExt_mem_torsion_of_iota_eq_zero (g : G) (h : scalarIota p G g = 0) : g ∈
    torsion G := by
  by_contra hg
  rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_zsmul_eq_zero] at hg
  push Not at hg
  let f : ℤ →ₗ[ℤ] G := LinearMap.toSpanSingleton ℤ G g
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    by_contra hm0
    exact hg m hm0 (by simpa [f] using hm)
  have hinj : Function.Injective (f.lTensor ℤ_[p]) :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf
  have h1 : f.lTensor ℤ_[p] ((1 : ℤ_[p]) ⊗ₜ[ℤ] (1 : ℤ)) = f.lTensor ℤ_[p] 0 := by
    rw [LinearMap.lTensor_tmul, map_zero]
    simpa [f, scalarIota_apply] using h
  have h2 := hinj h1
  have h3 := congrArg (TensorProduct.rid ℤ ℤ_[p]) h2
  simp at h3

/-- `M_p(G)` is spanned by `ι(G)` as an `O`-module. -/
theorem span_range_scalarIota : Submodule.span ℤ_[p] (Set.range (scalarIota p G)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine TensorProduct.inductionOn x ?_ ?_
  · intro c g
    have : c ⊗ₜ[ℤ] g = c • scalarIota p G g := by
      rw [scalarIota_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨g, rfl⟩)
  · intro y z hy hz
    exact add_mem hy hz

/-- `M_p(G)` is a countably generated `O`-module (for countable `G`). -/
theorem exists_countable_span_eq_top [Countable G] :
    ∃ s : Set (ScalarExt p G), s.Countable ∧ Submodule.span ℤ_[p] s = ⊤ :=
  ⟨Set.range (scalarIota p G), Set.countable_range _, span_range_scalarIota p G⟩

/-! ### (a) The kernel of `ι`, and the embedding of `G_(p)` -/

/-- `ι g = 0` iff `g` has finite order prime to `p`. -/
theorem scalarIota_eq_zero_iff (g : G) : scalarIota p G g = 0 ↔ ∃ n : ℕ, ¬ p ∣ n ∧ n • g = 0 := by
  constructor
  · intro h
    obtain ⟨n, hn, hng⟩ := mem_torsion.1 (scalarExt_mem_torsion_of_iota_eq_zero p G g h)
    obtain ⟨e, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p
        (Fact.out : p.Prime).ne_one
    refine ⟨m, hpm, ?_⟩
    apply scalarExt_eq_zero_of_pow_smul_eq_zero p G e
    · rw [smul_smul]; exact hng
    · rw [scalarExt_iota_nsmul, h, smul_zero]
  · rintro ⟨n, hn, hng⟩
    have h1 : (n : ℤ_[p]) • scalarIota p G g = 0 := by
      rw [← scalarExt_iota_nsmul, hng, map_zero]
    exact ((scalarExt_isUnit_natCast p hn).smul_eq_zero).1 h1

/-- (a) The kernel of `ι` is `⊕_{q ≠ p} T_q(G)`. -/
theorem ker_scalarIota :
    (scalarIota p G).ker = ⨆ (q : ℕ) (_ : q.Prime) (_ : q ≠ p), primary G q := by
  have hmem : ∀ q : ℕ, q.Prime → q ≠ p →
      primary G q ≤ ⨆ (q : ℕ) (_ : q.Prime) (_ : q ≠ p), primary G q :=
    fun q hq hqp => le_iSup_of_le q (le_iSup_of_le hq (le_iSup_of_le hqp le_rfl))
  have key : ∀ n : ℕ, n ≠ 0 → ¬ p ∣ n → ∀ g : G, n • g = 0 →
      g ∈ ⨆ (q : ℕ) (_ : q.Prime) (_ : q ≠ p), primary G q := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn hpn g hg
      by_cases hn1 : n = 1
      · subst hn1; rw [one_smul] at hg; rw [hg]; exact zero_mem _
      obtain ⟨q, hq, hqn⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ n :=
        ⟨Nat.minFac n, Nat.minFac_prime hn1, Nat.minFac_dvd n⟩
      have hqp : q ≠ p := fun h => hpn (h ▸ hqn)
      obtain ⟨e, m, hqm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.ne_one
      have he : e ≠ 0 := by
        rintro rfl
        exact hqm (by simpa using hqn)
      have hm0 : m ≠ 0 := fun h => hn (by simp [h])
      have hpm : ¬ p ∣ m := fun h => hpn (dvd_mul_of_dvd_right h _)
      have hlt : m < q ^ e * m := by
        have : 1 < q ^ e := Nat.one_lt_pow he hq.one_lt
        nlinarith [Nat.pos_of_ne_zero hm0]
      have hcop : IsCoprime ((q ^ e : ℕ) : ℤ) (m : ℤ) := by
        rw [Nat.isCoprime_iff_coprime]
        exact Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq).2 hqm)
      obtain ⟨u, v, huv⟩ := hcop
      have h1 : m • g ∈ primary G q := by
        rw [mem_primary]; exact ⟨e, by rw [smul_smul]; exact hg⟩
      have h2 : (q ^ e) • g ∈ ⨆ (q : ℕ) (_ : q.Prime) (_ : q ≠ p), primary G q :=
        ih m hlt hm0 hpm _ (by rw [smul_smul, mul_comm]; exact hg)
      have : g = u • ((q ^ e) • g) + v • (m • g) := by
        conv_lhs => rw [← one_smul ℤ g, ← huv]
        rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
      rw [this]
      exact add_mem (AddSubgroup.zsmul_mem _ h2 _) (AddSubgroup.zsmul_mem _ (hmem q hq hqp h1) _)
  apply le_antisymm
  · intro g hg
    obtain ⟨n, hn, hng⟩ := (scalarIota_eq_zero_iff p G g).1 hg
    have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero p)
    exact key n hn0 hn g hng
  · refine iSup_le fun q => iSup_le fun hq => iSup_le fun hqp => ?_
    intro g hg
    obtain ⟨k, hk⟩ := mem_primary.1 hg
    rw [AddMonoidHom.mem_ker, scalarIota_eq_zero_iff]
    refine ⟨q ^ k, ?_, hk⟩
    intro h
    exact hqp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq).1
      ((Fact.out : p.Prime).dvd_of_dvd_pow h)).symm

/-- (a) `ι` induces an embedding of `G_(p)` into `M`: an injective additive map `j` with
`s • j(g/s) = ι g` for every `g ∈ G` and every integer `s` prime to `p`. -/
theorem exists_locEmb : ∃ j : Loc p G →+ ScalarExt p G, Function.Injective j ∧
    ∀ (g : G) (s : primeToP p), (s : ℤ) • j (LocalizedModule.mk g s) = scalarIota p G g := by
  let ι' : G →ₗ[ℤ] ScalarExt p G := (scalarIota p G).toIntLinearMap
  have hu : ∀ s : primeToP p, IsUnit ((algebraMap ℤ (Module.End ℤ (ScalarExt p G))) s) := by
    intro s
    rw [Module.End.isUnit_iff]
    obtain ⟨v, hv⟩ := scalarExt_isUnit_intCast p s.2
    constructor
    · intro x y hxy
      simp only [Module.algebraMap_end_apply] at hxy
      rw [← Int.cast_smul_eq_zsmul ℤ_[p], ← Int.cast_smul_eq_zsmul ℤ_[p]] at hxy
      rw [← hv] at hxy
      exact (v.isUnit.smul_left_cancel).1 hxy
    · intro y
      refine ⟨((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • y, ?_⟩
      simp only [Module.algebraMap_end_apply]
      rw [← Int.cast_smul_eq_zsmul ℤ_[p], ← hv, smul_smul, Units.mul_inv, one_smul]
  have hmk : ∀ (g : G) (s : primeToP p),
      (s : ℤ) • LocalizedModule.lift (primeToP p) ι' hu (LocalizedModule.mk g s) =
          scalarIota p G g := by
    intro g s
    rw [LocalizedModule.lift_mk]
    have := congrArg (fun F : Module.End ℤ (ScalarExt p G) => F (scalarIota p G g))
        (hu s).mul_val_inv
    simp only [mul_apply_eq_comp, Module.algebraMap_end_apply, one_apply_eq_self] at this
    exact this
  refine ⟨(LocalizedModule.lift (primeToP p) ι' hu).toAddMonoidHom, ?_, hmk⟩
  rw [injective_iff_map_eq_zero]
  intro y hy
  induction y using LocalizedModule.induction_on with
  | h g s =>
    have h0 : scalarIota p G g = 0 := by
      rw [← hmk g s]
      exact (by simpa using congrArg (fun z => (s : ℤ) • z) hy : _)
    obtain ⟨n, hn, hng⟩ := (scalarIota_eq_zero_iff p G g).1 h0
    rw [← LocalizedModule.zero_mk (1 : primeToP p), LocalizedModule.mk_eq]
    refine ⟨⟨(n : ℤ), ?_⟩, ?_⟩
    · rw [mem_primeToP]; exact_mod_cast hn
    · simp only [smul_zero]
      show (n : ℤ) • (1 : primeToP p) • g = 0
      simp [hng]

/-- The embedding `G_(p) → M_p(G)` induced by `ι` (`exists_locEmb`). -/
noncomputable def locEmb : Loc p G →+ ScalarExt p G :=
  (exists_locEmb p G).choose

theorem locEmb_injective : Function.Injective (locEmb p G) :=
  (exists_locEmb p G).choose_spec.1

theorem smul_locEmb_mk (g : G) (s : primeToP p) :
    (s : ℤ) • locEmb p G (LocalizedModule.mk g s) = scalarIota p G g :=
  (exists_locEmb p G).choose_spec.2 g s

/-- `x/1 ↦ ι x`. -/
theorem locEmb_mk_one (g : G) : locEmb p G (LocalizedModule.mk g 1) = scalarIota p G g := by
  simpa using smul_locEmb_mk p G g 1

/-! ### (b) The torsion of `M` -/

/-- (b) `T(M) = ι(T_p(G))`. -/
theorem torsion_scalarExt : torsion (ScalarExt p G) = (primary G p).map (scalarIota p G) := by
  ext x
  rw [torsion_eq_primary_of_padic p (ScalarExt p G), AddSubgroup.mem_map]
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := mem_primary.1 hx
    obtain ⟨a, ha, rfl⟩ := scalarExt_exists_of_pow_smul_eq_zero p G k x hk
    exact ⟨a, mem_primary.2 ⟨k, ha⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨k, hk⟩ := mem_primary.1 ha
    exact mem_primary.2 ⟨k, by rw [← map_nsmul, hk, map_zero]⟩

/-- (b) `ι` restricts to an isomorphism `T_p(G) ≅ T(M)`. -/
theorem exists_primaryEquiv : ∃ e : primary G p ≃+ torsion (ScalarExt p G),
    ∀ x : primary G p, (e x : ScalarExt p G) = scalarIota p G x := by
  have hmem : ∀ x : primary G p, scalarIota p G (x : G) ∈ torsion (ScalarExt p G) := fun x => by
    rw [torsion_scalarExt]; exact ⟨x, x.2, rfl⟩
  let φ : primary G p →+ torsion (ScalarExt p G) :=
    ((scalarIota p G).comp (primary G p).subtype).codRestrict _ hmem
  have hφ : Function.Bijective φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have h0 : scalarIota p G (x : G) = 0 := congrArg Subtype.val hx
      obtain ⟨k, hk⟩ := mem_primary.1 x.2
      exact Subtype.ext (scalarExt_eq_zero_of_pow_smul_eq_zero p G k _ hk h0)
    · rintro ⟨y, hy⟩
      rw [torsion_scalarExt] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      exact ⟨⟨a, ha⟩, rfl⟩
  exact ⟨AddEquiv.ofBijective φ hφ, fun x => rfl⟩

/-! ### (e), (f) Flatness and right exactness -/

/-- (e) `Rel_p(ā) = {c ∈ O^m : ∑ cᵢ ι(aᵢ) = 0}` is the `O`-span of the integer relations of `ā`
(flatness of `ℤ_p` over `ℤ`). -/
theorem ker_linearCombination_scalarIota {m : ℕ} (a : Fin m → G) :
    LinearMap.ker (Fintype.linearCombination ℤ_[p] (fun i => scalarIota p G (a i))) =
      Submodule.span ℤ_[p]
      ((fun k : Fin m → ℤ => fun i => (k i : ℤ_[p])) '' {k | ∑ i, k i • a i = 0}) := by
  classical
  let φ : (Fin m → ℤ) →ₗ[ℤ] G := Fintype.linearCombination ℤ a
  let L := Fintype.linearCombination ℤ_[p] (fun i => scalarIota p G (a i))
  let τ := TensorProduct.piScalarRight ℤ ℤ_[p] ℤ_[p] (Fin m)
  have hτ : ∀ (c : ℤ_[p]) (k : Fin m → ℤ), τ (c ⊗ₜ[ℤ] k) = fun i => k i • c := fun c k => by
    rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  have hL : ∀ y, L (τ y) = φ.lTensor ℤ_[p] y := by
    intro y
    refine TensorProduct.inductionOn y ?_ ?_
    · intro c k
      rw [hτ, LinearMap.lTensor_tmul, Fintype.linearCombination_apply]
      simp only [φ, Fintype.linearCombination_apply, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [scalarIota_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul]
    · intro y z hy hz
      rw [map_add, map_add, hy, hz, map_add]
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := τ.surjective x
    rw [LinearMap.mem_ker, hL] at hx
    have hex := Module.Flat.lTensor_exact ℤ_[p] (LinearMap.exact_subtype_ker_map φ)
    obtain ⟨z, rfl⟩ := (hex y).1 hx
    clear hx hL
    refine TensorProduct.inductionOn z ?_ ?_
    · rintro c ⟨k, hk⟩
      rw [LinearMap.lTensor_tmul]
      have : τ (c ⊗ₜ[ℤ] k) = c • (fun i => (k i : ℤ_[p])) := by
        rw [hτ]; funext i; simp [mul_comm]
      show τ (c ⊗ₜ[ℤ] k) ∈ _
      rw [this]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, hk, rfl⟩)
    · intro y z hy hz
      rw [map_add, map_add]
      exact add_mem hy hz
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Fintype.linearCombination_apply]
    have : ∑ i, (k i : ℤ_[p]) • scalarIota p G (a i) = scalarIota p G (∑ i, k i • a i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (scalarExt_iota_zsmul p G (k i) (a i)).symm
    rw [this]
    have hk' : ∑ i, k i • a i = 0 := hk
    rw [hk', map_zero]

/-- (f) `M_p(G/H) ≅ M_p(G)/O·ι(H)`, compatible with `ι` (right exactness of `ℤ_p ⊗ _`). -/
theorem exists_quotientEquiv (H : AddSubgroup G) :
    ∃ e : ScalarExt p (G ⧸ H) ≃ₗ[ℤ_[p]] ScalarExt p G ⧸
    Submodule.span ℤ_[p] (scalarIota p G '' (H : Set G)),
      ∀ g : G, e (scalarIota p (G ⧸ H) (g : G ⧸ H)) = Submodule.Quotient.mk (scalarIota p G g) := by
  let ιH : H →ₗ[ℤ] G := H.subtype.toIntLinearMap
  let π : G →ₗ[ℤ] G ⧸ H := (QuotientAddGroup.mk' H).toIntLinearMap
  let T : ScalarExt p G →ₗ[ℤ_[p]] ScalarExt p (G ⧸ H) := π.baseChange ℤ_[p]
  have hπ : Function.Surjective π := QuotientAddGroup.mk_surjective
  have hT : Function.Surjective T := LinearMap.lTensor_surjective ℤ_[p] hπ
  have hex : Function.Exact ιH π := by
    intro y
    constructor
    · intro h
      exact ⟨⟨y, (QuotientAddGroup.eq_zero_iff y).1 h⟩, rfl⟩
    · rintro ⟨⟨z, hz⟩, rfl⟩
      exact (QuotientAddGroup.eq_zero_iff z).2 hz
  have hex' := Module.Flat.lTensor_exact ℤ_[p] hex
  have hT_iota : ∀ g : G, T (scalarIota p G g) = scalarIota p (G ⧸ H) (g : G ⧸ H) := fun g => rfl
  have hker : LinearMap.ker T = Submodule.span ℤ_[p] (scalarIota p G '' (H : Set G)) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨z, rfl⟩ := (hex' x).1 hx
      clear hx
      refine TensorProduct.inductionOn z ?_ ?_
      · intro c h
        have : (ιH.lTensor ℤ_[p]) (c ⊗ₜ[ℤ] h) = c • scalarIota p G (h : G) := by
          rw [LinearMap.lTensor_tmul, scalarIota_apply, TensorProduct.smul_tmul', smul_eq_mul,
              mul_one]
          rfl
        rw [this]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨h, h.2, rfl⟩)
      · intro y z hy hz
        rw [map_add]
        exact add_mem hy hz
    · rw [Submodule.span_le]
      rintro _ ⟨h, hh, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hT_iota, scalarIota_apply]
      have : ((h : G ⧸ H)) = 0 := (QuotientAddGroup.eq_zero_iff h).2 hh
      rw [this, TensorProduct.tmul_zero]
  let e : ScalarExt p (G ⧸ H) ≃ₗ[ℤ_[p]] ScalarExt p G ⧸
      Submodule.span ℤ_[p] (scalarIota p G '' (H : Set G)) :=
    ((LinearMap.quotKerEquivOfSurjective T hT).symm).trans (Submodule.quotEquivOfEq _ _ hker)
  refine ⟨e, fun g => ?_⟩
  rw [← hT_iota]
  show (Submodule.quotEquivOfEq _ _ hker)
      ((T.quotKerEquivOfSurjective hT).symm (T (scalarIota p G g))) = _
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

end Basic

section Basis

variable (p : ℕ) [Fact p.Prime] {G : Type u} [AddCommGroup G] {r : ℕ} {b : Fin r → G}

/-! ### (c) The free submodule `OF`, and `q_M` -/

/-! #### Helpers for the rational basis -/

theorem scalarExt_exists_coord_aux (hb : IsRationalBasis b) :
    ∃ f : ScalarExt p G →ₗ[ℤ_[p]] (Fin r → ℚ_[p]),
      ∀ g : G, f (scalarIota p G g) = fun i => ((coord hb g i : ℚ) : ℚ_[p]) := by
  let φ0 : G →+ (Fin r → ℚ_[p]) :=
    AddMonoidHom.mk' (fun g i => ((coord hb g i : ℚ) : ℚ_[p])) (by intro g h; funext i; simp)
  refine ⟨LinearMap.liftBaseChange ℤ_[p] φ0.toIntLinearMap, fun g => ?_⟩
  rw [scalarIota_apply, LinearMap.liftBaseChange_tmul, one_smul]
  rfl

theorem scalarExt_coord_sum (hb : IsRationalBasis b) (f : ScalarExt p G →ₗ[ℤ_[p]] (Fin r → ℚ_[p]))
    (hf : ∀ g : G, f (scalarIota p G g) = fun i => ((coord hb g i : ℚ) : ℚ_[p]))
    (c : Fin r → ℤ_[p]) : f (∑ i, c i • scalarIota p G (b i)) = fun j =>
    ((c j : ℤ_[p]) : ℚ_[p]) := by
  classical
  rw [map_sum]
  funext j
  simp only [map_smul, hf, coord_basis hb, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single j]
  · simp [Algebra.smul_def]
  · intro i _ hij
    simp [Pi.single_apply, hij.symm]
  · simp

theorem scalarExt_iota_mem_span_of_mem_closure (hb : IsRationalBasis b) {h : G}
    (hh : h ∈ AddSubgroup.closure (Set.range b)) :
    scalarIota p G h ∈ Submodule.span ℤ_[p] (Set.range fun i => scalarIota p G (b i)) := by
  induction hh using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

theorem scalarExt_decomp (hb : IsRationalBasis b) (g : G) :
    ∃ e m : ℕ, ¬ p ∣ m ∧ (p ^ e) • (m • g) ∈ AddSubgroup.closure (Set.range b) := by
  obtain ⟨n, hn, hF⟩ := hb.2 g
  obtain ⟨e, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p (Fact.out : p.Prime).ne_one
  exact ⟨e, m, hpm, by rwa [smul_smul]⟩

theorem scalarExt_tmul_eq (hb : IsRationalBasis b) (c : ℤ_[p]) (g : G) :
    ∃ (g' : G) (d : ℤ_[p]) (h : G), h ∈ AddSubgroup.closure (Set.range b) ∧
      c ⊗ₜ[ℤ] g = scalarIota p G g' + d • scalarIota p G h := by
  obtain ⟨e, m, hm, hF⟩ := scalarExt_decomp p hb g
  obtain ⟨w, hw⟩ := (scalarExt_isUnit_natCast p hm).exists_right_inv
  have hc : c ⊗ₜ[ℤ] g = (w * c) ⊗ₜ[ℤ] (m • g) := by
    rw [← TensorProduct.smul_tmul, nsmul_eq_mul, ← mul_assoc, hw, one_mul]
  have h1 := PadicInt.appr_spec e (w * c)
  rw [Ideal.mem_span_singleton'] at h1
  obtain ⟨d, hd⟩ := h1
  obtain ⟨a, ha⟩ : ∃ a : ℕ, w * c = (a : ℤ_[p]) + d * ((p ^ e : ℕ) : ℤ_[p]) :=
    ⟨(w * c).appr e, by push_cast; rw [hd]; ring⟩
  refine ⟨a • (m • g), d, (p ^ e) • (m • g), hF, ?_⟩
  rw [hc, ha, TensorProduct.add_tmul, map_nsmul, scalarIota_apply, scalarIota_apply]
  congr 1
  · rw [TensorProduct.smul_tmul', nsmul_eq_mul, mul_one]
  · rw [← nsmul_eq_mul', TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem scalarExt_rat_aux (c : ℤ_[p]) (r : ℚ) (h : ((c : ℤ_[p]) : ℚ_[p]) = (r : ℚ_[p])) :
    ∃ a s : ℤ, s ∈ primeToP p ∧ (s : ℤ_[p]) * c = a := by
  have hn : ‖(r : ℚ_[p])‖ ≤ 1 := by
    rw [← h, ← PadicInt.norm_def]; exact PadicInt.norm_le_one c
  have hu := PadicInt.isUnit_den r hn
  refine ⟨r.num, (r.den : ℤ), ?_, ?_⟩
  · rw [mem_primeToP]
    intro hdvd
    have h1 := (PadicInt.norm_int_lt_one_iff_dvd (p := p) (r.den : ℤ)).2 hdvd
    have h2 := PadicInt.isUnit_iff.1 hu
    simp at h1 h2
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 h2 h1
  · apply PadicInt.ext
    have h3 : ((r.den : ℚ_[p])) * (r : ℚ_[p]) = (r.num : ℚ_[p]) := by
      have := Rat.mul_den_eq_num r
      have h4 : (((r * r.den : ℚ)) : ℚ_[p]) = (r.num : ℚ_[p]) := by rw [this]; simp
      rw [← h4]; push_cast; ring
    simpa [h] using h3


/-- (c) `OF = ∑ O bᵢ` is free with basis `b̄`: the `ι bᵢ` are `O`-linearly independent. -/
theorem linearIndependent_scalarIota (hb : IsRationalBasis b) :
    LinearIndependent ℤ_[p] (fun i => scalarIota p G (b i)) := by
  obtain ⟨f, hf⟩ := scalarExt_exists_coord_aux p hb
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h1 := congrFun (scalarExt_coord_sum p hb f hf c) j
  rw [hc, map_zero] at h1
  have h2 : ((c j : ℤ_[p]) : ℚ_[p]) = 0 := h1.symm
  exact PadicInt.ext (by simpa using h2)

/-- (c) `M/OF ≅ (G/F)_p`, with `F = ⟨b̄⟩`. -/
theorem nonempty_quotient_span_equiv (hb : IsRationalBasis b) :
    Nonempty ((ScalarExt p G ⧸ Submodule.span ℤ_[p] (Set.range fun i => scalarIota p G (b i))) ≃+
      primary (G ⧸ AddSubgroup.closure (Set.range b)) p) := by
  let F := AddSubgroup.closure (Set.range b)
  obtain ⟨e, he⟩ := exists_quotientEquiv p G F
  have hspan : Submodule.span ℤ_[p] (scalarIota p G '' (F : Set G)) =
      Submodule.span ℤ_[p] (Set.range fun i => scalarIota p G (b i)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨h, hh, rfl⟩
      exact scalarExt_iota_mem_span_of_mem_closure p hb hh
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨b i, AddSubgroup.subset_closure ⟨i, rfl⟩, rfl⟩
  have htors : torsion (ScalarExt p (G ⧸ F)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine TensorProduct.inductionOn x ?_ ?_
    · intro c a
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨n, hn, hF⟩ := hb.2 g
      rw [mem_torsion]
      refine ⟨n, Nat.pos_of_ne_zero hn, ?_⟩
      rw [← TensorProduct.tmul_smul]
      have : n • (g : G ⧸ F) = 0 := by
        rw [← QuotientAddGroup.mk_nsmul]
        exact (QuotientAddGroup.eq_zero_iff _).2 hF
      rw [this, TensorProduct.tmul_zero]
    · intro y z hy hz
      exact add_mem hy hz
  obtain ⟨e2, he2⟩ := exists_primaryEquiv p (G ⧸ F)
  let e3 : ScalarExt p (G ⧸ F) ≃+ torsion (ScalarExt p (G ⧸ F)) :=
    AddSubgroup.topEquiv.symm.trans (AddEquiv.addSubgroupCongr htors.symm)
  exact ⟨(((Submodule.quotEquivOfEq _ _ hspan.symm).toAddEquiv.trans e.symm.toAddEquiv).trans
      e3).trans
    e2.symm⟩

/-- (c) `M/OF` is a `p`-group. -/
theorem exists_pow_smul_mem_span (hb : IsRationalBasis b) (x : ScalarExt p G) :
    ∃ k : ℕ, ((p : ℤ_[p]) ^ k) • x ∈
    Submodule.span ℤ_[p] (Set.range fun i => scalarIota p G (b i)) := by
  set S := Submodule.span ℤ_[p] (Set.range fun i => scalarIota p G (b i)) with hS
  refine TensorProduct.inductionOn x ?_ ?_
  · intro c g
    obtain ⟨e, m, hm, hF⟩ := scalarExt_decomp p hb g
    obtain ⟨w, hw⟩ := (scalarExt_isUnit_natCast p hm).exists_right_inv
    refine ⟨e, ?_⟩
    have h1 : ((p : ℤ_[p]) ^ e) • (c ⊗ₜ[ℤ] g) = (c * w) • scalarIota p G ((p ^ e) • (m • g)) := by
      rw [scalarIota_apply, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
          smul_eq_mul, mul_one]
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul]
      congr 1
      simp only [nsmul_eq_mul]
      push_cast
      linear_combination (-((p : ℤ_[p]) ^ e * c)) * hw
    rw [h1]
    exact Submodule.smul_mem _ _ (scalarExt_iota_mem_span_of_mem_closure p hb hF)
  · intro y z ⟨k1, hy⟩ ⟨k2, hz⟩
    refine ⟨k1 + k2, ?_⟩
    have e1 : ((p : ℤ_[p]) ^ (k1 + k2)) • y = ((p : ℤ_[p]) ^ k2) • (((p : ℤ_[p]) ^ k1) • y) := by
      rw [← mul_smul, pow_add, mul_comm]
    have e2 : ((p : ℤ_[p]) ^ (k1 + k2)) • z = ((p : ℤ_[p]) ^ k1) • (((p : ℤ_[p]) ^ k2) • z) := by
      rw [← mul_smul, pow_add]
    rw [smul_add, e1, e2]
    exact add_mem (S.smul_mem _ hy) (S.smul_mem _ hz)

/-- (c), as used later: if an `O`-submodule `S` contains `ι b̄`, then `M/S` is a torsion
`O`-module. -/
theorem isTorsion_quotient (hb : IsRationalBasis b) {S : Submodule ℤ_[p] (ScalarExt p G)}
    (hS : ∀ i, scalarIota p G (b i) ∈ S) : Module.IsTorsion ℤ_[p] (ScalarExt p G ⧸ S) := by
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨k, hk⟩ := exists_pow_smul_mem_span p hb y
  have hle : Submodule.span ℤ_[p] (Set.range fun i => scalarIota p G (b i)) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hS i
  refine ⟨⟨(p : ℤ_[p]) ^ k, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (NeZero.ne _))⟩, ?_⟩
  show ((p : ℤ_[p]) ^ k) • (Submodule.Quotient.mk y : ScalarExt p G ⧸ S) = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact hle hk

/-- (c) `q_M = id ⊗ q` exists: an `O`-linear map `M → ℚ_p^r` with `q_M(ι g) = q(g)`. -/
theorem exists_scalarCoord (hb : IsRationalBasis b) :
    ∃ f : ScalarExt p G →ₗ[ℤ_[p]] (Fin r → ℚ_[p]),
      ∀ g : G, f (scalarIota p G g) = fun i => ((coord hb g i : ℚ) : ℚ_[p]) :=
  scalarExt_exists_coord_aux p hb

/-- `q_M = id ⊗ q : M → ℚ_p^r` (`exists_scalarCoord`). -/
noncomputable def scalarCoord (hb : IsRationalBasis b) : ScalarExt p G →ₗ[ℤ_[p]] (Fin r → ℚ_[p]) :=
  (exists_scalarCoord p hb).choose

theorem scalarCoord_iota (hb : IsRationalBasis b) (g : G) :
    scalarCoord p hb (scalarIota p G g) = fun i => ((coord hb g i : ℚ) : ℚ_[p]) :=
  (exists_scalarCoord p hb).choose_spec g

/-- (c) The kernel of `q_M` is `T(M)`. -/
theorem scalarCoord_eq_zero_iff (hb : IsRationalBasis b) (x : ScalarExt p G) :
    scalarCoord p hb x = 0 ↔ x ∈ torsion (ScalarExt p G) := by
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := exists_pow_smul_mem_span p hb x
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).1 hk
    have h1 := scalarExt_coord_sum p hb (scalarCoord p hb) (scalarCoord_iota p hb) c
    rw [hc, map_smul, hx, smul_zero] at h1
    have hc0 : ∀ j, c j = 0 := fun j => by
      have := congrFun h1 j
      exact PadicInt.ext (by simpa using this.symm)
    rw [mem_torsion_iff_padic (p := p)]
    refine ⟨(p : ℤ_[p]) ^ k, pow_ne_zero _ (NeZero.ne _), ?_⟩
    rw [← hc]
    simp [hc0]
  · intro hx
    obtain ⟨c, hc, hcx⟩ := (mem_torsion_iff_padic (p := p)).1 hx
    have h1 : c • scalarCoord p hb x = 0 := by rw [← map_smul, hcx, map_zero]
    funext j
    have h2 := congrFun h1 j
    simp only [Pi.smul_apply, Algebra.smul_def, Pi.zero_apply] at h2
    have hc' : ((c : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun h => hc (PadicInt.ext (by simpa using h))
    exact (mul_eq_zero.1 h2).resolve_left hc'

/-- (c) `q_M` extends `q` on `G_(p)`: `q_M(g/s) = q(g)/s`. -/
theorem scalarCoord_locEmb (hb : IsRationalBasis b) (g : G) (s : primeToP p) :
    scalarCoord p hb (locEmb p G (LocalizedModule.mk g s)) =
      fun i => ((coord hb g i / (s : ℤ) : ℚ) : ℚ_[p]) := by
  have h1 := congrArg (scalarCoord p hb) (smul_locEmb_mk p G g s)
  rw [← Int.cast_smul_eq_zsmul ℤ_[p], map_smul, scalarCoord_iota] at h1
  have hs : (((s : ℤ) : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
    intro h
    have h' : ((s : ℤ) : ℤ_[p]) = 0 := PadicInt.ext (by simpa using h)
    have := (scalarExt_isUnit_intCast p s.2).ne_zero
    exact this h'
  funext i
  have h2 := congrFun h1 i
  simp only [Pi.smul_apply, Algebra.smul_def] at h2
  have h3 : (((s : ℤ) : ℚ_[p])) ≠ 0 := by simpa using hs
  push_cast
  rw [eq_div_iff (by exact_mod_cast h3), mul_comm]
  simpa using h2

/-! ### (d) Descent -/

theorem scalarExt_exists_sub_mem (hb : IsRationalBasis b) (x : ScalarExt p G) :
    ∃ g : G, x - scalarIota p G g ∈
    Submodule.span ℤ_[p] (Set.range fun i => scalarIota p G (b i)) := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro c g
    obtain ⟨g', d, h, hh, e⟩ := scalarExt_tmul_eq p hb c g
    refine ⟨g', ?_⟩
    rw [e, add_sub_cancel_left]
    exact Submodule.smul_mem _ d (scalarExt_iota_mem_span_of_mem_closure p hb hh)
  · rintro y z ⟨g1, h1⟩ ⟨g2, h2⟩
    refine ⟨g1 + g2, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact add_mem h1 h2

theorem scalarExt_smul_eq_zero {c : ℤ_[p]} (hc : c ≠ 0) {v : Fin r → ℚ_[p]} (h : c • v = 0) : v =
    0 := by
  funext j
  have h2 := congrFun h j
  simp only [Pi.smul_apply, Algebra.smul_def, Pi.zero_apply] at h2
  have hc' : ((c : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun h => hc (PadicInt.ext (by simpa using h))
  exact (mul_eq_zero.1 h2).resolve_left hc'

theorem scalarExt_scalarCoord_equiv (hb : IsRationalBasis b) {G' : Type u} [AddCommGroup G']
    {b' : Fin r → G'} (hb' : IsRationalBasis b') (Φ : ScalarExt p G ≃ₗ[ℤ_[p]] ScalarExt p G')
    (hΦ : ∀ i, Φ (scalarIota p G (b i)) = scalarIota p G' (b' i)) (x : ScalarExt p G) :
    scalarCoord p hb' (Φ x) = scalarCoord p hb x := by
  obtain ⟨k, hk⟩ := exists_pow_smul_mem_span p hb x
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).1 hk
  have h1 := scalarExt_coord_sum p hb (scalarCoord p hb) (scalarCoord_iota p hb) c
  have h2 := scalarExt_coord_sum p hb' (scalarCoord p hb') (scalarCoord_iota p hb') c
  have h3 : Φ (∑ i, c i • scalarIota p G (b i)) = ∑ i, c i • scalarIota p G' (b' i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hΦ]
  rw [← h3, hc, map_smul] at h2
  rw [hc, map_smul] at h1
  rw [← h1, map_smul] at h2
  rw [← sub_eq_zero]
  apply scalarExt_smul_eq_zero p (c := (p : ℤ_[p]) ^ k) (pow_ne_zero _ (NeZero.ne _))
  rw [smul_sub, h2, sub_self]

/-- (d) `G_(p) = {x ∈ M : q_M(x) ∈ ℚ^r}`. -/
theorem range_locEmb (hb : IsRationalBasis b) :
    Set.range (locEmb p G) =
    {x | ∃ v : Fin r → ℚ, scalarCoord p hb x = fun i => (v i : ℚ_[p])} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    induction y using LocalizedModule.induction_on with
    | h g s => exact ⟨fun i => coord hb g i / (s : ℤ), scalarCoord_locEmb p hb g s⟩
  · rintro ⟨v, hv⟩
    obtain ⟨g, hg⟩ := scalarExt_exists_sub_mem p hb x
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).1 hg
    have h1 := scalarExt_coord_sum p hb (scalarCoord p hb) (scalarCoord_iota p hb) c
    rw [hc, map_sub, hv, scalarCoord_iota] at h1
    have hrat : ∀ j, ∃ a s : ℤ, s ∈ primeToP p ∧ (s : ℤ_[p]) * c j = a := fun j =>
      scalarExt_rat_aux p (c j) (v j - coord hb g j) (by
        have := congrFun h1 j
        simp only [Pi.sub_apply] at this
        push_cast
        exact this.symm)
    choose a s hs hsa using hrat
    have hx : x = scalarIota p G g + ∑ j, c j • scalarIota p G (b j) := by rw [hc]; abel
    suffices hx' : x ∈ (locEmb p G).range from hx'
    rw [hx]
    refine add_mem (AddMonoidHom.mem_range.2 ⟨LocalizedModule.mk g 1, locEmb_mk_one p G g⟩)
      (sum_mem fun j _ => AddMonoidHom.mem_range.2 ?_)
    refine ⟨LocalizedModule.mk (a j • b j) ⟨s j, hs j⟩, ?_⟩
    have h2 := smul_locEmb_mk p G (a j • b j) ⟨s j, hs j⟩
    have h3 : ((s j : ℤ) : ℤ_[p]) • (c j • scalarIota p G (b j)) = scalarIota p G (a j • b j) := by
      rw [smul_smul, hsa, scalarExt_iota_zsmul]
    apply (scalarExt_isUnit_intCast p (hs j)).smul_left_cancel.1
    rw [h3, Int.cast_smul_eq_zsmul ℤ_[p]]
    exact h2

/-- (d) An `O`-isomorphism `Φ : M_p(G) → M_p(G')` with `Φ(b̄) = b̄'` restricts to an isomorphism
`G_(p) → G'_(p)`. -/
theorem scalarExt_locEmb_equiv_mem (hb : IsRationalBasis b) {G' : Type u} [AddCommGroup G']
    {b' : Fin r → G'} (hb' : IsRationalBasis b') (Φ : ScalarExt p G ≃ₗ[ℤ_[p]] ScalarExt p G')
    (hΦ : ∀ i, Φ (scalarIota p G (b i)) = scalarIota p G' (b' i)) (y : Loc p G) :
    ∃ y' : Loc p G', locEmb p G' y' = Φ (locEmb p G y) := by
  have h1 : locEmb p G y ∈ Set.range (locEmb p G) := ⟨y, rfl⟩
  rw [range_locEmb p hb] at h1
  obtain ⟨v, hv⟩ := h1
  have : Φ (locEmb p G y) ∈ Set.range (locEmb p G') := by
    rw [range_locEmb p hb']
    exact ⟨v, by rw [scalarExt_scalarCoord_equiv p hb hb' Φ hΦ]; exact hv⟩
  exact this

theorem exists_locEquiv (hb : IsRationalBasis b) {G' : Type u} [AddCommGroup G'] {b' : Fin r → G'}
    (hb' : IsRationalBasis b') (Φ : ScalarExt p G ≃ₗ[ℤ_[p]] ScalarExt p G')
    (hΦ : ∀ i, Φ (scalarIota p G (b i)) = scalarIota p G' (b' i)) :
    ∃ g : Loc p G ≃+ Loc p G', ∀ y : Loc p G, locEmb p G' (g y) = Φ (locEmb p G y) := by
  have hΦ' : ∀ i, Φ.symm (scalarIota p G' (b' i)) = scalarIota p G (b i) := fun i => by
    rw [LinearEquiv.symm_apply_eq, hΦ]
  choose g0 hg0 using scalarExt_locEmb_equiv_mem p hb hb' Φ hΦ
  have hadd : ∀ y z, g0 (y + z) = g0 y + g0 z := fun y z =>
    locEmb_injective p G' (by rw [hg0, map_add, map_add, map_add, hg0, hg0])
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' g0 hadd) ⟨?_, ?_⟩, fun y => hg0 y⟩
  · intro y z h
    apply locEmb_injective p G
    apply Φ.injective
    rw [← hg0, ← hg0]
    exact congrArg _ h
  · intro y'
    obtain ⟨y, hy⟩ := scalarExt_locEmb_equiv_mem p hb' hb Φ.symm hΦ' y'
    refine ⟨y, locEmb_injective p G' ?_⟩
    show locEmb p G' (g0 y) = locEmb p G' y'
    rw [hg0, hy]
    simp

end Basis

end AbelianCC
