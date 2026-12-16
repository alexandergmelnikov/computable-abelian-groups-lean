import AbelianCC.Algebra.PadicModules

/-!
# Ulm invariants and relative Ulm invariants (paper, §2.1 and §3.2.2: Lemmas `lem:Mheights` (a) and
`lem:ugf`)

Imports `PadicModules.lean`. Source: the paper, §2.1 ("Heights and Ulm invariants") and §3.2.2.

Dimensions. `fpDim p H K` is the `𝔽_p`-dimension (a cardinal, `Module.rank (ZMod p)`) of the
quotient of the group `H` by `(K ∩ H) + pH`. That quotient is killed by `p`, so it is an
`𝔽_p`-vector space; when `pH ⊆ K`, which holds in every use below, it is just `H/(K ∩ H)`
(`fpDim_eq_rank`), i.e. the paper's `dim_{𝔽_p} H/K` for `K ≤ H`.

| Paper | Here |
|---|---|
| `V_ξ = (p^ξ M)[p]` | `socleAt M p ξ` |
| `u_ξ(T) = dim (p^ξ T)[p] / (p^{ξ+1} T)[p]` | `ulmInv T p ξ` |
| `u_∞(T) = dim (p^∞ T)[p]` | `ulmInvInfty T p` |
| `S(ξ) = S ∩ p^ξ M` | `relAt S p ξ` |
| `S*(ξ) = {s ∈ S(ξ) : p s ∈ p^{ξ+2} M}` | `relStar S p ξ` |
| `g_ξ(S) = dim S*(ξ)/S(ξ+1)` | `gInv S p ξ` |
| `W_ξ(S) = (S + p^{ξ+1} M) ∩ V_ξ` | `relW S p ξ` |
| `f_ξ(M, S) = dim V_ξ / W_ξ(S)` (relative Ulm invariant) | `fInv S p ξ` |

The definitions are made for an arbitrary abelian group `G` and subgroup `S` (they use only the
group structure);
the paper uses them for `ℤ_p`-modules `M` and submodules `S`, where `T(M) = torsion M`
(`mem_torsion_iff_padic`).

Results.
* `lem:Mheights` (a), dimensions: `dim V_ξ/V_{ξ+1} = u_ξ(T)` (`ulmInv_torsion`) and
  `dim (p^∞ M)[p] = u_∞(T)` (`ulmInvInfty_torsion`), where `T` is the torsion subgroup; proved for
  any abelian group.
* `lem:ugf`: `u_ξ(T(M)) = g_ξ(S) + f_ξ(M, S)` for every subgroup `S`
  (`ulmInv_torsion_eq_gInv_add_fInv`, any abelian group); `g_ξ(S)` is finite for a finitely
  generated `ℤ_p`-submodule `S` (`gInv_lt_aleph0`); and a height-preserving isomorphism of finitely
  generated submodules preserves `f_ξ` when the Ulm invariants agree
  (`fInv_eq_of_heightPreserving`).
-/

namespace AbelianCC

universe u

/-! ## `𝔽_p`-dimensions of subquotients -/

section FpDim

variable {G : Type u} [AddCommGroup G] (p : ℕ)

/-- The quotient of the group `H` by `(K ∩ H) + pH`. It is killed by `p`; when `pH ⊆ K` it is
`H/(K ∩ H)`. -/
abbrev FpQuot (H K : AddSubgroup G) : Type u :=
  H ⧸ (K.addSubgroupOf H ⊔ pMul p (⊤ : AddSubgroup H))

/-- `FpQuot p H K` is killed by `p`, hence an `𝔽_p`-vector space. -/
instance (H K : AddSubgroup G) : Module (ZMod p) (FpQuot p H K) :=
  QuotientAddGroup.zmodModule fun x =>
      AddSubgroup.mem_sup_right (mem_pMul.2 ⟨x, AddSubgroup.mem_top x, rfl⟩)

/-- `fpDim p H K = dim_{𝔽_p} H / ((K ∩ H) + pH)`, a cardinal. When `pH ⊆ K` this is
`dim_{𝔽_p} H/(K ∩ H)` (`fpDim_eq_rank`). -/
noncomputable def fpDim (H K : AddSubgroup G) : Cardinal.{u} :=
  Module.rank (ZMod p) (FpQuot p H K)

/-- Membership in the subgroup killed in `FpQuot`: when `pH ⊆ K`, an element of `H` is in
`(K ∩ H) + pH` iff it is in `K`. -/
theorem mem_sup_pMul_iff (H K : AddSubgroup G) (hK : pMul p H ≤ K) (x : H) :
    x ∈ K.addSubgroupOf H ⊔ pMul p (⊤ : AddSubgroup H) ↔ (x : G) ∈ K := by
  constructor
  · intro hx
    have hle : K.addSubgroupOf H ⊔ pMul p (⊤ : AddSubgroup H) ≤ K.addSubgroupOf H := by
      refine sup_le le_rfl ?_
      intro y hy
      obtain ⟨z, -, rfl⟩ := mem_pMul.1 hy
      rw [AddSubgroup.mem_addSubgroupOf]
      exact hK (mem_pMul.2 ⟨z, z.2, rfl⟩)
    exact (AddSubgroup.mem_addSubgroupOf.1 (hle hx))
  · intro hx
    exact AddSubgroup.mem_sup_left (AddSubgroup.mem_addSubgroupOf.2 hx)

/-- Sanity check of the definition: when `pH ⊆ K`, `fpDim p H K` is the dimension of `H/(K ∩ H)` for
any `𝔽_p`-vector space structure on it (there is only one). -/
theorem fpDim_eq_rank (H K : AddSubgroup G) (hK : pMul p H ≤ K)
    [Module (ZMod p) (H ⧸ K.addSubgroupOf H)] : fpDim p H K =
    Module.rank (ZMod p) (H ⧸ K.addSubgroupOf H) := by
  have hsup : K.addSubgroupOf H ⊔ pMul p (⊤ : AddSubgroup H) = K.addSubgroupOf H := by
    refine sup_eq_left.2 fun y hy => ?_
    obtain ⟨z, -, rfl⟩ := mem_pMul.1 hy
    rw [AddSubgroup.mem_addSubgroupOf]
    exact hK (mem_pMul.2 ⟨z, z.2, rfl⟩)
  let e : FpQuot p H K ≃+ H ⧸ K.addSubgroupOf H := QuotientAddGroup.quotientAddEquivOfEq hsup
  let e' : FpQuot p H K ≃ₗ[ZMod p] H ⧸ K.addSubgroupOf H :=
    { e.toAddMonoidHom.toZModLinearMap p with
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv }
  exact e'.rank_eq

/-- Dimensions add up in a chain `V' ≤ W ≤ V` with `pV ⊆ V'`: `dim V/V' = dim V/W + dim W/V'`. -/
theorem fpDim_add [Fact p.Prime] {V W V' : AddSubgroup G} (h₁ : V' ≤ W) (h₂ : W ≤ V)
    (hp : pMul p V ≤ V') : fpDim p V V' = fpDim p V W + fpDim p W V' := by
  have hpW : pMul p W ≤ V' := le_trans (pMul_mono p h₂) hp
  have hpV : pMul p V ≤ W := hp.trans h₁
  let ι : FpQuot p W V' →ₗ[ZMod p] FpQuot p V V' :=
    (QuotientAddGroup.map _ _ (AddSubgroup.inclusion h₂) (by
      intro x hx
      rw [AddSubgroup.mem_comap]
      exact (mem_sup_pMul_iff p V V' hp _).2
          ((mem_sup_pMul_iff p W V' hpW x).1 hx))).toZModLinearMap p
  let π : FpQuot p V V' →ₗ[ZMod p] FpQuot p V W :=
    (QuotientAddGroup.map _ _ (AddMonoidHom.id V) (by
      intro x hx
      rw [AddSubgroup.mem_comap]
      exact (mem_sup_pMul_iff p V W hpV x).2
          (h₁ ((mem_sup_pMul_iff p V V' hp x).1 hx)))).toZModLinearMap p
  have hι : ∀ w : W, ι (QuotientAddGroup.mk w) = QuotientAddGroup.mk (AddSubgroup.inclusion h₂ w) :=
    fun w => rfl
  have hπ : ∀ v : V, π (QuotientAddGroup.mk v) = QuotientAddGroup.mk v := fun v => rfl
  have hinj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    induction a using QuotientAddGroup.induction_on with
    | H w =>
      rw [hι, QuotientAddGroup.eq_zero_iff, mem_sup_pMul_iff p V V' hp] at ha
      rw [QuotientAddGroup.eq_zero_iff, mem_sup_pMul_iff p W V' hpW]
      exact ha
  have hsurj : Function.Surjective π := by
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H v => exact ⟨QuotientAddGroup.mk v, rfl⟩
  have hker : LinearMap.ker π = LinearMap.range ι := by
    ext a
    induction a using QuotientAddGroup.induction_on with
    | H v =>
      rw [LinearMap.mem_ker, hπ, QuotientAddGroup.eq_zero_iff, mem_sup_pMul_iff p V W hpV]
      constructor
      · intro hv
        exact ⟨QuotientAddGroup.mk ⟨(v : G), hv⟩, rfl⟩
      · rintro ⟨b, hb⟩
        induction b using QuotientAddGroup.induction_on with
        | H w =>
          rw [hι, QuotientAddGroup.eq, mem_sup_pMul_iff p V V' hp] at hb
          have h3 : (v : G) = (w : G) + (↑(-AddSubgroup.inclusion h₂ w + v) : G) := by
            simp
          rw [h3]
          exact add_mem w.2 (h₁ hb)
  have hr1 : Module.rank (ZMod p) (FpQuot p V V' ⧸ LinearMap.range ι) = fpDim p V W := by
    refine LinearEquiv.rank_eq ?_
    exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective π hsurj)
  have hr2 : Module.rank (ZMod p) (LinearMap.range ι) = fpDim p W V' :=
    (LinearEquiv.ofInjective ι hinj).rank_eq.symm
  have := Submodule.rank_quotient_add_rank (LinearMap.range ι)
  rw [hr1, hr2] at this
  exact this.symm

/-- A surjective homomorphism `μ : H → Q` onto an `𝔽_p`-vector space whose kernel is `K ∩ H`, where
`pH ⊆ K`, computes `fpDim p H K` as the dimension of `Q`. -/
theorem fpDim_eq_rank_of_hom (H K : AddSubgroup G) (hK : pMul p H ≤ K) {Q : Type u} [AddCommGroup Q]
    [Module (ZMod p) Q] (μ : H →+ Q) (hμ : Function.Surjective μ)
    (hker : ∀ x : H, μ x = 0 ↔ (x : G) ∈ K) : fpDim p H K = Module.rank (ZMod p) Q := by
  let N : AddSubgroup H := K.addSubgroupOf H ⊔ pMul p (⊤ : AddSubgroup H)
  have hN : ∀ x : H, x ∈ N ↔ μ x = 0 := fun x => by rw [hker, mem_sup_pMul_iff p H K hK x]
  let L : FpQuot p H K →+ Q := QuotientAddGroup.lift N μ (fun x hx => (hN x).1 hx)
  have hbij : Function.Bijective L := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      induction a using QuotientAddGroup.induction_on with
      | H x =>
        rw [QuotientAddGroup.eq_zero_iff, hN]
        exact ha
    · intro q
      obtain ⟨x, rfl⟩ := hμ q
      exact ⟨QuotientAddGroup.mk x, rfl⟩
  exact (LinearEquiv.ofBijective (L.toZModLinearMap p) hbij).rank_eq

end FpDim

/-! ## Ulm invariants -/

section Ulm

variable (G : Type u) [AddCommGroup G]

/-- `V_ξ = (p^ξ G)[p]`, the socle of `p^ξ G`. -/
noncomputable def socleAt (p : ℕ) (ξ : Ordinal.{u}) : AddSubgroup G :=
  pUlm G p ξ ⊓ torsionBy G p

/-- The Ulm invariant `u_ξ(G) = dim_{𝔽_p} (p^ξ G)[p] / (p^{ξ+1} G)[p]` (paper §2.1, stated there for
`p`-groups). -/
noncomputable def ulmInv (p : ℕ) (ξ : Ordinal.{u}) : Cardinal.{u} :=
  fpDim p (socleAt G p ξ) (socleAt G p (ξ + 1))

/-- `u_∞(G) = dim_{𝔽_p} (p^∞ G)[p]` (for a `p`-group, the rank of the divisible part). -/
noncomputable def ulmInvInfty (p : ℕ) : Cardinal.{u} :=
  fpDim p (pInfty G p ⊓ torsionBy G p) ⊥

section Helpers

variable {G}

theorem mem_socleAt {p : ℕ} {ξ : Ordinal.{u}} {x : G} :
    x ∈ socleAt G p ξ ↔ x ∈ pUlm G p ξ ∧ p • x = 0 := by
  rw [socleAt, AddSubgroup.mem_inf, mem_torsionBy]

theorem pMul_le_of_le_torsionBy {p : ℕ} {A : AddSubgroup G} (hA : A ≤ torsionBy G p)
    (K : AddSubgroup G) : pMul p A ≤ K := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_pMul.1 hx
  rw [mem_torsionBy.1 (hA hy)]
  exact zero_mem K

theorem pMul_socleAt_le (p : ℕ) (ξ : Ordinal.{u}) (K : AddSubgroup G) : pMul p (socleAt G p ξ) ≤
    K :=
  pMul_le_of_le_torsionBy (fun _ hx => (AddSubgroup.mem_inf.1 hx).2) K

theorem mem_socleAt_torsion (p : ℕ) (ξ : Ordinal.{u}) (x : torsion G) :
    x ∈ socleAt (torsion G) p ξ ↔ (x : G) ∈ socleAt G p ξ := by
  rw [mem_socleAt, mem_socleAt, mem_pUlm_torsion_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, congrArg Subtype.val h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Subtype.ext h2⟩

theorem mem_pInfty_torsion (p : ℕ) (x : torsion G) : x ∈ pInfty (torsion G) p ↔ (x : G) ∈
    pInfty G p := by
  simp only [mem_pInfty, mem_pUlm_torsion_iff]

/-- Transport of `fpDim` along the inclusion of the torsion subgroup. -/
theorem fpDim_torsion (p : ℕ) [Fact p.Prime] (A K : AddSubgroup (torsion G)) (B L : AddSubgroup G)
    (hAB : ∀ x : torsion G, x ∈ A ↔ (x : G) ∈ B) (hKL : ∀ x : torsion G, x ∈ K ↔ (x : G) ∈ L)
    (hB : B ≤ torsion G) (hpK : pMul p A ≤ K) (hpL : pMul p B ≤ L) : fpDim p A K = fpDim p B L := by
  let e : A →+ B :=
    { toFun := fun x => ⟨(x : torsion G), (hAB _).1 x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let μ : A →+ FpQuot p B L := (QuotientAddGroup.mk' _).comp e
  have hsurj : Function.Surjective μ := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H y => exact ⟨⟨⟨(y : G), hB y.2⟩, (hAB _).2 y.2⟩, rfl⟩
  have hker : ∀ x : A, μ x = 0 ↔ ((x : torsion G) : torsion G) ∈ K := by
    intro x
    show (QuotientAddGroup.mk (e x) : FpQuot p B L) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, mem_sup_pMul_iff p B L hpL, hKL]
    rfl
  exact fpDim_eq_rank_of_hom p A K hpK μ hsurj hker

theorem socleAt_le_torsion (p : ℕ) [Fact p.Prime] (ξ : Ordinal.{u}) : socleAt G p ξ ≤ torsion G :=
  fun _ hx =>
      mem_torsion.2 ⟨p, (Fact.out : p.Prime).pos, mem_torsionBy.1 (AddSubgroup.mem_inf.1 hx).2⟩

end Helpers

/-- **`lem:Mheights` (a)**, dimensions: `dim V_ξ(G)/V_{ξ+1}(G) = u_ξ(T)` where `T` is the torsion
subgroup (computed in `T`). Holds for any abelian group (`pUlm_inf_torsion`). -/
theorem ulmInv_torsion (p : ℕ) [Fact p.Prime] (ξ : Ordinal.{u}) :
    ulmInv (torsion G) p ξ = ulmInv G p ξ := by
  refine fpDim_torsion p _ _ _ _ (mem_socleAt_torsion p ξ) (mem_socleAt_torsion p (ξ + 1))
    (socleAt_le_torsion p ξ) (pMul_socleAt_le p ξ _) (pMul_socleAt_le p ξ _)

/-- **`lem:Mheights` (a)**, last part: `dim (p^∞ G)[p] = u_∞(T)`. -/
theorem ulmInvInfty_torsion (p : ℕ) [Fact p.Prime] :
    ulmInvInfty (torsion G) p = ulmInvInfty G p := by
  have hle : ∀ (H : Type u) [AddCommGroup H], pInfty H p ⊓ torsionBy H p ≤ torsionBy H p :=
    fun _ _ _ hx => (AddSubgroup.mem_inf.1 hx).2
  refine fpDim_torsion p _ _ _ _ ?_ (fun x => by simp) ?_ (pMul_le_of_le_torsionBy (hle _) _)
    (pMul_le_of_le_torsionBy (hle _) _)
  · intro x
    rw [AddSubgroup.mem_inf, AddSubgroup.mem_inf, mem_pInfty_torsion, mem_torsionBy, mem_torsionBy]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, congrArg Subtype.val h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Subtype.ext h2⟩
  · intro x hx
    exact mem_torsion.2 ⟨p, (Fact.out : p.Prime).pos, mem_torsionBy.1 (AddSubgroup.mem_inf.1 hx).2⟩

end Ulm

/-! ## Relative Ulm invariants -/

section Relative

variable {G : Type u} [AddCommGroup G]

/-- `S(ξ) = S ∩ p^ξ G`. -/
noncomputable def relAt (S : AddSubgroup G) (p : ℕ) (ξ : Ordinal.{u}) : AddSubgroup G :=
  S ⊓ pUlm G p ξ

/-- `S*(ξ) = {s ∈ S(ξ) : p s ∈ p^{ξ+2} G}`. -/
noncomputable def relStar (S : AddSubgroup G) (p : ℕ) (ξ : Ordinal.{u}) : AddSubgroup G :=
  relAt S p ξ ⊓ (pUlm G p (ξ + 2)).comap (nsmulAddMonoidHom p)

/-- `g_ξ(S) = dim_{𝔽_p} S*(ξ)/S(ξ+1)`. -/
noncomputable def gInv (S : AddSubgroup G) (p : ℕ) (ξ : Ordinal.{u}) : Cardinal.{u} :=
  fpDim p (relStar S p ξ) (relAt S p (ξ + 1))

/-- `W_ξ(S) = (S + p^{ξ+1} G) ∩ V_ξ`. -/
noncomputable def relW (S : AddSubgroup G) (p : ℕ) (ξ : Ordinal.{u}) : AddSubgroup G :=
  (S ⊔ pUlm G p (ξ + 1)) ⊓ socleAt G p ξ

/-- The relative Ulm invariant `f_ξ(G, S) = dim_{𝔽_p} V_ξ / W_ξ(S)`. -/
noncomputable def fInv (S : AddSubgroup G) (p : ℕ) (ξ : Ordinal.{u}) : Cardinal.{u} :=
  fpDim p (socleAt G p ξ) (relW S p ξ)

theorem mem_relAt {S : AddSubgroup G} {p : ℕ} {ξ : Ordinal.{u}} {x : G} :
    x ∈ relAt S p ξ ↔ x ∈ S ∧ x ∈ pUlm G p ξ := AddSubgroup.mem_inf

theorem pUlm_two (p : ℕ) (ξ : Ordinal.{u}) : pUlm G p (ξ + 2) = pMul p (pUlm G p (ξ + 1)) := by
  rw [show ξ + 2 = ξ + 1 + 1 by rw [add_assoc, one_add_one_eq_two], pUlm_add_one]

theorem mem_relStar {S : AddSubgroup G} {p : ℕ} {ξ : Ordinal.{u}} {x : G} :
    x ∈ relStar S p ξ ↔ x ∈ S ∧ x ∈ pUlm G p ξ ∧ p • x ∈ pMul p (pUlm G p (ξ + 1)) := by
  rw [relStar, AddSubgroup.mem_inf, mem_relAt, AddSubgroup.mem_comap, nsmulAddMonoidHom_apply,
      pUlm_two,
    and_assoc]

theorem mem_relW {S : AddSubgroup G} {p : ℕ} {ξ : Ordinal.{u}} {x : G} :
    x ∈ relW S p ξ ↔ (∃ s ∈ S, ∃ z ∈ pUlm G p (ξ + 1), s + z = x) ∧ x ∈ socleAt G p ξ := by
  rw [relW, AddSubgroup.mem_inf, AddSubgroup.mem_sup]

theorem pMul_relStar_le (S : AddSubgroup G) (p : ℕ) (ξ : Ordinal.{u}) :
    pMul p (relStar S p ξ) ≤ relAt S p (ξ + 1) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_pMul.1 hx
  obtain ⟨hyS, -, hy2⟩ := mem_relStar.1 hy
  rw [mem_relAt]
  refine ⟨nsmul_mem hyS p, ?_⟩
  rw [← pUlm_two] at hy2
  exact pUlm_anti G p (by gcongr; exact le_of_lt one_lt_two) hy2

/-- **`lem:ugf`**, key step: `g_ξ(S) = dim W_ξ(S)/V_{ξ+1}`, via the map `μ` of the paper. -/
theorem gInv_eq_fpDim_relW (p : ℕ) [Fact p.Prime] (S : AddSubgroup G) (ξ : Ordinal.{u}) :
    gInv S p ξ = fpDim p (relW S p ξ) (socleAt G p (ξ + 1)) := by
  have hξ : pUlm G p (ξ + 1) ≤ pUlm G p ξ := pUlm_anti G p le_self_add
  have hp0 : pMul p (relW S p ξ) ≤ socleAt G p (ξ + 1) :=
    pMul_le_of_le_torsionBy (fun x hx =>
        mem_torsionBy.2 (mem_socleAt.1 (AddSubgroup.mem_inf.1 hx).2).2) _
  have hex : ∀ s : relStar S p ξ, ∃ w ∈ pUlm G p (ξ + 1), p • w = p • (s : G) := by
    intro s
    obtain ⟨w, hw, hws⟩ := mem_pMul.1 (mem_relStar.1 s.2).2.2
    exact ⟨w, hw, hws⟩
  choose w hw1 hw2 using hex
  have hmemW : ∀ s : relStar S p ξ, (s : G) - w s ∈ relW S p ξ := by
    intro s
    obtain ⟨hsS, hsξ, -⟩ := mem_relStar.1 s.2
    rw [mem_relW]
    refine ⟨⟨s, hsS, -(w s), neg_mem (hw1 s), by abel⟩, ?_⟩
    rw [mem_socleAt]
    refine ⟨sub_mem hsξ (hξ (hw1 s)), ?_⟩
    rw [smul_sub, hw2, sub_self]
  have hkey : ∀ a b : relW S p ξ, (b : G) - a ∈ socleAt G p (ξ + 1) →
      (QuotientAddGroup.mk a : FpQuot p (relW S p ξ) (socleAt G p (ξ + 1))) =
          QuotientAddGroup.mk b := by
    intro a b h
    rw [QuotientAddGroup.eq, mem_sup_pMul_iff p _ _ hp0]
    simpa [sub_eq_neg_add] using h
  let μ : relStar S p ξ →+ FpQuot p (relW S p ξ) (socleAt G p (ξ + 1)) :=
    { toFun := fun s => QuotientAddGroup.mk ⟨(s : G) - w s, hmemW s⟩
      map_zero' := by
        show (QuotientAddGroup.mk _ : FpQuot p (relW S p ξ) (socleAt G p (ξ + 1))) = 0
        rw [QuotientAddGroup.eq_zero_iff, mem_sup_pMul_iff p _ _ hp0]
        show ((0 : relStar S p ξ) : G) - w 0 ∈ socleAt G p (ξ + 1)
        refine mem_socleAt.2 ⟨?_, ?_⟩
        · simpa using neg_mem (hw1 0)
        · rw [smul_sub, hw2, sub_self]
      map_add' := by
        intro a b
        rw [← QuotientAddGroup.mk_add]
        apply hkey
        simp only [AddSubgroup.coe_add]
        refine mem_socleAt.2 ⟨?_, ?_⟩
        · have := sub_mem (sub_mem (hw1 (a + b)) (hw1 a)) (hw1 b)
          convert this using 1
          abel
        · have h2 := hw2 (a + b)
          have h3 := hw2 a
          have h4 := hw2 b
          simp only [AddSubgroup.coe_add, smul_add, smul_sub] at h2 h3 h4 ⊢
          rw [h2, h3, h4]
          abel }
  have hμ : ∀ x : relStar S p ξ, μ x = QuotientAddGroup.mk ⟨(x : G) - w x, hmemW x⟩ := fun _ => rfl
  have hsurj : Function.Surjective μ := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H u =>
      obtain ⟨⟨s, hsS, z, hz, hsz⟩, hu⟩ := mem_relW.1 u.2
      have hu' := mem_socleAt.1 hu
      have hsu : s = (u : G) - z := by rw [← hsz]; abel
      have hsξ : s ∈ pUlm G p ξ := by
        rw [hsu]; exact sub_mem hu'.1 (hξ hz)
      have hps : p • s ∈ pMul p (pUlm G p (ξ + 1)) := by
        refine mem_pMul.2 ⟨-z, neg_mem hz, ?_⟩
        rw [hsu, smul_sub, hu'.2, smul_neg, zero_sub]
      obtain ⟨s', hs'⟩ : ∃ s' : relStar S p ξ, (s' : G) = s :=
        ⟨⟨s, mem_relStar.2 ⟨hsS, hsξ, hps⟩⟩, rfl⟩
      refine ⟨s', ?_⟩
      rw [hμ]
      apply hkey
      have e1 := hw1 s'
      have e2 := hw2 s'
      rw [hs'] at e2
      have key : (u : G) - ((s' : G) - w s') = z + w s' := by
        rw [hs', hsu]; abel
      show (u : G) - ((s' : G) - w s') ∈ socleAt G p (ξ + 1)
      rw [key]
      refine mem_socleAt.2 ⟨add_mem hz e1, ?_⟩
      rw [smul_add, e2, ← smul_add, add_comm, hsz]
      exact hu'.2
  have hker : ∀ x : relStar S p ξ, μ x = 0 ↔ (x : G) ∈ relAt S p (ξ + 1) := by
    intro x
    rw [hμ, QuotientAddGroup.eq_zero_iff, mem_sup_pMul_iff p _ _ hp0, mem_socleAt, mem_relAt]
    have hx := (mem_relStar.1 x.2).1
    constructor
    · rintro ⟨h1, -⟩
      refine ⟨hx, ?_⟩
      have := add_mem h1 (hw1 x)
      simpa using this
    · rintro ⟨-, h1⟩
      refine ⟨sub_mem h1 (hw1 x), ?_⟩
      rw [smul_sub, hw2, sub_self]
  exact fpDim_eq_rank_of_hom p _ _ (pMul_relStar_le S p ξ) μ hsurj hker

/-- **`lem:ugf`**, the equation: `u_ξ(T(G)) = g_ξ(S) + f_ξ(G, S)` for every subgroup `S` (any
abelian group).
Proof (paper): `s ↦ s - w + V_{ξ+1}`, where `w ∈ p^{ξ+1} G` and `p w = p s`, is a well defined
homomorphism `S*(ξ) → V_ξ/V_{ξ+1}` with kernel `S(ξ+1)` and image `W_ξ(S)/V_{ξ+1}`; count dimensions
in `V_{ξ+1} ≤ W_ξ(S) ≤ V_ξ` (`fpDim_add`) and use `ulmInv_torsion`. -/
theorem ulmInv_torsion_eq_gInv_add_fInv (p : ℕ) [Fact p.Prime] (S : AddSubgroup G)
    (ξ : Ordinal.{u}) : ulmInv (torsion G) p ξ = gInv S p ξ + fInv S p ξ := by
  have h₁ : socleAt G p (ξ + 1) ≤ relW S p ξ := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_socleAt.1 hx
    have hξ : pUlm G p (ξ + 1) ≤ pUlm G p ξ := pUlm_anti G p le_self_add
    rw [mem_relW]
    exact ⟨⟨0, zero_mem S, x, hx1, zero_add x⟩, mem_socleAt.2 ⟨hξ hx1, hx2⟩⟩
  have h₂ : relW S p ξ ≤ socleAt G p ξ := inf_le_right
  rw [ulmInv_torsion, gInv_eq_fpDim_relW, add_comm]
  exact fpDim_add p h₁ h₂ (pMul_socleAt_le p ξ _)

end Relative

section Padic

variable {p : ℕ} [Fact p.Prime] {M : Type u} [AddCommGroup M] [Module ℤ_[p] M]

/-- **`lem:ugf`**: if `S` is a finitely generated `ℤ_p`-submodule, `g_ξ(S)` is finite. (`S*(ξ)` is a
finitely generated `ℤ_p`-module, since `p^ξ M` and `p^{ξ+2} M` are submodules and `ℤ_p` is
Noetherian, and `S*(ξ)/S(ξ+1)` is killed by `p`.) -/
theorem gInv_lt_aleph0 (S : Submodule ℤ_[p] M) (hS : S.FG) (ξ : Ordinal.{u}) :
    gInv S.toAddSubgroup p ξ < Cardinal.aleph0 := by
  let Sstar : Submodule ℤ_[p] M :=
    { carrier := relStar S.toAddSubgroup p ξ
      add_mem' := fun ha hb => add_mem ha hb
      zero_mem' := zero_mem _
      smul_mem' := by
        intro c x hx
        obtain ⟨hxS, hxξ, hx2⟩ := mem_relStar.1 hx
        refine mem_relStar.2 ⟨S.smul_mem c hxS, smul_mem_pUlm c hxξ, ?_⟩
        obtain ⟨y, hy, hyx⟩ := mem_pMul.1 hx2
        refine mem_pMul.2 ⟨c • y, smul_mem_pUlm c hy, ?_⟩
        rw [smul_comm, hyx, smul_comm] }
  have hle : Sstar ≤ S := fun x hx => (mem_relStar.1 hx).1
  obtain ⟨k, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (hS.of_le hle)
  have hvS : ∀ i, v i ∈ relStar S.toAddSubgroup p ξ := fun i => by
    have : v i ∈ Sstar := hv ▸ Submodule.subset_span ⟨i, rfl⟩
    exact this
  have hgen : ∀ x : relStar S.toAddSubgroup p ξ, ∃ n : Fin k → ℕ, ∃ t : relStar S.toAddSubgroup p ξ,
      x = ∑ i, n i • (⟨v i, hvS i⟩ : relStar S.toAddSubgroup p ξ) + p • t := by
    intro x
    have hx : (x : M) ∈ Submodule.span ℤ_[p] (Set.range v) := by rw [hv]; exact x.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).1 hx
    have hcd : ∀ i, ∃ n : ℕ, ∃ d : ℤ_[p], c i = n + p * d := by
      intro i
      obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range (c i)
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hn
      obtain ⟨d, hd⟩ := hn
      exact ⟨n, d, by linear_combination hd⟩
    choose n d hnd using hcd
    have ht : ∑ i, d i • v i ∈ Sstar := Submodule.sum_mem _ fun i _ => Sstar.smul_mem _ (hvS i)
    refine ⟨n, ⟨∑ i, d i • v i, ht⟩, Subtype.ext ?_⟩
    simp only [AddSubgroup.coe_add, AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_nsmul]
    rw [← hc, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hnd i, add_smul, mul_smul]
    simp only [Nat.cast_smul_eq_nsmul]
  let N : AddSubgroup (relStar S.toAddSubgroup p ξ) :=
    (relAt S.toAddSubgroup p (ξ + 1)).addSubgroupOf (relStar S.toAddSubgroup p ξ) ⊔
      pMul p (⊤ : AddSubgroup (relStar S.toAddSubgroup p ξ))
  let q : Fin k → FpQuot p (relStar S.toAddSubgroup p ξ) (relAt S.toAddSubgroup p (ξ + 1)) :=
    fun i => QuotientAddGroup.mk ⟨v i, hvS i⟩
  have hfin : Module.Finite (ZMod p)
      (FpQuot p (relStar S.toAddSubgroup p ξ) (relAt S.toAddSubgroup p (ξ + 1))) := by
    refine Module.finite_def.2 ?_
    have htop : Submodule.span (ZMod p) (Set.range q) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      induction y using QuotientAddGroup.induction_on with
      | H x =>
        obtain ⟨n, t, rfl⟩ := hgen x
        have hpt : (QuotientAddGroup.mk (p • t) : FpQuot p (relStar S.toAddSubgroup p ξ)
            (relAt S.toAddSubgroup p (ξ + 1))) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).2
              (AddSubgroup.mem_sup_right (mem_pMul.2 ⟨t, AddSubgroup.mem_top t, rfl⟩))
        have :
            (QuotientAddGroup.mk (∑ i, n i • (⟨v i, hvS i⟩ : relStar S.toAddSubgroup p ξ) + p • t) :
            FpQuot p (relStar S.toAddSubgroup p ξ) (relAt S.toAddSubgroup p (ξ + 1))) =
            ∑ i, n i • q i := by
          rw [QuotientAddGroup.mk_add, hpt, add_zero]
          have := map_sum (QuotientAddGroup.mk' N)
              (fun i => n i • (⟨v i, hvS i⟩ : relStar S.toAddSubgroup p ξ))
            Finset.univ
          simp only [QuotientAddGroup.mk'_apply, map_nsmul] at this
          exact this
        rw [this]
        exact Submodule.sum_mem _ fun i _ =>
            nsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
    rw [← htop]
    exact Submodule.fg_span (Set.finite_range q)
  exact Module.rank_lt_aleph0 (ZMod p) _

/-- **`lem:ugf`**, consequence: if `φ : S → S'` is a height-preserving isomorphism between finitely
generated submodules of `M` and `M'`, and `u_ξ(T(M)) = u_ξ(T(M'))`, then
`f_ξ(M, S) = f_ξ(M', S')`. -/
theorem fInv_eq_of_heightPreserving {M' : Type u} [AddCommGroup M'] [Module ℤ_[p] M']
    (S : Submodule ℤ_[p] M) (S' : Submodule ℤ_[p] M') (hS : S.FG) (hS' : S'.FG) (φ : S ≃ₗ[ℤ_[p]] S')
    (hφ : ∀ (s : S) (ξ : Ordinal.{u}), (s : M) ∈ pUlm M p ξ ↔ (φ s : M') ∈ pUlm M' p ξ)
    (ξ : Ordinal.{u}) (hu : ulmInv (torsion M) p ξ = ulmInv (torsion M') p ξ) :
    fInv S.toAddSubgroup p ξ = fInv S'.toAddSubgroup p ξ := by
  have hstar : ∀ s : S, (s : M) ∈ relStar S.toAddSubgroup p ξ ↔
      ((φ s : S') : M') ∈ relStar S'.toAddSubgroup p ξ := by
    intro s
    rw [mem_relStar, mem_relStar, ← pUlm_two, ← pUlm_two]
    have h1 := hφ s ξ
    have h2 := hφ (p • s) (ξ + 2)
    rw [map_nsmul] at h2
    simp only [AddSubmonoidClass.coe_nsmul] at h2
    exact ⟨fun ⟨_, a, b⟩ => ⟨(φ s).2, h1.1 a, h2.1 b⟩, fun ⟨_, a, b⟩ => ⟨s.2, h1.2 a, h2.2 b⟩⟩
  have hrel : ∀ (s : S) (η : Ordinal.{u}), (s : M) ∈ relAt S.toAddSubgroup p η ↔
      ((φ s : S') : M') ∈ relAt S'.toAddSubgroup p η := by
    intro s η
    rw [mem_relAt, mem_relAt]
    exact ⟨fun ⟨_, a⟩ => ⟨(φ s).2, (hφ s η).1 a⟩, fun ⟨_, a⟩ => ⟨s.2, (hφ s η).2 a⟩⟩
  have hmemS : ∀ x : relStar S.toAddSubgroup p ξ, (x : M) ∈ S := fun x => (mem_relStar.1 x.2).1
  let μ : relStar S.toAddSubgroup p ξ →+ FpQuot p (relStar S'.toAddSubgroup p ξ)
      (relAt S'.toAddSubgroup p (ξ + 1)) :=
    { toFun := fun x => QuotientAddGroup.mk ⟨((φ ⟨x, hmemS x⟩ : S') : M'),
        (hstar ⟨x, hmemS x⟩).1 x.2⟩
      map_zero' := by
        rw [← QuotientAddGroup.mk_zero]
        congr 1
        apply Subtype.ext
        exact congrArg (fun y : S' => (y : M')) (map_zero φ)
      map_add' := by
        intro a b
        rw [← QuotientAddGroup.mk_add]
        congr 1
        apply Subtype.ext
        exact congrArg (fun y : S' => (y : M')) (map_add φ ⟨a, hmemS a⟩ ⟨b, hmemS b⟩) }
  have hsurj : Function.Surjective μ := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      have hyS : (y : M') ∈ S' := (mem_relStar.1 y.2).1
      let s : S := φ.symm ⟨y, hyS⟩
      have hs : φ s = ⟨y, hyS⟩ := φ.apply_symm_apply _
      have hmem : (s : M) ∈ relStar S.toAddSubgroup p ξ := by
        rw [hstar, hs]
        exact y.2
      refine ⟨⟨s, hmem⟩, ?_⟩
      show (QuotientAddGroup.mk _ : FpQuot p (relStar S'.toAddSubgroup p ξ) _) = _
      congr 1
      apply Subtype.ext
      exact congrArg (fun y : S' => (y : M')) hs
  have hker : ∀ x : relStar S.toAddSubgroup p ξ, μ x = 0 ↔ (x : M) ∈
      relAt S.toAddSubgroup p (ξ + 1) := by
    intro x
    show (QuotientAddGroup.mk _ : FpQuot p (relStar S'.toAddSubgroup p ξ) _) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, mem_sup_pMul_iff p _ _ (pMul_relStar_le S'.toAddSubgroup p ξ)]
    exact (hrel ⟨x, hmemS x⟩ (ξ + 1)).symm
  have hg : gInv S.toAddSubgroup p ξ = gInv S'.toAddSubgroup p ξ :=
    fpDim_eq_rank_of_hom p _ _ (pMul_relStar_le S.toAddSubgroup p ξ) μ hsurj hker
  have e1 := ulmInv_torsion_eq_gInv_add_fInv p S.toAddSubgroup ξ
  have e2 := ulmInv_torsion_eq_gInv_add_fInv p S'.toAddSubgroup ξ
  rw [hu, e2, hg] at e1
  have hlt := gInv_lt_aleph0 S hS ξ
  rw [hg] at hlt
  rw [add_comm (gInv S'.toAddSubgroup p ξ), add_comm (gInv S'.toAddSubgroup p ξ)] at e1
  exact ((Cardinal.add_right_inj_of_lt_aleph0 hlt).1 e1).symm

end Padic

end AbelianCC
