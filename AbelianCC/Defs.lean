import Mathlib

/-!
# AbelianCC.Defs: shared definitions for the abelian c.c. formalisation

Source: the paper, §2.1 (Conventions).
All groups are additive abelian groups `G` with `[AddCommGroup G]`. The prime `p` is a natural
number; the definitions do not assume that it is prime.

| Paper | Here | Mathlib |
|---|---|---|
| `T(G)`, torsion subgroup | `AbelianCC.torsion G` | `AddCommGroup.torsion G` |
| `T_p(G)`, `p`-primary component | `AbelianCC.primary G p` | `AddCommGroup.primaryComponent G p` |
| `G[n] = {x : n x = 0}` | `AbelianCC.torsionBy G n` | kernel of `nsmulAddMonoidHom n` |
| `p^n G` | `AbelianCC.pPow G p n` | range of `nsmulAddMonoidHom (p ^ n)` |
| `p^ω G = ⋂ₙ pⁿ G` | `AbelianCC.pOmega G p` | |
| `p H` | `AbelianCC.pMul p H` | image of `H` under `nsmulAddMonoidHom p` |
| `p^α G`, `α` an ordinal | `AbelianCC.pUlm G p α` | |
| `p^∞ G = ⋂_α p^α G` | `AbelianCC.pInfty G p` | |
| height `h_p(x)`, finite part, in `ℕ∞` | `AbelianCC.pHeight p x` | |
| `h_p(x) = α` (ordinal height) | `AbelianCC.HasUlmHeight p x α` | |
| divisible subgroup | `AbelianCC.IsDivisible H` | (cf. the class `DivisibleBy`) |
| largest divisible subgroup inside `H` | `AbelianCC.divisiblePartIn H` | |
| `D(G)`, largest divisible subgroup | `AbelianCC.divisiblePart G` | |
| `D_p(G)`, largest divisible subgroup of `T_p` | `AbelianCC.Dp G p` | |
| reduced group | `AbelianCC.IsReduced G` | |
| rank (torsion-free rank) | `AbelianCC.rank G` | `Module.rank ℤ G` |
| rational basis | `AbelianCC.IsRationalBasis b` | |

Main facts proved here (so that later files can use the definitions without unfolding them):
* membership lemmas `mem_torsion`, `mem_primary`, `mem_torsionBy`, `mem_pPow`, `mem_pOmega`,
  `mem_pMul`, `mem_pUlm`;
* the Ulm filtration: `pUlm_zero`, `pUlm_succ`, `pUlm_add_one`, `pUlm_of_isSuccLimit`,
  `pUlm_antitone`, `pUlm_natCast` (`p^n G` agrees with `pPow`), `pUlm_omega0` (`p^ω G` agrees
  with `pOmega`);
* heights: `le_pHeight_iff` (`n ≤ h(x) ↔ x ∈ pⁿ G`), `pHeight_eq_top_iff` (`h(x) = ⊤ ↔ x ∈ p^ω G`),
  `pHeight_eq_coe_iff`, `HasUlmHeight.unique`, `hasUlmHeight_natCast_iff`;
* divisible part: `divisiblePartIn_le`, `isDivisible_divisiblePartIn`, `le_divisiblePartIn`;
* rank: `rank_eq_of_isRationalBasis` (a rational basis indexed by `ι` gives rank `#ι`) and
  `rank_eq_one` (the rank-one case).
-/

namespace AbelianCC

open Cardinal

universe u

/-! ## Torsion subgroups -/

section Torsion

variable (G : Type u) [AddCommGroup G]

/-- `T(G)`, the torsion subgroup: Mathlib's `AddCommGroup.torsion`. -/
abbrev torsion : AddSubgroup G := AddCommGroup.torsion G

/-- `T_p(G)`, the `p`-primary component, the elements killed by some power of `p`:
Mathlib's `AddCommGroup.primaryComponent`. -/
abbrev primary (p : ℕ) : AddSubgroup G := AddCommGroup.primaryComponent G p

/-- `G[n] = {x | n • x = 0}`. -/
def torsionBy (n : ℕ) : AddSubgroup G := (nsmulAddMonoidHom (α := G) n).ker

variable {G}

theorem mem_torsion {x : G} : x ∈ torsion G ↔ ∃ n : ℕ, 0 < n ∧ n • x = 0 :=
  isOfFinAddOrder_iff_nsmul_eq_zero

theorem mem_primary {p : ℕ} {x : G} : x ∈ primary G p ↔ ∃ k : ℕ, p ^ k • x = 0 :=
  AddCommGroup.mem_primaryComponent

theorem mem_torsionBy {n : ℕ} {x : G} : x ∈ torsionBy G n ↔ n • x = 0 := by
  rw [torsionBy, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]

theorem primary_le_torsion {p : ℕ} (hp : 0 < p) : primary G p ≤ torsion G := by
  intro x hx
  obtain ⟨k, hk⟩ := mem_primary.1 hx
  exact mem_torsion.2 ⟨p ^ k, pow_pos hp k, hk⟩

end Torsion

/-! ## `p^n G`, `p^ω G` and the Ulm filtration `p^α G` -/

section Filtration

variable (G : Type u) [AddCommGroup G]

/-- `p^n G = {p^n • y | y ∈ G}`. -/
def pPow (p n : ℕ) : AddSubgroup G := (nsmulAddMonoidHom (α := G) (p ^ n)).range

/-- `p^ω G = ⋂ₙ pⁿ G`, the elements of infinite `p`-height. -/
def pOmega (p : ℕ) : AddSubgroup G := ⨅ n : ℕ, pPow G p n

variable {G}

/-- `p H`, the image of the subgroup `H` under multiplication by `p`. -/
def pMul (p : ℕ) (H : AddSubgroup G) : AddSubgroup G := H.map (nsmulAddMonoidHom p)

theorem mem_pPow {p n : ℕ} {x : G} : x ∈ pPow G p n ↔ ∃ y : G, p ^ n • y = x := by
  simp only [pPow, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]

theorem mem_pOmega {p : ℕ} {x : G} : x ∈ pOmega G p ↔ ∀ n : ℕ, x ∈ pPow G p n :=
  AddSubgroup.mem_iInf

theorem mem_pMul {p : ℕ} {H : AddSubgroup G} {x : G} : x ∈ pMul p H ↔ ∃ y ∈ H, p • y = x := by
  simp only [pMul, AddSubgroup.mem_map, nsmulAddMonoidHom_apply]

theorem pMul_mono (p : ℕ) {H K : AddSubgroup G} (h : H ≤ K) : pMul p H ≤ pMul p K :=
  AddSubgroup.map_mono h

variable (G)

theorem pPow_zero (p : ℕ) : pPow G p 0 = ⊤ := by
  ext x
  simp only [mem_pPow, pow_zero, one_smul, exists_eq, AddSubgroup.mem_top]

theorem pPow_succ (p n : ℕ) : pPow G p (n + 1) = pMul p (pPow G p n) := by
  ext x
  simp only [mem_pMul, mem_pPow]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨p ^ n • y, ⟨y, rfl⟩, by rw [smul_smul, ← pow_succ']⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, by rw [smul_smul, ← pow_succ']⟩

theorem pPow_antitone (p : ℕ) : Antitone (pPow G p) := by
  refine antitone_nat_of_succ_le fun n x hx => ?_
  rw [pPow_succ, mem_pMul] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨z, rfl⟩ := mem_pPow.1 hy
  exact mem_pPow.2 ⟨p • z, by rw [smul_smul, smul_smul, mul_comm]⟩

theorem pOmega_le_pPow (p n : ℕ) : pOmega G p ≤ pPow G p n := fun _ hx => mem_pOmega.1 hx n

/-- The Ulm filtration `p^α G`, for an ordinal `α`, defined by
`p^α G = ⋂_{β < α} p (p^β G)`. This gives `p^0 G = G`, `p^{α+1} G = p (p^α G)` and
`p^λ G = ⋂_{β < λ} p^β G` for limit `λ` (`pUlm_zero`, `pUlm_succ`, `pUlm_of_isSuccLimit`), which
is the paper's definition. -/
noncomputable def pUlm (p : ℕ) (α : Ordinal.{u}) : AddSubgroup G :=
  ⨅ (β : Ordinal.{u}) (_ : β < α), pMul p (pUlm p β)
termination_by α
decreasing_by assumption

/-- `p^∞ G = ⋂_α p^α G`; its elements are those of height `∞` in the paper. -/
noncomputable def pInfty (p : ℕ) : AddSubgroup G := ⨅ α : Ordinal.{u}, pUlm G p α

theorem pUlm_eq (p : ℕ) (α : Ordinal.{u}) :
    pUlm G p α = ⨅ (β : Ordinal.{u}) (_ : β < α), pMul p (pUlm G p β) := by
  rw [pUlm]

variable {G}

theorem mem_pUlm {p : ℕ} {α : Ordinal.{u}} {x : G} :
    x ∈ pUlm G p α ↔ ∀ β < α, x ∈ pMul p (pUlm G p β) := by
  rw [pUlm_eq]
  simp only [AddSubgroup.mem_iInf]

theorem mem_pInfty {p : ℕ} {x : G} : x ∈ pInfty G p ↔ ∀ α : Ordinal.{u}, x ∈ pUlm G p α :=
  AddSubgroup.mem_iInf

variable (G)

theorem pUlm_zero (p : ℕ) : pUlm G p 0 = ⊤ := by
  ext x
  simp only [mem_pUlm, AddSubgroup.mem_top, iff_true]
  intro β hβ
  exact absurd hβ (not_lt_of_ge zero_le)

theorem pUlm_anti (p : ℕ) {α β : Ordinal.{u}} (h : β ≤ α) : pUlm G p α ≤ pUlm G p β := by
  intro x hx
  rw [mem_pUlm] at hx ⊢
  exact fun γ hγ => hx γ (lt_of_lt_of_le hγ h)

theorem pUlm_antitone (p : ℕ) : Antitone (pUlm G p) := fun _ _ h => pUlm_anti G p h

theorem pUlm_succ (p : ℕ) (α : Ordinal.{u}) : pUlm G p (Order.succ α) = pMul p (pUlm G p α) := by
  apply le_antisymm
  · intro x hx
    exact mem_pUlm.1 hx α (Order.lt_succ α)
  · intro x hx
    rw [mem_pUlm]
    intro β hβ
    exact pMul_mono p (pUlm_anti G p (Order.lt_succ_iff.1 hβ)) hx

theorem pUlm_add_one (p : ℕ) (α : Ordinal.{u}) : pUlm G p (α + 1) = pMul p (pUlm G p α) := by
  rw [← Order.succ_eq_add_one, pUlm_succ]

theorem pUlm_of_isSuccLimit (p : ℕ) {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    pUlm G p α = ⨅ (β : Ordinal.{u}) (_ : β < α), pUlm G p β := by
  apply le_antisymm
  · simp only [le_iInf_iff]
    intro β hβ
    exact pUlm_anti G p hβ.le
  · intro x hx
    simp only [AddSubgroup.mem_iInf] at hx
    rw [mem_pUlm]
    intro β hβ
    have h := hx (Order.succ β) (hα.succ_lt hβ)
    rwa [pUlm_succ] at h

theorem pUlm_natCast (p n : ℕ) : pUlm G p (n : Ordinal.{u}) = pPow G p n := by
  induction n with
  | zero => rw [Nat.cast_zero, pUlm_zero, pPow_zero]
  | succ n ih => rw [Nat.cast_succ, pUlm_add_one, ih, pPow_succ]

theorem pUlm_omega0 (p : ℕ) : pUlm G p Ordinal.omega0.{u} = pOmega G p := by
  rw [pUlm_of_isSuccLimit G p Ordinal.isSuccLimit_omega0]
  apply le_antisymm
  · intro x hx
    simp only [AddSubgroup.mem_iInf] at hx
    rw [mem_pOmega]
    intro n
    rw [← pUlm_natCast]
    exact hx n (Ordinal.natCast_lt_omega0 n)
  · intro x hx
    simp only [AddSubgroup.mem_iInf]
    intro β hβ
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hβ
    rw [pUlm_natCast]
    exact mem_pOmega.1 hx n

theorem pInfty_le_pUlm (p : ℕ) (α : Ordinal.{u}) : pInfty G p ≤ pUlm G p α :=
  fun _ hx => mem_pInfty.1 hx α

end Filtration

/-! ## Heights -/

section Height

variable {G : Type u} [AddCommGroup G]

/-- The `p`-height of `x`, as an element of `ℕ∞`: the supremum of the `n` with `x ∈ pⁿ G`.
It is `n` iff `x ∈ pⁿ G \ p^{n+1} G` (`pHeight_eq_coe_iff`) and `⊤` iff `x ∈ p^ω G`
(`pHeight_eq_top_iff`). So it is the paper's height `h_p(x)` when that is finite, and `⊤` when
the paper's height is at least `ω` (for ordinal heights see `HasUlmHeight`). -/
noncomputable def pHeight (p : ℕ) (x : G) : ℕ∞ := ⨆ (n : ℕ) (_ : x ∈ pPow G p n), (n : ℕ∞)

theorem le_pHeight_iff {p n : ℕ} {x : G} : (n : ℕ∞) ≤ pHeight p x ↔ x ∈ pPow G p n := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pPow_zero]
      exact AddSubgroup.mem_top x
    · have hlt : ((n - 1 : ℕ) : ℕ∞) < pHeight p x :=
        lt_of_lt_of_le (ENat.natCast_lt_natCast.2 (Nat.sub_lt hn one_pos)) h
      rw [pHeight, lt_iSup_iff] at hlt
      obtain ⟨m, hm⟩ := hlt
      rw [lt_iSup_iff] at hm
      obtain ⟨hxm, hlt'⟩ := hm
      have hnm : n ≤ m := by
        have := ENat.natCast_lt_natCast.1 hlt'
        omega
      exact pPow_antitone G p hnm hxm
  · intro h
    exact le_iSup₂ (f := fun (m : ℕ) (_ : x ∈ pPow G p m) => (m : ℕ∞)) n h

theorem pHeight_eq_top_iff {p : ℕ} {x : G} : pHeight p x = ⊤ ↔ x ∈ pOmega G p := by
  rw [mem_pOmega, ENat.eq_top_iff_forall_ge]
  simp only [le_pHeight_iff]

theorem pHeight_eq_coe_iff {p n : ℕ} {x : G} :
    pHeight p x = n ↔ x ∈ pPow G p n ∧ x ∉ pPow G p (n + 1) := by
  rw [← le_pHeight_iff, ← le_pHeight_iff]
  constructor
  · intro h
    rw [h]
    refine ⟨le_rfl, fun h' => ?_⟩
    have := ENat.natCast_le_natCast.1 h'
    omega
  · rintro ⟨h1, h2⟩
    have hne : pHeight p x ≠ ⊤ := fun htop => h2 (htop ▸ le_top)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
    rw [← hm] at h1 h2 ⊢
    have h1' := ENat.natCast_le_natCast.1 h1
    have h2' : ¬ n + 1 ≤ m := fun h => h2 (ENat.natCast_le_natCast.2 h)
    congr 1
    omega

/-- `HasUlmHeight p x α` says that `x` has `p`-height exactly the ordinal `α`:
`x ∈ p^α G \ p^{α+1} G`. -/
def HasUlmHeight (p : ℕ) (x : G) (α : Ordinal.{u}) : Prop :=
  x ∈ pUlm G p α ∧ x ∉ pUlm G p (Order.succ α)

theorem HasUlmHeight.unique {p : ℕ} {x : G} {α β : Ordinal.{u}} (h₁ : HasUlmHeight p x α)
    (h₂ : HasUlmHeight p x β) : α = β := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact h₁.2 (pUlm_anti G p (Order.succ_le_of_lt h) h₂.1)
  · exact h₂.2 (pUlm_anti G p (Order.succ_le_of_lt h) h₁.1)

theorem hasUlmHeight_natCast_iff {p n : ℕ} {x : G} :
    HasUlmHeight p x (n : Ordinal.{u}) ↔ pHeight p x = n := by
  rw [pHeight_eq_coe_iff, HasUlmHeight, Order.succ_eq_add_one, ← Nat.cast_succ, pUlm_natCast,
    pUlm_natCast]

end Height

/-! ## Divisible subgroups and the divisible part -/

section Divisible

variable {G : Type u} [AddCommGroup G]

/-- The subgroup `H` is divisible: every `x ∈ H` is divisible within `H` by every `n ≠ 0`. -/
def IsDivisible (H : AddSubgroup G) : Prop :=
  ∀ x ∈ H, ∀ n : ℕ, n ≠ 0 → ∃ y ∈ H, n • y = x

/-- The largest divisible subgroup of `G` contained in `H` (see `divisiblePartIn_le`,
`isDivisible_divisiblePartIn` and `le_divisiblePartIn`). -/
def divisiblePartIn (H : AddSubgroup G) : AddSubgroup G :=
  sSup {K : AddSubgroup G | K ≤ H ∧ IsDivisible K}

variable (G) in
/-- `D(G)`, the largest divisible subgroup of `G`. -/
def divisiblePart : AddSubgroup G := divisiblePartIn (⊤ : AddSubgroup G)

variable (G) in
/-- `D_p(G)`, the largest divisible subgroup of `T_p(G)`. -/
def Dp (p : ℕ) : AddSubgroup G := divisiblePartIn (primary G p)

variable (G) in
/-- `G` is reduced: its only divisible subgroup is `0`. -/
def IsReduced : Prop := divisiblePart G = ⊥

theorem isDivisible_sSup {S : Set (AddSubgroup G)} (hS : ∀ K ∈ S, IsDivisible K) :
    IsDivisible (sSup S) := by
  let D : AddSubgroup G :=
    { carrier := {x | ∀ n : ℕ, n ≠ 0 → ∃ y ∈ sSup S, n • y = x}
      zero_mem' := fun n _ => ⟨0, zero_mem _, smul_zero n⟩
      add_mem' := by
        intro a b ha hb n hn
        obtain ⟨y, hy, rfl⟩ := ha n hn
        obtain ⟨z, hz, rfl⟩ := hb n hn
        exact ⟨y + z, add_mem hy hz, smul_add n y z⟩
      neg_mem' := by
        intro a ha n hn
        obtain ⟨y, hy, rfl⟩ := ha n hn
        exact ⟨-y, neg_mem hy, smul_neg n y⟩ }
  have hle : sSup S ≤ D := by
    refine sSup_le fun K hK x hx n hn => ?_
    obtain ⟨y, hy, hxy⟩ := hS K hK x hx n hn
    exact ⟨y, le_sSup hK hy, hxy⟩
  exact fun x hx => hle hx

theorem divisiblePartIn_le (H : AddSubgroup G) : divisiblePartIn H ≤ H :=
  sSup_le fun _ hK => hK.1

theorem isDivisible_divisiblePartIn (H : AddSubgroup G) : IsDivisible (divisiblePartIn H) :=
  isDivisible_sSup fun _ hK => hK.2

theorem le_divisiblePartIn {H K : AddSubgroup G} (hKH : K ≤ H) (hK : IsDivisible K) :
    K ≤ divisiblePartIn H :=
  le_sSup ⟨hKH, hK⟩

theorem isDivisible_divisiblePart : IsDivisible (divisiblePart G) :=
  isDivisible_divisiblePartIn _

theorem le_divisiblePart {K : AddSubgroup G} (hK : IsDivisible K) : K ≤ divisiblePart G :=
  le_divisiblePartIn le_top hK

theorem Dp_le_primary (p : ℕ) : Dp G p ≤ primary G p :=
  divisiblePartIn_le _

theorem isReduced_iff : IsReduced G ↔ ∀ K : AddSubgroup G, IsDivisible K → K = ⊥ := by
  constructor
  · intro h K hK
    exact eq_bot_iff.2 (h ▸ le_divisiblePart hK)
  · intro h
    exact h _ isDivisible_divisiblePart

theorem isDivisible_bot : IsDivisible (⊥ : AddSubgroup G) := by
  intro x hx n _
  rw [AddSubgroup.mem_bot] at hx
  exact ⟨0, zero_mem _, by rw [smul_zero, hx]⟩

/-- Bridge to Mathlib: a group with a `DivisibleBy G ℕ` structure is divisible. -/
theorem isDivisible_top_of_divisibleBy [DivisibleBy G ℕ] : IsDivisible (⊤ : AddSubgroup G) :=
  fun x _ _ hn => ⟨DivisibleBy.div x _, AddSubgroup.mem_top _, DivisibleBy.div_cancel x hn⟩

end Divisible

/-! ## Rank -/

section Rank

variable (G : Type u) [AddCommGroup G]

/-- The rank (torsion-free rank) of `G`: Mathlib's `Module.rank ℤ G`, the supremum of the
cardinalities of `ℤ`-linearly independent families. `ℤ`-linear independence is the paper's
"independent". -/
noncomputable abbrev rank : Cardinal.{u} := Module.rank ℤ G

variable {G}

/-- `b` is a rational basis of `G`: it is independent and `G / ⟨b⟩` is a torsion group. -/
def IsRationalBasis {ι : Type*} (b : ι → G) : Prop :=
  LinearIndependent ℤ b ∧ ∀ x : G, ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ AddSubgroup.closure (Set.range b)

/-- A group with a rational basis indexed by `ι` has rank `#ι`. -/
theorem rank_eq_of_isRationalBasis {ι : Type u} {b : ι → G} (hb : IsRationalBasis b) :
    rank G = #ι := by
  have h1 := rank_quotient_add_rank_of_isDomain (Submodule.span ℤ (Set.range b))
  have h2 : Module.rank ℤ (G ⧸ Submodule.span ℤ (Set.range b)) = 0 := by
    rw [rank_eq_zero_iff]
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨n, hn, hx⟩ := hb.2 x
    refine ⟨(n : ℤ), Int.natCast_ne_zero.2 hn, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, natCast_zsmul,
      ← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure]
    exact hx
  have h3 : Module.rank ℤ (Submodule.span ℤ (Set.range b)) = #ι := by
    rw [rank_span hb.1, Cardinal.mk_range_eq _ hb.1.injective]
  change Module.rank ℤ G = #ι
  rw [← h1, h2, h3, zero_add]

/-- Rank one: if `b` has infinite order and every element has a nonzero multiple in `⟨b⟩`,
then `G` has rank `1`. -/
theorem rank_eq_one {b : G} (hb : ∀ n : ℤ, n • b = 0 → n = 0)
    (htors : ∀ x : G, ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ AddSubgroup.zmultiples b) : rank G = 1 := by
  have hbasis : IsRationalBasis (fun _ : PUnit.{u + 1} => b) := by
    refine ⟨?_, ?_⟩
    · rw [linearIndependent_iff]
      intro l hl
      rw [Finsupp.linearCombination_unique] at hl
      ext
      simpa using hb _ hl
    · intro x
      obtain ⟨n, hn, hx⟩ := htors x
      refine ⟨n, hn, ?_⟩
      rwa [Set.range_const, ← AddSubgroup.zmultiples_eq_closure]
  rw [rank_eq_of_isRationalBasis hbasis, Cardinal.mk_punit]

end Rank

end AbelianCC
