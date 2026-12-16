import AbelianCC.Algebra.ExtensionThm
import AbelianCC.Algebra.Kulikov

/-!
# Self-similar finite quotients of `ℤ_p`-modules (paper, §3.2.4: the core of `prop:selfsim`)

Source: the paper, §3.2.4, the proof of Proposition `prop:selfsim`, parts "Choice of `A`", "Ulm
invariants of `M/A`", "Heights of `S` in `M/A`" and the first sentence of "Conclusion". The rest
of the proof (descent from `M = M_p(G)` to `G` with `lem:scalar` (d) and `lem:locglob`) and Lemma
`lem:greatest` are in `Algebra/SelfSim.lean`.

*Proposition `prop:selfsim`. Let `G` be a countable abelian group of finite rank, `p` a prime,
`α ≥ ω` a limit ordinal and `n < ω`. If `u_{α+n}(T_p)` is infinite, then there is `a ∈ T_p` of order
`p^{n+1}` and of height exactly `α` such that `G/⟨a⟩ ≅ G`. Moreover, for any given finite tuple `c̄`
of `G` the element `a` can be chosen so that there is an isomorphism `G/⟨a⟩ → G` sending `c̄ + ⟨a⟩`
to `c̄`.*

The module statement proved here (`exists_selfSim_module`): let `M` be a countably generated
`ℤ_p`-module, `T = T(M)`, `α ≥ ω` a limit ordinal, `n < ω` with `u_{α+n}(T)` infinite, and `S ≤ M` a
finitely generated submodule with `M/S` torsion. Then there is `a ∈ U = p^α M ∩ T` (`= p^α T`,
`lem:Mheights` (a)) with `a ∉ pU` (height exactly `α`) and of order `p^{n+1}`, and an isomorphism
`Φ : M/⟨a⟩ → M` of `ℤ_p`-modules with `Φ(s + ⟨a⟩) = s` for all `s ∈ S`.

Formalisation: heights are group-level (`pUlm M p ξ`, as in `ExtensionThm.lean`); `u_ξ(T)` is
`ulmInv (torsion M) p ξ` (`UlmInvariants.lean`); `⟨a⟩` is `Submodule.span ℤ_[p] {a}` (equal to the
cyclic subgroup, as `a` is torsion); "infinite" is `ℵ₀ ≤ u_{α+n}(T)`.

Proof (the paper's). Let `B = p^α M` and `U = T(B) = p^α M ∩ T`.
* *Choice of `A`.* `u_n(U) = u_{α+n}(T)` (`pUlm_add`, `pUlm_inf_torsion`) is infinite; choose
  `s₀, s₁, … ∈ (p^n U)[p]` linearly independent modulo `(p^{n+1} U)[p]` and `eᵢ ∈ U` with
  `p^n eᵢ = sᵢ`; `C = Σᵢ ℤ_p eᵢ` is `⊕ᵢ ⟨eᵢ⟩` with each `eᵢ` of order `p^{n+1}`, and `C` is pure in
  `U` (a combination with least valuation `v ≤ n` of the coefficients has height exactly `v` in
  `U`); `U` is pure in `B`, so `C` is a bounded pure submodule of `B` and `B = C ⊕ B₁` (Kulikov,
  `IsPureSubmodule.exists_isCompl_of_bounded`). The finitely generated module `S ∩ B` projects into
  `⊕_{i<k} ⟨eᵢ⟩` for some `k`; put `a = e_k`, `A = ⟨a⟩`, `B₃ = ⊕_{i≠k} ⟨eᵢ⟩ ⊕ B₁`, so `B = A ⊕ B₃`
  and `S ∩ B ⊆ B₃`. By purity `a ∉ pU`;
  also `A ∩ S = 0`.
* *Ulm invariants of `M/A`.* `T(M/A) = T/A`; `U = A ⊕ U₃` with `U₃ = U ∩ B₃ = ⊕_{i≠k} ⟨eᵢ⟩ ⊕ T(B₁)`,
  and `A ⊕ ⊕_{i≠k} ⟨eᵢ⟩ ≅ ⊕_{i≠k} ⟨eᵢ⟩`, so `p^α(T/A) = U/A ≅ U₃ ≅ U` (`lem:std` (b),
  `pUlm_quotient_of_finite`); hence `u_ξ(T/A) = u_ξ(T)` for `ξ ≥ α` and `u_∞(T/A) = u_∞(T)`. For
  `ξ < α` (so `ξ + 1 < α`, `α` being a limit):
  `p^ξ(T/A) = p^ξ T/A` and `V_ξ(T/A) = {x + A : x ∈ p^ξ T, px ∈ A}`; `x + A ↦ px + pA` is a
  homomorphism `V_ξ(T/A) → A/pA`, onto because `a ∈ p^{ξ+1} T`, with kernel
  `(V_ξ(T) + A)/A ≅ V_ξ(T)/A[p]`; comparing these exact sequences for `ξ` and `ξ + 1` gives
  `V_ξ(T/A)/V_{ξ+1}(T/A) ≅ V_ξ(T)/V_{ξ+1}(T)`. So `SameUlmInvariants p (M ⧸ A) M`.
* *Heights of `S` in `M/A`.* For `f ∈ S`: `f + A ∈ p^ξ(M/A)` iff `f ∈ p^ξ M + A`
  (`pUlm_quotient_of_finite`). For `ξ ≤ α` this is `f ∈ p^ξ M`, as `A ⊆ p^ξ M`. For
  `ξ = α + ξ' > α`: `p^ξ M = p^{ξ'} B = p^{ξ'} A ⊕ p^{ξ'} B₃` (`pUlm_add`); if `f = y + a'` with
  `y ∈ p^{ξ'} B`, `a' ∈ A`, then `f ∈ S ∩ B ⊆ B₃`, so `f` is the `B₃`-component of `y`, which lies
  in `p^{ξ'} B₃ ⊆ p^ξ M`. So `h_{M/A}(f + A) = h_M(f)`.
* *Conclusion.* `(S + A)/A → S`, `f + A ↦ f`, is a height-preserving isomorphism between finitely
  generated submodules of `M/A` and of `M` with torsion quotients; by `thm:ext`
  (`exists_extend_linearEquiv`) it extends to `Φ : M/A ≃ M`.
-/

namespace AbelianCC

section SelfSimHelpers

universe u

namespace SelfSimAux

section Compl

variable {p : ℕ} [Fact p.Prime] {N : Type*} [AddCommGroup N] [Module ℤ_[p] N]

/-- Key lemma: purity/independence of the family `e`, by induction on the exponent. -/
theorem key (n : ℕ) (e : ℕ → N) (he : ∀ i, (p : ℤ_[p]) ^ (n + 1) • e i = 0)
    (hind : ∀ (s : Finset ℕ) (c : ℕ → ℤ_[p]) (x : N),
      ∑ i ∈ s, c i • ((p : ℤ_[p]) ^ n • e i) = (p : ℤ_[p]) ^ (n + 1) • x → ∀ i ∈ s, (p : ℤ_[p]) ∣
      c i) :
    ∀ (j : ℕ) (s : Finset ℕ) (c : ℕ → ℤ_[p]) (x : N), ∑ i ∈ s, c i • e i = (p : ℤ_[p]) ^ j • x →
      ∀ i ∈ s, ∃ c' : ℤ_[p], c i • e i = ((p : ℤ_[p]) ^ j * c') • e i := by
  intro j
  induction j with
  | zero => intro s c x _ i _; exact ⟨c i, by simp⟩
  | succ j ih =>
    intro s c x hx
    have hx' : ∑ i ∈ s, c i • e i = (p : ℤ_[p]) ^ j • ((p : ℤ_[p]) • x) := by
      rw [hx, smul_smul, ← pow_succ]
    obtain ⟨c', hc'⟩ : ∃ c' : ℕ → ℤ_[p], ∀ i ∈ s, c i • e i = ((p : ℤ_[p]) ^ j * c' i) • e i := by
      have := ih s c _ hx'
      choose! c' hc' using this
      exact ⟨c', hc'⟩
    by_cases hj : n + 1 ≤ j
    · refine fun i hi => ⟨0, ?_⟩
      have h0 : (p : ℤ_[p]) ^ j • e i = 0 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
        rw [pow_add, mul_comm, mul_smul, he, smul_zero]
      rw [hc' i hi, mul_comm, mul_smul, h0, smul_zero, mul_zero, zero_smul]
    · have hjn : j ≤ n := by omega
      have hsum : ∑ i ∈ s, c' i • ((p : ℤ_[p]) ^ n • e i) = (p : ℤ_[p]) ^ (n + 1) • x := by
        have h1 : (p : ℤ_[p]) ^ j • ∑ i ∈ s, c' i • e i = (p : ℤ_[p]) ^ j • ((p : ℤ_[p]) • x) := by
          rw [← hx', Finset.smul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hc' i hi, smul_smul, mul_comm, mul_smul]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjn
        have h2 := congrArg (fun y => (p : ℤ_[p]) ^ m • y) h1
        simp only [← mul_smul, ← pow_add] at h2
        have h3 : ∑ i ∈ s, c' i • ((p : ℤ_[p]) ^ (j + m) • e i) = (p : ℤ_[p]) ^ (m + j) • ∑ i ∈ s,
            c' i • e i := by
          rw [Finset.smul_sum, add_comm m j]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_comm]
        rw [h3, h2]
        congr 1
        ring
      intro i hi
      obtain ⟨d, hd⟩ := hind s c' x hsum i hi
      exact ⟨d, by rw [hc' i hi, hd]; congr 1; ring⟩


/-- Elements of the span of `e '' T` are finite combinations with indices in `T`. -/
theorem exists_sum_of_mem_span (e : ℕ → N) (T : Set ℕ) {x : N}
    (hx : x ∈ Submodule.span ℤ_[p] (e '' T)) :
    ∃ (s : Finset ℕ) (l : ℕ → ℤ_[p]), (↑s ⊆ T) ∧ x = ∑ i ∈ s, l i • e i := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℤ_[p]).1 hx
  refine ⟨l.support, l, hl, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum]

theorem sum_mem_span_range (e : ℕ → N) (s : Finset ℕ) (l : ℕ → ℤ_[p]) :
    ∑ i ∈ s, l i • e i ∈ Submodule.span ℤ_[p] (Set.range e) :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The submodule `⟨e i⟩` has a complement containing a given finitely generated submodule, for some
`i`. -/
theorem exists_compl (n : ℕ) (e : ℕ → N) (he : ∀ i, (p : ℤ_[p]) ^ (n + 1) • e i = 0)
    (hind : ∀ (s : Finset ℕ) (c : ℕ → ℤ_[p]) (x : N),
      ∑ i ∈ s, c i • ((p : ℤ_[p]) ^ n • e i) = (p : ℤ_[p]) ^ (n + 1) • x → ∀ i ∈ s, (p : ℤ_[p]) ∣
      c i)
    {F : Submodule ℤ_[p] N} (hF : F.FG) :
    ∃ (k : ℕ) (B₃ : Submodule ℤ_[p] N), IsCompl (Submodule.span ℤ_[p] {e k}) B₃ ∧ F ≤ B₃ := by
  have hkey := key n e he hind
  set C : Submodule ℤ_[p] N := Submodule.span ℤ_[p] (Set.range e) with hC
  have hpure : IsPureSubmodule C := by
    intro r x hrx
    by_cases hr : r = 0
    · exact ⟨0, zero_mem _, by simp [hr]⟩
    obtain ⟨u, v, rfl⟩ : ∃ (u : ℤ_[p]ˣ) (v : ℕ), r = (u : ℤ_[p]) * (p : ℤ_[p]) ^ v :=
      ⟨_, _, PadicInt.unitCoeff_spec hr⟩
    obtain ⟨s, l, -, hl⟩ := exists_sum_of_mem_span e Set.univ (by rwa [Set.image_univ])
    have hrx' : ((u : ℤ_[p]) * (p : ℤ_[p]) ^ v) • x = (p : ℤ_[p]) ^ v • ((u : ℤ_[p]) • x) := by
      rw [smul_smul, mul_comm]
    obtain ⟨c', hc'⟩ : ∃ c' : ℕ → ℤ_[p], ∀ i ∈ s, l i • e i = ((p : ℤ_[p]) ^ v * c' i) • e i := by
      have := hkey v s l _ (hl.symm.trans hrx')
      choose! c' hc' using this
      exact ⟨c', hc'⟩
    refine ⟨((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ∑ i ∈ s, c' i • e i, ?_, ?_⟩
    · exact Submodule.smul_mem _ _ (sum_mem_span_range e s c')
    · rw [smul_smul]
      have hu : (u : ℤ_[p]) * (p : ℤ_[p]) ^ v * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = (p : ℤ_[p]) ^ v := by
        calc (u : ℤ_[p]) * (p : ℤ_[p]) ^ v * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
            = ((u : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * (p : ℤ_[p]) ^ v := by ring
          _ = _ := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      rw [hu, Finset.smul_sum, hl]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hc' i hi, smul_smul]
  have hbdd : ∀ x ∈ C, (p : ℤ_[p]) ^ (n + 1) • x = 0 := by
    intro x hx
    obtain ⟨s, l, -, rfl⟩ := exists_sum_of_mem_span e Set.univ (by rwa [Set.image_univ])
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, he, smul_zero]
  obtain ⟨K, hK⟩ := hpure.exists_isCompl_of_bounded (r := (p : ℤ_[p]) ^ (n + 1))
    (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) hbdd
  -- decomposition of the generators
  obtain ⟨gs, hgs⟩ := hF
  have hdec : ∀ f : N, ∃ c ∈ C, ∃ b ∈ K, c + b = f := by
    intro f
    have : f ∈ C ⊔ K := by rw [hK.sup_eq_top]; trivial
    obtain ⟨c, hc, b, hb, h⟩ := Submodule.mem_sup.1 this
    exact ⟨c, hc, b, hb, h⟩
  choose cf hcf bf hbf hsum using hdec
  have hbound : ∀ f : N, ∃ m : ℕ, cf f ∈ Submodule.span ℤ_[p] (e '' {i | i < m}) := by
    intro f
    obtain ⟨s, l, -, hl⟩ := exists_sum_of_mem_span e Set.univ (by rw [Set.image_univ]; exact hcf f)
    refine ⟨s.sup id + 1, ?_⟩
    rw [hl]
    refine Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_, rfl⟩)
    have := Finset.le_sup (f := id) hi
    simp only [id] at this
    show i < s.sup id + 1
    omega
  choose m hm using hbound
  set k : ℕ := gs.sup m with hk
  set C' : Submodule ℤ_[p] N := Submodule.span ℤ_[p] (e '' {i | i ≠ k}) with hC'
  refine ⟨k, C' ⊔ K, ⟨?_, ?_⟩, ?_⟩
  · -- disjoint
    rw [Submodule.disjoint_def]
    intro t ht1 ht2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht1
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 ht2
    have hC'C : C' ≤ C := Submodule.span_mono (Set.image_subset_range _ _)
    have hek : e k ∈ C := Submodule.subset_span ⟨k, rfl⟩
    have hyC : y ∈ C := by
      have : y = c • e k - x := by rw [← hxy]; abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hek) (hC'C hx)
    have hy0 : y = 0 := by
      have : y ∈ C ⊓ K := ⟨hyC, hy⟩
      rw [hK.disjoint.eq_bot] at this
      exact this
    rw [hy0, add_zero] at hxy
    obtain ⟨s, l, hs, rfl⟩ := exists_sum_of_mem_span e _ hx
    have hks : k ∉ s := fun h => hs h rfl
    have hz : ∑ i ∈ insert k s, (if i = k then c else - l i) • e i = (p : ℤ_[p]) ^ (n + 1) •
        (0 : N) := by
      rw [Finset.sum_insert hks, smul_zero]
      simp only [↓reduceIte]
      have : ∑ i ∈ s, (if i = k then c else - l i) • e i = - ∑ i ∈ s, l i • e i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≠ k := fun h => hks (h ▸ hi)
        simp only [hik, ↓reduceIte, neg_smul]
      rw [this, hxy]
      abel
    obtain ⟨c', hc'⟩ := hkey (n + 1) _ _ _ hz k (Finset.mem_insert_self _ _)
    simp only [↓reduceIte] at hc'
    rw [hc', mul_comm, mul_smul, he, smul_zero]
  · -- codisjoint
    rw [codisjoint_iff, eq_top_iff]
    rw [← hK.sup_eq_top]
    refine sup_le ?_ (le_sup_of_le_right le_sup_right)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    by_cases hik : i = k
    · subst hik
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.subset_span ⟨i, hik, rfl⟩))
  · -- F ≤ B₃
    rw [← hgs, Submodule.span_le]
    intro f hf
    rw [← hsum f]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right (hbf f))
    refine Submodule.span_mono (Set.image_mono ?_) (hm f)
    intro i hi
    have : m f ≤ k := Finset.le_sup (f := m) hf
    show i ≠ k
    have hi' : i < m f := hi
    omega

end Compl

section Choice

variable {p : ℕ} [Fact p.Prime] {M : Type u} [AddCommGroup M] [Module ℤ_[p] M]

/-- `p^α M` as a `ℤ_p`-submodule. -/
noncomputable def ulmSub (p : ℕ) [Fact p.Prime] (M : Type u) [AddCommGroup M] [Module ℤ_[p] M]
    (α : Ordinal.{u}) : Submodule ℤ_[p] M where
  carrier := pUlm M p α
  add_mem' := fun ha hb => add_mem ha hb
  zero_mem' := zero_mem _
  smul_mem' := fun c _ hx => smul_mem_pUlm c hx

theorem mem_ulmSub {α : Ordinal.{u}} {x : M} : x ∈ ulmSub p M α ↔ x ∈ pUlm M p α := Iff.rfl

omit [Fact p.Prime] [Module ℤ_[p] M] in
/-- `p^{α+k} M = p^k (p^α M)`. -/
theorem mem_pUlm_add_nat (α : Ordinal.{u}) (k : ℕ) {x : M} :
    x ∈ pUlm M p (α + k) ↔ ∃ y ∈ pUlm M p α, p ^ k • y = x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, pUlm_add_one, mem_pMul]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, hy, rfl⟩ := (ih).1 hz
      exact ⟨y, hy, by rw [smul_smul, ← pow_succ']⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨p ^ k • y, (ih).2 ⟨y, hy, rfl⟩, by rw [smul_smul, ← pow_succ']⟩

omit [Fact p.Prime] [Module ℤ_[p] M] in
theorem nsmul_mem_pUlm_add_nat {α : Ordinal.{u}} {y : M} (hy : y ∈ pUlm M p α) (k : ℕ) :
    p ^ k • y ∈ pUlm M p (α + k) := (mem_pUlm_add_nat α k).2 ⟨y, hy, rfl⟩


theorem exists_family (n : ℕ) {α : Ordinal.{u}}
    (hu : Cardinal.aleph0 ≤ ulmInv (torsion M) p (α + n)) :
    ∃ e : ℕ → M, (∀ i, e i ∈ pUlm M p α) ∧ (∀ i, (p : ℤ_[p]) ^ (n + 1) • e i = 0) ∧
      ∀ (s : Finset ℕ) (c : ℕ → ℤ_[p]) (x : M), x ∈ pUlm M p α →
        ∑ i ∈ s, c i • ((p : ℤ_[p]) ^ n • e i) = (p : ℤ_[p]) ^ (n + 1) • x → ∀ i ∈ s, (p : ℤ_[p]) ∣
        c i := by
  rw [ulmInv_torsion] at hu
  let H : AddSubgroup M := socleAt M p (α + n)
  let K : AddSubgroup M := socleAt M p (α + n + 1)
  have hu' : Cardinal.aleph0 ≤ Module.rank (ZMod p) (FpQuot p H K) := hu
  obtain ⟨s, hs, hli⟩ := exists_set_linearIndependent (ZMod p) (FpQuot p H K)
  have hinf : Infinite s := by
    rw [← Cardinal.aleph0_le_mk_iff, hs]; exact hu'
  let emb : ℕ ↪ s := Infinite.natEmbedding s
  let v : ℕ → FpQuot p H K := fun i => (emb i : FpQuot p H K)
  have hv : LinearIndependent (ZMod p) v := hli.comp emb emb.injective
  have hd : ∀ i, ∃ d : H, QuotientAddGroup.mk d = v i := fun i => QuotientAddGroup.mk_surjective _
  choose d hd using hd
  have hdU : ∀ i, (d i : M) ∈ pUlm M p (α + n) := fun i => (mem_socleAt.1 (d i).2).1
  have hde : ∀ i, ∃ y ∈ pUlm M p α, p ^ n • y = (d i : M) := fun i =>
      (mem_pUlm_add_nat α n).1 (hdU i)
  choose e he1 he2 using hde
  have hpd : ∀ i, p • (d i : M) = 0 := fun i => (mem_socleAt.1 (d i).2).2
  have hq : ∀ j, (p : ℤ_[p]) ^ n • e j = (d j : M) := by
    intro j
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact he2 j
  have hpd' : ∀ j, (p : ℤ_[p]) • (d j : M) = 0 := by
    intro j
    rw [Nat.cast_smul_eq_nsmul ℤ_[p] p]
    exact hpd j
  have he3 : ∀ i, (p : ℤ_[p]) ^ (n + 1) • e i = 0 := by
    intro i
    rw [pow_succ', mul_smul, hq]
    exact hpd' i
  refine ⟨e, he1, he3, ?_⟩
  intro s c x hx hsum i hi
  have hcd : ∀ j, ∃ m : ℕ, ∃ t : ℤ_[p], c j = m + p * t := by
    intro j
    obtain ⟨m, -, hm⟩ := PadicInt.exists_mem_range (c j)
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
    obtain ⟨t, ht⟩ := hm
    exact ⟨m, t, by linear_combination ht⟩
  choose nn tt hnt using hcd
  have hterm : ∀ j, c j • ((p : ℤ_[p]) ^ n • e j) = nn j • (d j : M) := by
    intro j
    rw [hq, hnt j, add_smul, mul_smul, Nat.cast_smul_eq_nsmul, smul_comm, hpd', smul_zero, add_zero]
  have hy : ∑ j ∈ s, nn j • (d j : M) ∈ pUlm M p (α + n + 1) := by
    rw [← Finset.sum_congr rfl fun j _ => hterm j, hsum, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
      show α + n + 1 = α + ((n + 1 : ℕ) : Ordinal.{u}) by rw [Nat.cast_succ, add_assoc]]
    exact nsmul_mem_pUlm_add_nat hx (n + 1)
  have hmk : (QuotientAddGroup.mk (∑ j ∈ s, nn j • d j) : FpQuot p H K) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, mem_sup_pMul_iff p H K (pMul_socleAt_le p _ K)]
    simp only [AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_nsmul]
    refine mem_socleAt.2 ⟨hy, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_comm, hpd, smul_zero]
  have hmap : (QuotientAddGroup.mk (∑ j ∈ s, nn j • d j) : FpQuot p H K) =
      ∑ j ∈ s, ((nn j : ℕ) : ZMod p) • v j := by
    have := map_sum (QuotientAddGroup.mk' (K.addSubgroupOf H ⊔ pMul p (⊤ : AddSubgroup H)))
      (fun j => nn j • d j) s
    simp only [QuotientAddGroup.mk'_apply, map_nsmul] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_smul_eq_nsmul, hd]
  have hz := (linearIndependent_iff'.1 hv) s (fun j => ((nn j : ℕ) : ZMod p)) (by rw [← hmap, hmk])
      i hi
  have hdvd : p ∣ nn i := (ZMod.natCast_eq_zero_iff (nn i) p).1 hz
  rw [hnt i]
  exact dvd_add (Nat.cast_dvd_cast hdvd) (dvd_mul_right _ _)


theorem exists_decomp (n : ℕ) {α : Ordinal.{u}}
    (hu : Cardinal.aleph0 ≤ ulmInv (torsion M) p (α + n)) {S : Submodule ℤ_[p] M} (hS : S.FG) :
    ∃ (a : M) (B₃ : Submodule ℤ_[p] M), a ∈ pUlm M p α ∧ p ^ (n + 1) • a = 0 ∧
      p ^ n • a ∉ pUlm M p (α + ((n + 1 : ℕ) : Ordinal.{u})) ∧ B₃ ≤ ulmSub p M α ∧
      Disjoint (Submodule.span ℤ_[p] {a}) B₃ ∧ Submodule.span ℤ_[p] {a} ⊔ B₃ = ulmSub p M α ∧
      S ⊓ ulmSub p M α ≤ B₃ := by
  obtain ⟨e, he1, he2, he3⟩ := exists_family n hu
  let Bs : Submodule ℤ_[p] M := ulmSub p M α
  let eN : ℕ → Bs := fun i => ⟨e i, he1 i⟩
  have heN : ∀ i, (p : ℤ_[p]) ^ (n + 1) • eN i = 0 := fun i => Subtype.ext (he2 i)
  have hindN : ∀ (s : Finset ℕ) (c : ℕ → ℤ_[p]) (x : Bs),
      ∑ i ∈ s, c i • ((p : ℤ_[p]) ^ n • eN i) = (p : ℤ_[p]) ^ (n + 1) • x →
        ∀ i ∈ s, (p : ℤ_[p]) ∣ c i := by
    intro s c x h
    refine he3 s c x x.2 ?_
    have := congrArg (fun y : Bs => (y : M)) h
    simpa using this
  have hSfg : (S ⊓ Bs).FG := by
    have : Module.Finite ℤ_[p] S := Module.Finite.iff_fg.2 hS
    have : IsNoetherian ℤ_[p] S := isNoetherian_of_isNoetherianRing_of_finite ℤ_[p] S
    have := (IsNoetherian.noetherian (Submodule.comap S.subtype Bs)).map S.subtype
    rwa [Submodule.map_comap_subtype] at this
  have hFfg : (Submodule.comap Bs.subtype S).FG := by
    refine Submodule.fg_of_fg_map_injective Bs.subtype Bs.injective_subtype ?_
    rwa [Submodule.map_comap_subtype, inf_comm]
  obtain ⟨k, B₃', hcompl, hF⟩ := exists_compl n eN heN hindN hFfg
  have he2' : p ^ (n + 1) • e k = 0 := by
    have := he2 k
    rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at this
  have hspan : Submodule.span ℤ_[p] {e k} = (Submodule.span ℤ_[p] {eN k}).map Bs.subtype := by
    rw [Submodule.map_span, Set.image_singleton]; rfl
  refine ⟨e k, B₃'.map Bs.subtype, he1 k, he2', ?_, Submodule.map_subtype_le _ _, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨x, hx, hxe⟩ := (mem_pUlm_add_nat α (n + 1)).1 h
    have := he3 {k} (fun _ => 1) x hx (by
      rw [Finset.sum_singleton, one_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← Nat.cast_pow,
        Nat.cast_smul_eq_nsmul]
      exact hxe.symm)
    have h1 : (p : ℤ_[p]) ∣ 1 := this k (Finset.mem_singleton_self k)
    exact PadicInt.p_nonunit (isUnit_of_dvd_one h1)
  · rw [hspan]
    exact Submodule.disjoint_map Bs.injective_subtype hcompl.disjoint
  · rw [hspan, ← Submodule.map_sup, hcompl.sup_eq_top, Submodule.map_subtype_top]
  · intro x hx
    have hxF : (⟨x, hx.2⟩ : Bs) ∈ Submodule.comap Bs.subtype S := hx.1
    exact ⟨_, hF hxF, rfl⟩

end Choice


section Quot

variable {p : ℕ} {G G' : Type u} [AddCommGroup G] [AddCommGroup G']

/-- Comparison of `fpDim` along a homomorphism that is onto modulo `K'` and has the right kernel
condition. -/
theorem fpDim_congr_of_hom (H K : AddSubgroup G) (H' K' : AddSubgroup G') (hK : pMul p H ≤ K)
    (hK' : pMul p H' ≤ K') (μ : H →+ H') (hμ : ∀ y : H', ∃ x : H, ((y : G') - (μ x : G')) ∈ K')
    (hker : ∀ x : H, (μ x : G') ∈ K' ↔ (x : G) ∈ K) : fpDim p H K = fpDim p H' K' := by
  let ν : H →+ FpQuot p H' K' := (QuotientAddGroup.mk' _).comp μ
  have hsurj : Function.Surjective ν := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      obtain ⟨x, hx⟩ := hμ y
      refine ⟨x, ?_⟩
      show (QuotientAddGroup.mk (μ x) : FpQuot p H' K') = QuotientAddGroup.mk y
      rw [QuotientAddGroup.eq, mem_sup_pMul_iff p H' K' hK']
      have : (-μ x + y : H') = y - μ x := by abel
      rw [this]
      exact hx
  have hk : ∀ x : H, ν x = 0 ↔ (x : G) ∈ K := by
    intro x
    show (QuotientAddGroup.mk (μ x) : FpQuot p H' K') = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, mem_sup_pMul_iff p H' K' hK']
    exact hker x
  exact fpDim_eq_rank_of_hom p H K hK ν hsurj hk


theorem mem_pUlm_quot (A : AddSubgroup G) (hA : (A : Set G).Finite) (ξ : Ordinal.{u}) {y : G ⧸ A} :
    y ∈ pUlm (G ⧸ A) p ξ ↔ ∃ x ∈ pUlm G p ξ, (x : G ⧸ A) = y := by
  rw [pUlm_quotient_of_finite p A hA ξ, AddSubgroup.mem_map]
  rfl

/-- Ulm invariants of a quotient by a finite subgroup, in terms of elementary conditions in `G`. -/
theorem ulmInv_quot_eq [Fact p.Prime] (A : AddSubgroup G) (hA : (A : Set G).Finite)
    (ξ : Ordinal.{u}) (K : AddSubgroup G)
    (hi : ∀ x ∈ pUlm G p ξ, p • x ∈ A →
      ∃ x' ∈ socleAt G p ξ, ∃ x'' ∈ pUlm G p (ξ + 1), x - x' - x'' ∈ A)
    (hii : ∀ x ∈ socleAt G p ξ, (∃ x' ∈ pUlm G p (ξ + 1), x - x' ∈ A) ↔ x ∈ K) :
    ulmInv (G ⧸ A) p ξ = fpDim p (socleAt G p ξ) K := by
  have hmemQ : ∀ x : G, x ∈ pUlm G p ξ → (x : G ⧸ A) ∈ pUlm (G ⧸ A) p ξ :=
    fun x hx => (mem_pUlm_quot A hA ξ).2 ⟨x, hx, rfl⟩
  let μ : socleAt G p ξ →+ socleAt (G ⧸ A) p ξ :=
    { toFun := fun x => ⟨(x : G), mem_socleAt.2 ⟨hmemQ x (mem_socleAt.1 x.2).1, by
        rw [← QuotientAddGroup.mk_nsmul, (mem_socleAt.1 x.2).2]; rfl⟩⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  symm
  refine fpDim_congr_of_hom (socleAt G p ξ) K (socleAt (G ⧸ A) p ξ) (socleAt (G ⧸ A) p (ξ + 1))
    (pMul_le_of_le_torsionBy (fun _ hx => (AddSubgroup.mem_inf.1 hx).2) _)
    (pMul_socleAt_le p _ _) μ ?_ ?_
  · intro y
    obtain ⟨x0, hx0, hxy⟩ := (mem_pUlm_quot A hA ξ).1 (mem_socleAt.1 y.2).1
    have hpy := (mem_socleAt.1 y.2).2
    have hp : p • x0 ∈ A := by
      rw [← hxy, ← QuotientAddGroup.mk_nsmul] at hpy
      exact (QuotientAddGroup.eq_zero_iff _).1 hpy
    obtain ⟨x', hx', x'', hx'', hxx⟩ := hi x0 hx0 hp
    refine ⟨⟨x', hx'⟩, ?_⟩
    have hx'' : (x'' : G ⧸ A) = (y : G ⧸ A) - (x' : G ⧸ A) := by
      rw [← hxy, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq]
      have : -x'' + (x0 - x') = x0 - x' - x'' := by abel
      rw [this]
      exact hxx
    show (y : G ⧸ A) - (x' : G ⧸ A) ∈ socleAt (G ⧸ A) p (ξ + 1)
    rw [mem_socleAt, ← hx'']
    refine ⟨(mem_pUlm_quot A hA (ξ + 1)).2 ⟨x'', ‹_›, rfl⟩, ?_⟩
    rw [hx'', smul_sub, hpy, ← QuotientAddGroup.mk_nsmul, (mem_socleAt.1 hx').2]
    simp
  · intro x
    show (x : G ⧸ A) ∈ socleAt (G ⧸ A) p (ξ + 1) ↔ _
    have hpx : p • (x : G ⧸ A) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, (mem_socleAt.1 x.2).2]; rfl
    rw [← hii x x.2, mem_socleAt, mem_pUlm_quot A hA (ξ + 1)]
    simp only [hpx, and_true]
    constructor
    · rintro ⟨x', hx', hxx⟩
      refine ⟨x', hx', ?_⟩
      have := QuotientAddGroup.eq.1 hxx
      rw [sub_eq_neg_add]
      exact this
    · rintro ⟨x', hx', hxx⟩
      refine ⟨x', hx', QuotientAddGroup.eq.2 ?_⟩
      rwa [sub_eq_neg_add] at hxx

end Quot


section Proj

variable {p : ℕ} {N : Type u} [AddCommGroup N]

theorem exists_proj (A' B' : AddSubgroup N) (hd : Disjoint A' B')
    (hs : ∀ x : N, ∃ a ∈ A', ∃ b ∈ B', a + b = x) :
    ∃ P : N →+ N, (∀ x, P x ∈ B') ∧ ∀ x, x - P x ∈ A' := by
  choose a ha b hb hab using hs
  have hadd : ∀ x y : N, b (x + y) = b x + b y := by
    intro x y
    have h0 : a (x + y) + b (x + y) = (a x + b x) + (a y + b y) := by rw [hab, hab, hab]
    have h3 : a (x + y) + b (x + y) - (a x + a y) = b x + b y := by rw [h0]; abel
    have h2 : a (x + y) - (a x + a y) = (b x + b y) - b (x + y) := by rw [← h3]; abel
    have h1 : a (x + y) - (a x + a y) ∈ A' ⊓ B' :=
      AddSubgroup.mem_inf.2 ⟨sub_mem (ha _) (add_mem (ha _) (ha _)),
        h2 ▸ sub_mem (add_mem (hb _) (hb _)) (hb _)⟩
    rw [hd.eq_bot, AddSubgroup.mem_bot, h2, sub_eq_zero] at h1
    exact h1.symm
  refine ⟨AddMonoidHom.mk' b hadd, fun x => hb x, fun x => ?_⟩
  show x - b x ∈ A'
  have : x - b x = a x := (eq_sub_of_add_eq (hab x)).symm
  rw [this]
  exact ha x

theorem exists_comp_pUlm (A' B' : AddSubgroup N) (hd : Disjoint A' B')
    (hs : ∀ x : N, ∃ a ∈ A', ∃ b ∈ B', a + b = x) (ξ : Ordinal.{u}) {x : N} (hx : x ∈ pUlm N p ξ) :
    ∃ y ∈ B', x - y ∈ A' ∧ y ∈ pUlm N p ξ := by
  obtain ⟨P, hP1, hP2⟩ := exists_proj A' B' hd hs
  exact ⟨P x, hP1 x, hP2 x, map_pUlm_le P p ξ ⟨x, hx, rfl⟩⟩

end Proj

section Decomp

variable {p : ℕ} [Fact p.Prime] {M : Type u} [AddCommGroup M] [Module ℤ_[p] M]

/-- The data produced by the choice step: `a` of order `p^{n+1}` and height `α` in `B = p^α M`, with
`B = ⟨a⟩ ⊕ B₃`. -/
structure Decomp (α : Ordinal.{u}) (n : ℕ) (a : M) (B₃ : Submodule ℤ_[p] M) : Prop where
  mem : a ∈ pUlm M p α
  order : p ^ (n + 1) • a = 0
  height : p ^ n • a ∉ pUlm M p (α + ((n + 1 : ℕ) : Ordinal.{u}))
  le : B₃ ≤ ulmSub p M α
  disj : Disjoint (Submodule.span ℤ_[p] {a}) B₃
  sup : Submodule.span ℤ_[p] {a} ⊔ B₃ = ulmSub p M α

variable {α : Ordinal.{u}} {n : ℕ} {a : M} {B₃ : Submodule ℤ_[p] M}

theorem Decomp.span_le (D : Decomp α n a B₃) : Submodule.span ℤ_[p] {a} ≤ ulmSub p M α :=
  D.sup ▸ le_sup_left

theorem Decomp.mem_pUlm_of_mem_span (D : Decomp α n a B₃) {z : M}
    (hz : z ∈ Submodule.span ℤ_[p] {a}) {ξ : Ordinal.{u}} (hξ : ξ ≤ α) : z ∈ pUlm M p ξ :=
  pUlm_anti M p hξ (D.span_le hz)

theorem Decomp.mem_span_iff (D : Decomp α n a B₃) {z : M} :
    z ∈ Submodule.span ℤ_[p] {a} ↔ ∃ m : ℕ, z = m • a := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec (p := p) (n + 1) c)
    refine ⟨c.appr (n + 1), ?_⟩
    have hc : c = (c.appr (n + 1) : ℤ_[p]) + t * (p : ℤ_[p]) ^ (n + 1) := by rw [ht]; ring
    have hord : (p : ℤ_[p]) ^ (n + 1) • a = 0 := by
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; exact D.order
    calc c • a = ((c.appr (n + 1) : ℤ_[p]) + t * (p : ℤ_[p]) ^ (n + 1)) • a := by rw [← hc]
      _ = c.appr (n + 1) • a := by
        rw [add_smul, mul_smul, hord, smul_zero, add_zero, Nat.cast_smul_eq_nsmul]
  · rintro ⟨m, rfl⟩
    exact ⟨(m : ℤ_[p]), by rw [Nat.cast_smul_eq_nsmul]⟩

theorem Decomp.finite (D : Decomp α n a B₃) :
    ((Submodule.span ℤ_[p] {a}).toAddSubgroup : Set M).Finite := by
  have hp : 0 < p ^ (n + 1) := pow_pos (Fact.out : p.Prime).pos _
  have : ((Submodule.span ℤ_[p] {a}).toAddSubgroup : Set M) ⊆
      Set.range (fun m : Fin (p ^ (n + 1)) => (m : ℕ) • a) := by
    intro z hz
    obtain ⟨m, rfl⟩ := D.mem_span_iff.1 hz
    refine ⟨⟨m % p ^ (n + 1), Nat.mod_lt _ hp⟩, ?_⟩
    show (m % p ^ (n + 1)) • a = m • a
    conv_rhs => rw [← Nat.mod_add_div m (p ^ (n + 1)), add_smul, mul_comm (p ^ (n + 1)), mul_smul,
        D.order,
      smul_zero, add_zero]
  exact (Set.finite_range _).subset this

theorem Decomp.addOrderOf_eq (D : Decomp α n a B₃) : addOrderOf a = p ^ (n + 1) := by
  refine addOrderOf_eq_prime_pow (fun h => D.height ?_) D.order
  have : p ^ n • a = 0 := h
  rw [this]
  exact zero_mem _

theorem Decomp.exists_of_mem_span (D : Decomp α n a B₃) {z : M} (hz : z ∈ Submodule.span ℤ_[p] {a})
    (hpz : p • z = 0) : ∃ m : ℕ, z = m • (p ^ n • a) := by
  obtain ⟨m, rfl⟩ := D.mem_span_iff.1 hz
  have h1 : (p * m) • a = 0 := by rw [mul_smul]; exact hpz
  have h2 : p ^ (n + 1) ∣ p * m := by
    rw [← D.addOrderOf_eq]; exact addOrderOf_dvd_of_nsmul_eq_zero h1
  rw [pow_succ'] at h2
  obtain ⟨m', hm'⟩ := Nat.dvd_of_mul_dvd_mul_left (Fact.out : p.Prime).pos h2
  exact ⟨m', by rw [hm', mul_comm, mul_smul]⟩

theorem Decomp.nsmul_mem_pUlm (D : Decomp α n a B₃) : p ^ n • a ∈ pUlm M p (α + n) :=
  nsmul_mem_pUlm_add_nat D.mem n

theorem Decomp.mem_of_mem_span_of_nsmul_eq_zero (D : Decomp α n a B₃) {z : M}
    (hz : z ∈ Submodule.span ℤ_[p] {a}) (hpz : p • z = 0) : z ∈ pUlm M p (α + n) := by
  obtain ⟨m, rfl⟩ := D.exists_of_mem_span hz hpz
  exact _root_.nsmul_mem D.nsmul_mem_pUlm m

theorem Decomp.mem_B₃ (D : Decomp α n a B₃) {x : M}
    (hx : x ∈ pUlm M p (α + ((n + 1 : ℕ) : Ordinal.{u}))) : x ∈ B₃ := by
  obtain ⟨y, hy, rfl⟩ := (mem_pUlm_add_nat α (n + 1)).1 hx
  have hy' : y ∈ ulmSub p M α := hy
  rw [← D.sup] at hy'
  obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.1 hy'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have : p ^ (n + 1) • c • a = 0 := by rw [smul_comm, D.order, smul_zero]
  rw [smul_add, this, zero_add]
  exact _root_.nsmul_mem hw _

theorem Decomp.exists_comp (D : Decomp α n a B₃) {ξ : Ordinal.{u}} (hξ : α ≤ ξ) {x : M}
    (hx : x ∈ pUlm M p ξ) : ∃ y ∈ B₃, x - y ∈ Submodule.span ℤ_[p] {a} ∧ y ∈ pUlm M p ξ := by
  let A' : AddSubgroup (pUlm M p α) :=
    (Submodule.span ℤ_[p] {a}).toAddSubgroup.addSubgroupOf (pUlm M p α)
  let B' : AddSubgroup (pUlm M p α) := B₃.toAddSubgroup.addSubgroupOf (pUlm M p α)
  have hd : Disjoint A' B' := by
    rw [AddSubgroup.disjoint_def]
    intro x hxA hxB
    have : (x : M) ∈ Submodule.span ℤ_[p] {a} ⊓ B₃ := ⟨hxA, hxB⟩
    rw [D.disj.eq_bot] at this
    exact Subtype.ext (by simpa using this)
  have hs : ∀ x : pUlm M p α, ∃ a ∈ A', ∃ b ∈ B', a + b = x := by
    intro x
    have hx' : (x : M) ∈ Submodule.span ℤ_[p] {a} ⊔ B₃ := by rw [D.sup]; exact x.2
    obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.1 hx'
    refine ⟨⟨z, D.span_le hz⟩, hz, ⟨w, D.le hw⟩, hw, Subtype.ext hzw⟩
  obtain ⟨ξ', rfl⟩ : ∃ ξ', ξ = α + ξ' := ⟨ξ - α, (Ordinal.add_sub_cancel_of_le hξ).symm⟩
  rw [← pUlm_add M p α ξ', AddSubgroup.mem_map] at hx
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y, hy, hxy, hyp⟩ := exists_comp_pUlm A' B' hd hs ξ' hx'
  refine ⟨(y : M), hy, hxy, ?_⟩
  rw [← pUlm_add M p α ξ', AddSubgroup.mem_map]
  exact ⟨y, hyp, rfl⟩

end Decomp


theorem exists_Decomp (n : ℕ) {α : Ordinal.{u}} {p : ℕ} [Fact p.Prime] {M : Type u} [AddCommGroup M]
    [Module ℤ_[p] M] (hu : Cardinal.aleph0 ≤ ulmInv (torsion M) p (α + n)) {S : Submodule ℤ_[p] M}
    (hS : S.FG) : ∃ (a : M) (B₃ : Submodule ℤ_[p] M), Decomp α n a B₃ ∧ S ⊓ ulmSub p M α ≤ B₃ := by
  obtain ⟨a, B₃, h1, h2, h3, h4, h5, h6, h7⟩ := exists_decomp n hu hS
  exact ⟨a, B₃, ⟨h1, h2, h3, h4, h5, h6⟩, h7⟩

section Quotient

variable {p : ℕ} [Fact p.Prime] {G : Type u} [AddCommGroup G]

theorem fpDim_lt_aleph0_of_sup_finite (V' Z : AddSubgroup G) (hZ : (Z : Set G).Finite) :
    fpDim p (V' ⊔ Z) V' < Cardinal.aleph0 := by
  have hfin : Finite (FpQuot p (V' ⊔ Z) V') := by
    have hsurj : Function.Surjective (fun z : Z =>
        (QuotientAddGroup.mk (⟨(z : G), AddSubgroup.mem_sup_right z.2⟩ : ↥(V' ⊔ Z)) : FpQuot p
            (V' ⊔ Z) V')) := by
      intro q
      induction q using QuotientAddGroup.induction_on with
      | H w =>
        obtain ⟨v, hv, z, hz, hvz⟩ := AddSubgroup.mem_sup.1 w.2
        refine ⟨⟨z, hz⟩, ?_⟩
        show (QuotientAddGroup.mk _ : FpQuot p (V' ⊔ Z) V') = QuotientAddGroup.mk w
        rw [QuotientAddGroup.eq]
        refine AddSubgroup.mem_sup_left ?_
        rw [AddSubgroup.mem_addSubgroupOf]
        have : -z + (w : G) = v := by rw [← hvz]; abel
        simpa [this] using hv
    have : Finite Z := hZ.to_subtype
    exact Finite.of_surjective _ hsurj
  have : Module.Finite (ZMod p) (FpQuot p (V' ⊔ Z) V') := Module.Finite.of_finite
  exact Module.rank_lt_aleph0 (ZMod p) _

end Quotient


section QuotientM

variable {p : ℕ} [Fact p.Prime] {M : Type u} [AddCommGroup M] [Module ℤ_[p] M]
  {α : Ordinal.{u}} {n : ℕ} {a : M} {B₃ : Submodule ℤ_[p] M}

theorem Decomp.ulmInv_quot_eq_fpDim (D : Decomp α n a B₃) (hlim : Order.IsSuccLimit α)
    (ξ : Ordinal.{u}) : ulmInv (M ⧸ Submodule.span ℤ_[p] {a}) p ξ =
      fpDim p (socleAt M p ξ)
        (socleAt M p (ξ + 1) ⊔ (socleAt M p ξ ⊓ (Submodule.span ℤ_[p] {a}).toAddSubgroup)) := by
  let A : AddSubgroup M := (Submodule.span ℤ_[p] {a}).toAddSubgroup
  have hmemA : ∀ z, z ∈ A ↔ z ∈ Submodule.span ℤ_[p] {a} := fun z => Iff.rfl
  have hpA : ∀ y ∈ B₃, ∀ z ∈ Submodule.span ℤ_[p] {a}, p • y = z → z = 0 := by
    intro y hy z hz hyz
    have : z ∈ Submodule.span ℤ_[p] {a} ⊓ B₃ := ⟨hz, hyz ▸ nsmul_mem hy p⟩
    rw [D.disj.eq_bot] at this
    exact this
  have hanti : ∀ η : Ordinal.{u}, socleAt M p (η + 1) ≤ socleAt M p η := fun η x hx => by
    obtain ⟨h1, h2⟩ := mem_socleAt.1 hx
    exact mem_socleAt.2 ⟨pUlm_anti M p le_self_add h1, h2⟩
  change ulmInv (M ⧸ A) p ξ = _
  refine ulmInv_quot_eq A D.finite ξ _ ?_ ?_
  · intro x hx hpx
    rcases lt_or_ge ξ α with hξ | hξ
    · have h1 : ξ + 1 < α := by simpa [Order.succ_eq_add_one] using hlim.succ_lt hξ
      have h2 : ξ + 1 + 1 < α := by simpa [Order.succ_eq_add_one] using hlim.succ_lt h1
      have ha : a ∈ pUlm M p (ξ + 1 + 1) := pUlm_anti M p h2.le D.mem
      rw [pUlm_add_one, mem_pMul] at ha
      obtain ⟨w, hw, hwa⟩ := ha
      obtain ⟨m, hm⟩ := D.mem_span_iff.1 hpx
      refine ⟨x - m • w, ?_, m • w, nsmul_mem hw m, by simp⟩
      refine mem_socleAt.2 ⟨sub_mem hx (pUlm_anti M p le_self_add (nsmul_mem hw m)), ?_⟩
      rw [smul_sub, hm, smul_comm, hwa, sub_self]
    · obtain ⟨y, hy, hxy, hyp⟩ := D.exists_comp hξ hx
      have hpy : p • y = 0 := by
        refine hpA y hy (p • y) ?_ rfl
        have : p • y = p • x - p • (x - y) := by rw [smul_sub]; abel
        rw [this]
        exact sub_mem hpx (nsmul_mem hxy p)
      exact ⟨y, mem_socleAt.2 ⟨hyp, hpy⟩, 0, zero_mem _, by rw [sub_zero]; exact hxy⟩
  · intro x hx
    constructor
    · rintro ⟨x', hx', hxx⟩
      rcases lt_or_ge ξ α with hξ | hξ
      · have h1 : ξ + 1 < α := by simpa [Order.succ_eq_add_one] using hlim.succ_lt hξ
        have : x ∈ pUlm M p (ξ + 1) := by
          have := add_mem (D.mem_pUlm_of_mem_span hxx h1.le) hx'
          simpa using this
        exact AddSubgroup.mem_sup_left (mem_socleAt.2 ⟨this, (mem_socleAt.1 hx).2⟩)
      · obtain ⟨y, hy, hxy, hyp⟩ := D.exists_comp (hξ.trans le_self_add) hx'
        have hxy' : x - y ∈ Submodule.span ℤ_[p] {a} := by
          have := add_mem hxx hxy
          rwa [sub_add_sub_cancel] at this
        have hpy : p • y = 0 := by
          refine hpA y hy (p • y) ?_ rfl
          have : p • y = p • x - p • (x - y) := by rw [smul_sub]; abel
          rw [this, (mem_socleAt.1 hx).2, zero_sub]
          exact neg_mem (nsmul_mem hxy' p)
        have hyS : y ∈ socleAt M p (ξ + 1) := mem_socleAt.2 ⟨hyp, hpy⟩
        have : x = y + (x - y) := by abel
        rw [this]
        exact add_mem (AddSubgroup.mem_sup_left hyS) (AddSubgroup.mem_sup_right
          (AddSubgroup.mem_inf.2 ⟨sub_mem hx (hanti ξ hyS), hxy'⟩))
    · intro hxK
      obtain ⟨v, hv, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hxK
      refine ⟨v, (mem_socleAt.1 hv).1, ?_⟩
      rw [add_sub_cancel_left]
      exact (AddSubgroup.mem_inf.1 hz).2

theorem Decomp.ulmInv_quot (D : Decomp α n a B₃) (hlim : Order.IsSuccLimit α)
    (hu : Cardinal.aleph0 ≤ ulmInv M p (α + n)) (ξ : Ordinal.{u}) :
    ulmInv (M ⧸ Submodule.span ℤ_[p] {a}) p ξ = ulmInv M p ξ := by
  rw [D.ulmInv_quot_eq_fpDim hlim ξ]
  have hanti : ∀ η : Ordinal.{u}, socleAt M p (η + 1) ≤ socleAt M p η := fun η x hx => by
    obtain ⟨h1, h2⟩ := mem_socleAt.1 hx
    exact mem_socleAt.2 ⟨pUlm_anti M p le_self_add h1, h2⟩
  have hcast : α + ((n + 1 : ℕ) : Ordinal.{u}) = α + n + 1 := by rw [Nat.cast_succ, add_assoc]
  by_cases hξ : ξ = α + n
  · subst hξ
    set A : AddSubgroup M := (Submodule.span ℤ_[p] {a}).toAddSubgroup with hA
    have hfin : ((socleAt M p (α + n) ⊓ A : AddSubgroup M) : Set M).Finite :=
      D.finite.subset fun z hz => (AddSubgroup.mem_inf.1 hz).2
    have h₁ : socleAt M p (α + n + 1) ≤ socleAt M p (α + n + 1) ⊔ (socleAt M p (α + n) ⊓ A) :=
        le_sup_left
    have h₂ : socleAt M p (α + n + 1) ⊔ (socleAt M p (α + n) ⊓ A) ≤ socleAt M p (α + n) :=
      sup_le (hanti _) inf_le_left
    have hadd := fpDim_add p h₁ h₂ (pMul_socleAt_le p (α + n) _)
    have hlt := fpDim_lt_aleph0_of_sup_finite (p := p) (socleAt M p (α + n + 1)) _ hfin
    have hu' : Cardinal.aleph0 ≤ fpDim p (socleAt M p (α + n)) (socleAt M p (α + n + 1)) := hu
    have hVK : Cardinal.aleph0 ≤ fpDim p (socleAt M p (α + n))
        (socleAt M p (α + n + 1) ⊔ (socleAt M p (α + n) ⊓ A)) := by
      by_contra h
      rw [not_le] at h
      rw [hadd] at hu'
      exact absurd hu' (not_le.2 (Cardinal.add_lt_aleph0 h hlt))
    show _ = fpDim p (socleAt M p (α + n)) (socleAt M p (α + n + 1))
    rw [hadd, Cardinal.add_eq_left hVK (hlt.le.trans hVK)]
  · have hle : socleAt M p ξ ⊓ (Submodule.span ℤ_[p] {a}).toAddSubgroup ≤ socleAt M p (ξ + 1) := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := AddSubgroup.mem_inf.1 hz
      obtain ⟨hzξ, hpz⟩ := mem_socleAt.1 hz1
      rcases lt_or_gt_of_ne hξ with h | h
      · have hz3 := D.mem_of_mem_span_of_nsmul_eq_zero hz2 hpz
        exact mem_socleAt.2 ⟨pUlm_anti M p (Order.add_one_le_of_lt h) hz3, hpz⟩
      · have h' : α + n + 1 ≤ ξ := Order.add_one_le_of_lt h
        have hzB : z ∈ B₃ := D.mem_B₃ (hcast ▸ pUlm_anti M p h' hzξ)
        have : z ∈ Submodule.span ℤ_[p] {a} ⊓ B₃ := ⟨hz2, hzB⟩
        rw [D.disj.eq_bot] at this
        have hz0 : z = 0 := this
        rw [hz0]
        exact zero_mem _
    rw [sup_eq_left.2 hle]
    rfl

theorem Decomp.ulmInvInfty_quot (D : Decomp α n a B₃) :
    ulmInvInfty (M ⧸ Submodule.span ℤ_[p] {a}) p = ulmInvInfty M p := by
  let A : AddSubgroup M := (Submodule.span ℤ_[p] {a}).toAddSubgroup
  change ulmInvInfty (M ⧸ A) p = ulmInvInfty M p
  have hB : ∀ x ∈ pInfty M p, x ∈ B₃ := fun x hx => D.mem_B₃ (pInfty_le_pUlm M p _ hx)
  have hmem : ∀ x : M, x ∈ pInfty M p ⊓ torsionBy M p → (x : M ⧸ A) ∈ pInfty (M ⧸ A) p ⊓ torsionBy
      (M ⧸ A) p := by
    intro x hx
    obtain ⟨h1, h2⟩ := AddSubgroup.mem_inf.1 hx
    refine AddSubgroup.mem_inf.2 ⟨?_, ?_⟩
    · rw [pInfty_quotient_of_finite p A D.finite]
      exact ⟨x, h1, rfl⟩
    · rw [mem_torsionBy, ← QuotientAddGroup.mk_nsmul, mem_torsionBy.1 h2]
      rfl
  let μ : ↥(pInfty M p ⊓ torsionBy M p) →+ ↥(pInfty (M ⧸ A) p ⊓ torsionBy (M ⧸ A) p) :=
    { toFun := fun x => ⟨(x : M), hmem x x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine (fpDim_bot_congr (p := p) (fun _ hx => (AddSubgroup.mem_inf.1 hx).2)
    (fun _ hx => (AddSubgroup.mem_inf.1 hx).2) μ ⟨?_, ?_⟩).symm
  · intro x y hxy
    have h1 : ((x : M) : M ⧸ A) = ((y : M) : M ⧸ A) := congrArg Subtype.val hxy
    have h2 := QuotientAddGroup.eq.1 h1
    have h3 : -(x : M) + (y : M) ∈ B₃ :=
      add_mem (neg_mem (hB _ (AddSubgroup.mem_inf.1 x.2).1)) (hB _ (AddSubgroup.mem_inf.1 y.2).1)
    have : -(x : M) + (y : M) ∈ Submodule.span ℤ_[p] {a} ⊓ B₃ := ⟨h2, h3⟩
    rw [D.disj.eq_bot] at this
    have h4 : -(x : M) + (y : M) = 0 := this
    exact Subtype.ext (neg_add_eq_zero.1 h4)
  · intro z
    obtain ⟨hz1, hz2⟩ := AddSubgroup.mem_inf.1 z.2
    have hz1' : (z : M ⧸ A) ∈ (pInfty M p).map (QuotientAddGroup.mk' A) := by
      rw [← pInfty_quotient_of_finite p A D.finite]; exact hz1
    obtain ⟨x, hx, hxz⟩ := AddSubgroup.mem_map.1 hz1'
    
    have hxz' : (x : M ⧸ A) = (z : M ⧸ A) := hxz
    have hpx : p • x ∈ A := by
      rw [mem_torsionBy, ← hxz', ← QuotientAddGroup.mk_nsmul] at hz2
      exact (QuotientAddGroup.eq_zero_iff _).1 hz2
    have hpx0 : p • x = 0 := by
      have : p • x ∈ Submodule.span ℤ_[p] {a} ⊓ B₃ := ⟨hpx, nsmul_mem (hB x hx) p⟩
      rw [D.disj.eq_bot] at this
      exact this
    exact ⟨⟨x, AddSubgroup.mem_inf.2 ⟨hx, mem_torsionBy.2 hpx0⟩⟩, Subtype.ext hxz'⟩

theorem Decomp.mem_pUlm_quot_iff (D : Decomp α n a B₃) {S : Submodule ℤ_[p] M}
    (hS : S ⊓ ulmSub p M α ≤ B₃) {f : M} (hf : f ∈ S) (ξ : Ordinal.{u}) :
    (Submodule.Quotient.mk f : M ⧸ Submodule.span ℤ_[p] {a}) ∈ pUlm (M ⧸ Submodule.span ℤ_[p] {a}) p
    ξ ↔
      f ∈ pUlm M p ξ := by
  let A : AddSubgroup M := (Submodule.span ℤ_[p] {a}).toAddSubgroup
  have key : (Submodule.Quotient.mk f : M ⧸ Submodule.span ℤ_[p] {a}) ∈ pUlm (M ⧸ A) p ξ ↔
      ∃ x ∈ pUlm M p ξ, (x : M ⧸ A) = (f : M ⧸ A) := mem_pUlm_quot A D.finite ξ
  refine key.trans ⟨?_, fun h => ⟨f, h, rfl⟩⟩
  rintro ⟨y, hy, hyf⟩
  have h2 : -y + f ∈ Submodule.span ℤ_[p] {a} := QuotientAddGroup.eq.1 hyf
  rcases le_total ξ α with hξ | hξ
  · have := add_mem hy (D.mem_pUlm_of_mem_span h2 hξ)
    simpa using this
  · obtain ⟨y₃, hy3, hyz, hyp⟩ := D.exists_comp hξ hy
    have hfy : f - y₃ ∈ Submodule.span ℤ_[p] {a} := by
      have := add_mem h2 hyz
      have e : -y + f + (y - y₃) = f - y₃ := by abel
      rwa [e] at this
    have hfB : f ∈ ulmSub p M α := by
      have := add_mem (D.span_le hfy) (D.le hy3)
      simpa using this
    have hfB₃ : f ∈ B₃ := hS ⟨hf, hfB⟩
    have : f - y₃ ∈ Submodule.span ℤ_[p] {a} ⊓ B₃ := ⟨hfy, sub_mem hfB₃ hy3⟩
    rw [D.disj.eq_bot] at this
    have h5 : f - y₃ = 0 := this
    rw [sub_eq_zero.1 h5]
    exact hyp

end QuotientM

end SelfSimAux

end SelfSimHelpers

universe u

variable {p : ℕ} [Fact p.Prime] {M : Type u} [AddCommGroup M] [Module ℤ_[p] M]

/-- **The core of `prop:selfsim`** (module form). Let `M` be a countably generated `ℤ_p`-module,
`α ≥ ω` a limit ordinal and `n < ω` with `u_{α+n}(T(M))` infinite, and `S ≤ M` finitely generated
with `M/S` torsion. Then there is `a ∈ U = p^α M ∩ T(M)`, `a ∉ pU`, of order `p^{n+1}`, and an
isomorphism `Φ : M/⟨a⟩ ≃ M` with `Φ(s + ⟨a⟩) = s` for all `s ∈ S`. -/
theorem exists_selfSim_module (hM : ∃ s : Set M, s.Countable ∧ Submodule.span ℤ_[p] s = ⊤)
    {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) (hlim : Order.IsSuccLimit α) (n : ℕ)
    (hu : Cardinal.aleph0 ≤ ulmInv (torsion M) p (α + n))
    {S : Submodule ℤ_[p] M} (hS : S.FG) (hST : Module.IsTorsion ℤ_[p] (M ⧸ S)) :
    ∃ a : M, a ∈ pUlm M p α ⊓ torsion M ∧ a ∉ pMul p (pUlm M p α ⊓ torsion M) ∧ addOrderOf a = p ^
    (n + 1) ∧
      ∃ Φ : (M ⧸ Submodule.span ℤ_[p] {a}) ≃ₗ[ℤ_[p]] M,
        ∀ s ∈ S, Φ (Submodule.Quotient.mk s) = s := by
  have _hα := hα
  have hu' : Cardinal.aleph0 ≤ ulmInv M p (α + n) := by rwa [ulmInv_torsion] at hu
  obtain ⟨a, B₃, D, hSB⟩ := SelfSimAux.exists_Decomp n hu hS
  refine ⟨a, AddSubgroup.mem_inf.2
      ⟨D.mem, mem_torsion.2 ⟨p ^ (n + 1), pow_pos (Fact.out : p.Prime).pos _, D.order⟩⟩,
    ?_, D.addOrderOf_eq, ?_⟩
  · intro hmem
    obtain ⟨u, hu1, hua⟩ := mem_pMul.1 hmem
    apply D.height
    have hu2 : u ∈ pUlm M p α := (AddSubgroup.mem_inf.1 hu1).1
    have : p ^ n • a = p ^ (n + 1) • u := by rw [← hua, smul_smul, ← pow_succ]
    rw [this]
    exact SelfSimAux.nsmul_mem_pUlm_add_nat hu2 (n + 1)
  · set A : Submodule ℤ_[p] M := Submodule.span ℤ_[p] {a} with hA
    have hU : SameUlmInvariants p (M ⧸ A) M := by
      refine ⟨fun ξ => ?_, ?_⟩
      · rw [ulmInv_torsion, ulmInv_torsion]
        exact D.ulmInv_quot hlim hu' ξ
      · rw [ulmInvInfty_torsion, ulmInvInfty_torsion]
        exact D.ulmInvInfty_quot
    have hQ : ∃ s : Set (M ⧸ A), s.Countable ∧ Submodule.span ℤ_[p] s = ⊤ := by
      obtain ⟨s, hs, hsp⟩ := hM
      refine ⟨A.mkQ '' s, hs.image _, ?_⟩
      rw [← Submodule.map_span, hsp, Submodule.map_top, Submodule.range_mkQ]
    set S' : Submodule ℤ_[p] (M ⧸ A) := S.map A.mkQ with hS'def
    have hS'fg : S'.FG := hS.map _
    have hQtors : Module.IsTorsion ℤ_[p] ((M ⧸ A) ⧸ S') := by
      intro x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨c, hc⟩ := @hST (Submodule.Quotient.mk y')
      refine ⟨c, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hc
      exact ⟨c • y', hc, rfl⟩
    have hinter : ∀ s ∈ S, s ∈ A → s = 0 := by
      intro s hsS hsA
      have h1 : s ∈ B₃ := hSB ⟨hsS, D.span_le hsA⟩
      have : s ∈ A ⊓ B₃ := ⟨hsA, h1⟩
      rw [D.disj.eq_bot] at this
      exact this
    let φ₀ : S →ₗ[ℤ_[p]] (M ⧸ A) := A.mkQ ∘ₗ S.subtype
    have hinj : Function.Injective φ₀ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro s hs
      have : (s : M) ∈ A := by
        have h0 : A.mkQ (s : M) = 0 := hs
        rwa [mkQ_eq_zero_iff'] at h0
      exact Subtype.ext (hinter s s.2 this)
    have hrange : LinearMap.range φ₀ = S' := by
      rw [hS'def, LinearMap.range_comp, Submodule.range_subtype]
    let e : S ≃ₗ[ℤ_[p]] S' := (LinearEquiv.ofInjective φ₀ hinj).trans (LinearEquiv.ofEq _ _ hrange)
    have he : ∀ s : S, ((e s : S') : M ⧸ A) = Submodule.Quotient.mk (s : M) := fun s => rfl
    have hφ : IsHeightPreserving (e.symm) := by
      intro s' ξ
      obtain ⟨s, rfl⟩ := e.surjective s'
      rw [LinearEquiv.symm_apply_apply, he]
      exact (D.mem_pUlm_quot_iff hSB s.2 ξ)
    obtain ⟨Φ, hΦ⟩ := exists_extend_linearEquiv hU hQ hM hS'fg hS hQtors hST e.symm hφ
    refine ⟨Φ, fun s hs => ?_⟩
    have := hΦ (e ⟨s, hs⟩)
    rw [LinearEquiv.symm_apply_apply, he] at this
    exact this

end AbelianCC
