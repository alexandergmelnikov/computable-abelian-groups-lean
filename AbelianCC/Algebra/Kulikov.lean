import Mathlib

/-!
# Kulikov's theorem and the Prüfer–Baer theorem (paper, Lemma `lem:std` (d))

Source: the paper, §2.1, Lemma `lem:std` (d), which the paper quotes from Fuchs (Thm. 27.5) and
Kaplansky (Thm. 7):

* *A bounded pure subgroup is a direct summand; the same holds for bounded pure submodules of
  modules over a principal ideal domain* (`IsPureSubgroup.exists_isCompl_of_bounded`,
  `IsPureSubmodule.exists_isCompl_of_bounded`). The paper uses the module version for modules over
  the `p`-adic integers in `prop:selfsim`.
* *A bounded `p`-group is a direct sum of cyclic groups* (Prüfer–Baer; here for every bounded
  abelian group, `exists_iSupIndep_zmultiples_of_bounded`, and every bounded module over a PID,
  `exists_iSupIndep_span_singleton_of_bounded`). The rest of (d), "determined up to isomorphism by
  its Ulm invariants", is not formalised: the formal proof of `thm:bounded` does not need it.

A submodule `N` of `M` is *pure* if `N ∩ rM = rN` for every `r`, i.e. an element of `N` divisible by
`r` in `M` is divisible by `r` in `N` (`IsPureSubmodule`; for subgroups, with natural number
multiples, `IsPureSubgroup`). It is *bounded* if `r N = 0` for some `r ≠ 0`. A direct summand is a
submodule with a complement (`IsCompl`).

Route (Fuchs, Kaplansky), as intermediate statements: purity of a quotient image and transitivity
of purity (`isPureSubmodule_of_map_mkQ`), the reduction to `M` bounded by passing to `M/rM`
(`IsPureSubmodule.disjoint_smul_top`, `IsPureSubmodule.map_mkQ_smul_top`), a nonzero bounded module
has a nonzero pure cyclic submodule (`exists_ne_zero_isPureSubmodule_span_singleton`), and elements
of a quotient by a pure submodule lift with the same annihilator (`IsPureSubmodule.exists_lift`).
Then Zorn's lemma.
-/

namespace AbelianCC

/-! ## Pure submodules -/

section Module

open scoped Pointwise

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Bézout in a principal ideal domain, in the form used below. -/
theorem exists_gcd_bezout [IsPrincipalIdealRing R] (s r : R) :
    ∃ g α β s' r' : R, s = g * s' ∧ r = g * r' ∧ g = α * s + β * r := by
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (Ideal.span {s, r})
  have hg' : Ideal.span {s, r} = Ideal.span {g} := by simpa using hg
  have h1 : g ∈ Ideal.span {s, r} := by rw [hg']; exact Ideal.mem_span_singleton_self g
  have h2 : s ∈ Ideal.span {g} := by rw [← hg']; exact Ideal.subset_span (by simp)
  have h3 : r ∈ Ideal.span {g} := by rw [← hg']; exact Ideal.subset_span (by simp)
  obtain ⟨α, β, hab⟩ := Ideal.mem_span_pair.1 h1
  obtain ⟨s', hs'⟩ := Ideal.mem_span_singleton'.1 h2
  obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.1 h3
  exact ⟨g, α, β, s', r', by rw [← hs']; ring, by rw [← hr']; ring, by rw [← hab]⟩

theorem mkQ_eq_zero_iff' (P : Submodule R M) (x : M) : P.mkQ x = 0 ↔ x ∈ P := by
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

/-- `N` is a pure submodule of `M`: `N ∩ rM = rN` for every `r ∈ R`. -/
def IsPureSubmodule (N : Submodule R M) : Prop :=
  ∀ (r : R) (x : M), r • x ∈ N → ∃ y ∈ N, r • y = r • x

/-- Purity is transitive: if `P ≤ Q`, `P` is pure in `M` and `Q/P` is pure in `M/P`, then `Q` is
pure in `M`. -/
theorem isPureSubmodule_of_map_mkQ {P Q : Submodule R M} (hPQ : P ≤ Q) (hP : IsPureSubmodule P)
    (hQ : IsPureSubmodule (Q.map P.mkQ)) : IsPureSubmodule Q := by
  intro r x hx
  obtain ⟨_, ⟨q, hq, rfl⟩, h⟩ := hQ r (P.mkQ x) (by
    rw [← map_smul]; exact ⟨_, hx, rfl⟩)
  have h1 : r • (x - q) ∈ P := by
    rw [← mkQ_eq_zero_iff', smul_sub, map_sub, map_smul, map_smul, h, sub_self]
  obtain ⟨p', hp', hp'2⟩ := hP r (x - q) h1
  refine ⟨q + p', Q.add_mem hq (hPQ hp'), ?_⟩
  rw [smul_add, hp'2, smul_sub]; abel

/-- A pure submodule killed by `r` meets `rM` only in `0`. -/
theorem IsPureSubmodule.disjoint_smul_top {N : Submodule R M} (hN : IsPureSubmodule N) {r : R}
    (hrN : ∀ x ∈ N, r • x = 0) : Disjoint N (r • (⊤ : Submodule R M)) := by
  rw [Submodule.disjoint_def]
  intro x hxN hxr
  obtain ⟨m, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hxr
  obtain ⟨y, hy, hy2⟩ := hN r m hxN
  rw [← hy2]; exact hrN y hy

/-- Over a PID, a pure submodule killed by `r` stays pure in `M/rM`. -/
theorem IsPureSubmodule.map_mkQ_smul_top [IsDomain R] [IsPrincipalIdealRing R]
    {N : Submodule R M} (hN : IsPureSubmodule N) {r : R} (hrN : ∀ x ∈ N, r • x = 0) :
    IsPureSubmodule (N.map (r • (⊤ : Submodule R M)).mkQ) := by
  intro s z hz
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
  rw [← map_smul] at hz
  obtain ⟨n, hn, hnx⟩ := hz
  have h1 : s • x - n ∈ r • (⊤ : Submodule R M) := by
    rw [← mkQ_eq_zero_iff', map_sub, hnx, sub_self]
  obtain ⟨m, -, hm⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h1
  obtain ⟨g, α, β, s', r', hs, hr, hg⟩ := exists_gcd_bezout s r
  have hn' : n = g • (s' • x - r' • m) := by
    have : n = s • x - r • m := by rw [hm]; abel
    rw [this, smul_sub, smul_smul, smul_smul, ← hs, ← hr]
  obtain ⟨n₁, hn₁, hn₁2⟩ := hN g _ (by rw [← hn']; exact hn)
  have hn2 : n = s • (α • n₁) := by
    rw [hn', ← hn₁2, hg, add_smul, mul_comm β r, mul_smul r β, smul_comm r β n₁, hrN n₁ hn₁,
        mul_comm α s,
      mul_smul]
    simp
  refine ⟨_, ⟨α • n₁, N.smul_mem α hn₁, rfl⟩, ?_⟩
  rw [← map_smul, ← hn2, hnx, map_smul]

/-- Over a PID, every element of `M/P`, for `P` pure, lifts to an element of `M` with the same
annihilator. -/
theorem IsPureSubmodule.exists_lift [IsDomain R] [IsPrincipalIdealRing R] {P : Submodule R M}
    (hP : IsPureSubmodule P) (z : M ⧸ P) :
    ∃ y : M, P.mkQ y = z ∧ Ideal.torsionOf R M y = Ideal.torsionOf R (M ⧸ P) z := by
  obtain ⟨y₀, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal (Ideal.torsionOf R (M ⧸ P) (P.mkQ y₀))
  have hd' : Ideal.torsionOf R (M ⧸ P) (P.mkQ y₀) = Ideal.span {d} := by simpa using hd
  have hdz : d • P.mkQ y₀ = 0 := by
    rw [← Ideal.mem_torsionOf_iff, hd']; exact Ideal.mem_span_singleton_self d
  have h1 : d • y₀ ∈ P := by
    rw [← mkQ_eq_zero_iff', map_smul]; exact hdz
  obtain ⟨p', hp', hp'2⟩ := hP d y₀ h1
  refine ⟨y₀ - p', ?_, ?_⟩
  · rw [map_sub, (mkQ_eq_zero_iff' P p').2 hp', sub_zero]
  · ext a
    rw [Ideal.mem_torsionOf_iff, Ideal.mem_torsionOf_iff]
    constructor
    · intro h
      have := congrArg P.mkQ h
      rw [map_smul, map_sub, (mkQ_eq_zero_iff' P p').2 hp', sub_zero, map_zero] at this
      exact this
    · intro h
      have : a ∈ Ideal.span {d} := by rw [← hd']; exact (Ideal.mem_torsionOf_iff _ _).2 h
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 this
      rw [mul_smul, smul_sub, hp'2, sub_self, smul_zero]

/-- Over a PID, a nonzero module killed by some `r ≠ 0` has a nonzero pure cyclic submodule. -/
theorem exists_ne_zero_isPureSubmodule_span_singleton [IsDomain R] [IsPrincipalIdealRing R]
    [Nontrivial M] {r : R} (hr : r ≠ 0) (hrM : ∀ x : M, r • x = 0) :
    ∃ y : M, y ≠ 0 ∧ IsPureSubmodule (R ∙ y) := by
  have hgen : ∀ y : M, ∃ d : R, Ideal.torsionOf R M y = Ideal.span {d} := fun y => by
    obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal (Ideal.torsionOf R M y)
    exact ⟨d, by simpa using hd⟩
  have hdiv : ∀ y : M, ∀ d, Ideal.torsionOf R M y = Ideal.span {d} → ∃ e, r = d * e := by
    intro y d hd
    have : r ∈ Ideal.span {d} := by rw [← hd, Ideal.mem_torsionOf_iff]; exact hrM y
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨e, by rw [← he]; ring⟩
  obtain ⟨y, hy0, hymin⟩ : ∃ y : M, y ≠ 0 ∧ ∀ z : M, z ≠ 0 →
      Ideal.torsionOf R M z ≤ Ideal.torsionOf R M y →
        Ideal.torsionOf R M y ≤ Ideal.torsionOf R M z := by
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : M)
    obtain ⟨d₀, hd₀⟩ := hgen y₀
    obtain ⟨e₀, he₀⟩ := hdiv y₀ d₀ hd₀
    obtain ⟨e, ⟨y, hy0, d, hd, hde⟩, hmin⟩ := (wellFounded_dvdNotUnit (α := R)).has_min
      {e | ∃ y : M, y ≠ 0 ∧ ∃ d, Ideal.torsionOf R M y = Ideal.span {d} ∧ r = d * e}
      ⟨e₀, y₀, hy₀, d₀, hd₀, he₀⟩
    refine ⟨y, hy0, fun z hz hzy => ?_⟩
    obtain ⟨dz, hdz⟩ := hgen z
    obtain ⟨ez, hez⟩ := hdiv z dz hdz
    have hmem : dz ∈ Ideal.span {d} := by
      rw [← hd]; exact hzy (by rw [hdz]; exact Ideal.mem_span_singleton_self dz)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
    have hd0 : d ≠ 0 := by
      rintro rfl; apply hr; rw [hde]; simp
    have hez0 : ez ≠ 0 := by
      rintro rfl; apply hr; rw [hez]; simp
    have he : e = c * ez := by
      apply mul_left_cancel₀ hd0
      calc d * e = r := hde.symm
        _ = dz * ez := hez
        _ = d * (c * ez) := by rw [← hc]; ring
    have hunit : IsUnit c := by
      by_contra hc'
      exact hmin ez ⟨z, hz, dz, hdz, hez⟩ ⟨hez0, c, hc', by rw [he]; ring⟩
    obtain ⟨u, hu⟩ := hunit
    rw [hd, hdz, Ideal.span_singleton_le_span_singleton]
    exact ⟨↑u⁻¹, by rw [← hc, ← hu, mul_comm (↑u : R) d, mul_assoc]; simp⟩
  have hann : ∀ x : M, Ideal.torsionOf R M y ≤ Ideal.torsionOf R M x := by
    intro x
    set N' : Submodule R M := (R ∙ y) ⊔ (R ∙ x) with hN'
    have : Module.Finite R N' := by
      rw [hN']; exact Module.Finite.iff_fg.2 ((Submodule.fg_span_singleton y).sup
        (Submodule.fg_span_singleton x))
    obtain ⟨z', hz'⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator (R := R) (M := N')
    have hyN : y ∈ N' := Submodule.mem_sup_left (Submodule.mem_span_singleton_self y)
    have hxN : x ∈ N' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
    have hzann : ∀ a : R, a • (z' : M) = 0 ↔ a ∈ Module.annihilator R N' := by
      intro a
      rw [← hz', LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← Submodule.coe_eq_zero,
        Submodule.coe_smul]
    have hz0 : (z' : M) ≠ 0 := by
      intro h0
      have := (hzann 1).1 (by rw [h0, smul_zero])
      have h1 := (Module.mem_annihilator.1 this) ⟨y, hyN⟩
      apply hy0
      simpa using congrArg Subtype.val h1
    have hle : Ideal.torsionOf R M (z' : M) ≤ Ideal.torsionOf R M y := by
      intro a ha
      rw [Ideal.mem_torsionOf_iff, hzann] at ha
      rw [Ideal.mem_torsionOf_iff]
      simpa using congrArg Subtype.val (Module.mem_annihilator.1 ha ⟨y, hyN⟩)
    intro a ha
    have h2 := hymin _ hz0 hle ha
    rw [Ideal.mem_torsionOf_iff, hzann] at h2
    rw [Ideal.mem_torsionOf_iff]
    simpa using congrArg Subtype.val (Module.mem_annihilator.1 h2 ⟨x, hxN⟩)
  refine ⟨y, hy0, ?_⟩
  obtain ⟨d, hd⟩ := hgen y
  have hd0 : d ≠ 0 := by
    obtain ⟨e, he⟩ := hdiv y d hd
    rintro rfl; apply hr; rw [he]; simp
  have hdx : ∀ x : M, d • x = 0 := fun x => by
    rw [← Ideal.mem_torsionOf_iff]; exact hann x (by rw [hd]; exact Ideal.mem_span_singleton_self d)
  intro s x hx
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨g, α, β, s', d', hs, hdd, hg⟩ := exists_gcd_bezout s d
  have hdy : d • y = 0 := hdx y
  have h1 : (d' * t) • y = 0 := by
    rw [mul_smul, ht, smul_smul, show d' * s = s' * d by rw [hs, hdd]; ring, mul_smul, hdx,
      smul_zero]
  have h2 : d' * t ∈ Ideal.span {d} := by
    rw [← hd, Ideal.mem_torsionOf_iff]; exact h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h2
  have hd'0 : d' ≠ 0 := by
    rintro rfl; apply hd0; rw [hdd]; simp
  have htc : t = c * g := by
    apply mul_left_cancel₀ hd'0
    calc d' * t = c * d := hc.symm
      _ = d' * (c * g) := by rw [hdd]; ring
  refine ⟨(c * α) • y, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y), ?_⟩
  have h3 : c * g = s * (c * α) + d * (c * β) := by rw [hg]; ring
  rw [← ht, htc, h3, add_smul, mul_smul d, smul_comm d (c * β) y, hdy, smul_zero, add_zero,
    smul_smul]

/-- Inserting an element disjoint from the supremum keeps a set independent. -/
theorem sSupIndep_insert_of_disjoint {α : Type*} [CompleteLattice α] [IsModularLattice α]
    {T : Set α} {C : α} (hT : sSupIndep T) (hC : Disjoint C (sSup T)) :
    sSupIndep (insert C T) := by
  intro a ha
  by_cases hac : a = C
  · subst hac
    refine hC.mono_right (sSup_le_sSup fun z hz => ?_)
    exact hz.1.resolve_left hz.2
  · have haT : a ∈ T := ha.resolve_left hac
    have h1 := hT haT
    have : insert C T \ {a} = insert C (T \ {a}) := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz | hz, hza⟩
        · exact Or.inl hz
        · exact Or.inr ⟨hz, hza⟩
      · rintro (hz | ⟨hz, hza⟩)
        · exact ⟨Or.inl hz, fun h => hac (h.symm.trans hz)⟩
        · exact ⟨Or.inr hz, hza⟩
    rw [this, sSup_insert, sup_comm]
    refine h1.disjoint_sup_right_of_disjoint_sup_left ?_
    refine hC.symm.mono_left (sup_le (le_sSup haT) (sSup_le_sSup Set.sdiff_subset))

/-- A cyclic submodule whose generator has the same annihilator as its image in `M/P` is disjoint
from `P`. -/
theorem disjoint_span_singleton_of_torsionOf_le (P : Submodule R M) (y : M)
    (h : Ideal.torsionOf R (M ⧸ P) (P.mkQ y) ≤ Ideal.torsionOf R M y) :
    Disjoint (R ∙ y) P := by
  rw [Submodule.disjoint_def]
  intro x hx hxP
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have h1 : t ∈ Ideal.torsionOf R (M ⧸ P) (P.mkQ y) := by
    rw [Ideal.mem_torsionOf_iff, ← map_smul]; exact (mkQ_eq_zero_iff' P _).2 hxP
  have h2 := h h1
  rw [Ideal.mem_torsionOf_iff] at h2
  exact h2

theorem map_mkQ_span_sup (P : Submodule R M) (y : M) :
    (R ∙ y ⊔ P).map P.mkQ = R ∙ P.mkQ y := by
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, Submodule.mkQ_map_self,
    sup_bot_eq]

/-- A chain-closed upper bound step for Kulikov's theorem: for a nonempty chain of submodules
`K` with `Disjoint N K` and `N ⊔ K` pure, the supremum has the same properties. -/
theorem exists_isCompl_of_killed [IsDomain R] [IsPrincipalIdealRing R]
    {N : Submodule R M} (hN : IsPureSubmodule N) {r : R} (hr : r ≠ 0)
    (hrM : ∀ x : M, r • x = 0) : ∃ K : Submodule R M, IsCompl N K := by
  set S : Set (Submodule R M) := {K | Disjoint N K ∧ IsPureSubmodule (N ⊔ K)} with hS
  have hbot : (⊥ : Submodule R M) ∈ S := by
    refine ⟨disjoint_bot_right, ?_⟩
    simpa using hN
  obtain ⟨K, -, hKmax⟩ := zorn_le_nonempty₀ S (fun c hcS hc y hy => by
    have hne : c.Nonempty := ⟨y, hy⟩
    have hdir : DirectedOn (· ≤ ·) c := hc.directedOn
    refine ⟨sSup c, ⟨?_, ?_⟩, fun z hz => le_sSup hz⟩
    · rw [Submodule.disjoint_def]
      intro x hxN hxc
      obtain ⟨K₀, hK₀, hx⟩ := (Submodule.mem_sSup_of_directed hne hdir).1 hxc
      exact (Submodule.disjoint_def.1 (hcS hK₀).1) x hxN hx
    · intro a x hx
      obtain ⟨n, hn, k, hk, hnk⟩ := Submodule.mem_sup.1 hx
      obtain ⟨K₀, hK₀, hkK⟩ := (Submodule.mem_sSup_of_directed hne hdir).1 hk
      obtain ⟨w, hw, hw2⟩ := (hcS hK₀).2 a x (Submodule.mem_sup.2 ⟨n, hn, k, hkK, hnk⟩)
      exact ⟨w, sup_le_sup_left (le_sSup hK₀) N hw, hw2⟩) ⊥ hbot
  obtain ⟨⟨hKd, hKp⟩, hKm⟩ := hKmax
  refine ⟨K, hKd, ?_⟩
  by_contra hcod
  have hPtop : N ⊔ K ≠ ⊤ := fun h => hcod (codisjoint_iff.2 h)
  have hQ : Nontrivial (M ⧸ (N ⊔ K)) := Submodule.Quotient.nontrivial_iff.2 hPtop
  obtain ⟨yb, hyb0, hybp⟩ := exists_ne_zero_isPureSubmodule_span_singleton (R := R)
    (M := M ⧸ (N ⊔ K)) hr (fun x => by
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← map_smul, hrM, map_zero])
  obtain ⟨y, hy1, hy2⟩ := IsPureSubmodule.exists_lift hKp yb
  have hdisj : Disjoint N (K ⊔ R ∙ y) := by
    rw [Submodule.disjoint_def]; intro x hxN hxK'
    obtain ⟨k, hk, w, hw, hkw⟩ := Submodule.mem_sup.1 hxK'
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hxP : (N ⊔ K).mkQ x = 0 := (mkQ_eq_zero_iff' _ x).2 (Submodule.mem_sup_left hxN)
    have hkP : (N ⊔ K).mkQ k = 0 := (mkQ_eq_zero_iff' _ k).2 (Submodule.mem_sup_right hk)
    have ht : t • yb = 0 := by
      rw [← hy1, ← map_smul]
      have := congrArg (N ⊔ K).mkQ hkw
      rwa [map_add, hkP, zero_add, hxP] at this
    have : t ∈ Ideal.torsionOf R M y := by
      rw [hy2, Ideal.mem_torsionOf_iff]; exact ht
    rw [Ideal.mem_torsionOf_iff] at this
    rw [this, add_zero] at hkw
    exact Submodule.disjoint_def.1 hKd x hxN (hkw ▸ hk)
  have hpure : IsPureSubmodule (N ⊔ (K ⊔ R ∙ y)) := by
    refine isPureSubmodule_of_map_mkQ (sup_le_sup_left le_sup_left N) hKp ?_
    have : (N ⊔ (K ⊔ R ∙ y)).map (N ⊔ K).mkQ = R ∙ yb := by
      have hN0 : N.map (N ⊔ K).mkQ = ⊥ := by
        rw [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
        exact le_sup_left
      have hK0 : K.map (N ⊔ K).mkQ = ⊥ := by
        rw [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
        exact le_sup_right
      rw [Submodule.map_sup, Submodule.map_sup, hN0, hK0, Submodule.map_span,
        Set.image_singleton, hy1, bot_sup_eq, bot_sup_eq]
    rw [this]; exact hybp
  have hle := hKm ⟨hdisj, hpure⟩ le_sup_left
  apply hyb0
  rw [← hy1]
  exact (mkQ_eq_zero_iff' _ y).2 (Submodule.mem_sup_right
    (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))))

/-- **Kulikov's theorem** for modules over a PID: a bounded pure submodule is a direct summand. -/
theorem IsPureSubmodule.exists_isCompl_of_bounded [IsDomain R] [IsPrincipalIdealRing R]
    {N : Submodule R M} (hN : IsPureSubmodule N) {r : R} (hr : r ≠ 0)
    (hrN : ∀ x ∈ N, r • x = 0) : ∃ K : Submodule R M, IsCompl N K := by
  set I : Submodule R M := r • (⊤ : Submodule R M) with hI
  have hdisj := hN.disjoint_smul_top hrN
  have hpure := hN.map_mkQ_smul_top hrN
  obtain ⟨K', hK'⟩ := exists_isCompl_of_killed (M := M ⧸ I) hpure hr (fun x => by
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [← map_smul, (mkQ_eq_zero_iff' I _), hI]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨m, Submodule.mem_top, rfl⟩)
  refine ⟨K'.comap I.mkQ, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxN hxK
    have h1 : I.mkQ x ∈ N.map I.mkQ ⊓ K' := ⟨⟨x, hxN, rfl⟩, hxK⟩
    rw [hK'.1.eq_bot] at h1
    have h2 : x ∈ I := (mkQ_eq_zero_iff' I x).1 (by simpa using h1)
    exact Submodule.disjoint_def.1 hdisj x hxN h2
  · rw [codisjoint_iff, eq_top_iff]
    intro m _
    have h1 : I.mkQ m ∈ N.map I.mkQ ⊔ K' := by rw [hK'.2.eq_top]; trivial
    obtain ⟨_, ⟨n, hn, rfl⟩, k, hk, hnk⟩ := Submodule.mem_sup.1 h1
    refine Submodule.mem_sup.2 ⟨n, hn, m - n, ?_, by abel⟩
    show I.mkQ (m - n) ∈ K'
    rw [map_sub, ← hnk]; simpa using hk

/-- **Prüfer–Baer** for modules over a PID: a module killed by some `r ≠ 0` is the direct sum of
cyclic submodules `R x`, `x ∈ s`. -/
theorem exists_iSupIndep_span_singleton_of_bounded [IsDomain R] [IsPrincipalIdealRing R]
    {r : R} (hr : r ≠ 0) (hrM : ∀ x : M, r • x = 0) :
    ∃ s : Set M, iSupIndep (fun x : s => R ∙ (x : M)) ∧ ⨆ x : s, R ∙ (x : M) = ⊤ := by
  set S : Set (Set (Submodule R M)) :=
    {T | sSupIndep T ∧ (∀ C ∈ T, ∃ x : M, C = R ∙ x) ∧ IsPureSubmodule (sSup T)} with hS
  have hempty : (∅ : Set (Submodule R M)) ∈ S := by
    refine ⟨sSupIndep_empty, by simp, ?_⟩
    rw [sSup_empty]
    intro a x hx
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [Submodule.mem_bot] at hx
    rw [hx, smul_zero]
  obtain ⟨T, -, hTmax⟩ := zorn_subset_nonempty S (fun c hcS hc hne => by
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun T hT => Set.subset_sUnion_of_mem hT⟩
    · exact iSupIndep_sUnion_of_directed hc.directedOn fun T hT => (hcS hT).1
    · rintro C ⟨T, hT, hCT⟩
      exact (hcS hT).2.1 C hCT
    · intro a x hx
      rw [sSup_sUnion, ← sSup_image] at hx
      have hdir : DirectedOn (· ≤ ·) (sSup '' c) := by
        rw [directedOn_image]
        exact hc.directedOn.mono @fun s t => sSup_le_sSup
      obtain ⟨_, ⟨T₀, hT₀, rfl⟩, hxT⟩ :=
        (Submodule.mem_sSup_of_directed (hne.image _) hdir).1 hx
      obtain ⟨w, hw, hw2⟩ := (hcS hT₀).2.2 a x hxT
      refine ⟨w, ?_, hw2⟩
      exact sSup_le_sSup (Set.subset_sUnion_of_mem hT₀) hw) ∅ hempty
  obtain ⟨⟨hTind, hTcyc, hTpure⟩, hTm⟩ := hTmax
  have hTtop : sSup T = ⊤ := by
    by_contra hPtop
    have hQ : Nontrivial (M ⧸ sSup T) := Submodule.Quotient.nontrivial_iff.2 hPtop
    obtain ⟨yb, hyb0, hybp⟩ := exists_ne_zero_isPureSubmodule_span_singleton (R := R)
      (M := M ⧸ sSup T) hr (fun x => by
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
        rw [← map_smul, hrM, map_zero])
    obtain ⟨y, hy1, hy2⟩ := IsPureSubmodule.exists_lift hTpure yb
    have hdisj : Disjoint (R ∙ y) (sSup T) :=
      disjoint_span_singleton_of_torsionOf_le _ y (by rw [hy1, hy2])
    have hmem : insert (R ∙ y) T ∈ S := by
      refine ⟨sSupIndep_insert_of_disjoint hTind hdisj, ?_, ?_⟩
      · intro C hC
        rcases hC with rfl | hC
        · exact ⟨y, rfl⟩
        · exact hTcyc C hC
      · rw [sSup_insert]
        refine isPureSubmodule_of_map_mkQ le_sup_right hTpure ?_
        rw [map_mkQ_span_sup, hy1]; exact hybp
    have hsub := hTm hmem (Set.subset_insert _ _)
    apply hyb0
    rw [← hy1]
    exact (mkQ_eq_zero_iff' _ y).2 (le_sSup (hsub (Set.mem_insert _ _))
      (Submodule.mem_span_singleton_self y))
  choose g hg using fun C : T => hTcyc C.1 C.2
  refine ⟨Set.range g, ?_, ?_⟩
  · have hind : iSupIndep (fun C : T => (C : Submodule R M)) := (sSupIndep_iff T).1 hTind
    refine iSupIndep.comp' (f := Set.rangeFactorization g) ?_ Set.rangeFactorization_surjective
    convert hind using 1
    funext C
    exact (hg C).symm
  · have hsurj : Function.Surjective (Set.rangeFactorization g) := Set.rangeFactorization_surjective
    have : (⨆ x : Set.range g, R ∙ (x : M)) = ⨆ C : T, R ∙ g C := by
      rw [← hsurj.iSup_comp]; rfl
    rw [this]
    have h2 : (⨆ C : T, R ∙ g C) = sSup T := by
      rw [sSup_eq_iSup']
      refine iSup_congr fun C => ?_
      exact (hg C).symm
    rw [h2, hTtop]

end Module

/-! ## Abelian groups -/

section Group

variable {G : Type*} [AddCommGroup G]

/-- `H` is a pure subgroup of `G`: `H ∩ nG = nH` for every `n`. -/
def IsPureSubgroup (H : AddSubgroup G) : Prop :=
  ∀ (n : ℕ) (x : G), n • x ∈ H → ∃ y ∈ H, n • y = n • x

/-- Purity of a subgroup is purity of the corresponding `ℤ`-submodule. -/
theorem isPureSubgroup_iff (H : AddSubgroup G) :
    IsPureSubgroup H ↔ IsPureSubmodule (AddSubgroup.toIntSubmodule H) := by
  constructor
  · intro h n x hx
    have hx' : n • x ∈ H := hx
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rw [natCast_zsmul] at hx'
      obtain ⟨y, hy, hy2⟩ := h m x hx'
      exact ⟨y, hy, by rw [natCast_zsmul, natCast_zsmul, hy2]⟩
    · rw [neg_smul, neg_mem_iff, natCast_zsmul] at hx'
      obtain ⟨y, hy, hy2⟩ := h m x hx'
      exact ⟨y, hy, by rw [neg_smul, neg_smul, natCast_zsmul, natCast_zsmul, hy2]⟩
  · intro h n x hx
    obtain ⟨y, hy, hy2⟩ := h (n : ℤ) x (by
      show (n : ℤ) • x ∈ H
      rw [natCast_zsmul]; exact hx)
    exact ⟨y, hy, by rw [natCast_zsmul, natCast_zsmul] at hy2; exact hy2⟩

/-- **Kulikov's theorem**: a bounded pure subgroup is a direct summand. -/
theorem IsPureSubgroup.exists_isCompl_of_bounded {H : AddSubgroup G} (hH : IsPureSubgroup H)
    {n : ℕ} (hn : 0 < n) (hnH : ∀ x ∈ H, n • x = 0) : ∃ K : AddSubgroup G, IsCompl H K := by
  obtain ⟨K, hK⟩ := IsPureSubmodule.exists_isCompl_of_bounded
    (R := ℤ) ((isPureSubgroup_iff H).1 hH) (r := (n : ℤ)) (by exact_mod_cast hn.ne')
    (fun x hx => by rw [natCast_zsmul]; exact hnH x hx)
  refine ⟨(AddSubgroup.toIntSubmodule (M := G)).symm K, ?_⟩
  rw [(AddSubgroup.toIntSubmodule (M := G)).isCompl_iff, OrderIso.apply_symm_apply]
  exact hK

/-- **Prüfer–Baer**: a bounded abelian group is the direct sum of cyclic subgroups. -/
theorem exists_iSupIndep_zmultiples_of_bounded {n : ℕ} (hn : 0 < n) (hnG : ∀ x : G, n • x = 0) :
    ∃ s : Set G, iSupIndep (fun x : s => AddSubgroup.zmultiples (x : G)) ∧
      ⨆ x : s, AddSubgroup.zmultiples (x : G) = ⊤ := by
  obtain ⟨s, hind, htop⟩ := exists_iSupIndep_span_singleton_of_bounded (R := ℤ) (M := G)
    (r := (n : ℤ)) (by exact_mod_cast hn.ne') (fun x => by rw [natCast_zsmul]; exact hnG x)
  set e : AddSubgroup G ≃o Submodule ℤ G := AddSubgroup.toIntSubmodule with he
  have hz : ∀ x : G, e (AddSubgroup.zmultiples x) = ℤ ∙ x := by
    intro x
    rw [he, AddSubgroup.zmultiples_eq_closure]
    exact AddSubgroup.toIntSubmodule_closure _
  refine ⟨s, ?_, ?_⟩
  · rw [← iSupIndep_map_orderIso_iff e]
    convert hind using 1
    funext x
    exact hz x
  · apply e.injective
    rw [e.map_iSup, e.map_top]
    simp_rw [hz]
    exact htop

end Group

end AbelianCC
