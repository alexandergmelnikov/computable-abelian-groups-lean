import AbelianCC.ThmBounded
import AbelianCC.SplitCopies
import AbelianCC.Statements

/-!
# `thm:split` and the Remark after it: split primary components

Source: the paper, §8: Theorem `thm:split`, its proof from `thm:bounded`, and Remark `rem:split`.

*`thm:split`: Let `G` be a computable, computably categorical abelian group of finite rank such that
every primary component `T_p` is a direct summand of `G`. Then every `T_p` is computably
categorical, every `T_p/D_p` is bounded, and `G` is relatively `Δ⁰_3`-categorical.*

*The Remark after `thm:split`: if `G` has finite computable dimension and every `T_p` is a direct
summand, then every `T_p` has finite computable dimension, hence is computably categorical [Gon80,
Corollary 1 to Theorem 3], and `G` is relatively `Δ⁰_3`-categorical.*

Formalisation:
* "computable, computably categorical" is `IsCompCat (groupStr G)` (which includes computability);
  "finite computable dimension" is `HasFiniteCompDim (groupStr G)`; "`T_p` is a direct summand" is
  `∃ C, IsCompl (primary G p) C`;
  "`T_p/D_p` is bounded" is `∃ n, ∀ x ∈ T_p, p^n • x ∈ D_p`; "relatively `Δ⁰_3`-categorical" is
  `IsRelCatAt (groupStr G) (natNotation 2)`, as in `thmBounded`.
* "Every `T_p` is computably categorical" (and, in the Remark, "has finite computable dimension") is
  stated for the infinite `T_p`: a computable copy is a bijection `ℕ ≃ T_p`, so a finite `T_p` has
  none in this formalisation (the paper counts finite groups as computably categorical). For a
  finite `T_p` boundedness holds trivially.
* The examples in parentheses in `thm:split` ("for instance, `T(G)` is a direct summand, or `G/T(G)`
  is finitely generated") are not formalised.
* Quoted results are hypotheses (`Statements.lean`): `GoncharovSmithStatement` (the reduced part of
  a computable, computably categorical `p`-group is bounded) in both theorems; in the Remark also
  `GoncharovFinDimStatement` ([Gon80, Corollary 1 to Theorem 3]) and `GoncharovInfRank` (finite
  computable dimension forces finite rank).
* The paper's proof: `T_p` is decidable (`computablePred_mem_primary`); computable copies `A₁, A₂`
  of `T_p` give computable copies `A_i ⊕ Q` of `G` in which `T_p` sits computably
  (`exists_computable_summand`); a computable isomorphism between those restricts to one between
  `A₁` and `A₂`. Then `GoncharovSmithStatement` bounds `T_p/D_p`, and `thmBounded` gives the `Δ⁰_3`
  bound.
-/

namespace AbelianCC

open Foundations CETheory KPComplete

variable {G : Type} [AddCommGroup G]

namespace ThmSplitAux

/-- **Restriction lemma** (the last step of the proof of `thm:split`): let `H` be a subgroup of `G`
that every additive automorphism of `G` maps into itself, `a₁, a₂` copies of `H`, and `E₁, E₂`
copies of `G` in which `a₁, a₂` sit computably (`E_i.symm ∘ a_i` is computable, with a computable
inverse `π_i` on the codes of the elements of `H`). If `E₁` and `E₂` are computably isomorphic then
so are `a₁` and `a₂`. -/
theorem compIso_restrict {H : AddSubgroup G} (hH : ∀ σ : G ≃+ G, ∀ x ∈ H, σ x ∈ H)
    {a₁ a₂ : ℕ ≃ H} {E₁ E₂ : ℕ ≃ G}
    (h₁ : Computable (fun n => E₁.symm (a₁ n : G)))
    (π₂ : ℕ → ℕ) (hπ₂ : Computable π₂) (hπ₂' : ∀ n, E₂ n ∈ H → (a₂ (π₂ n) : G) = E₂ n)
    (hE : CompIso (groupStr G) E₁ E₂) : CompIso (groupStr ↥H) a₁ a₂ := by
  obtain ⟨σ, hσ, hc⟩ := hE
  rw [isAut_groupStr_iff] at hσ
  let σa : G ≃+ G := AddEquiv.mk σ hσ
  have hσH : ∀ x : H, σ x ∈ H := fun x => hH σa x x.2
  have hσH' : ∀ x : H, σ.symm x ∈ H := fun x => hH σa.symm x x.2
  let τ : H ≃ H :=
    { toFun := fun x => ⟨σ x, hσH x⟩
      invFun := fun x => ⟨σ.symm x, hσH' x⟩
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  refine ⟨τ, ?_, ?_⟩
  · rw [isAut_groupStr_iff]
    intro x y
    exact Subtype.ext (hσ x y)
  · refine (hπ₂.comp (hc.comp h₁)).of_eq fun n => ?_
    have hmem : E₂ (E₂.symm (σ (E₁ (E₁.symm (a₁ n))))) ∈ H := by
      simpa using hσH (a₁ n)
    have := hπ₂' _ hmem
    simp only [Equiv.apply_symm_apply] at this
    apply a₂.injective
    apply Subtype.ext
    simp [this, τ]

theorem σ_mem_primary {p : ℕ} (σ : G ≃+ G) {x : G} (hx : x ∈ primary G p) : σ x ∈ primary G p := by
  obtain ⟨k, hk⟩ := mem_primary.1 hx
  exact mem_primary.2 ⟨k, by rw [← map_nsmul, hk, map_zero]⟩

/-- If every infinite `T_p` is computably categorical, then every `T_p/D_p` is bounded (`thm:split`
(2)): by `GoncharovSmithStatement` for infinite `T_p`, trivially for finite `T_p`. -/
theorem bounded_of_infinite_cc (hGS : GoncharovSmithStatement)
    (hcc : ∀ p : ℕ, p.Prime → Infinite ↥(primary G p) → IsCompCat (groupStr ↥(primary G p))) :
    ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ x ∈ primary G p, p ^ n • x ∈ Dp G p := by
  intro p hp
  have hkill : ∀ x : ↥(primary G p), ∃ k : ℕ, p ^ k • x = 0 := fun x => by
    obtain ⟨k, hk⟩ := mem_primary.1 x.2
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  rcases finite_or_infinite ↥(primary G p) with hfin | hinf
  · classical
    have := Fintype.ofFinite ↥(primary G p)
    choose k hk using hkill
    refine ⟨Finset.univ.sup k, fun x hx => ?_⟩
    have h0 : p ^ (Finset.univ.sup k) • (⟨x, hx⟩ : ↥(primary G p)) = 0 := by
      have h1 : k ⟨x, hx⟩ ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ _)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
      rw [hd, pow_add, mul_comm, mul_nsmul', hk]
      simp
    have : p ^ (Finset.univ.sup k) • x = 0 := by
      simpa using congrArg Subtype.val h0
    rw [this]
    exact zero_mem _
  · obtain ⟨n, hn⟩ := hGS ↥(primary G p) p hp hkill (hcc p hp hinf)
    refine ⟨n, fun x hx => ?_⟩
    let K : AddSubgroup G := (divisiblePart ↥(primary G p)).map (primary G p).subtype
    have hKdiv : IsDivisible K := by
      rintro _ ⟨y, hy, rfl⟩ m hm
      obtain ⟨z, hz, hzy⟩ := isDivisible_divisiblePart (G := ↥(primary G p)) y hy m hm
      exact ⟨(primary G p).subtype z, ⟨z, hz, rfl⟩, by rw [← map_nsmul, hzy]⟩
    have hKle : K ≤ primary G p := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    refine le_divisiblePartIn hKle hKdiv ⟨p ^ n • (⟨x, hx⟩ : ↥(primary G p)), hn ⟨x, hx⟩, ?_⟩
    simp

end ThmSplitAux

/-- **`thm:split`**: let `G` be a computably categorical abelian group (computable,
`IsCompCat (groupStr G)`) of finite rank in which every primary component `T_p` is a direct summand.
Then (1) every infinite `T_p` is computably categorical; (2) every `T_p/D_p` is bounded:
`p^n T_p ⊆ D_p` for some `n`; (3) `G` is relatively `Δ⁰_3`-categorical.
The Goncharov–Smith classification enters as the hypothesis `GoncharovSmithStatement`. -/
theorem thmSplit (hGS : GoncharovSmithStatement) (hcc : IsCompCat (groupStr G))
    (hrank : rank G < Cardinal.aleph0)
    (hsplit : ∀ p : ℕ, p.Prime → ∃ C : AddSubgroup G, IsCompl (primary G p) C) :
    (∀ p : ℕ, p.Prime → Infinite ↥(primary G p) → IsCompCat (groupStr ↥(primary G p))) ∧
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ x ∈ primary G p, p ^ n • x ∈ Dp G p) ∧
      IsRelCatAt (groupStr G) (natNotation 2) := by
  classical
  obtain ⟨e, he⟩ := hcc.1
  have he' : AbelianCC.IsComputableCopy e := (isComputableCopy_groupStr_iff e).1 he
  obtain ⟨r, b, hb⟩ := exists_rationalBasis hrank
  have h1 : ∀ p : ℕ, p.Prime → Infinite ↥(primary G p) → IsCompCat (groupStr ↥(primary G p)) := by
    intro p hp hinf
    have hdec := computablePred_mem_primary he' hb hp
    obtain ⟨C, hC⟩ := hsplit p hp
    refine ⟨?_, fun a₁ a₂ ha₁ ha₂ => ?_⟩
    · obtain ⟨eH, heH, -⟩ := exists_computable_subgroup he' hdec hinf
      exact ⟨eH, (isComputableCopy_groupStr_iff eH).2 heH⟩
    · obtain ⟨E₁, hE₁, hE₁c, π₁, hπ₁, hπ₁'⟩ :=
        exists_computable_summand he' hdec hC ((isComputableCopy_groupStr_iff a₁).1 ha₁)
      obtain ⟨E₂, hE₂, hE₂c, π₂, hπ₂, hπ₂'⟩ :=
        exists_computable_summand he' hdec hC ((isComputableCopy_groupStr_iff a₂).1 ha₂)
      exact ThmSplitAux.compIso_restrict (fun σ x hx => ThmSplitAux.σ_mem_primary σ hx) hE₁c π₂ hπ₂
          hπ₂'
        (hcc.2 E₁ E₂ ((isComputableCopy_groupStr_iff E₁).2 hE₁)
            ((isComputableCopy_groupStr_iff E₂).2 hE₂))
  have h2 := ThmSplitAux.bounded_of_infinite_cc hGS h1
  exact ⟨h1, h2, thmBounded hcc.1 hrank h2⟩

/-- **The Remark after `thm:split`**: let `G` be a computable abelian group of finite computable
dimension in which every primary component `T_p` is a direct summand. Then every infinite `T_p` has
finite computable dimension, hence is computably categorical, and `G` is relatively
`Δ⁰_3`-categorical. Quoted results as hypotheses: `GoncharovInfRank` (so `G` has finite rank),
`GoncharovFinDimStatement` ([Gon80, Corollary 1 to Theorem 3]) and `GoncharovSmithStatement`. -/
theorem thmSplit_finiteCompDim (hinf : GoncharovInfRank) (hGS : GoncharovSmithStatement)
    (hGF : GoncharovFinDimStatement) (hfd : HasFiniteCompDim (groupStr G))
    (hsplit : ∀ p : ℕ, p.Prime → ∃ C : AddSubgroup G, IsCompl (primary G p) C) :
    (∀ p : ℕ, p.Prime → Infinite ↥(primary G p) →
        HasFiniteCompDim (groupStr ↥(primary G p)) ∧ IsCompCat (groupStr ↥(primary G p))) ∧
      IsRelCatAt (groupStr G) (natNotation 2) := by
  classical
  have hrank : rank G < Cardinal.aleph0 := by
    by_contra hnot
    exact hinf G [] ((isComputableStr_withConsts_nil_iff (groupStr G)).2 hfd.1) (not_lt.1 hnot)
      ((hasFiniteCompDim_withConsts_nil_iff (groupStr G)).2 hfd)
  obtain ⟨e, he⟩ := hfd.1
  obtain ⟨N, L, hLlen, hLc, hLcov⟩ := hfd.2
  have he' : AbelianCC.IsComputableCopy e := (isComputableCopy_groupStr_iff e).1 he
  obtain ⟨r, b, hb⟩ := exists_rationalBasis hrank
  have h1 : ∀ p : ℕ, p.Prime → Infinite ↥(primary G p) →
      HasFiniteCompDim (groupStr ↥(primary G p)) ∧ IsCompCat (groupStr ↥(primary G p)) := by
    intro p hp hinf
    have hdec := computablePred_mem_primary he' hb hp
    obtain ⟨C, hC⟩ := hsplit p hp
    have hfin : HasFiniteCompDim (groupStr ↥(primary G p)) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨eH, heH, -⟩ := exists_computable_subgroup he' hdec hinf
        exact ⟨eH, (isComputableCopy_groupStr_iff eH).2 heH⟩
      · -- the summand copies `Ef a` of the computable copies `a` of `T_p`
        have hex : ∀ a : ℕ ≃ ↥(primary G p), Foundations.IsComputableCopy (groupStr ↥(primary G p))
            a →
            ∃ E : ℕ ≃ G, AbelianCC.IsComputableCopy E ∧ Computable (fun n => E.symm (a n : G)) ∧
              ∃ π : ℕ → ℕ, Computable π ∧ ∀ n, E n ∈ primary G p → (a (π n) : G) = E n :=
          fun a ha => exists_computable_summand he' hdec hC ((isComputableCopy_groupStr_iff a).1 ha)
        have : Nonempty (ℕ ≃ G) := ⟨e⟩
        choose! Ef hEf using hex
        -- `a'` is a computable copy of `T_p` whose summand copy is computably isomorphic to `e'`
        let f : (ℕ ≃ G) → Option (ℕ ≃ ↥(primary G p)) := fun e' =>
          if h : ∃ a, Foundations.IsComputableCopy (groupStr ↥(primary G p)) a ∧
              CompIso (groupStr G) e' (Ef a) then some h.choose else none
        refine ⟨N, L.filterMap f, (List.length_filterMap_le _ _).trans hLlen, ?_, ?_⟩
        · intro a' ha'
          obtain ⟨e', -, he'f⟩ := List.mem_filterMap.1 ha'
          have hh : ∃ a, Foundations.IsComputableCopy (groupStr ↥(primary G p)) a ∧
              CompIso (groupStr G) e' (Ef a) := by
            by_contra hh; simp [f, hh] at he'f
          simp only [f, hh, dite_true, Option.some.injEq] at he'f
          rw [← he'f]
          exact hh.choose_spec.1
        · intro a ha
          obtain ⟨hEc, -⟩ := hEf a ha
          obtain ⟨e', he'L, hiso⟩ := hLcov (Ef a) ((isComputableCopy_groupStr_iff _).2 hEc)
          have hh : ∃ a, Foundations.IsComputableCopy (groupStr ↥(primary G p)) a ∧
              CompIso (groupStr G) e' (Ef a) := ⟨a, ha, hiso⟩
          have hfe : f e' = some hh.choose := by simp [f, hh]
          refine ⟨hh.choose, List.mem_filterMap.2 ⟨e', he'L, hfe⟩, ?_⟩
          obtain ⟨hEc', hc₁, π₁, hπ₁, hπ₁'⟩ := hEf _ hh.choose_spec.1
          obtain ⟨-, -, π₂, hπ₂, hπ₂'⟩ := hEf a ha
          exact ThmSplitAux.compIso_restrict (fun σ x hx => ThmSplitAux.σ_mem_primary σ hx) hc₁ π₂
              hπ₂ hπ₂'
            (hh.choose_spec.2.symm.trans hiso)
    refine ⟨hfin, hGF ↥(primary G p) p hp (fun x => ?_) hfin⟩
    obtain ⟨k, hk⟩ := mem_primary.1 x.2
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  exact ⟨h1, thmBounded hfd.1 hrank (ThmSplitAux.bounded_of_infinite_cc hGS fun p hp hinf =>
      (h1 p hp hinf).2)⟩

end AbelianCC
