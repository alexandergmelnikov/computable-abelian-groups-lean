import AbelianCC.DiagConstruction

/-!
# The search of a ready requirement succeeds (the swap inside the construction)

The first file of the verification (the others are `DiagVerify.lean` and `SelfQuot.lean`). Source:
the paper, §4.3, case (2) of the strategy for `R_k`:

*Otherwise `z_ε = f_s⁻¹(y_ε)` defines an injective linear map `ε ↦ z_ε` from `𝔽_p^N` into
`K[p] ∩ D_s`. Its image has dimension `N > dim S[p]`, so we can fix `ε` with `z = z_ε ∉ S`. (a) If
`λ(z) ≠ 0`, set `Res(k) = {z}`. (b) If `λ(z) = 0`, ... act with the map `g` of Lemma `lem:swap` and
set `Res(k) = {z + t}`.*

Formalisation. The verification of the construction of `DiagConstruction.lean` (this file and
`DiagVerify.lean`) assumes `IsSem χ eP p I`: the ingredients `I` compute the operations of a coding
`eP : ℕ ≃ P` of a pair `(P, χ)` and membership in `K[p] = ker χ ∩ P[p]`, and the swap holds in the
form of `DiagCert.exists_swap_certP`, with `I.cz` as the test "`λ = 0`": for finite subgroups
`S ≤ D ≤ P` and `z ∈ D ∖ S` in `K[p]` there is an injective homomorphism `g : D → P` with
`χ ∘ g = χ`, the identity on `S`, such that `g(z) ∈ K[p]` and `λ(g(z)~) ≠ 0`. (`SelfQuot.lean`
derives `IsSem` from `DiagIngr.IsIngr`.)

`exists_candidate`: at every stage, a requirement `R_k` that is ready and finds no violation has a
valid candidate, a code `c` of a pair `(j, gl)` accepted by `candOK`. So its search, which at stage
`s` tries the codes below `s`, succeeds at a later stage unless a requirement of higher priority
fires first. The proof needs two invariants of the construction: the restraints of the requirements,
and the generators recorded by a waiting requirement, are codes in the current list `F`; and the
generators recorded by a waiting requirement with `N` witnesses generate a subgroup with fewer than
`N` elements (when the witnesses were chosen, `N = 1 + |F|` and the generators were codes in `F`, so
they generated a subgroup of `D`). Then the `N` distinct elements `z_j = eP F[y_j]` are not all in
`S = ⟨gens⟩`, and the swap at some `z_j ∉ S` gives `gl` (the codes of `g(F[0]), g(F[1]), …`), which
`validAct` accepts.
-/

namespace AbelianCC

namespace DiagCons

universe u

/-- The hypotheses of the verification of the construction (see the module docstring): the
ingredients `I` compute the operations of the coding `eP` of the pair `(P, χ)` and membership in
`K[p] = ker χ ∩ P[p]`, and the swap holds with `I.cz` as the test "`λ = 0`". -/
structure IsSem {P : Type u} [AddCommGroup P] {r : ℕ} (χ : P →+ (Fin r → QZ)) (eP : ℕ ≃ P) (p : ℕ)
    (I : Ingr) : Prop where
  /-- Addition. -/
  add : ∀ m n, eP (I.add m n) = eP m + eP n
  /-- `n • x`. -/
  nsmul : ∀ n x, eP (I.nsmul n x) = n • eP x
  /-- The code of `0`. -/
  zero : eP I.zero = 0
  /-- Equality of `χ`. -/
  chiEq : ∀ m n, I.chiEq m n = true ↔ χ (eP m) = χ (eP n)
  /-- Membership in `K[p] = ker χ ∩ P[p]`. -/
  kp : ∀ n, I.kp n = true ↔ χ (eP n) = 0 ∧ p • eP n = 0
  /-- The swap (`lem:swap`, in the form of `DiagCert.exists_swap_certP`), with `I.cz` as the test
  "`λ = 0`". -/
  swap : ∀ {S D : AddSubgroup P}, S ≤ D → (D : Set P).Finite → ∀ {z : P} (hzD : z ∈ D),
    I.kp (eP.symm z) = true → z ∉ S →
    ∃ g : D →+ P, Function.Injective g ∧ (∀ x : D, χ (g x) = χ x) ∧
        (∀ x : D, (x : P) ∈ S → g x = x) ∧
      I.kp (eP.symm (g ⟨z, hzD⟩)) = true ∧ I.cz (eP.symm (g ⟨z, hzD⟩)) = false

namespace DiagSearchAux

open DiagConsAux

variable {P : Type u} [AddCommGroup P] {eP : ℕ ≃ P} {I : Ingr}

/-- The invariants of the stages: the restraints of all requirements are codes in `F`, and a waiting
requirement with `N` witnesses has generators generating a subgroup with fewer than `N` elements. -/
def GoodReq (eP : ℕ ≃ P) (F : List ℕ) (req : List RState) : Prop :=
  (∀ r ∈ req, ∀ c ∈ r.2.2.2, c ∈ F) ∧
    ∀ r ∈ req, r.1 = 1 → Nat.card (AddSubgroup.closure (eP '' {c | c ∈ r.2.2.1})) < r.2.1

theorem getD_mem_or (req : List RState) (k : ℕ) : req.getD k rInit ∈ req ∨ req.getD k rInit =
    rInit := by
  by_cases hk : k < req.length
  · left; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  · right; exact List.getD_eq_default _ _ (by omega)

theorem getD_mem (F : List ℕ) {j : ℕ} (hj : j < F.length) : F.getD j 0 ∈ F := by
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

theorem gensOf_mem (F : List ℕ) (k : ℕ) (acc : List ℕ) (hacc : ∀ c ∈ acc, c ∈ F) :
    ∀ c ∈ gensOf F k acc, c ∈ F := by
  intro c hc
  unfold gensOf at hc
  simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hc
  rcases hc with (hj | ⟨j, ⟨_, hj⟩, rfl⟩) | h
  · exact hj.2
  · exact getD_mem F hj
  · exact hacc c h

theorem acc_subset_gensOf (F : List ℕ) (k : ℕ) (acc : List ℕ) : ∀ c ∈ acc, c ∈ gensOf F k acc := by
  intro c hc
  unfold gensOf
  simp only [List.mem_append]
  exact Or.inr hc

theorem finite_subgrp (hcp : Cp I eP) {F : List ℕ} (hF : Sub I F) : Finite (subgrp hcp hF) := by
  have : Finite {c : ℕ // c ∈ F} := inferInstance
  exact Finite.of_injective (fun x : subgrp hcp hF => (⟨eP.symm x, x.2⟩ : {c : ℕ // c ∈ F}))
    (fun x y h => Subtype.ext (eP.symm.injective (congrArg Subtype.val h)))

theorem card_subgrp (hcp : Cp I eP) {F : List ℕ} (hF : Sub I F) : Nat.card (subgrp hcp hF) =
    F.length := by
  have e : subgrp hcp hF ≃ F.toFinset :=
    { toFun := fun x => ⟨eP.symm x, List.mem_toFinset.2 x.2⟩
      invFun := fun c => ⟨eP c.1, (mem_subgrp' hcp hF c.1).2 (List.mem_toFinset.1 c.2)⟩
      left_inv := fun x => by apply Subtype.ext; simp
      right_inv := fun c => by apply Subtype.ext; simp }
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, List.toFinset_card_of_nodup hF.1]

theorem card_closure_le (hcp : Cp I eP) {F : List ℕ} (hF : Sub I F) {gens : List ℕ}
    (hg : ∀ c ∈ gens, c ∈ F) : Nat.card (AddSubgroup.closure (eP '' {c | c ∈ gens})) ≤
    F.length := by
  have := finite_subgrp hcp hF
  have hle : AddSubgroup.closure (eP '' {c | c ∈ gens}) ≤ subgrp hcp hF := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨c, hc, rfl⟩
    exact (mem_subgrp' hcp hF c).2 (hg c hc)
  exact (AddSubgroup.card_le_of_le hle).trans (card_subgrp hcp hF).le

theorem refreshAux_succ (F : List ℕ) (req : List RState) (n : ℕ) :
    refreshAux F req (n + 1) = refreshAux F req n ++
      [if (req.getD n rInit).1 = 0 ∨
          (req.getD n rInit).2.2.1 ≠
          gensOf F n ((refreshAux F req n).flatMap (fun q => q.2.2.2)) then
        (1, F.length + 1, gensOf F n ((refreshAux F req n).flatMap (fun q => q.2.2.2)), [])
      else req.getD n rInit] := rfl

/-- Properties of the refreshed records. -/
theorem refreshAux_inv (hcp : Cp I eP) {F : List ℕ} {req : List RState} (hF : Sub I F)
    (hg : GoodReq eP F req) : ∀ n, ∀ r ∈ refreshAux F req n, (∀ c ∈ r.2.2.1, c ∈ F) ∧
    (∀ c ∈ r.2.2.2, c ∈ F) ∧
      (r.1 = 1 → Nat.card (AddSubgroup.closure (eP '' {c | c ∈ r.2.2.1})) < r.2.1) := by
  intro n
  induction n with
  | zero => intro r hr; simp [refreshAux] at hr
  | succ n ih =>
    intro r hr
    rw [refreshAux_succ, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact ih r hr
    · have hacc : ∀ c ∈ (refreshAux F req n).flatMap (fun q => q.2.2.2), c ∈ F := by
        intro c hc
        obtain ⟨q, hq, hcq⟩ := List.mem_flatMap.1 hc
        exact (ih q hq).2.1 c hcq
      have hgg := gensOf_mem F n _ hacc
      split_ifs with hc
      · refine ⟨hgg, by simp, fun _ => ?_⟩
        exact lt_of_le_of_lt (card_closure_le hcp hF hgg) (Nat.lt_succ_self _)
      · simp only [not_or, not_not] at hc
        have h1 : (req.getD n rInit).2.2.1 = _ := hc.2
        rcases getD_mem_or req n with hm | hm
        · refine ⟨h1 ▸ hgg, hg.1 _ hm, fun ht => hg.2 _ hm ht⟩
        · exact absurd (by rw [hm]; rfl) hc.1

theorem refreshAux_prefix (F : List ℕ) (req : List RState) {n m : ℕ} (h : n ≤ m) :
    (refreshAux F req m).take n = refreshAux F req n := by
  induction m with
  | zero => obtain rfl : n = 0 := by omega
            rfl
  | succ m ih =>
    rcases Nat.lt_or_ge m n with hlt | hle
    · obtain rfl : n = m + 1 := by omega
      rw [List.take_of_length_le (by simp [refreshAux_length])]
    · rw [refreshAux_succ, List.take_append_of_le_length (by simp [refreshAux_length]; omega),
        ih hle]

theorem refresh_gens (F : List ℕ) (req : List RState) {k : ℕ} (hk : k < req.length) :
    ((refresh F req).getD k rInit).2.2.1 =
      gensOf F k (((refresh F req).take k).flatMap (fun q => q.2.2.2)) := by
  unfold refresh
  have h1 := refreshAux_prefix F req (n := k) (m := req.length) hk.le
  have h2 := refreshAux_prefix F req (n := k + 1) (m := req.length) hk
  rw [h1]
  have hlen : (refreshAux F req (req.length)).length = req.length := refreshAux_length _ _ _
  rw [List.getD_eq_getElem _ _ (by omega)]
  have h3 : (refreshAux F req req.length)[k] = ((refreshAux F req req.length).take (k + 1))[k]'(by
      simp [hlen]; omega) := by
    rw [List.getElem_take]
  rw [h3]
  simp only [h2]
  simp only [refreshAux_succ]
  rw [List.getElem_append_right (by simp [refreshAux_length])]
  simp only [refreshAux_length, Nat.sub_self, List.getElem_singleton]
  split_ifs with hc
  · rfl
  · simp only [not_or, not_not] at hc; exact hc.2

theorem validAct_iff (I : Ingr) (F gens : List ℕ) (y : ℕ) (gl : List ℕ) :
    I.validAct F gens y gl = true ↔
      gl.length = F.length ∧ gl.Nodup ∧
      (∀ a b c, a < F.length → b < F.length → c < F.length → F.getD a 0 =
      I.add (F.getD b 0) (F.getD c 0) →
        gl.getD a 0 = I.add (gl.getD b 0) (gl.getD c 0)) ∧
      (∀ a, a < F.length → I.chiEq (gl.getD a 0) (F.getD a 0) = true) ∧
      (∀ a, a < F.length → F.getD a 0 ∈ gens → gl.getD a 0 = F.getD a 0) ∧
      I.kp (gl.getD y 0) = true ∧ I.cz (gl.getD y 0) = false := by
  unfold Ingr.validAct
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hl, hn⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    refine ⟨hl, hn, fun a b c ha hb hc e => ?_, h4, fun a ha hm => ?_, h6, h7⟩
    · rcases h3 a ha b hb c hc with h | h
      · exact absurd e h
      · exact h
    · rcases h5 a ha with h | h
      · exact absurd hm h
      · exact h
  · rintro ⟨hl, hn, h3, h4, h5, h6, h7⟩
    refine ⟨⟨⟨⟨⟨⟨hl, hn⟩, fun a ha b hb c hc => ?_⟩, h4⟩, fun a ha => ?_⟩, h6⟩, h7⟩
    · by_cases e : F.getD a 0 = I.add (F.getD b 0) (F.getD c 0)
      · exact Or.inr (h3 a b c ha hb hc e)
      · exact Or.inl e
    · by_cases e : F.getD a 0 ∈ gens
      · exact Or.inr (h5 a ha e)
      · exact Or.inl e

theorem mem_of_validAct_fix {I : Ingr} {F gens : List ℕ} {y : ℕ} {gl : List ℕ}
    (h : I.validAct F gens y gl = true) {c : ℕ} (hcF : c ∈ F) (hcg : c ∈ gens) : c ∈ gl := by
  obtain ⟨hl, -, -, -, h5, -⟩ := (validAct_iff I F gens y gl).1 h
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hcF
  have hF : F.getD a 0 = F[a] := List.getD_eq_getElem F 0 ha
  have := h5 a ha (hF ▸ hcg)
  rw [hF, List.getD_eq_getElem gl 0 (hl ▸ ha)] at this
  rw [← this]
  exact List.getElem_mem _

theorem step_cases' (I : Ingr) (s : ℕ) (st : State) :
    I.step s st = (I.expand st.1, refresh st.1 st.2 ++ [rInit]) ∨
    I.step s st = (st.1, refresh st.1 st.2 ++ [rInit]) ∨
    ∃ F' k res, k < (refresh st.1 st.2).length ∧
      I.ready s st.1 k ((refresh st.1 st.2).getD k rInit) = true ∧
      I.outcome s st.1 k ((refresh st.1 st.2).getD k rInit) = some (F', res) ∧
      I.step s st = (I.expand F', fireAt (refresh st.1 st.2) k res ++ [rInit]) := by
  unfold Ingr.step
  split
  · left; rfl
  · rename_i k hk
    split
    · right; left; rfl
    · rename_i F' res ho
      right; right
      have hr := List.find?_some hk
      refine ⟨F', k, res, ?_, hr, ho, rfl⟩
      have h2 := List.mem_of_find?_eq_some hk
      simpa using h2

theorem ys_lt_of_ready {I : Ingr} {s : ℕ} {F : List ℕ} {k : ℕ} {r : RState}
    (h : I.ready s F k r = true) : ∀ y ∈ I.ys s k r.2.1, y < F.length := by
  unfold Ingr.ready at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h.2

theorem outcome_res (I : Ingr) (s : ℕ) (F : List ℕ) (k : ℕ) (r : RState) (F' res : List ℕ)
    (hready : I.ready s F k r = true) (h : I.outcome s F k r = some (F', res)) :
    (F' = F ∨ ∃ y, I.validAct F r.2.2.1 y F' = true) ∧ ∀ c ∈ res, c ∈ F' := by
  have hys := ys_lt_of_ready hready
  unfold Ingr.outcome at h
  split at h
  · simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Or.inl rfl, by simp⟩
  · split at h
    · rename_i y hy
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨Or.inl rfl, ?_⟩
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact getD_mem F (hys y (List.mem_of_find?_eq_some hy))
    · split at h
      · rename_i c hc
        have hcok := List.find?_some hc
        unfold Ingr.candOK at hcok
        split at h
        · rename_i j gl hd
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          rw [hd] at hcok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcok
          refine ⟨Or.inr ⟨_, hcok.2⟩, ?_⟩
          intro c hc
          simp only [List.mem_singleton] at hc
          subst hc
          have hj : (I.ys s k r.2.1).getD j 0 ∈ I.ys s k r.2.1 := by
            rw [List.getD_eq_getElem _ _ hcok.1]; exact List.getElem_mem hcok.1
          have hlt := hys _ hj
          have hl := ((validAct_iff I F r.2.2.1 _ gl).1 hcok.2).1
          exact getD_mem gl (hl ▸ hlt)
        · simp at h
      · simp at h

theorem good_stage (hcp : Cp I eP) (s : ℕ) : GoodReq eP (I.stage s).1 (I.stage s).2 := by
  induction s with
  | zero => exact ⟨by simp [Ingr.stage], by simp [Ingr.stage]⟩
  | succ s ih =>
    have hF := stage_sub hcp s
    have hR : ∀ r ∈ refresh (I.stage s).1 (I.stage s).2, (∀ c ∈ r.2.2.1, c ∈ (I.stage s).1) ∧
        (∀ c ∈ r.2.2.2, c ∈ (I.stage s).1) ∧
        (r.1 = 1 → Nat.card (AddSubgroup.closure (eP '' {c | c ∈ r.2.2.1})) < r.2.1) :=
      refreshAux_inv hcp hF ih _
    have hstep : I.stage (s + 1) = I.step s (I.stage s) := rfl
    rw [hstep]
    rcases step_cases' I s (I.stage s) with e | e | ⟨F', k, res, hk, hrdy, ho, e⟩ <;> rw [e]
    · refine ⟨?_, ?_⟩
      · intro r hr c hc
        rcases List.mem_append.1 hr with hr | hr
        · exact (expand_prefix I _).subset ((hR r hr).2.1 c hc)
        · simp at hr; subst hr; simp [rInit] at hc
      · intro r hr h1
        rcases List.mem_append.1 hr with hr | hr
        · exact (hR r hr).2.2 h1
        · simp at hr; subst hr; simp [rInit] at h1
    · refine ⟨?_, ?_⟩
      · intro r hr c hc
        rcases List.mem_append.1 hr with hr | hr
        · exact (hR r hr).2.1 c hc
        · simp at hr; subst hr; simp [rInit] at hc
      · intro r hr h1
        rcases List.mem_append.1 hr with hr | hr
        · exact (hR r hr).2.2 h1
        · simp at hr; subst hr; simp [rInit] at h1
    · obtain ⟨hout, hres⟩ := outcome_res I s _ k _ F' res hrdy ho
      have hk' : k < (I.stage s).2.length := by rwa [refresh_length] at hk
      have hgens := refresh_gens (I.stage s).1 (I.stage s).2 hk'
      have hacc : ∀ r ∈ (refresh (I.stage s).1 (I.stage s).2).take k, ∀ c ∈ r.2.2.2, c ∈ F' := by
        intro r hr c hc
        have hrR : r ∈ refresh (I.stage s).1 (I.stage s).2 := List.mem_of_mem_take hr
        have hcF := (hR r hrR).2.1 c hc
        rcases hout with h | ⟨y, hy⟩
        · rw [h]; exact hcF
        · apply mem_of_validAct_fix hy hcF
          rw [hgens]
          exact acc_subset_gensOf _ _ _ c (List.mem_flatMap.2 ⟨r, hr, hc⟩)
      refine ⟨?_, ?_⟩
      · intro r hr c hc
        simp only [fireAt, List.mem_append, List.mem_singleton, List.mem_replicate] at hr
        apply (expand_prefix I F').subset
        rcases hr with ((hr | rfl) | ⟨_, rfl⟩) | rfl
        · exact hacc r hr c hc
        · exact hres c hc
        · simp [rInit] at hc
        · simp [rInit] at hc
      · intro r hr h1
        simp only [fireAt, List.mem_append, List.mem_singleton, List.mem_replicate] at hr
        rcases hr with ((hr | rfl) | ⟨_, rfl⟩) | rfl
        · exact (hR r (List.mem_of_mem_take hr)).2.2 h1
        · simp at h1
        · simp [rInit] at h1
        · simp [rInit] at h1

end DiagSearchAux

namespace Ingr

variable (I : Ingr) {P : Type u} [AddCommGroup P] {r : ℕ} {χ : P →+ (Fin r → QZ)} {eP : ℕ ≃ P}
    {p : ℕ}

/-- The search of a ready requirement succeeds: if at stage `s` the requirement `R_k`, in its state
after `refresh`, is ready and finds no violation, some code `c` is a valid candidate `(j, gl)` for
it. -/
theorem exists_candidate (h : IsSem χ eP p I) {s k : ℕ}
    (hready : I.ready s (I.frame s) k ((refresh (I.frame s) (I.stage s).2).getD k rInit) = true)
    (hviol : I.viol s (I.frame s) k ((refresh (I.frame s) (I.stage s).2).getD k rInit).2.1 =
    false) : ∃ c, I.candOK (I.frame s) ((refresh (I.frame s) (I.stage s).2).getD k rInit).2.2.1
      (I.ys s k ((refresh (I.frame s) (I.stage s).2).getD k rInit).2.1) c = true := by
  classical
  have hcp : DiagConsAux.Cp I eP := ⟨h.add, h.nsmul, h.zero⟩
  have hF : DiagConsAux.Sub I (I.stage s).1 := DiagConsAux.stage_sub hcp s
  have hg := DiagSearchAux.good_stage hcp s
  simp only [Ingr.frame] at hready hviol ⊢
  generalize hRdef : refresh (I.stage s).1 (I.stage s).2 = R at hready hviol ⊢
  generalize hFdef : (I.stage s).1 = F at hready hviol hF hRdef ⊢
  have hRinv : ∀ r ∈ R, (∀ c ∈ r.2.2.1, c ∈ F) ∧ (∀ c ∈ r.2.2.2, c ∈ F) ∧
      (r.1 = 1 → Nat.card (AddSubgroup.closure (eP '' {c | c ∈ r.2.2.1})) < r.2.1) := by
    subst hFdef
    rw [← hRdef]
    exact DiagSearchAux.refreshAux_inv hcp hF hg _
  generalize hrdef : R.getD k rInit = r at hready hviol ⊢
  have hr1 : r.1 = 1 := by
    unfold Ingr.ready at hready
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hready
    exact hready.1.1.1
  have hrmem : r ∈ R := by
    rcases DiagSearchAux.getD_mem_or R k with h1 | h1
    · rwa [hrdef] at h1
    · rw [hrdef] at h1; subst h1; simp [rInit] at hr1
  obtain ⟨hgensF, -, hcard⟩ := hRinv r hrmem
  have hcard := hcard hr1
  have hys := DiagSearchAux.ys_lt_of_ready hready
  have hlen : (I.ys s k r.2.1).length = r.2.1 := by simp [Ingr.ys, Ingr.outs, Ingr.wits]
  have hkpall : ∀ y ∈ I.ys s k r.2.1, I.kp (F.getD y 0) = true := by
    intro y hy
    unfold Ingr.viol at hviol
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hviol
    obtain ⟨hv1, -⟩ := hviol
    unfold Ingr.ys at hy
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hy
    have := hv1 o ho
    exact this.1
  have hnd : (I.ys s k r.2.1).Nodup := by
    unfold Ingr.viol at hviol
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hviol
    exact hviol.2
  generalize hysdef : I.ys s k r.2.1 = ys at hys hlen hkpall hnd ⊢
  generalize hNdef : r.2.1 = N at hlen hcard
  generalize hgdef : r.2.2.1 = gens at hgensF hcard ⊢
  have hDfin : Finite (DiagConsAux.subgrp hcp hF) := DiagSearchAux.finite_subgrp hcp hF
  set S : AddSubgroup P := AddSubgroup.closure (eP '' {c | c ∈ gens}) with hS
  have hSD : S ≤ DiagConsAux.subgrp hcp hF := by
    rw [hS, AddSubgroup.closure_le]
    rintro _ ⟨c, hc, rfl⟩
    exact (DiagConsAux.mem_subgrp' hcp hF c).2 (hgensF c hc)
  have hSfin : Finite S := Finite.of_injective (AddSubgroup.inclusion hSD)
      (AddSubgroup.inclusion_injective hSD)
  have hFinj : ∀ a b, a < F.length → b < F.length → F.getD a 0 = F.getD b 0 → a = b := by
    intro a b ha hb e
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at e
    exact (List.Nodup.getElem_inj_iff hF.1).1 e
  have hjlt : ∀ j, (hj : j < ys.length) → ys[j] < F.length := fun j hj =>
      hys _ (List.getElem_mem hj)
  obtain ⟨j, hj, hzS⟩ : ∃ j, ∃ hj : j < ys.length, eP (F.getD ys[j] 0) ∉ S := by
    by_contra hall
    push Not at hall
    let φ : Fin ys.length → S := fun j => ⟨eP (F.getD ys[j.1] 0), hall j.1 j.2⟩
    have hφ : Function.Injective φ := by
      intro a b e
      have e1 : eP (F.getD ys[a.1] 0) = eP (F.getD ys[b.1] 0) := congrArg Subtype.val e
      have e2 := hFinj _ _ (hjlt a.1 a.2) (hjlt b.1 b.2) (eP.injective e1)
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 e2)
    have := Nat.card_le_card_of_injective φ hφ
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  set y := ys[j] with hy
  have hyF : y < F.length := hjlt j hj
  set c₀ := F.getD y 0 with hc₀
  have hc₀F : c₀ ∈ F := DiagSearchAux.getD_mem F hyF
  have hzD : eP c₀ ∈ DiagConsAux.subgrp hcp hF := (DiagConsAux.mem_subgrp' hcp hF c₀).2 hc₀F
  have hkz : I.kp (eP.symm (eP c₀)) = true := by
    rw [Equiv.symm_apply_apply]; exact hkpall y (List.getElem_mem hj)
  obtain ⟨g, hginj, hgχ, hgS, hgk, hgc⟩ := h.swap hSD (Set.finite_coe_iff.1 hDfin) hzD hkz hzS
  let gfun : ℕ → ℕ := fun c =>
    if hc : c ∈ F then eP.symm (g ⟨eP c, (DiagConsAux.mem_subgrp' hcp hF c).2 hc⟩) else 0
  have hgfun : ∀ c (hc : c ∈ F), eP (gfun c) =
      g ⟨eP c, (DiagConsAux.mem_subgrp' hcp hF c).2 hc⟩ := by
    intro c hc
    simp only [gfun, Equiv.apply_symm_apply, hc, dite_true]
  let gl : List ℕ := F.map gfun
  have hgl : ∀ a, a < F.length → gl.getD a 0 = gfun (F.getD a 0) := by
    intro a ha
    simp only [gl, List.getD_eq_getElem _ _ ha,
        List.getD_eq_getElem _ _ (by simpa using ha : a < (F.map gfun).length),
      List.getElem_map]
  have hxD : ∀ a (ha : a < F.length), eP (F.getD a 0) ∈ DiagConsAux.subgrp hcp hF := fun a ha =>
    (DiagConsAux.mem_subgrp' hcp hF _).2 (DiagSearchAux.getD_mem F ha)
  have hglF : ∀ a (ha : a < F.length), eP (gl.getD a 0) =
      g ⟨eP (F.getD a 0), hxD a ha⟩ := by
    intro a ha
    rw [hgl a ha]; exact hgfun _ (DiagSearchAux.getD_mem F ha)
  have hgf : gfun c₀ = eP.symm (g ⟨eP c₀, hzD⟩) := by
    simp only [gfun, hc₀F, dite_true]
  have hvalid : I.validAct F gens y gl = true := by
    rw [DiagSearchAux.validAct_iff]
    refine ⟨by simp [gl], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine List.Nodup.map_on (fun c hc c' hc' e => ?_) hF.1
      have e1 := congrArg eP e
      rw [hgfun c hc, hgfun c' hc'] at e1
      have e2 := congrArg Subtype.val (hginj e1)
      exact eP.injective e2
    · intro a b c ha hb hc e
      apply eP.injective
      rw [h.add, hglF a ha, hglF b hb, hglF c hc, ← map_add]
      congr 1
      apply Subtype.ext
      simp only [AddSubgroup.coe_add]
      rw [e, h.add]
    · intro a ha
      rw [h.chiEq, hglF a ha, hgχ]
    · intro a ha hm
      apply eP.injective
      rw [hglF a ha]
      have hx : eP (F.getD a 0) ∈ S := AddSubgroup.subset_closure ⟨_, hm, rfl⟩
      exact hgS ⟨eP (F.getD a 0), hxD a ha⟩ hx
    · rw [hgl y hyF, hgf]; exact hgk
    · rw [hgl y hyF, hgf]; exact hgc
  refine ⟨Encodable.encode (j, gl), ?_⟩
  unfold Ingr.candOK
  rw [Encodable.encodek]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hj, ?_⟩
  have : ys.getD j 0 = y := by rw [List.getD_eq_getElem _ _ hj]
  rw [this]
  exact hvalid

end Ingr

end DiagCons

end AbelianCC
