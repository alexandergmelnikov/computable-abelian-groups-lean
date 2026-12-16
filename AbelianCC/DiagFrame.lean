import AbelianCC.DiagComp

/-!
# The frame of §4.3: a convergent sequence of finite identifications gives a computable copy of a
pair

Source: the paper, §4.3 (the frame) and Lemma `lem:conv` (the certificate on the pair is in
`DiagCert.lean`):

*We build a computable pair `(P', χ')` with domain `ω` as the union of finite groups
`P'_0 ≤ P'_1 ≤ ⋯`, together with finite subgroups `D_s ≤ P` and isomorphisms `f_s : D_s → P'_s` with
`χ' ∘ f_s = χ`. The group `B` is the pullback of `(P', χ')`; it is a computable group. Each stage
consists of at most one action followed by one expansion step.
An action is given by an injective homomorphism `g : D_s → P` with `χ ∘ g = χ`. It replaces `D_s` by
`g(D_s)` and `f_s` by `f_s ∘ g⁻¹`. Thus `P'_s` and `χ'` do not change; only the identification of
`P'_s` with a subgroup of `P` changes. The expansion step adjoins the least `x_k` not in the current
domain ... the new elements receive the least unused numbers as images ...* (`lem:conv`) *The limit
`f = lim_s f_s` exists and is an isomorphism of pairs `(P, χ) → (P', χ')`.*

Formalisation. Since `P'_s` is an initial segment of `ℕ` and the numbers are never reused, a stage
is recorded as a list `F s` of codes (in a fixed computable copy `eP` of the pair `(P, χ)`):
`(F s).getD j 0` is the code of `f_s⁻¹(j)`, so `D_s = {eP c : c ∈ F s}`. `IsFrame χ eP F` collects
the invariants of the construction:
* `D_s` is a finite subgroup listed without repetitions (`nodup`, `add_mem`; a finite subset of a
  group closed under addition is a subgroup);
* old numbers keep their place: `F (s+1)` is at least as long as `F s` and its first entries are the
  images of those of `F s` under an injective homomorphism `g` with `χ ∘ g = χ` (an action, possibly
  the identity), i.e. the addition table on numbers and `χ'` are preserved (`hom`, `chi`;
  injectivity is `nodup` at the next stage).
The limit pair is then the same `(P, χ)` with a new coding `e' : ℕ ≃ P`,
`e' j = lim_s eP ((F s).getD j 0)`:
`exists_isComputablePair_of_frame` shows that when every number's preimage converges and every
element of `P` is eventually the stable preimage of some number (the two halves of `lem:conv`), `e'`
is a computable copy of the pair, although the limit itself is not computable: the addition table
and `χ'` are read off at the first stage at which the numbers involved exist.

`exists_uniformPullback` is the pullback of `lem:pullback` (c) for such a copy, with a coding of `B`
that is fixed in advance (it depends only on `r`), so that the construction can read from the code
of an element `(y, v)` of `B` its first coordinate `y` and whether `v = 0` without knowing the copy
`e'` (a uniform version of `DiagComp.exists_computable_pullback`; it uses `DiagCompAux.pbMap`).
-/

namespace AbelianCC

universe u

variable {P : Type u} [AddCommGroup P] {r : ℕ} {χ : P →+ (Fin r → QZ)} {eP : ℕ ≃ P}

/-- The frame invariants of §4.3 for a sequence `F` of finite lists of codes in the copy `eP`:
`(F s).getD j 0` is the code of `f_s⁻¹(j)`. -/
structure IsFrame (χ : P →+ (Fin r → QZ)) (eP : ℕ ≃ P) (F : ℕ → List ℕ) : Prop where
  /-- `f_s` is injective. -/
  nodup : ∀ s, (F s).Nodup
  /-- `D_s` is closed under addition (so it is a subgroup, being finite). -/
  add_mem : ∀ s, ∀ c ∈ F s, ∀ c' ∈ F s, eP.symm (eP c + eP c') ∈ F s
  /-- Numbers, once used, stay used. -/
  length_le : ∀ s, (F s).length ≤ (F (s + 1)).length
  /-- The addition table on numbers is preserved (the identification changes by a homomorphism). -/
  hom : ∀ s i j k, i < (F s).length → j < (F s).length → k < (F s).length →
    eP ((F s).getD i 0) = eP ((F s).getD j 0) + eP ((F s).getD k 0) →
      eP ((F (s + 1)).getD i 0) = eP ((F (s + 1)).getD j 0) + eP ((F (s + 1)).getD k 0)
  /-- `χ'` is preserved (the identification changes by a map with `χ ∘ g = χ`). -/
  chi : ∀ s j, j < (F s).length → χ (eP ((F (s + 1)).getD j 0)) = χ (eP ((F s).getD j 0))

namespace DiagFrameAux

variable {F : ℕ → List ℕ}

theorem len_mono (hfr : IsFrame χ eP F) {s t : ℕ} (h : s ≤ t) : (F s).length ≤ (F t).length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hfr.length_le _)

theorem chi_stable (hfr : IsFrame χ eP F) {s t : ℕ} (h : s ≤ t) {j : ℕ} (hj : j < (F s).length) :
    χ (eP ((F t).getD j 0)) = χ (eP ((F s).getD j 0)) := by
  induction h with
  | refl => rfl
  | step h ih => rw [hfr.chi _ j (lt_of_lt_of_le hj (len_mono hfr h)), ih]

theorem hom_stable (hfr : IsFrame χ eP F) {s t : ℕ} (h : s ≤ t) {i j k : ℕ} (hi : i < (F s).length)
    (hj : j < (F s).length) (hk : k < (F s).length)
    (e : eP ((F s).getD i 0) = eP ((F s).getD j 0) + eP ((F s).getD k 0)) :
    eP ((F t).getD i 0) = eP ((F t).getD j 0) + eP ((F t).getD k 0) := by
  induction h with
  | refl => exact e
  | step h ih =>
    exact hfr.hom _ i j k (lt_of_lt_of_le hi (len_mono hfr h)) (lt_of_lt_of_le hj (len_mono hfr h))
      (lt_of_lt_of_le hk (len_mono hfr h)) ih

theorem getD_mem {l : List ℕ} {j : ℕ} (hj : j < l.length) : l.getD j 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

end DiagFrameAux

/-- `lem:conv` and the computability of the frame: if the preimage of every number converges
(`hconv`) and every element of `P` is eventually the stable preimage of some number (`hsurj`), then
the limit coding `e'` is a computable copy of the pair `(P, χ)`. -/
theorem exists_isComputablePair_of_frame (hP : IsComputablePair χ eP) {F : ℕ → List ℕ}
    (hF : Computable F) (hfr : IsFrame χ eP F)
    (hconv : ∀ j, ∃ s₀, j < (F s₀).length ∧ ∀ s, s₀ ≤ s → (F s).getD j 0 = (F s₀).getD j 0)
    (hsurj : ∀ c, ∃ j s₀, ∀ s, s₀ ≤ s → j < (F s).length ∧ (F s).getD j 0 = c) :
    ∃ e' : ℕ ≃ P, IsComputablePair χ e' ∧
      ∀ j, ∃ s₀, ∀ s, s₀ ≤ s → j < (F s).length ∧ e' j = eP ((F s).getD j 0) := by
  classical
  obtain ⟨heP, num, den, hnum, hden, hspec⟩ := hP
  choose s₀ hs₀len hs₀ using hconv
  obtain ⟨lim, hlim⟩ : ∃ lim : ℕ → ℕ, ∀ j, lim j = (F (s₀ j)).getD j 0 := ⟨_, fun _ => rfl⟩
  have hstab : ∀ j s, s₀ j ≤ s → j < (F s).length ∧ (F s).getD j 0 = lim j := fun j s hs =>
    ⟨lt_of_lt_of_le (hs₀len j) (DiagFrameAux.len_mono hfr hs), by rw [hs₀ j s hs, hlim]⟩
  have hlim_inj : Function.Injective lim := by
    intro j j' h
    obtain ⟨hj, hj'⟩ := hstab j (max (s₀ j) (s₀ j')) (le_max_left _ _)
    obtain ⟨hk, hk'⟩ := hstab j' (max (s₀ j) (s₀ j')) (le_max_right _ _)
    have : (F (max (s₀ j) (s₀ j'))).getD j 0 = (F (max (s₀ j) (s₀ j'))).getD j' 0 := by
      rw [hj', hk', h]
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at this
    exact ((hfr.nodup _).getElem_inj_iff).1 this
  have hlim_surj : Function.Surjective lim := by
    intro c
    obtain ⟨j, t, ht⟩ := hsurj c
    refine ⟨j, ?_⟩
    rw [← (hstab j (max t (s₀ j)) (le_max_right _ _)).2]
    exact (ht _ (le_max_left _ _)).2
  let e' : ℕ ≃ P := (Equiv.ofBijective lim ⟨hlim_inj, hlim_surj⟩).trans eP
  have he' : ∀ j, e' j = eP (lim j) := fun j => rfl
  -- the least stage at which two numbers exist
  have hlen : Computable (fun n => (F n).length) := Computable.list_length.comp hF
  have hlt : Computable₂ (fun a b : ℕ => decide (a < b)) := Primrec.nat_lt.decide.to_comp
  have hp2 : Computable₂ (fun (a : ℕ × ℕ) (n : ℕ) =>
      decide (a.1 < (F n).length) && decide (a.2 < (F n).length)) := by
    have h1 : Computable (fun q : (ℕ × ℕ) × ℕ => decide (q.1.1 < (F q.2).length)) :=
      hlt.comp (Computable.fst.comp Computable.fst) (hlen.comp Computable.snd)
    have h2 : Computable (fun q : (ℕ × ℕ) × ℕ => decide (q.1.2 < (F q.2).length)) :=
      hlt.comp (Computable.snd.comp Computable.fst) (hlen.comp Computable.snd)
    exact (Primrec.and.to_comp : Computable₂ and).comp h1 h2
  obtain ⟨st, hst, hst'⟩ := CompGroupsAux.exists_computable_least hp2 (fun a => by
    refine ⟨max (s₀ a.1) (s₀ a.2), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(hstab _ _ (le_max_left _ _)).1, (hstab _ _ (le_max_right _ _)).1⟩)
  have hst2 : ∀ a : ℕ × ℕ, a.1 < (F (st a)).length ∧ a.2 < (F (st a)).length := fun a => by
    have := (hst' a).1
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  have hgetD : Computable₂ (fun (l : List ℕ) (i : ℕ) => l.getD i 0) := (Primrec.list_getD 0).to_comp
  have hcF : Computable (fun a : ℕ × ℕ => F (st a)) := hF.comp hst
  -- the addition table
  have hA : Computable (fun a : ℕ × ℕ => (F (st a)).idxOf (addTable eP ((F (st a)).getD a.1 0)
      ((F (st a)).getD a.2 0))) := by
    have hc1 : Computable (fun a : ℕ × ℕ => (F (st a)).getD a.1 0) := hgetD.comp hcF Computable.fst
    have hc2 : Computable (fun a : ℕ × ℕ => (F (st a)).getD a.2 0) := hgetD.comp hcF Computable.snd
    exact ((Primrec.list_idxOf.to_comp : Computable₂ (@List.idxOf ℕ _)).comp (heP.comp hc1 hc2) hcF)
  have hAeq : ∀ j j', (F (st (j, j'))).idxOf (addTable eP ((F (st (j, j'))).getD j 0)
      ((F (st (j, j'))).getD j' 0)) = addTable e' j j' := by
    intro j j'
    obtain ⟨hj, hj'⟩ := hst2 (j, j')
    simp only at hj hj'
    set s := st (j, j') with hs
    set d := addTable eP ((F s).getD j 0) ((F s).getD j' 0) with hd
    have hdmem : d ∈ F s :=
      hfr.add_mem s _ (DiagFrameAux.getD_mem hj) _ (DiagFrameAux.getD_mem hj')
    have hk : (F s).idxOf d < (F s).length := List.idxOf_lt_length_iff.2 hdmem
    have hkd : (F s).getD ((F s).idxOf d) 0 = d := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_idxOf hk
    set k := (F s).idxOf d with hkdef
    show k = e'.symm (e' j + e' j')
    rw [eq_comm, Equiv.symm_apply_eq]
    rw [he', he', he']
    set t := max (max s (s₀ j)) (max (s₀ j') (s₀ k)) with ht
    have hst1 : s ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
    have hj1 : s₀ j ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
    have hj2 : s₀ j' ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
    have hk1 : s₀ k ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
    have h0 : eP ((F s).getD k 0) = eP ((F s).getD j 0) + eP ((F s).getD j' 0) := by
      rw [hkd, hd]; simp [addTable]
    have h1 := DiagFrameAux.hom_stable hfr hst1 hk hj hj' h0
    rw [(hstab k t hk1).2, (hstab j t hj1).2, (hstab j' t hj2).2] at h1
    exact h1.symm
  have hcopy : IsComputableCopy e' := hA.of_eq fun a => hAeq a.1 a.2
  -- representatives
  have hrep : Computable (fun j : ℕ => (F (st (j, j))).getD j 0) :=
    hgetD.comp (hcF.comp (Computable.id.pair Computable.id)) Computable.id
  refine ⟨e',
      ⟨hcopy, fun j => num ((F (st (j, j))).getD j 0), fun j => den ((F (st (j, j))).getD j 0),
    hnum.comp hrep, hden.comp hrep, fun j => ?_⟩, fun j => ⟨s₀ j, fun s hs => ?_⟩⟩
  · obtain ⟨hj, _⟩ := hst2 (j, j)
    simp only at hj
    obtain ⟨hN, hlt', hχ⟩ := hspec ((F (st (j, j))).getD j 0)
    refine ⟨hN, hlt', ?_⟩
    rw [← hχ, he']
    have h1 := DiagFrameAux.chi_stable hfr (le_max_left (st (j, j)) (s₀ j)) hj
    rw [(hstab j _ (le_max_right _ _)).2] at h1
    exact h1
  · obtain ⟨h1, h2⟩ := hstab j s hs
    exact ⟨h1, by rw [h2, he']⟩

/-- `lem:pullback` (c), uniformly: a computable coding `en` of `ℕ × ℕ^r`, fixed in advance, such
that every computable copy `eP` of a pair `(P, χ)` gives a computable copy `eB` of the pullback `B`
in which the element with code `n` has first coordinate `eP (en n).1`, and second coordinate `0` iff
`χ (eP (en n).1) = 0` and `(en n).2 = 0`. -/
theorem exists_uniformPullback (r : ℕ) :
    ∃ en : ℕ ≃ ℕ × (Fin r → ℕ), Computable en ∧ Computable en.symm ∧
      ∀ {P : Type u} [AddCommGroup P] {χ : P →+ (Fin r → QZ)} {eP : ℕ ≃ P}, IsComputablePair χ eP →
        ∃ eB : ℕ ≃ pullback χ, AbelianCC.IsComputableCopy eB ∧ ∀ n,
          (eB n : P × (Fin r → ℚ)).1 = eP (en n).1 ∧
            ((eB n : P × (Fin r → ℚ)).2 = 0 ↔ χ (eP (en n).1) = 0 ∧ (en n).2 = 0) := by
  classical
  obtain ⟨en, hen, hens⟩ := DiagCompAux.exists_computable_equiv_nat (ℕ × (Fin r → ℕ))
  refine ⟨en, hen, hens, fun {P} _ {χ} {eP} hP => ?_⟩
  obtain ⟨heP, num, den, hnum, hden, hspec⟩ := hP
  let Φ : (ℕ × (Fin r → ℕ)) ≃ pullback χ :=
    Equiv.ofBijective (DiagCompAux.pbMap hspec) (DiagCompAux.pbMap_bijective hspec)
  have hΦ : ∀ w, Φ w = DiagCompAux.pbMap hspec w := fun w => rfl
  refine ⟨en.trans Φ, ?_, fun n => ⟨rfl, ?_⟩⟩
  · -- addition
    have hadd : ∀ w w', Φ.symm (Φ w + Φ w') = DiagCompAux.addW eP num den w w' := by
      intro w w'
      rw [Equiv.symm_apply_eq, hΦ, hΦ, hΦ, DiagCompAux.pbMap_add]
    have hcarry : ∀ i : Fin r,
        Computable (fun x : ℕ × ℕ => DiagCompAux.carry num den (en x.1).1 (en x.2).1 i) := by
      intro i
      have hc1 : Computable fun x : ℕ × ℕ => (en x.1).1 :=
          Computable.fst.comp (hen.comp Computable.fst)
      have hc2 : Computable fun x : ℕ × ℕ => (en x.2).1 :=
          Computable.fst.comp (hen.comp Computable.snd)
      have hd1 := hden.comp hc1
      have hd2 := hden.comp hc2
      have hn1 : Computable fun x : ℕ × ℕ => num (en x.1).1 i :=
        CompGroupsAux.computable_fin_apply (hnum.comp hc1) i
      have hn2 : Computable fun x : ℕ × ℕ => num (en x.2).1 i :=
        CompGroupsAux.computable_fin_apply (hnum.comp hc2) i
      have := Computable.cond (DiagCompAux.c_le (DiagCompAux.c_mul hd1 hd2)
        (DiagCompAux.c_add (DiagCompAux.c_mul hd2 hn1) (DiagCompAux.c_mul hd1 hn2)))
        (Computable.const 1) (Computable.const 0)
      refine this.of_eq fun x => ?_
      simp only [DiagCompAux.carry]
      split_ifs <;> simp_all
    have hA : Computable (fun x : ℕ × ℕ => addTable eP (en x.1).1 (en x.2).1) :=
      heP.comp (Computable.fst.comp (hen.comp Computable.fst))
          (Computable.fst.comp (hen.comp Computable.snd))
    have hB : Computable (fun x : ℕ × ℕ => fun i : Fin r => DiagCompAux.zigE.symm
        (DiagCompAux.zig ((en x.1).2 i) + DiagCompAux.zig ((en x.2).2 i) +
          DiagCompAux.carry num den (en x.1).1 (en x.2).1 i)) := by
      refine CompGroupsAux.computable_fin_curry fun i => ?_
      have h1 : Computable fun x : ℕ × ℕ => (en x.1).2 i :=
        CompGroupsAux.computable_fin_apply (Computable.snd.comp (hen.comp Computable.fst)) i
      have h2 : Computable fun x : ℕ × ℕ => (en x.2).2 i :=
        CompGroupsAux.computable_fin_apply (Computable.snd.comp (hen.comp Computable.snd)) i
      have h3 : Computable fun x : ℕ × ℕ => DiagCompAux.carry num den (en x.1).1 (en x.2).1 i :=
          hcarry i
      have h4 := DiagCompAux.computable_zigsum.comp (h1.pair (h2.pair h3))
      exact h4
    have hW : Computable (fun x : ℕ × ℕ => DiagCompAux.addW eP num den (en x.1) (en x.2)) :=
      (hA.pair hB).of_eq fun x => rfl
    have := hens.comp hW
    refine this.of_eq fun x => ?_
    show en.symm (DiagCompAux.addW eP num den (en x.1) (en x.2)) =
        (en.trans Φ).symm ((en.trans Φ) x.1 + (en.trans Φ) x.2)
    rw [Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.trans_apply, hadd]
  · have hnum0 : num (en n).1 = 0 ↔ χ (eP (en n).1) = 0 := by
      obtain ⟨hN, hlt, hχ⟩ := hspec (en n).1
      rw [hχ, DiagCompAux.modZ_rep_eq_zero_iff hN hlt]
    show ((DiagCompAux.pbMap hspec (en n) : pullback χ) : P × (Fin r → ℚ)).2 = 0 ↔ _
    rw [DiagCompAux.pbMap_snd_eq_zero_iff hspec (en n), hnum0]

end AbelianCC
