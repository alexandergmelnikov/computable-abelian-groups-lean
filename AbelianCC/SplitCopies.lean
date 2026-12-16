import AbelianCC.DiagComp

/-!
# Computable copies of subgroups, products and direct summands

The computable copies that Theorem `thm:split` and Corollary `cor:Wcons` need (§7–§8 of the paper).
From
the proof of `thm:split`:

*Fix `p` and a rational basis. Then `T_p` is a decidable subgroup of `G` (compute `q(g)` and the
order of `g`), so `G/T_p` has a computable copy `Q`, and `Q` has no `p`-torsion. Let `A_1, A_2` be
computable copies of `T_p`. As `T_p` is a summand, `A_1 ⊕ Q` and `A_2 ⊕ Q` are computable copies of
`G`. Computable isomorphisms from `G` onto them restrict to computable isomorphisms from `T_p(G)`
onto `A_1` and onto `A_2`.*

Copies are codings `e : ℕ ≃ G` and "computable" is `IsComputableCopy` (computable addition on codes,
`CompStructure.lean`; `isComputableCopy_groupStr_iff` in `GroupStr.lean` is the bridge to
`Foundations`). This file:
* `computablePred_mem_torsion`, `computablePred_mem_primary`: in a computable copy of a group with a
  finite rational basis `b̄`, the torsion subgroup and every primary component are decidable (`x` is
  torsion iff its rational coordinates vanish; a torsion `x` with `m • x = 0`, `m ≥ 1`, is in `T_p`
  iff `p^m • x = 0`);
* `exists_computable_subgroup`: an infinite subgroup decidable in a computable copy has a computable
  copy in which the inclusion is computable, with a computable inverse on the codes of its elements;
* `isComputableCopy_prod`: computable copies of `A` and `B` give a computable copy of `A × B`
  (through the pairing `ℕ ≃ ℕ × ℕ`);
* `exists_computable_summand`: if `H` is decidable in a computable copy of `G` and has a complement
  `C`, then every computable copy `a` of `H` gives a computable copy `E` of `G` (`a ⊕ Q` with `Q` a
  computable copy of `G/H ≅ C`) in which the inclusion `H → G` is computable from `a` to `E`, with a
  computable inverse on the codes of elements of `H`.
  The complement may be finite, and then has no copy `ℕ ≃ C`: then `E` interleaves `a` with the
  finitely many elements of `C`.

## Proof hints

`computablePred_mem_torsion`: `exists_computable_coord` (`DiagComp.lean`) and `coord_eq_zero_iff`
(`Algebra/Coordinates.lean`). `computablePred_mem_primary`: for torsion `x` search the least `m ≥ 1`
with `m • x = 0` (`exists_computable_least`, `computable_nsmul`), then test `p^m • x = 0` (if
`p^k • x = 0`, the order `p^j` of `x` divides `m`, so `j ≤ m`). `exists_computable_subgroup`:
`exists_enum` (`CompGroups.lean`) enumerates the codes of elements of `H` increasingly with a
computable index function; the addition of the new copy is the addition of `e` conjugated by the
enumeration. `isComputableCopy_prod`: the addition table is `⟨addTable a m₁ n₁, addTable c m₂ n₂⟩`
on unpaired codes. `exists_computable_summand`: `G ⧸ H ≃+ C` (the complement), `(h, c) ↦ h + c` is
an isomorphism `H × C ≃+ G` (e.g. through the `ℤ`-module structure and
`Submodule.prodEquivOfIsCompl`); if `G ⧸ H` is infinite use `exists_computable_quotient`
(`CompGroups.lean`), `isComputableCopy_trans` and `isComputableCopy_prod`; if it is finite, with `k`
elements, use `n ↦ (n / k, n % k)` and a fixed enumeration of `C`. Elements of `H` are the codes
whose `C`-component is `0`.

Auxiliary lemmas are in the namespace `SplitCopiesAux`.
-/

namespace AbelianCC

section Decidable

variable {G : Type} [AddCommGroup G]

/-- In a computable copy of a group with a finite rational basis, the torsion subgroup is
decidable. -/
theorem computablePred_mem_torsion {e : ℕ ≃ G} (he : IsComputableCopy e) {r : ℕ} {b : Fin r → G}
    (hb : IsRationalBasis b) : ComputablePred (fun n => e n ∈ torsion G) := by
  classical
  obtain ⟨pos, neg, den, hpos, hneg, hden, hspec⟩ := exists_computable_coord he hb
  refine Computable.computablePred ((CompGroupsAux.computable_decide_eq hpos hneg).of_eq fun n =>
      ?_)
  rw [decide_eq_decide, ← coord_eq_zero_iff hb, (hspec n).2]
  have hd : (den n : ℚ) ≠ 0 := by have := (hspec n).1; positivity
  constructor
  · intro h; funext i
    have := congrFun h i
    simp [this]
  · intro h; funext i
    have := congrFun h i
    simp only [Pi.zero_apply, div_eq_zero_iff, hd, or_false, sub_eq_zero] at this
    exact_mod_cast this

/-- In a computable copy of a group with a finite rational basis, every primary component `T_p` is
decidable. -/
theorem computablePred_mem_primary {e : ℕ ≃ G} (he : IsComputableCopy e) {r : ℕ} {b : Fin r → G}
    (hb : IsRationalBasis b) {p : ℕ} (hp : p.Prime) :
    ComputablePred (fun n => e n ∈ primary G p) := by
  classical
  have hT := computablePred_mem_torsion he hb
  have hTd : Computable fun n => decide (e n ∈ torsion G) := hT.decide
  -- search for the least m+1 killing e n (or stop at once if not torsion)
  have hP : Computable₂ (fun (n m : ℕ) => decide (e.symm ((m + 1) • e n) = e.symm 0) || !decide
      (e n ∈ torsion G)) := by
    refine (Primrec.or.to_comp : Computable₂ or).comp ?_ ?_
    · exact CompGroupsAux.computable_decide_eq
        ((computable_nsmul he).comp (Primrec.succ.to_comp.comp Computable.snd) Computable.fst)
            (Computable.const _)
    · exact (Primrec.not.to_comp).comp (hTd.comp Computable.fst)
  obtain ⟨s, hs, hs'⟩ := CompGroupsAux.exists_computable_least hP (fun n => by
    by_cases h : e n ∈ torsion G
    · obtain ⟨k, hk, hk0⟩ := mem_torsion.1 h
      refine ⟨k - 1, ?_⟩
      have : k - 1 + 1 = k := by omega
      simp [this, hk0]
    · exact ⟨0, by simp [h]⟩)
  refine Computable.computablePred ?_
  have hf : Computable fun n => decide (e n ∈ torsion G) && decide
      (e.symm ((p ^ (s n + 1)) • e n) = e.symm 0) := by
    refine (Primrec.and.to_comp : Computable₂ and).comp hTd ?_
    refine CompGroupsAux.computable_decide_eq ?_ (Computable.const _)
    refine (computable_nsmul he).comp ?_ Computable.id
    exact ((Primrec₂.unpaired'.1 Nat.Primrec.pow : Primrec₂ fun a b : ℕ => a ^ b).to_comp).comp
        (Computable.const p) (Primrec.succ.to_comp.comp hs)
  refine hf.of_eq fun n => ?_
  rw [← Bool.decide_and, decide_eq_decide]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨hn, hk⟩
    exact mem_primary.2 ⟨s n + 1, hk⟩
  · intro hn
    have hn' : e n ∈ torsion G := primary_le_torsion hp.pos hn
    refine ⟨hn', ?_⟩
    obtain ⟨k, hk⟩ := mem_primary.1 hn
    have h1 : (s n + 1) • e n = 0 := by
      have := (hs' n).1
      simpa [hn'] using this
    have h2 : ∀ m, 0 < m → m • e n = 0 → s n + 1 ≤ m := by
      intro m hm hm0
      by_contra hlt
      push Not at hlt
      have := (hs' n).2 (m - 1) (by omega)
      have h3 : m - 1 + 1 = m := by omega
      simp [h3, hm0] at this
    have hord : addOrderOf (e n) = s n + 1 := by
      apply le_antisymm (addOrderOf_le_of_nsmul_eq_zero (by omega) h1)
      exact h2 _ (addOrderOf_pos_iff.2 (mem_torsion.1 hn' |> fun ⟨k, hk, hk0⟩ =>
          isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨k, hk, hk0⟩)) (addOrderOf_nsmul_eq_zero _)
    have hdvd : s n + 1 ∣ p ^ k := hord ▸ (addOrderOf_dvd_iff_nsmul_eq_zero.2 hk)
    obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow hp).1 hdvd
    have hjm : j ≤ s n + 1 := by
      have := Nat.lt_pow_self hp.one_lt (n := j)
      omega
    have : s n + 1 ∣ p ^ (s n + 1) := by
      have h5 : p ^ j ∣ p ^ (s n + 1) := pow_dvd_pow p hjm
      rwa [← hj'] at h5
    have := (addOrderOf_dvd_iff_nsmul_eq_zero (x := e n) (n := p ^ (s n + 1))).1 (hord ▸ this)
    simpa using congrArg e.symm this

end Decidable

section Copies

variable {G : Type} [AddCommGroup G]

/-- **Subgroups.** An infinite subgroup `H` that is decidable in the computable copy `e` has a
computable copy `eH`; the inclusion `H → G` is computable from `eH` to `e`, and on the codes `n`
with `e n ∈ H` its inverse is computable. -/
theorem exists_computable_subgroup {e : ℕ ≃ G} (he : IsComputableCopy e) {H : AddSubgroup G}
    (hH : ComputablePred (fun n => e n ∈ H)) (hinf : Infinite H) :
    ∃ eH : ℕ ≃ H, IsComputableCopy eH ∧ Computable (fun n => e.symm (eH n : G)) ∧
      ∃ idx : ℕ → ℕ, Computable idx ∧ ∀ n (hn : e n ∈ H), eH (idx n) = ⟨e n, hn⟩ := by
  classical
  have hHd : Computable fun n => decide (e n ∈ H) := hH.decide
  have hinf' : ∀ a, ∃ n, a ≤ n ∧ decide (e n ∈ H) = true := by
    intro a
    by_contra hcon
    push Not at hcon
    have this : Finite {n : ℕ // e n ∈ H} := by
      refine Finite.of_injective (fun x : {n : ℕ // e n ∈ H} => (⟨x.1, lt_of_not_ge fun hx => by
        have := hcon x.1 hx
        simp [x.2] at this⟩ : Fin a)) ?_
      intro x y hxy
      exact Subtype.ext (by simpa using hxy)
    have hfin : Finite H := Finite.of_equiv {n : ℕ // e n ∈ H}
        (Equiv.subtypeEquiv e fun _ => Iff.rfl)
    exact not_finite H
  obtain ⟨r, idx, hr, hidx, hmono, hRr, hidx'⟩ := CompGroupsAux.exists_enum hHd hinf'
  have hmem : ∀ k, e (r k) ∈ H := fun k => by simpa using hRr k
  have hinj : Function.Injective (fun k => (⟨e (r k), hmem k⟩ : H)) := fun k l h => by
    have := congrArg Subtype.val h
    exact hmono.injective (e.injective this)
  have hsurj : Function.Surjective (fun k => (⟨e (r k), hmem k⟩ : H)) := fun h => by
    have hn : decide (e (e.symm h) ∈ H) = true := by simp
    refine ⟨idx (e.symm h), Subtype.ext ?_⟩
    simp [hidx' _ hn]
  let eH : ℕ ≃ H := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have heH : ∀ k, eH k = ⟨e (r k), hmem k⟩ := fun k => rfl
  have hidx2 : ∀ n (hn : e n ∈ H), eH (idx n) = ⟨e n, hn⟩ := fun n hn => by
    rw [heH]
    have hn' : decide (e n ∈ H) = true := by simpa using hn
    exact Subtype.ext (by simp [hidx' _ hn'])
  refine ⟨eH, ?_, ?_, idx, hidx, hidx2⟩
  · have := hidx.comp (he.comp (hr.comp Computable.fst) (hr.comp Computable.snd))
    refine this.of_eq fun ⟨k, l⟩ => ?_
    have hmem' : e (addTable e (r k) (r l)) ∈ H := by
      rw [addTable_spec]; exact H.add_mem (hmem k) (hmem l)
    rw [← eH.apply_eq_iff_eq, hidx2 _ hmem', addTable_spec eH k l]
    apply Subtype.ext
    simp [heH, addTable_spec]
  · refine hr.of_eq fun k => ?_
    simp [heH]

/-- **Products.** Computable copies `a` of `A` and `c` of `B` give the computable copy
`n ↦ (a n₁, c n₂)` of `A × B`, where `n = ⟨n₁, n₂⟩` (`Nat.pairEquiv`). -/
theorem isComputableCopy_prod {A B : Type} [AddCommGroup A] [AddCommGroup B] {a : ℕ ≃ A} {c : ℕ ≃ B}
    (ha : IsComputableCopy a) (hc : IsComputableCopy c) :
    IsComputableCopy (Nat.pairEquiv.symm.trans (a.prodCongr c)) := by
  have h : Computable₂ (fun m n : ℕ => Nat.pair (addTable a m.unpair.1 n.unpair.1)
      (addTable c m.unpair.2 n.unpair.2)) := by
    refine Primrec₂.natPair.to_comp.comp ?_ ?_
    · exact ha.comp (Primrec.fst.comp Primrec.unpair |>.to_comp |>.comp Computable.fst)
        (Primrec.fst.comp Primrec.unpair |>.to_comp |>.comp Computable.snd)
    · exact hc.comp (Primrec.snd.comp Primrec.unpair |>.to_comp |>.comp Computable.fst)
        (Primrec.snd.comp Primrec.unpair |>.to_comp |>.comp Computable.snd)
  refine h.of_eq fun ⟨m, n⟩ => ?_
  simp only [addTable, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.symm_trans_apply,
      Equiv.prodCongr_symm]
  rfl

namespace SplitCopiesAux
variable {G : Type} [AddCommGroup G]

theorem sumMap_bijective {H C : AddSubgroup G} (hHC : IsCompl H C) :
    Function.Bijective (AddMonoidHom.coprod H.subtype C.subtype) := by
  constructor
  · rintro ⟨h, c⟩ ⟨h', c'⟩ heq
    simp only [AddMonoidHom.coprod_apply, AddSubgroup.coe_subtype] at heq
    have h1 : (h : G) - h' ∈ H := H.sub_mem h.2 h'.2
    have h2 : (h : G) - h' ∈ C := by
      have : (h : G) - h' = c' - c := by
        rw [sub_eq_sub_iff_add_eq_add]; rw [add_comm (c' : G)]; exact heq
      rw [this]; exact C.sub_mem c'.2 c.2
    have h3 : (h : G) - h' ∈ H ⊓ C := ⟨h1, h2⟩
    rw [hHC.inf_eq_bot, AddSubgroup.mem_bot, sub_eq_zero] at h3
    have h4 : h = h' := Subtype.ext h3
    subst h4
    have : (c : G) = c' := by simpa using heq
    exact Prod.ext rfl (Subtype.ext this)
  · intro g
    have : g ∈ H ⊔ C := by rw [hHC.sup_eq_top]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 this
    exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩

/-- `(h, c) ↦ h + c`. -/
noncomputable def sumEquiv {H C : AddSubgroup G} (hHC : IsCompl H C) : H × C ≃+ G :=
  AddEquiv.ofBijective _ (sumMap_bijective hHC)

theorem sumEquiv_apply {H C : AddSubgroup G} (hHC : IsCompl H C) (h : H) (c : C) :
    sumEquiv hHC (h, c) = (h : G) + c := rfl

theorem sumEquiv_symm_inl {H C : AddSubgroup G} (hHC : IsCompl H C) (h : H) :
    (sumEquiv hHC).symm (h : G) = (h, 0) := by
  rw [AddEquiv.symm_apply_eq]; simp [sumEquiv_apply]

theorem exists_summand_of_copy {H C : AddSubgroup G} (hHC : IsCompl H C) {a : ℕ ≃ H}
    (d : ℕ ≃ H × C) (hd : IsComputableCopy d) (h2 : Computable (fun n => d.symm (a n, 0)))
    (h3 : Computable (fun n => a.symm (d n).1)) :
    ∃ E : ℕ ≃ G, IsComputableCopy E ∧ Computable (fun n => E.symm (a n : G)) ∧
      ∃ π : ℕ → ℕ, Computable π ∧ ∀ n, E n ∈ H → (a (π n) : G) = E n := by
  refine ⟨d.trans (sumEquiv hHC).toEquiv, isComputableCopy_trans hd _, ?_, _, h3, ?_⟩
  · refine h2.of_eq fun n => ?_
    simp [sumEquiv_symm_inl]
  · intro n hn
    have hn' : (((d n).1 : H) : G) + ((d n).2 : C) ∈ H := hn
    have hc : (((d n).2 : C) : G) ∈ H := by
      have := H.sub_mem hn' (d n).1.2
      simpa using this
    have hc0 : (((d n).2 : C) : G) = 0 := by
      have : (((d n).2 : C) : G) ∈ H ⊓ C := ⟨hc, (d n).2.2⟩
      rw [hHC.inf_eq_bot, AddSubgroup.mem_bot] at this
      exact this
    have : (sumEquiv hHC) (d n) = ((d n).1 : G) + ((d n).2 : C) := rfl
    simp [this, hc0]

/-- `C ≃+ G ⧸ H` for a complement `C` of `H`. -/
noncomputable def complQuot {H C : AddSubgroup G} (hHC : IsCompl H C) : C ≃+ G ⧸ H :=
  AddEquiv.ofBijective ((QuotientAddGroup.mk' H).comp C.subtype) (by
    constructor
    · intro c c' heq
      have h1 : ((c : G) - c') ∈ H := by
        have := (QuotientAddGroup.eq_iff_sub_mem).1 heq
        simpa using this
      have h2 : ((c : G) - c') ∈ C := C.sub_mem c.2 c'.2
      have h3 : ((c : G) - c') ∈ H ⊓ C := ⟨h1, h2⟩
      rw [hHC.inf_eq_bot, AddSubgroup.mem_bot, sub_eq_zero] at h3
      exact Subtype.ext h3
    · intro q
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
      have : g ∈ H ⊔ C := by rw [hHC.sup_eq_top]; trivial
      obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 this
      refine ⟨⟨z, hz⟩, ?_⟩
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype,
          QuotientAddGroup.mk'_apply]
      rw [QuotientAddGroup.eq_iff_sub_mem]
      simpa using hy)

theorem exists_summand_infinite {e : ℕ ≃ G} (he : IsComputableCopy e) {H C : AddSubgroup G}
    (hH : ComputablePred (fun n => e n ∈ H)) (hHC : IsCompl H C) {a : ℕ ≃ H}
    (ha : IsComputableCopy a) (hinf : Infinite (G ⧸ H)) :
    ∃ E : ℕ ≃ G, IsComputableCopy E ∧ Computable (fun n => E.symm (a n : G)) ∧
      ∃ π : ℕ → ℕ, Computable π ∧ ∀ n, E n ∈ H → (a (π n) : G) = E n := by
  obtain ⟨eQ, heQ, -⟩ := exists_computable_quotient he hH hinf
  let c : ℕ ≃ C := eQ.trans (complQuot hHC).symm.toEquiv
  have hc : IsComputableCopy c := isComputableCopy_trans heQ _
  refine exists_summand_of_copy hHC (Nat.pairEquiv.symm.trans (a.prodCongr c))
    (isComputableCopy_prod ha hc) ?_ ?_
  · refine (Primrec₂.natPair.to_comp.comp Computable.id (Computable.const (c.symm 0))).of_eq
      fun n => ?_
    simp
  · refine (Primrec.fst.comp Primrec.unpair).to_comp.of_eq fun n => ?_
    simp

theorem exists_summand_finite {H C : AddSubgroup G} (hHC : IsCompl H C) {a : ℕ ≃ H}
    (ha : IsComputableCopy a) (hfin : Finite C) :
    ∃ E : ℕ ≃ G, IsComputableCopy E ∧ Computable (fun n => E.symm (a n : G)) ∧
      ∃ π : ℕ → ℕ, Computable π ∧ ∀ n, E n ∈ H → (a (π n) : G) = E n := by
  classical
  have hk : 0 < Nat.card C := Nat.card_pos
  have : NeZero (Nat.card C) := ⟨hk.ne'⟩
  generalize hkd : Nat.card C = k at *
  have : NeZero k := ⟨hk.ne'⟩
  let f : Fin k ≃ C := hkd ▸ (Finite.equivFin C).symm
  let d : ℕ ≃ H × C := (Nat.divModEquiv k).trans (a.prodCongr f)
  have hofNat : Primrec (fun n : ℕ => (Fin.ofNat k n : Fin k)) := by
    refine Primrec.fin_val_iff.1 ?_
    simp only [Fin.val_ofNat]
    exact Primrec.nat_mod.comp Primrec.id (Primrec.const k)
  have hdiv : Primrec (fun n : ℕ => n / k) := Primrec.nat_div.comp Primrec.id (Primrec.const k)
  refine exists_summand_of_copy hHC d ?_ ?_ ?_
  · let tab : Fin k × Fin k → ℕ := fun q => (f.symm (f q.1 + f q.2)).val
    have htab : Primrec tab := Primrec.dom_finite tab
    have h1 : Computable₂ (fun m n : ℕ => addTable a (m / k) (n / k) * k +
        tab (Fin.ofNat k m, Fin.ofNat k n)) := by
      have hA : Computable₂ (fun m n : ℕ => addTable a (m / k) (n / k)) :=
        ha.comp (hdiv.to_comp.comp Computable.fst) (hdiv.to_comp.comp Computable.snd)
      have hB : Computable₂ (fun m n : ℕ => tab (Fin.ofNat k m, Fin.ofNat k n)) :=
        (htab.comp (Primrec.pair (hofNat.comp Primrec.fst) (hofNat.comp Primrec.snd))).to_comp
      exact (Primrec.nat_add.to_comp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ)).comp
        ((Primrec.nat_mul.to_comp : Computable₂ ((· * ·) : ℕ → ℕ → ℕ)).comp hA (Computable.const k))
            hB
    refine h1.of_eq fun ⟨m, n⟩ => ?_
    simp [addTable, d, tab]
  · refine (Primrec.nat_add.to_comp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ)).comp
      ((Primrec.nat_mul.to_comp : Computable₂ ((· * ·) : ℕ → ℕ → ℕ)).comp Computable.id
          (Computable.const k))
      (Computable.const (f.symm 0).val) |>.of_eq fun n => ?_
    simp [d]
  · exact hdiv.to_comp.of_eq fun n => by simp [d]
end SplitCopiesAux

/-- **Direct summands** (the copies `A_i ⊕ Q` of the proof of `thm:split`). Let `e` be a computable
copy of `G` and `H` a subgroup decidable in `e` with a complement `C`. Every computable copy `a` of
`H` gives a computable copy `E` of `G` in which `H` sits through `a`: the inclusion `H → G` is
computable from `a` to `E`, and on the codes `n` with `E n ∈ H` its inverse is computable. -/
theorem exists_computable_summand {e : ℕ ≃ G} (he : IsComputableCopy e) {H C : AddSubgroup G}
    (hH : ComputablePred (fun n => e n ∈ H)) (hHC : IsCompl H C) {a : ℕ ≃ H}
    (ha : IsComputableCopy a) : ∃ E : ℕ ≃ G, IsComputableCopy E ∧
    Computable (fun n => E.symm (a n : G)) ∧
      ∃ π : ℕ → ℕ, Computable π ∧ ∀ n, E n ∈ H → (a (π n) : G) = E n := by
  classical
  rcases finite_or_infinite (G ⧸ H) with hfin | hinf
  · have : Finite C := Finite.of_equiv _ (SplitCopiesAux.complQuot hHC).symm.toEquiv
    exact SplitCopiesAux.exists_summand_finite hHC ha this
  · exact SplitCopiesAux.exists_summand_infinite he hH hHC ha hinf

end Copies

end AbelianCC
