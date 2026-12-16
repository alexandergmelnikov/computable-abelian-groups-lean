import AbelianCC.DiagComp

/-!
# The certificate `λ` on `K[p]`, its computability in the pair, and the swap

The companion of `DiagFrame.lean`. Source: the paper, §4.2–§4.3: Lemma `lem:cert`, the first
paragraph of §4.3 (*the torsion lift is a computable isomorphism `K → T_p(C)`, `z ↦ z̃`, and we
write `λ(z)` for `λ(z̃)` when `z ∈ K[p]`*), Lemma `lem:swap` and its use in case (2)(b) of the
strategy for `R_k`.

Setting: `C = G` with a rational basis `b̄` (so `(P, χ)` is the pair of `(G, b̄)`, `P = G/⟨b̄⟩`,
`χ = pairChar hb`), and `f : G → G` the cycle map (onto, finite kernel `L ⊆ U = p^α T_p(G)`,
`a ∈ L ∖ pU`, from `DiagSetup.exists_cycleMap`).

* `Kp hb p = ker χ ∩ P[p]` and `torsionLiftP hb p : K[p] → G[p]`, the torsion lift `z ↦ z̃` of
  `lem:pullback` (a) restricted to `K[p]`.
* `exists_computable_certZeroP`: in a copy `eP` of `P` in which the quotient map from the copy `e`
  of `G` is computable, "`λ(z̃) = 0`" is decidable on (codes of) `K[p]`
  (`exists_computable_torsionLift` + `exists_computable_certZero`).
* `exists_swap_certP` (`lem:swap` with `lem:cert` (b), cases (2)(a) and (2)(b) at once): for finite
  subgroups `S ≤ D ≤ P` and `z ∈ (K[p] ∩ D) ∖ S` there is an action `g : D → P` (an injective
  homomorphism with `χ ∘ g = χ`) which is the identity on `S` and makes the certificate of `g(z)`
  nonzero. (If `λ(z̃) ≠ 0`, `g` is the inclusion; otherwise `g = id + δ` with `g(z) = z + t`,
  `λ(t̃) ≠ 0`, `t ∉ D`.) The construction (`DiagConstruction.lean`) searches for such a `g`
  directly.
* `not_mem_pAlphaTorsion_of_certMap_ne_zero`: `λ(t) ≠ 0` certifies `t ∉ p^α T_p(G)` (`lem:cert` (a),
  with the hypothesis `f⁻¹(U) = U` discharged by `comap_pAlphaTorsion`).
-/

namespace AbelianCC

universe u

section KpDefs

variable {G : Type u} [AddCommGroup G] {r : ℕ} {b : Fin r → G}

/-- `K[p] = ker χ ∩ P[p]` for the pair `(P, χ)` of `(G, b̄)`. -/
noncomputable abbrev Kp (hb : IsRationalBasis b) (p : ℕ) : AddSubgroup (G ⧸ basisSpan b) :=
  (pairChar hb).ker ⊓ torsionBy (G ⧸ basisSpan b) p

namespace DiagCertAux

theorem torsionLift_mem_torsionBy (hb : IsRationalBasis b) (p : ℕ) (z : Kp hb p) :
    ((torsionLift hb ⟨z, (AddSubgroup.mem_inf.1 z.2).1⟩ : torsion G) : G) ∈ torsionBy G p := by
  rw [mem_torsionBy]
  have h0 : p • (⟨z, (AddSubgroup.mem_inf.1 z.2).1⟩ : (pairChar hb).ker) = 0 :=
    Subtype.ext (mem_torsionBy.1 (AddSubgroup.mem_inf.1 z.2).2)
  have h1 := congrArg (fun w => ((torsionLift hb w : torsion G) : G)) h0
  simpa only [map_nsmul, AddSubgroup.coe_nsmul, map_zero, ZeroMemClass.coe_zero] using h1

end DiagCertAux

/-- The torsion lift `z ↦ z̃` on `K[p]`, landing in `G[p]`. -/
noncomputable def torsionLiftP (hb : IsRationalBasis b) (p : ℕ) : Kp hb p →+ torsionBy G p :=
  AddMonoidHom.codRestrict
    ((torsion G).subtype.comp ((torsionLift hb).toAddMonoidHom.comp
      (AddSubgroup.inclusion (inf_le_left : Kp hb p ≤ (pairChar hb).ker))))
    (torsionBy G p) (fun z => DiagCertAux.torsionLift_mem_torsionBy hb p z)

theorem coe_torsionLiftP (hb : IsRationalBasis b) (p : ℕ) (z : Kp hb p) :
    ((torsionLiftP hb p z : torsionBy G p) : G) =
      ((torsionLift hb ⟨z, (AddSubgroup.mem_inf.1 z.2).1⟩ : torsion G) : G) :=
  rfl

/-- `z̃ + F = z`. -/
theorem torsionLiftP_mk (hb : IsRationalBasis b) (p : ℕ) (z : Kp hb p) :
    (((torsionLiftP hb p z : torsionBy G p) : G) : G ⧸ basisSpan b) = z :=
  torsionLift_mk hb _

end KpDefs

section Cert

variable {G : Type u} [AddCommGroup G] {r : ℕ} {b : Fin r → G} {p : ℕ} [Fact p.Prime]
    {α : Ordinal.{u}}
  {f : G →+ G}

/-- `lem:cert` (a) on `K[p]`, computably: in a copy `eP` of `P` in which the quotient map from the
computable copy `e` of `G` is computable, and with `f` computable in `e`, "`λ(z̃) = 0`" is decidable
from the code of `z ∈ K[p]`. -/
theorem exists_computable_certZeroP {e : ℕ ≃ G} (he : IsComputableCopy e) (hb : IsRationalBasis b)
    {eP : ℕ ≃ G ⧸ basisSpan b} (hmk : Computable (fun n => eP.symm (e n : G ⧸ basisSpan b)))
    (hf : Function.Surjective f) (hLU : f.ker ≤ pAlphaTorsion G p α) (hfin : (f.ker : Set G).Finite)
    (hfc : Computable (fun n => e.symm (f (e n)))) :
    ∃ cz : ℕ → Bool, Computable cz ∧
      ∀ z : Kp hb p, (cz (eP.symm z) = true ↔ certMap hf hLU (torsionLiftP hb p z) = 0) := by
  obtain ⟨tl, htl, htls⟩ := exists_computable_torsionLift he hb hmk
  obtain ⟨c, hc, hcs⟩ := exists_computable_certZero (p := p) (α := α) he hf hLU hfin hfc
  refine ⟨fun n => c (tl n), hc.comp htl, fun z => ?_⟩
  have h1 := htls ⟨z, (AddSubgroup.mem_inf.1 z.2).1⟩
  show c (tl (eP.symm z)) = true ↔ _
  rw [show eP.symm (z : G ⧸ basisSpan b) =
      eP.symm ((⟨z, (AddSubgroup.mem_inf.1 z.2).1⟩ : (pairChar hb).ker) : G ⧸ basisSpan b) from rfl,
      h1, ← hcs]
  rw [← coe_torsionLiftP hb p z]

/-- `lem:swap` with `lem:cert` (b) (cases (2)(a) and (2)(b) of the strategy): for finite subgroups
`S ≤ D ≤ P` and `z ∈ (K[p] ∩ D) ∖ S` there is an injective homomorphism `g : D → P` with
`χ ∘ g = χ`, the identity on `S`, such that `g(z) ∈ K[p]` and `λ(g(z)~) ≠ 0`. -/
theorem exists_swap_certP (hα : Ordinal.omega0 ≤ α) (hb : IsRationalBasis b)
    (hf : Function.Surjective f) (hfin : (f.ker : Set G).Finite) (hLU : f.ker ≤ pAlphaTorsion G p α)
    {a : G} (ha : a ∈ f.ker) (haU : a ∉ pMul p (pAlphaTorsion G p α))
    {S D : AddSubgroup (G ⧸ basisSpan b)} (hSD : S ≤ D) (hD : (D : Set (G ⧸ basisSpan b)).Finite)
    {z : G ⧸ basisSpan b} (hzD : z ∈ D) (hzK : z ∈ Kp hb p) (hzS : z ∉ S) :
    ∃ g : D →+ G ⧸ basisSpan b, Function.Injective g ∧
    (∀ x : D, pairChar hb (g x) = pairChar hb x) ∧
      (∀ x : D, (x : G ⧸ basisSpan b) ∈ S → g x = x) ∧
      ∃ hgz : g ⟨z, hzD⟩ ∈ Kp hb p, certMap hf hLU (torsionLiftP hb p ⟨g ⟨z, hzD⟩, hgz⟩) ≠ 0 := by
  classical
  have hp : p.Prime := Fact.out
  by_cases hc : certMap hf hLU (torsionLiftP hb p ⟨z, hzK⟩) = 0
  swap
  · exact ⟨D.subtype, Subtype.val_injective, fun _ => rfl, fun _ _ => rfl, hzK, hc⟩
  have hpz : p • z ∈ S := by
    rw [mem_torsionBy.1 (AddSubgroup.mem_inf.1 hzK).2]; exact zero_mem _
  obtain ⟨M, hM, ψ, hψS, hψz⟩ := exists_swapChar hSD hD hzD hzS hpz
  have hpre := comap_pAlphaTorsion f hf hfin hLU
  have hH := infinite_socle_iterKer f hf hfin hLU ha haU
  have hHU := iterKer_le f hf hfin hLU
  have hTfin : {t : G | t ∈ torsion G ∧ (t : G ⧸ basisSpan b) ∈ D}.Finite :=
    Set.Finite.of_injOn (f := QuotientAddGroup.mk' (basisSpan b)) (t := (D : Set (G ⧸ basisSpan b)))
      (fun t ht => ht.2) ((mk_injOn_torsion hb).mono fun t ht => ht.1) hD
  obtain ⟨t, htE, hct, htpow⟩ :=
    exists_certMap_ne_zero hα hf hLU hpre ha haU hH hHU (M - 1) hTfin.toFinset
  obtain ⟨w, hw⟩ := mem_pPow.1 htpow
  have htp : p • (t : G) = 0 := mem_torsionBy.1 t.2
  have hM1 : M - 1 + 1 = M := by omega
  have hpMw : p ^ M • w = 0 := by
    have : p ^ M • w = p • (t : G) := by
      rw [← hw, smul_smul, ← pow_succ', hM1]
    rw [this, htp]
  have hwtors : w ∈ torsion G := mem_torsion.2 ⟨p ^ M, pow_pos hp.pos _, hpMw⟩
  have htors : ∀ s : torsionBy G p, (s : G) ∈ torsion G := fun s =>
    mem_torsion.2 ⟨p, hp.pos, mem_torsionBy.1 s.2⟩
  have hmkn : ∀ (n : ℕ) (x : G), ((n • x : G) : G ⧸ basisSpan b) = n • (x : G ⧸ basisSpan b) :=
    fun n x => map_nsmul (QuotientAddGroup.mk' (basisSpan b)) n x
  have hu : pairChar hb (w : G ⧸ basisSpan b) = 0 := by
    rw [pairChar_mk, (coord_eq_zero_iff hb w).2 hwtors, map_zero]
  have hpu : p ^ M • (w : G ⧸ basisSpan b) = 0 := by
    rw [← hmkn, hpMw]; rfl
  have htu : p ^ (M - 1) • (w : G ⧸ basisSpan b) = ((t : G) : G ⧸ basisSpan b) := by
    rw [← hmkn, hw]
  have ht : p ^ (M - 1) • (w : G ⧸ basisSpan b) ∉ D := by
    rw [htu]
    intro hmem
    exact htE (hTfin.mem_toFinset.2 ⟨htors t, hmem⟩)
  -- `exists_swap` needs the target of `χ` in the universe of `P`; lift `pairChar hb` by `ULift`
  let χ' : (G ⧸ basisSpan b) →+ ULift.{u} (Fin r → QZ) :=
    (AddEquiv.ulift (α := Fin r → QZ)).symm.toAddMonoidHom.comp (pairChar hb)
  have hχ' : ∀ x y, χ' x = χ' y ↔ pairChar hb x = pairChar hb y := fun x y =>
    (AddEquiv.ulift (α := Fin r → QZ)).symm.injective.eq_iff
  obtain ⟨g, hginj, hgχ', hgS, hg⟩ := exists_swap χ' hSD ψ hψS
    (by rw [← map_zero χ']; exact (hχ' _ 0).2 (by rw [hu, map_zero])) hpu ht
  have hgχ : ∀ x : D, pairChar hb (g x) = pairChar hb x := fun x => (hχ' _ _).1 (hgχ' x)
  have hgz : g ⟨z, hzD⟩ = z + ((t : G) : G ⧸ basisSpan b) := by
    rw [hg, hψz, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right hp.one_lt (by omega)),
        htu]
  have hzker : pairChar hb z = 0 := (AddSubgroup.mem_inf.1 hzK).1
  have hgzK : g ⟨z, hzD⟩ ∈ Kp hb p := by
    refine AddSubgroup.mem_inf.2 ⟨?_, ?_⟩
    · show pairChar hb (g ⟨z, hzD⟩) = 0
      rw [hgχ]; exact hzker
    · rw [mem_torsionBy, hgz, smul_add, mem_torsionBy.1 (AddSubgroup.mem_inf.1 hzK).2, zero_add,
        ← hmkn, htp]
      rfl
  refine ⟨g, hginj, hgχ, hgS, hgzK, ?_⟩
  have key : torsionLiftP hb p ⟨g ⟨z, hzD⟩, hgzK⟩ = torsionLiftP hb p ⟨z, hzK⟩ + t := by
    apply Subtype.ext
    refine mk_injOn_torsion hb (htors _) (add_mem (htors _) (htors t)) ?_
    show (((torsionLiftP hb p ⟨g ⟨z, hzD⟩, hgzK⟩ : torsionBy G p) : G) : G ⧸ basisSpan b) =
      ((((torsionLiftP hb p ⟨z, hzK⟩ : torsionBy G p) : G) + (t : G) : G) : G ⧸ basisSpan b)
    rw [torsionLiftP_mk, QuotientAddGroup.mk_add, torsionLiftP_mk]
    exact hgz
  rw [key, map_add, hc, zero_add]
  exact hct

/-- `lem:cert` (a): `λ(t) ≠ 0` certifies `t ∉ p^α T_p(G)`. -/
theorem not_mem_pAlphaTorsion_of_certMap_ne_zero (hf : Function.Surjective f)
    (hfin : (f.ker : Set G).Finite) (hLU : f.ker ≤ pAlphaTorsion G p α) (t : torsionBy G p)
    (ht : certMap hf hLU t ≠ 0) : (t : G) ∉ pAlphaTorsion G p α := by
  exact not_mem_of_certMap_ne_zero hf hLU (comap_pAlphaTorsion f hf hfin hLU) t ht

end Cert

end AbelianCC
