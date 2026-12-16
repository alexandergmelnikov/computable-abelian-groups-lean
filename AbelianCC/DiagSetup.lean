import AbelianCC.DiagComp
import AbelianCC.GroupStr

/-!
# The non-uniform data of the diagonalization (§4.1–§4.2 and the witnesses of §4.3)

The diagonalization is split into the set-up (this file), the frame and the certificate on the pair
(`DiagFrame.lean`, `DiagCert.lean`), the construction (`DiagConstruction.lean`, `DiagIngr.lean`),
and the verification with `thm:selfquot` (`DiagSearch.lean`, `DiagVerify.lean`, `SelfQuot.lean`).
Source: the paper, §4.1 (the maps `q_i`, `lem:pull`, the cycle, `lem:witness`) and the strategy of
§4.3 (*"let `w_1, …, w_N` be the first `N`
linearly independent elements in a fixed enumeration of `W_i[p]`"*).

*For `i < d` let `a_i ∈ G_i` correspond to `a` under some isomorphism `G → G_i`. The quotient
`G_i/⟨a_i⟩` is a computable group (the subgroup is finite) isomorphic to `G`, so it is computably
isomorphic to `G_{j(i)}` for some `j(i) < d`. Composing with the quotient map we obtain a computable
surjective homomorphism `q_i : G_i → G_{j(i)}`, `ker q_i = ⟨a_i⟩`. ... The map `i ↦ j(i)` on the
finite set `{0, …, d−1}` has a cycle. For each `i` follow the edges from `i` to the first vertex
`c(i)` that lies on a cycle, let `g_i : G_i → G_{c(i)}` be the composition along this path ..., and
for a vertex `c` on a cycle let `f_c : G_c → G_c` be the composition once around the cycle, starting
with `q_c`. Put `H_c = ⋃_{m ≥ 1} ker f_c^m`, `W_i = g_i⁻¹(H_{c(i)})`.* (`lem:witness`: *`W_i` is a
c.e. subgroup of `U_i = p^α T_p(G_i)` and its socle `W_i[p]` is infinite.*)

Setting (§4 with `rem:constSQ`): `(G, c̄)` is a computable abelian group with the named constants
`cs`; `L` is a complete list of its computable copies up to computable isomorphism (every member is
a computable copy of `withConsts (groupStr G) cs`, and every computable copy is computably
isomorphic to a member, as in `HasCompDimLE`);
`a ∈ U = p^α T_p(G)` (`pAlphaTorsion G p α`) with `a ∉ pU` (height exactly `α`); `φ : G/⟨a⟩ ≅ G`.

Formalisation. A copy is an equivalence `e : ℕ ≃ G`: the paper's `G_i` is `G` coded by `L.get i`. So
the element `a_i` is `a` itself, `U_i` is `U`, and a map `G_i → G_j` is an endomorphism `g` of `G`
that is computable from `L.get i` to `L.get j`, i.e. `n ↦ (L.get j).symm (g (L.get i n))` is
computable. Copies are computable in the sense of `Foundations`
(`IsComputableCopy (withConsts (groupStr G) cs)`), which is the group notion
`AbelianCC.IsComputableCopy` (`isComputableCopy_withConsts_groupStr_iff`).
* `exists_quotMaps` (§4.1): for each `i` an index `j(i)` and a computable surjection `q_i` from
  `G_i` onto `G_{j(i)}` with kernel `⟨a⟩` (from `CompGroups.exists_computable_selfQuot` and the
  completeness of `L`).
* `exists_cycleMap` (§4.1, the map `f_c`): a vertex `c` and a surjective endomorphism `f` of `G`,
  computable from `G_c` to itself, with finite kernel inside `U` and `a ∈ ker f`. With
  `Algebra/DiagAlgebra.lean` this gives `f⁻¹(U) = U` (`comap_pAlphaTorsion`), `H = ⋃ ker f^m ⊆ U`
  (`iterKer_le`), `H[p]` infinite (`infinite_socle_iterKer`), and the certificate `λ` of `lem:cert`
  (`certMap`, `exists_certMap_ne_zero`; decidability of `λ = 0` by
  `DiagComp.exists_computable_certZero`).
* `exists_computable_indepSeq`: an infinite c.e. subgroup of `G[p]` contains a computable sequence
  of independent elements (greedy: the next enumerated element outside the span of the previous
  ones).
* `exists_witnessSeq` (`lem:witness` with the enumeration of §4.3): for every `i`, uniformly in `i`,
  a computable sequence of codes in `G_i` of independent elements of `W_i[p] ⊆ U[p]`; the first `N`
  of them serve as the witnesses `w_1, …, w_N` of a requirement `R_⟨i,e⟩` (`W_i` itself,
  `g_i⁻¹(H_{c(i)})`, appears only in the proof).
* The constants play no role: the maps `q_i` need not preserve them, and the construction never uses
  that they do.
-/

namespace AbelianCC

namespace DiagSetupAux


theorem digit_low {p : ℕ} (hp : 0 < p) {s n N t : ℕ} (hs : s < n) :
    (N + p ^ n * t) / p ^ s % p = N / p ^ s % p := by
  have h1 : p ^ n = p ^ s * p ^ (n - s) := by rw [← pow_add]; congr 1; omega
  have h2 : 0 < p ^ s := pow_pos hp s
  have h3 : p ^ (n - s) = p * p ^ (n - s - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [h1, mul_assoc, Nat.add_mul_div_left _ _ h2, h3, mul_assoc, Nat.add_mul_mod_self_left]

theorem digit_top {p : ℕ} (hp : 0 < p) {n N t : ℕ} (hN : N < p ^ n) (ht : t < p) :
    (N + p ^ n * t) / p ^ n % p = t := by
  have h2 : 0 < p ^ n := pow_pos hp n
  rw [Nat.add_mul_div_left _ _ h2, Nat.div_eq_of_lt hN, zero_add, Nat.mod_eq_of_lt ht]

theorem primrec_pow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow

variable {G : Type} [AddCommGroup G]

theorem closure_mem_span {p : ℕ} (hp : 0 < p) (x : ℕ → G) (hx : ∀ t, p • x t = 0) (n : ℕ) :
    ∀ {g : G}, g ∈ AddSubgroup.closure (x '' Set.Iio n) →
      ∃ N < p ^ n, g = ∑ t ∈ Finset.range n, (N / p ^ t % p) • x t := by
  induction n with
  | zero =>
    intro g hg
    have : x '' Set.Iio 0 = ∅ := by ext y; simp
    rw [this, AddSubgroup.closure_empty, AddSubgroup.mem_bot] at hg
    exact ⟨0, by simp, by simp [hg]⟩
  | succ n ih =>
    intro g hg
    have himg : x '' Set.Iio (n + 1) = {x n} ∪ x '' Set.Iio n := by
      ext y
      simp only [Set.mem_image, Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | h
        · exact Or.inr ⟨t, h, rfl⟩
        · exact Or.inl (by rw [h])
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
        · exact ⟨t, Nat.lt_succ_of_lt ht, rfl⟩
    rw [himg, AddSubgroup.closure_union, AddSubgroup.mem_sup] at hg
    obtain ⟨y, hy, z, hz, rfl⟩ := hg
    rw [← AddSubgroup.zmultiples_eq_closure, AddSubgroup.mem_zmultiples_iff] at hy
    obtain ⟨k, rfl⟩ := hy
    obtain ⟨N', hN', rfl⟩ := ih hz
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
    set t : ℕ := (k % (p : ℤ)).toNat with ht
    have htlt : t < p := by
      have h1 : k % (p : ℤ) < p := Int.emod_lt_of_pos k (by exact_mod_cast hp)
      omega
    have hkx : k • x n = t • x n := by
      have h0 : (0 : ℤ) ≤ k % (p : ℤ) := Int.emod_nonneg k hpz
      have h1 : k = (t : ℤ) + (p : ℤ) * (k / (p : ℤ)) := by
        have := Int.emod_add_mul_ediv k (p : ℤ)
        omega
      conv_lhs => rw [h1]
      rw [add_smul, mul_comm, mul_smul, natCast_zsmul, natCast_zsmul, hx, smul_zero, add_zero]
    refine ⟨N' + p ^ n * t, ?_, ?_⟩
    · calc N' + p ^ n * t < p ^ n + p ^ n * t := by omega
        _ = p ^ n * (t + 1) := by ring
        _ ≤ p ^ n * p := Nat.mul_le_mul_left _ htlt
        _ = p ^ (n + 1) := by ring
    · rw [Finset.sum_range_succ, digit_top hp hN' htlt, hkx, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [digit_low hp (Finset.mem_range.1 hs)]

open Nat.Partrec in
/-- A c.e. infinite set of numbers has a computable enumeration (with repetitions) -/
theorem exists_enumeration {P : ℕ → Prop} (hre : REPred P) (hinf : {n | P n}.Infinite) :
    ∃ u : ℕ → ℕ, Computable u ∧ (∀ k, P (u k)) ∧ ∀ n, P n → ∃ k, u k = n := by
  classical
  let g : ℕ →. ℕ := fun n => (Part.assert (P n) fun _ => Part.some ()).map (fun _ => 0)
  have hg : Partrec g := Partrec.map hre (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hg)
  let T : ℕ → ℕ → Bool := fun n s => (Nat.Partrec.Code.evaln s c n).isSome
  have hT : Computable₂ T := by
    have h1 := (Primrec.option_isSome.comp
      (Nat.Partrec.Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair Primrec.snd (Primrec.const c)) Primrec.fst))).to_comp
    exact h1
  have hTP : ∀ n, P n ↔ ∃ s, T n s = true := by
    intro n
    have h1 : P n ↔ (g n).Dom := by simp [g, Part.assert]
    rw [h1]
    have : g n = Nat.Partrec.Code.eval c n := by rw [← hc]
    rw [this]
    constructor
    · intro hd
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 (Part.get_mem hd)
      exact ⟨k, by simp only [T, Option.isSome_iff_exists]; exact ⟨_, hk⟩⟩
    · rintro ⟨s, hs⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
      exact Part.dom_iff_mem.2 ⟨x, Nat.Partrec.Code.evaln_sound hx⟩
  let R : ℕ → Bool := fun m => T m.unpair.1 m.unpair.2
  have hR : Computable R := hT.comp (Computable.fst.comp Computable.unpair)
      (Computable.snd.comp Computable.unpair)
  have hRinf : ∀ a, ∃ n, a ≤ n ∧ R n = true := by
    intro a
    obtain ⟨n, hn, hlt⟩ := hinf.exists_gt a
    obtain ⟨s, hs⟩ := (hTP n).1 hn
    exact ⟨Nat.pair n s, le_trans hlt.le (Nat.left_le_pair n s), by simpa [R] using hs⟩
  obtain ⟨r, idx, hr, hidx, hmono, hRr, hidx'⟩ := CompGroupsAux.exists_enum hR hRinf
  refine ⟨fun k => (r k).unpair.1, (Computable.fst.comp Computable.unpair).comp hr, fun k => ?_,
      fun n hn => ?_⟩
  · exact (hTP _).2 ⟨_, by simpa [R] using hRr k⟩
  · obtain ⟨s, hs⟩ := (hTP n).1 hn
    refine ⟨idx (Nat.pair n s), ?_⟩
    have hRm : R (Nat.pair n s) = true := by simpa [R] using hs
    show (Nat.unpair (r (idx (Nat.pair n s)))).1 = n
    rw [hidx' _ hRm]
    simp


section Greedy

variable {p : ℕ}

/-- the code of the combination `Σ_{t < n} digit_t(N) • e(ws_t)` -/
def sp (e : ℕ ≃ G) (p : ℕ) (ws : List ℕ) (N n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (e.symm 0)
    (fun t acc => addTable e acc (e.symm ((N / p ^ t % p) • e (ws.getD t 0)))) n

theorem e_sp (e : ℕ ≃ G) (p : ℕ) (ws : List ℕ) (N n : ℕ) :
    e (sp e p ws N n) = ∑ t ∈ Finset.range n, (N / p ^ t % p) • e (ws.getD t 0) := by
  induction n with
  | zero => simp [sp]
  | succ n ih =>
    show e (addTable e (sp e p ws N n) (e.symm ((N / p ^ n % p) • e (ws.getD n 0)))) = _
    rw [addTable_spec, ih, Finset.sum_range_succ, Equiv.apply_symm_apply]

theorem computable_sp {e : ℕ ≃ G} (he : AbelianCC.IsComputableCopy e) (p : ℕ) :
    Computable (fun x : List ℕ × ℕ × ℕ => sp e p x.1 x.2.1 x.2.2) := by
  have hdig : Computable (fun z : (List ℕ × ℕ × ℕ) × ℕ × ℕ => z.1.2.1 / p ^ z.2.1 % p) :=
    (Primrec.nat_mod.comp (Primrec.nat_div.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (primrec_pow.comp (Primrec.const p) (Primrec.fst.comp Primrec.snd)))
          (Primrec.const p)).to_comp
  have hget : Computable (fun z : (List ℕ × ℕ × ℕ) × ℕ × ℕ => z.1.1.getD z.2.1 0) :=
    (Primrec.list_getD 0).to_comp.comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd)
  have h := Computable.nat_rec (f := fun x : List ℕ × ℕ × ℕ => x.2.2) (g := fun _ => e.symm 0)
    (h := fun (x : List ℕ × ℕ × ℕ) (y : ℕ × ℕ) =>
      addTable e y.2 (e.symm ((x.2.1 / p ^ y.1 % p) • e (x.1.getD y.1 0))))
    (Computable.snd.comp Computable.snd) (Computable.const _)
    (he.comp (Computable.snd.comp Computable.snd) ((computable_nsmul he).comp hdig hget))
  exact h


theorem indepSeq_aux {p : ℕ} [Fact p.Prime] {e : ℕ ≃ G} (he : AbelianCC.IsComputableCopy e)
    {W : AddSubgroup G} (hWp : W ≤ torsionBy G p) (hre : REPred (fun n => e n ∈ W))
    (hinf : (W : Set G).Infinite) :
    ∃ w : ℕ → ℕ, Computable w ∧ ∀ n, e (w n) ∈ W ∧
      e (w n) ∉ AddSubgroup.closure ((fun m => e (w m)) '' Set.Iio n) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hinfN : {n | e n ∈ W}.Infinite := by
    intro hfin
    apply hinf
    refine (hfin.image e).subset fun g hg => ⟨e.symm g, ?_, by simp⟩
    simpa using hg
  obtain ⟨u, hu, huW, hucov⟩ := exists_enumeration hre hinfN
  let sc : List ℕ → ℕ → ℕ := fun ws N => sp e p ws N ws.length
  have hsc : Computable₂ sc := by
    have := (computable_sp he p).comp
      (Computable.pair Computable.fst
          (Computable.pair Computable.snd (Computable.list_length.comp Computable.fst)))
    exact this
  let q : List ℕ → ℕ → Bool := fun ws k =>
      decide (∀ N < p ^ ws.length, (!decide (sc ws N = u k)) = true)
  have hq : Computable₂ q := by
    have h1 : Computable₂ (fun (a : List ℕ × ℕ) (N : ℕ) => !decide (sc a.1 N = u a.2)) := by
      refine (Primrec.not.to_comp).comp ?_
      exact CompGroupsAux.computable_decide_eq
          (hsc.comp (Computable.fst.comp Computable.fst) Computable.snd)
        (hu.comp (Computable.snd.comp Computable.fst))
    have h2 := (CompGroupsAux.computable_forall_lt h1).comp Computable.id
      ((primrec_pow.to_comp).comp (Computable.const p) (Computable.list_length.comp Computable.fst))
    exact h2.of_eq fun ⟨ws, k⟩ => rfl
  have htot : ∀ ws, ∃ k, q ws k = true := by
    intro ws
    obtain ⟨n, hn, hnF⟩ := hinfN.exists_notMem_finset ((Finset.range (p ^ ws.length)).image (sc ws))
    obtain ⟨k, rfl⟩ := hucov n hn
    refine ⟨k, ?_⟩
    simp only [q, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    intro N hN heq
    exact hnF (Finset.mem_image.2 ⟨N, Finset.mem_range.2 hN, heq⟩)
  obtain ⟨s, hs, hs'⟩ := CompGroupsAux.exists_computable_least hq htot
  let next : List ℕ → ℕ := fun ws => u (s ws)
  have hnext : Computable next := hu.comp hs
  have hnextW : ∀ ws, e (next ws) ∈ W := fun ws => huW _
  have hnextN : ∀ ws, ∀ N < p ^ ws.length, sc ws N ≠ next ws := by
    intro ws N hN heq
    have := of_decide_eq_true (hs' ws).1
    exact absurd (by simpa using this N hN) (by simpa using heq)
  let lst : ℕ → List ℕ := fun n => Nat.rec (motive := fun _ => List ℕ) []
      (fun _ ws => ws ++ [next ws]) n
  have hlst : Computable lst := by
    have := Computable.nat_rec (f := fun n : ℕ => n) (g := fun _ : ℕ => ([] : List ℕ))
      (h := fun (_ : ℕ) (y : ℕ × List ℕ) => y.2 ++ [next y.2]) Computable.id (Computable.const _)
      (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
        (hnext.comp (Computable.snd.comp Computable.snd)))
    exact this
  let w : ℕ → ℕ := fun n => next (lst n)
  have hw : Computable w := hnext.comp hlst
  have hlst_eq : ∀ n, lst n = (List.range n).map w := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show lst n ++ [next (lst n)] = _
      rw [List.range_succ, List.map_append, ← ih]
      rfl
  refine ⟨w, hw, fun n => ⟨hnextW _, fun hmem => ?_⟩⟩
  have hx : ∀ t, p • e (w t) = 0 := fun t => mem_torsionBy.1 (hWp (hnextW _))
  obtain ⟨N, hN, hNeq⟩ := closure_mem_span hp (fun t => e (w t)) hx n hmem
  have hlen : (lst n).length = n := by rw [hlst_eq]; simp
  have hget : ∀ t < n, (lst n).getD t 0 = w t := by
    intro t ht
    rw [hlst_eq]
    simp [List.getD_eq_getElem?_getD, ht]
  have h1 : e (sc (lst n) N) = ∑ t ∈ Finset.range n, (N / p ^ t % p) • e (w t) := by
    show e (sp e p (lst n) N (lst n).length) = _
    rw [e_sp, hlen]
    exact Finset.sum_congr rfl fun t ht => by rw [hget t (Finset.mem_range.1 ht)]
  have h2 : e (sc (lst n) N) = e (next (lst n)) := by rw [h1, ← hNeq]
  exact hnextN (lst n) N (by rwa [hlen]) (e.injective h2)

end Greedy

section Paths

variable {G : Type} [AddCommGroup G]

/-- The vertices visited from `i` by iterating `j`. -/
def vtx {n : ℕ} (j : Fin n → Fin n) (i : Fin n) : ℕ → Fin n
  | 0 => i
  | m + 1 => j (vtx j i m)

/-- The composition `q_{j^{m-1} i} ∘ ⋯ ∘ q_{j i} ∘ q_i` (first `q_i`), `path j q i 0 = id`. -/
def path {n : ℕ} (j : Fin n → Fin n) (q : Fin n → G →+ G) (i : Fin n) : ℕ → G →+ G
  | 0 => AddMonoidHom.id G
  | m + 1 => (q (vtx j i m)).comp (path j q i m)

theorem vtx_add {n : ℕ} (j : Fin n → Fin n) (i : Fin n) (m k : ℕ) :
    vtx j (vtx j i m) k = vtx j i (m + k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg j ih

/-- Pigeonhole: `j^[n] i` lies on a cycle. -/
theorem exists_cycle {n : ℕ} (j : Fin n → Fin n) (i : Fin n) :
    ∃ m, 1 ≤ m ∧ vtx j (vtx j i n) m = vtx j i n := by
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) => vtx j i k)
      (by simp)
  have key : ∀ a b : ℕ, a < b → b ≤ n → vtx j i a = vtx j i b → ∃ m, 1 ≤ m ∧ vtx j (vtx j i n) m =
      vtx j i n := by
    intro a b hab hbn hvab
    refine ⟨b - a, by omega, ?_⟩
    have h1 : vtx j (vtx j i b) (n - a) = vtx j (vtx j i a) (n - a) := by rw [hvab]
    rw [vtx_add, vtx_add] at h1
    rw [vtx_add]
    have e1 : b + (n - a) = n + (b - a) := by omega
    have e2 : a + (n - a) = n := by omega
    rw [e1, e2] at h1
    exact h1
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
  · exact key x y h (by omega) hf
  · exact key y x h (by omega) hf.symm

variable {p : ℕ} {α : Ordinal.{0}}

theorem zmultiples_finite {a : G} {p : ℕ} (ha : a ∈ primary G p) [Fact p.Prime] :
    ((AddSubgroup.zmultiples a : AddSubgroup G) : Set G).Finite := by
  obtain ⟨k, hk⟩ := mem_primary.1 ha
  have hp : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have : IsOfFinAddOrder a := isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨p ^ k, hp, hk⟩
  have := this.finite_zmultiples
  exact Set.toFinite _

theorem path_props [Fact p.Prime] {n : ℕ} (j : Fin n → Fin n) (q : Fin n → G →+ G) {a : G}
    (ha : a ∈ pAlphaTorsion G p α) (hs : ∀ i, Function.Surjective (q i))
    (hk : ∀ i, (q i).ker = AddSubgroup.zmultiples a) (i : Fin n) (m : ℕ) :
    Function.Surjective (path j q i m) ∧ ((path j q i m).ker : Set G).Finite ∧
      (path j q i m).ker ≤ pAlphaTorsion G p α := by
  have hfin : ∀ i, ((q i).ker : Set G).Finite := fun i => by rw [hk]; exact zmultiples_finite ha.2
  have hle : ∀ i, (q i).ker ≤ pAlphaTorsion G p α := fun i => by
    rw [hk]; exact AddSubgroup.zmultiples_le.2 ha
  induction m with
  | zero =>
    refine ⟨Function.surjective_id, ?_, ?_⟩
    · have : (path j q i 0).ker = ⊥ := by
        ext x; simp [path]
      rw [this]; simp
    · have : (path j q i 0).ker = ⊥ := by
        ext x; simp [path]
      rw [this]; exact bot_le
  | succ m ih =>
    exact pull_comp (path j q i m) (q (vtx j i m)) ih.1 (hs _) ih.2.1 (hfin _) ih.2.2 (hle _)

theorem a_mem_ker_path {n : ℕ} (j : Fin n → Fin n) (q : Fin n → G →+ G) {a : G}
    (hk : ∀ i, (q i).ker = AddSubgroup.zmultiples a) (i : Fin n) (m : ℕ) :
    a ∈ (path j q i (m + 1)).ker := by
  have ha : ∀ i, q i a = 0 := fun i => by
    have : a ∈ (q i).ker := by rw [hk]; exact AddSubgroup.mem_zmultiples a
    exact this
  induction m with
  | zero => simp [path, ha]
  | succ m ih =>
    have h0 : path j q i (m + 1) a = 0 := ih
    show (path j q i (m + 1 + 1)) a = 0
    simp only [path, AddMonoidHom.coe_comp, Function.comp_apply] at h0 ⊢
    rw [h0, map_zero]

theorem computable_path {L : List (ℕ ≃ G)} (j : Fin L.length → Fin L.length)
    (q : Fin L.length → G →+ G)
    (hqc : ∀ i, Computable (fun n => (L.get (j i)).symm (q i (L.get i n))))
    (i : Fin L.length) (m : ℕ) :
    Computable (fun n => (L.get (vtx j i m)).symm (path j q i m (L.get i n))) := by
  induction m with
  | zero => exact Computable.id.of_eq fun n => by simp [vtx, path]
  | succ m ih =>
    have h := (hqc (vtx j i m)).comp ih
    exact h.of_eq fun n => by simp [vtx, path]

end Paths

end DiagSetupAux

open Foundations

variable {G : Type} [AddCommGroup G] {cs : List G} {L : List (ℕ ≃ G)} {p : ℕ} [Fact p.Prime]
  {α : Ordinal.{0}}

/-- §4.1, the maps `q_i`: for every copy `G_i` in the complete list `L` there are an index `j(i)`
and a surjective endomorphism `q_i` of `G` with kernel `⟨a⟩`, computable from the copy `G_i` to the
copy `G_{j(i)}`. -/
theorem exists_quotMaps
    (hL : ∀ e ∈ L, Foundations.IsComputableCopy (withConsts (groupStr G) cs) e)
    (hcomp : ∀ e : ℕ ≃ G, Foundations.IsComputableCopy (withConsts (groupStr G) cs) e →
      ∃ e' ∈ L, CompIso (withConsts (groupStr G) cs) e' e)
    {a : G} (ha : a ∈ primary G p) (φ : (G ⧸ AddSubgroup.zmultiples a) ≃+ G) :
    ∃ (j : Fin L.length → Fin L.length) (q : Fin L.length → G →+ G), ∀ i,
      Function.Surjective (q i) ∧ (q i).ker = AddSubgroup.zmultiples a ∧
        Computable (fun n => (L.get (j i)).symm (q i (L.get i n))) := by
  classical
  have key : ∀ i : Fin L.length, ∃ (j : Fin L.length) (q : G →+ G), Function.Surjective q ∧
      q.ker = AddSubgroup.zmultiples a ∧ Computable (fun n => (L.get j).symm (q (L.get i n))) := by
    intro i
    have hinf : Infinite G := Infinite.of_injective (L.get i) (L.get i).injective
    have he : AbelianCC.IsComputableCopy (L.get i) :=
      (isComputableCopy_withConsts_groupStr_iff cs _).1 (hL _ (List.get_mem L i))
    obtain ⟨e', he', hc'⟩ := exists_computable_selfQuot he (A := AddSubgroup.zmultiples a)
      (DiagSetupAux.zmultiples_finite ha) hinf φ
    obtain ⟨e'', he''L, hiso⟩ := hcomp e' ((isComputableCopy_withConsts_groupStr_iff cs _).2 he')
    obtain ⟨σ, hσ, hσc⟩ := hiso.symm
    have hσadd := (isAut_groupStr_iff σ).1 ((isAut_withConsts_iff _ _ σ).1 hσ).1
    let σ' : G →+ G := AddMonoidHom.mk' σ hσadd
    obtain ⟨k, hk⟩ := List.mem_iff_get.1 he''L
    refine ⟨k, σ'.comp (φ.toAddMonoidHom.comp (QuotientAddGroup.mk' (AddSubgroup.zmultiples a))),
      ?_, ?_, ?_⟩
    · exact σ.surjective.comp (φ.surjective.comp (QuotientAddGroup.mk_surjective))
    · ext x
      have hσ0 : σ 0 = 0 := σ'.map_zero
      rw [AddMonoidHom.mem_ker]
      show σ (φ (x : G ⧸ AddSubgroup.zmultiples a)) = 0 ↔ _
      rw [← hσ0, σ.apply_eq_iff_eq, map_eq_zero_iff _ φ.injective, QuotientAddGroup.eq_zero_iff]
    · rw [hk]
      refine (hσc.comp hc').of_eq fun n => ?_
      simp [σ']
  choose j q hq using key
  exact ⟨j, q, fun i => hq i⟩

/-- §4.1, the cycle: a vertex `c` and the composition `f = f_c` of the maps `q` once around a cycle
through `c`, starting with `q_c`: a surjective endomorphism of `G` with finite kernel inside
`U = p^α T_p(G)`, with `a ∈ ker f`, computable from the copy `G_c` to itself. -/
theorem exists_cycleMap
    (hL : ∀ e ∈ L, Foundations.IsComputableCopy (withConsts (groupStr G) cs) e)
    (hcomp : ∀ e : ℕ ≃ G, Foundations.IsComputableCopy (withConsts (groupStr G) cs) e →
      ∃ e' ∈ L, CompIso (withConsts (groupStr G) cs) e' e)
    (hne : L ≠ []) {a : G} (ha : a ∈ pAlphaTorsion G p α)
    (φ : (G ⧸ AddSubgroup.zmultiples a) ≃+ G) : ∃ (c : Fin L.length) (f : G →+ G),
    Function.Surjective f ∧ (f.ker : Set G).Finite ∧
      f.ker ≤ pAlphaTorsion G p α ∧ a ∈ f.ker ∧
        Computable (fun n => (L.get c).symm (f (L.get c n))) := by
  classical
  obtain ⟨j, q, hq⟩ := exists_quotMaps hL hcomp ha.2 φ
  have hs := fun i => (hq i).1
  have hk := fun i => (hq i).2.1
  have hqc := fun i => (hq i).2.2
  let i0 : Fin L.length := ⟨0, List.length_pos_iff.2 hne⟩
  obtain ⟨m, hm1, hcyc⟩ := DiagSetupAux.exists_cycle j i0
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set c := DiagSetupAux.vtx j i0 L.length with hc
  obtain ⟨h1, h2, h3⟩ := DiagSetupAux.path_props j q ha hs hk c (m' + 1)
  refine ⟨c, DiagSetupAux.path j q c (m' + 1), h1, h2, h3,
    DiagSetupAux.a_mem_ker_path j q hk c m', ?_⟩
  have := DiagSetupAux.computable_path j q hqc c (m' + 1)
  rw [hcyc] at this
  exact this

/-- An infinite subgroup `W` of `G[p]` that is c.e. in a computable copy `e` contains a computable
sequence of independent elements: each one lies outside the subgroup generated by the earlier
ones. -/
theorem exists_computable_indepSeq {e : ℕ ≃ G} (he : AbelianCC.IsComputableCopy e)
    {W : AddSubgroup G} (hWp : W ≤ torsionBy G p) (hre : REPred (fun n => e n ∈ W))
    (hinf : (W : Set G).Infinite) : ∃ w : ℕ → ℕ, Computable w ∧ ∀ n, e (w n) ∈ W ∧
      e (w n) ∉ AddSubgroup.closure ((fun m => e (w m)) '' Set.Iio n) := by
  exact DiagSetupAux.indepSeq_aux he hWp hre hinf

/-- `lem:witness`, with the enumeration of §4.3: for every copy `G_i` in the list, uniformly in `i`,
a computable sequence of codes in `G_i` of independent elements of `U[p]`, `U = p^α T_p(G)` (in the
proof they are taken from `W_i[p]`, which is c.e. and infinite). -/
theorem exists_witnessSeq
    (hL : ∀ e ∈ L, Foundations.IsComputableCopy (withConsts (groupStr G) cs) e)
    (hcomp : ∀ e : ℕ ≃ G, Foundations.IsComputableCopy (withConsts (groupStr G) cs) e →
      ∃ e' ∈ L, CompIso (withConsts (groupStr G) cs) e' e)
    {a : G} (ha : a ∈ pAlphaTorsion G p α) (haU : a ∉ pMul p (pAlphaTorsion G p α))
    (φ : (G ⧸ AddSubgroup.zmultiples a) ≃+ G) :
    ∃ wit : ℕ → ℕ → ℕ, Computable₂ wit ∧ ∀ (i : Fin L.length) (n : ℕ),
      L.get i (wit i n) ∈ pAlphaTorsion G p α ⊓ torsionBy G p ∧
        L.get i (wit i n) ∉ AddSubgroup.closure ((fun m => L.get i (wit i m)) '' Set.Iio n) := by
  classical
  obtain ⟨j, q, hq⟩ := exists_quotMaps hL hcomp ha.2 φ
  have hs := fun i => (hq i).1
  have hk := fun i => (hq i).2.1
  have hqc := fun i => (hq i).2.2
  have key : ∀ i : Fin L.length, ∃ w : ℕ → ℕ, Computable w ∧ ∀ n,
      L.get i (w n) ∈ pAlphaTorsion G p α ⊓ torsionBy G p ∧
        L.get i (w n) ∉ AddSubgroup.closure ((fun m => L.get i (w m)) '' Set.Iio n) := by
    intro i
    obtain ⟨m, hm1, hcyc⟩ := DiagSetupAux.exists_cycle j i
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    set c := DiagSetupAux.vtx j i L.length with hc
    obtain ⟨hg1, hg2, hg3⟩ := DiagSetupAux.path_props j q ha hs hk i L.length
    obtain ⟨hf1, hf2, hf3⟩ := DiagSetupAux.path_props j q ha hs hk c (m' + 1)
    have hfa := DiagSetupAux.a_mem_ker_path j q hk c m'
    have hgc := DiagSetupAux.computable_path j q hqc i L.length
    have hfc := DiagSetupAux.computable_path j q hqc c (m' + 1)
    rw [hcyc] at hfc
    have he : AbelianCC.IsComputableCopy (L.get i) :=
      (isComputableCopy_withConsts_groupStr_iff cs _).1 (hL _ (List.get_mem L i))
    have hre := rePred_mem_comap_iterKer_inf he (DiagSetupAux.path j q c (m' + 1))
      (DiagSetupAux.path j q i L.length) hfc hgc p
    have hinf := infinite_socle_comap_iterKer (DiagSetupAux.path j q c (m' + 1)) hf1 hf2 hf3 hfa haU
      (DiagSetupAux.path j q i L.length) hg1 hg2
    have hsub := comap_iterKer_le (DiagSetupAux.path j q c (m' + 1)) hf1 hf2 hf3
      (DiagSetupAux.path j q i L.length) hg1 hg2 hg3
    obtain ⟨w, hw, hw'⟩ := exists_computable_indepSeq he (inf_le_right) hre hinf
    refine ⟨w, hw, fun n => ⟨?_, (hw' n).2⟩⟩
    obtain ⟨h1, h2⟩ := AddSubgroup.mem_inf.1 (hw' n).1
    exact AddSubgroup.mem_inf.2 ⟨hsub h1, h2⟩
  choose w hw using key
  refine ⟨fun i n => (List.ofFn (fun k : Fin L.length => w k n)).getD i 0, ?_, fun i n => ?_⟩
  · have h1 : Computable (fun n : ℕ => List.ofFn (fun k : Fin L.length => w k n)) :=
      Computable.list_ofFn (f := fun k n => w k n) fun k => (hw k).1
    exact ((Primrec.list_getD 0).to_comp : Computable₂ fun (l : List ℕ) (i : ℕ) => l.getD i 0).comp
      (h1.comp Computable.snd) Computable.fst
  · have : ∀ m, (List.ofFn (fun k : Fin L.length => w k m)).getD i 0 = w i m := by
      intro m
      simp [List.getD_eq_getElem?_getD]
    simp only [this]
    exact (hw i).2 n

end AbelianCC
