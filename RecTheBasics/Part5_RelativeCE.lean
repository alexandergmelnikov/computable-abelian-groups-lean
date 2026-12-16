import RecTheBasics.Part4_CETheory

/-! # Part V. Relative c.e., simple and creative sets, the limit lemma -/

-- BEGIN PART V
namespace CETheory
open Nat.Partrec Nat.Partrec.Code KPComplete

theorem rfind_some_dom (q : ℕ → Bool) :
    (Nat.rfind fun k => (Part.some (q k) : Part Bool)).Dom ↔ ∃ k, q k = true := by
  let r : ℕ →. Bool := fun k => Part.some (q k)
  change (Nat.rfind r).Dom ↔ _
  rw [Nat.rfind_dom']
  simp [r]

theorem rfind_some_mem {q : ℕ → Bool} {k : ℕ}
    (h : k ∈ Nat.rfind fun k => (Part.some (q k) : Part Bool)) : q k = true := by
  simpa using (Nat.mem_rfind.mp h).1

theorem map_decide_some (v : ℕ) :
    ((fun m => decide (m = 0)) <$> (Part.some v : Part ℕ)) = Part.some (decide (v = 0)) := by
  simp

theorem prefix_eq_of_agrees {p : List Bool} {X : ℕ → Bool}
    (hp : KleenePost.Agrees p X) : p = (List.range p.length).map X := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < p.length
  · rw [hp i hi, range_lookup X hi]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem agrees_range (X : ℕ → Bool) (L : ℕ) :
    KleenePost.Agrees ((List.range L).map X) X := by
  intro i hi
  exact range_lookup X (by simpa using hi)

theorem find?_range_spec {N : ℕ} {p : ℕ → Bool} {k : ℕ}
    (h : (List.range N).find? p = some k) :
    p k = true ∧ k < N ∧ ∀ j < k, p j = false := by
  have hp := List.find?_some h
  have hk := List.mem_range.mp (List.mem_of_find?_eq_some h)
  obtain ⟨_, q, hq, hqk, hbefore⟩ := List.find?_eq_some_iff_getElem.mp h
  have hqk' : q = k := by simpa using hqk
  refine ⟨hp, hk, fun j hj => ?_⟩
  have hjq : j < q := by omega
  have hjN : j < (List.range N).length := by simp; omega
  have hbefore' := hbefore j hjq
  rw [List.getElem_range hjN] at hbefore'
  simpa using hbefore'

theorem find?_range_le {N : ℕ} {p : ℕ → Bool} {k : ℕ}
    (hk : k < N) (hp : p k = true) :
    ∃ k', (List.range N).find? p = some k' ∧ k' ≤ k := by
  have his : ((List.range N).find? p).isSome := by
    rw [List.find?_isSome]
    exact ⟨k, List.mem_range.mpr hk, hp⟩
  obtain ⟨k', hfind⟩ := Option.isSome_iff_exists.mp his
  refine ⟨k', hfind, ?_⟩
  have hbefore := (find?_range_spec hfind).2.2
  by_contra hn
  have hlt : k < k' := by omega
  have := hbefore k hlt
  simp_all

def Simple (p : ℕ → Prop) : Prop :=
  REPred p ∧ {x | ¬ p x}.Infinite ∧
    ∀ e, (Friedberg.W e).Infinite → ∃ x ∈ Friedberg.W e, p x

def postTest (e k : ℕ) : Bool :=
  decide (2 * e < (Nat.unpair k).1) &&
    (Code.evaln (Nat.unpair k).2 (Code.ofNatCode e) (Nat.unpair k).1).isSome

def postPsi (e : ℕ) : Part ℕ :=
  (Nat.rfind fun k => (Part.some (postTest e k) : Part Bool)).map (fun k => (Nat.unpair k).1)

def postS (y : ℕ) : Prop := ∃ e, y ∈ postPsi e

theorem postTest_computable : Computable₂ postTest := by
  have hu : Primrec (fun a : ℕ × ℕ => Nat.unpair a.2) :=
    Primrec.unpair.comp Primrec.snd
  have hx : Primrec (fun a : ℕ × ℕ => (Nat.unpair a.2).1) := Primrec.fst.comp hu
  have hs : Primrec (fun a : ℕ × ℕ => (Nat.unpair a.2).2) := Primrec.snd.comp hu
  have he : Primrec (fun a : ℕ × ℕ => 2 * a.1) :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst
  have ht := (Primrec.nat_lt.comp he hx).decide
  have hv := Primrec.option_isSome.comp
    (Code.primrec_evaln.comp ((hs.pair (primrec_ofNatCode.comp Primrec.fst)).pair hx))
  exact (Primrec.and.comp ht hv).to_comp.to₂

theorem postPsi_partrec : Partrec postPsi := by
  exact (Partrec.rfind postTest_computable.partrec₂).map
    ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to_comp.to₂)

theorem postPsi_spec {e y : ℕ} (h : y ∈ postPsi e) :
    2 * e < y ∧ y ∈ Friedberg.W e := by
  obtain ⟨k, hk, rfl⟩ := (Part.mem_map_iff _).mp h
  have ht := rfind_some_mem hk
  simp only [postTest, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ht.2
  exact ⟨ht.1, Part.dom_iff_mem.mpr ⟨v, Code.evaln_sound hv⟩⟩

theorem postPsi_dom {e x : ℕ} (hx : x ∈ Friedberg.W e) (h2 : 2 * e < x) :
    (postPsi e).Dom := by
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hx
  obtain ⟨s, hs⟩ := Code.evaln_complete.mp hv
  have ht : postTest e (Nat.pair x s) = true := by
    have his : (Code.evaln s (Code.ofNatCode e) x).isSome = true :=
      Option.isSome_iff_exists.mpr ⟨v, Option.mem_def.mp hs⟩
    simp [postTest, h2, his]
  change (Nat.rfind fun k => (Part.some (postTest e k) : Part Bool)).Dom
  exact (rfind_some_dom _).mpr ⟨_, ht⟩

theorem postS_re : REPred postS :=
  (re_iff_range_partrec postS).mpr ⟨postPsi, postPsi_partrec, fun _ => Iff.rfl⟩

theorem postS_card (n : ℕ) :
    (by classical exact ((Finset.range (2 * n)).filter postS).card ≤ n) := by
  classical
  let ch : ℕ → ℕ := fun y => if h : postS y then Classical.choose h else 0
  have hch (y : ℕ) (h : postS y) : y ∈ postPsi (ch y) := by
    simpa only [ch, dite_eq_left h] using Classical.choose_spec h
  calc
    _ ≤ (Finset.range n).card := by
      apply Finset.card_le_card_of_injOn ch
      · intro y hy
        have hy' := Finset.mem_filter.mp hy
        have hbound := (postPsi_spec (hch y hy'.2)).1
        have hybound : y < 2 * n := Finset.mem_range.mp hy'.1
        change ch y ∈ Finset.range n
        rw [Finset.mem_range]
        omega
      · intro x hx y hy hxy
        have h1 := hch x (Finset.mem_filter.mp hx).2
        have h2 := hch y (Finset.mem_filter.mp hy).2
        rw [← hxy] at h2
        exact Part.mem_unique h1 h2
    _ = n := Finset.card_range n

theorem postS_coinfinite : {x | ¬ postS x}.Infinite := by
  classical
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  have hsub : Finset.Ico (N + 1) (2 * (N + 2)) ⊆
      (Finset.range (2 * (N + 2))).filter postS := by
    intro x hx
    have hb := Finset.mem_Ico.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hb.2, ?_⟩
    by_contra hn
    have hbound := hN (show x ∈ {x | ¬ postS x} from hn)
    omega
  have hc := Finset.card_le_card hsub
  have hs := postS_card (N + 2)
  simp only [Nat.card_Ico] at hc
  omega

theorem postS_meets (e : ℕ) (he : (Friedberg.W e).Infinite) :
    ∃ x ∈ Friedberg.W e, postS x := by
  obtain ⟨x, hx, hgt⟩ := he.exists_gt (2 * e)
  have hd := postPsi_dom hx hgt
  exact ⟨(postPsi e).get hd, (postPsi_spec (Part.get_mem hd)).2, e, Part.get_mem hd⟩

theorem postS_simple : Simple postS := ⟨postS_re, postS_coinfinite, postS_meets⟩

theorem simple_not_computable {p : ℕ → Prop} (hp : Simple p) : ¬ ComputablePred p := by
  intro hc
  obtain ⟨e, he⟩ := Friedberg.REPred_exists_W (ComputablePred.not hc).to_re
  have hW : Friedberg.W e = {x | ¬ p x} := Set.ext he
  obtain ⟨x, hx, hpx⟩ := hp.2.2 e (hW ▸ hp.2.1)
  exact ((he x).mp hx) hpx

def Productive (P : ℕ → Prop) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧
    ∀ e, (∀ x, x ∈ Friedberg.W e → P x) → P (f e) ∧ f e ∉ Friedberg.W e

def Creative (C : ℕ → Prop) : Prop := REPred C ∧ Productive (fun x => ¬ C x)

theorem K_compl_productive : Productive (fun x => ¬ KPComplete.ordinaryK x) := by
  refine ⟨id, Computable.id, fun e h => ?_⟩
  have hne : ¬ KPComplete.ordinaryK e := fun hk => h e hk hk
  exact ⟨hne, hne⟩

theorem K_creative : Creative KPComplete.ordinaryK := ⟨K_re, K_compl_productive⟩

theorem exists_code_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ cf : Code, cf.eval = fun n => Part.some (f n) :=
  Code.exists_code.mp (Partrec.nat_iff.mp hf.partrec)

theorem exists_precomp_code {f : ℕ → ℕ} (hf : Computable f) :
    ∃ cp : Code, ∀ e x, cp.eval (Nat.pair e x) = (Code.ofNatCode e).eval (f x) := by
  have h : Partrec (fun z : ℕ =>
      (Code.ofNatCode (Nat.unpair z).1).eval (f (Nat.unpair z).2)) :=
    Code.eval_part.comp
      (primrec_ofNatCode.to_comp.comp (Computable.fst.comp Computable.unpair))
      (hf.comp (Computable.snd.comp Computable.unpair))
  obtain ⟨cp, hcp⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
  exact ⟨cp, fun e x => by rw [hcp]; simp⟩

theorem mem_W_curry {cp : Code} {f : ℕ → ℕ}
    (hcp : ∀ e x, cp.eval (Nat.pair e x) = (Code.ofNatCode e).eval (f x)) (e x : ℕ) :
    x ∈ Friedberg.W (Encodable.encode (cp.curry e)) ↔ f x ∈ Friedberg.W e := by
  change ((Code.ofNatCode (Encodable.encode (cp.curry e))).eval x).Dom ↔
    ((Code.ofNatCode e).eval (f x)).Dom
  rw [code_roundtrip, Code.eval_curry, hcp]

theorem productive_of_m {A B : ℕ → Prop} (hAB : ManyOneReducible A B)
    (hA : Productive (fun x => ¬ A x)) : Productive (fun x => ¬ B x) := by
  obtain ⟨f, hf, hfAB⟩ := hAB
  obtain ⟨p, hp, hpP⟩ := hA
  obtain ⟨cp, hcp⟩ := exists_precomp_code hf
  let g : ℕ → ℕ := fun e => Encodable.encode (cp.curry e)
  have hg : Computable g :=
    (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const cp) Primrec.id)).to_comp
  refine ⟨fun e => f (p (g e)), hf.comp (hp.comp hg), fun e he => ?_⟩
  have hsub : ∀ x, x ∈ Friedberg.W (g e) → ¬ A x := fun x hx hAx =>
    he (f x) ((mem_W_curry hcp e x).mp hx) ((hfAB x).mp hAx)
  obtain ⟨h1, h2⟩ := hpP (g e) hsub
  exact ⟨fun hB => h1 ((hfAB _).mpr hB), fun hm =>
    h2 ((mem_W_curry hcp e _).mpr hm)⟩

theorem creative_of_K_le {C : ℕ → Prop} (hC : REPred C)
    (h : ManyOneReducible KPComplete.ordinaryK C) : Creative C :=
  ⟨hC, productive_of_m h K_compl_productive⟩

theorem exists_empty_code : ∃ c0 : Code, c0.eval = fun _ => Part.none :=
  Code.exists_code.mp (Partrec.nat_iff.mp Partrec.none)

theorem exists_ins_code : ∃ ci : Code, ∀ e y x,
    ci.eval (Nat.pair (Nat.pair e y) x) =
      if x = y then Part.some 0 else (Code.ofNatCode e).eval x := by
  let e : ℕ → ℕ := fun z => (Nat.unpair (Nat.unpair z).1).1
  let y : ℕ → ℕ := fun z => (Nat.unpair (Nat.unpair z).1).2
  let x : ℕ → ℕ := fun z => (Nat.unpair z).2
  have hu : Primrec (fun z : ℕ => Nat.unpair z) := Primrec.unpair
  have hi : Primrec (fun z : ℕ => Nat.unpair (Nat.unpair z).1) :=
    Primrec.unpair.comp (Primrec.fst.comp hu)
  have he : Primrec e := Primrec.fst.comp hi
  have hy : Primrec y := Primrec.snd.comp hi
  have hx : Primrec x := Primrec.snd.comp hu
  have hc : Computable (fun z => decide (x z = y z)) := (Primrec.eq.comp hx hy).decide.to_comp
  have hv : Partrec (fun z => (Code.ofNatCode (e z)).eval (x z)) :=
    Code.eval_part.comp (primrec_ofNatCode.to_comp.comp he.to_comp) hx.to_comp
  have hf := Partrec.cond hc (Partrec.const' (Part.some 0)) hv
  obtain ⟨ci, hci⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  refine ⟨ci, fun a b c => ?_⟩
  rw [hci]
  simp [e, y, x]

def ins (ci : Code) (e y : ℕ) : ℕ := Encodable.encode (ci.curry (Nat.pair e y))

theorem ins_spec {ci : Code} (hci : ∀ e y x,
    ci.eval (Nat.pair (Nat.pair e y) x) =
      if x = y then Part.some 0 else (Code.ofNatCode e).eval x) (e y x : ℕ) :
    x ∈ Friedberg.W (ins ci e y) ↔ x = y ∨ x ∈ Friedberg.W e := by
  change ((Code.ofNatCode (Encodable.encode _)).eval x).Dom ↔ _
  rw [code_roundtrip, Code.eval_curry, hci]
  by_cases hxy : x = y <;> simp [hxy, Friedberg.W]

theorem ins_computable (ci : Code) : Computable₂ (ins ci) :=
  (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const ci)
    (Primrec₂.natPair.comp Primrec.fst Primrec.snd))).to_comp.to₂

def prodSeq (c0 ci : Code) (pf : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (Encodable.encode c0) (fun _ v => ins ci v (pf v)) n

theorem prodSeq_computable (c0 ci : Code) {pf : ℕ → ℕ} (hpf : Computable pf) :
    Computable (prodSeq c0 ci pf) := by
  have hu : Computable (fun z : ℕ × (ℕ × ℕ) =>
      ins ci z.2.2 (pf z.2.2)) :=
    (ins_computable ci).comp (Computable.snd.comp Computable.snd)
      (hpf.comp (Computable.snd.comp Computable.snd))
  exact (Computable.nat_rec Computable.id (Computable.const (Encodable.encode c0))
    hu.to₂).of_eq (fun _ => rfl)

theorem prodSeq_W (c0 ci : Code) (pf : ℕ → ℕ)
    (hc0 : c0.eval = fun _ => Part.none)
    (hci : ∀ e y x, ci.eval (Nat.pair (Nat.pair e y) x) =
      if x = y then Part.some 0 else (Code.ofNatCode e).eval x) :
    ∀ n x, x ∈ Friedberg.W (prodSeq c0 ci pf n) ↔
      ∃ k < n, x = pf (prodSeq c0 ci pf k) := by
  intro n
  induction n with
  | zero =>
    intro x
    change ((Code.ofNatCode (Encodable.encode c0)).eval x).Dom ↔ _
    rw [code_roundtrip, hc0]
    simp
  | succ n ih =>
    intro x
    change x ∈ Friedberg.W (ins ci (prodSeq c0 ci pf n) (pf (prodSeq c0 ci pf n))) ↔ _
    rw [ins_spec hci, ih]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      by_cases he : k = n
      · left; simpa [he] using h
      · right; exact ⟨k, by omega, h⟩

theorem productive_infinite_re {P : ℕ → Prop} (hP : Productive P) :
    ∃ R : ℕ → Prop, REPred R ∧ (∀ x, R x → P x) ∧ {x | R x}.Infinite := by
  obtain ⟨pf, hpf, hprod⟩ := hP
  obtain ⟨c0, hc0⟩ := exists_empty_code
  obtain ⟨ci, hci⟩ := exists_ins_code
  let seq := prodSeq c0 ci pf
  have hW : ∀ n x, x ∈ Friedberg.W (seq n) ↔ ∃ k < n, x = pf (seq k) :=
    prodSeq_W c0 ci pf hc0 hci
  have hall : ∀ n, ∀ k < n, P (pf (seq k)) := by
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      have hsub : ∀ x, x ∈ Friedberg.W (seq n) → P x := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := (hW n x).mp hx
        exact ih k hk
      have hn := (hprod (seq n) hsub).1
      intro k hk
      by_cases he : k = n
      · simpa [he] using hn
      · exact ih k (by omega)
  have hnew (n : ℕ) : pf (seq n) ∉ Friedberg.W (seq n) := by
    apply (hprod (seq n) ?_).2
    intro x hx
    obtain ⟨k, hk, rfl⟩ := (hW n x).mp hx
    exact hall n k hk
  have hinj : Function.Injective (fun n => pf (seq n)) := by
    intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hnew j ((hW j _).mpr ⟨i, h, hij.symm⟩)
    · exact hnew i ((hW i _).mpr ⟨j, h, hij⟩)
  refine ⟨fun x => ∃ n, pf (seq n) = x, ?_, ?_, ?_⟩
  · exact (re_iff_empty_or_range _).mpr
      (Or.inr ⟨fun n => pf (seq n), hpf.comp (prodSeq_computable c0 ci hpf), fun _ => Iff.rfl⟩)
  · rintro x ⟨n, rfl⟩
    exact hall (n + 1) n (Nat.lt_succ_self n)
  · exact Set.infinite_range_of_injective hinj

theorem simple_not_creative {S : ℕ → Prop} (hS : Simple S) : ¬ Creative S := by
  rintro ⟨_, hprod⟩
  obtain ⟨R, hR, hRP, hRinf⟩ := productive_infinite_re hprod
  obtain ⟨e, he⟩ := Friedberg.REPred_exists_W hR
  have hWe : Friedberg.W e = {x | R x} := Set.ext he
  obtain ⟨x, hx, hSx⟩ := hS.2.2 e (hWe ▸ hRinf)
  exact hRP x ((he x).mp hx) hSx

theorem simple_not_K_le {S : ℕ → Prop} (hS : Simple S) :
    ¬ ManyOneReducible KPComplete.ordinaryK S :=
  fun h => simple_not_creative hS (creative_of_K_le hS.1 h)

theorem post_simple_set : ∃ S : ℕ → Prop,
    REPred S ∧ ¬ ComputablePred S ∧ ¬ ManyOneReducible KPComplete.ordinaryK S :=
  ⟨postS, postS_re, simple_not_computable postS_simple, simple_not_K_le postS_simple⟩

def Kst (s n : ℕ) : Bool := (Code.evaln s (Code.ofNatCode n) n).isSome

theorem Kst_primrec : Primrec₂ Kst :=
  Primrec.option_isSome.comp (Code.primrec_evaln.comp
    ((Primrec.fst.pair (primrec_ofNatCode.comp Primrec.snd)).pair Primrec.snd))

theorem Kst_mono {s t n : ℕ} (h : s ≤ t) (hs : Kst s n = true) : Kst t n = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  exact Option.isSome_iff_exists.mpr ⟨v, Code.evaln_mono h hv⟩

theorem Kst_sound {s n : ℕ} (h : Kst s n = true) : ordinaryKOracle n = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  exact (ordinaryKOracle_spec n).mp (Part.dom_iff_mem.mpr ⟨v, Code.evaln_sound hv⟩)

theorem Kst_complete {n : ℕ} (h : ordinaryKOracle n = true) : ∃ s, Kst s n = true := by
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp ((ordinaryKOracle_spec n).mpr h)
  obtain ⟨s, hs⟩ := Code.evaln_complete.mp hv
  exact ⟨s, Option.isSome_iff_exists.mpr ⟨v, hs⟩⟩

theorem Kst_stable (u : ℕ) :
    ∃ T, ∀ s, T ≤ s → ∀ i, i < u → Kst s i = ordinaryKOracle i := by
  induction u with
  | zero => exact ⟨0, fun _ _ _ h => by omega⟩
  | succ u ih =>
    obtain ⟨T, hT⟩ := ih
    cases hK : ordinaryKOracle u with
    | false =>
      refine ⟨T, fun s hs i hi => ?_⟩
      by_cases hiu : i = u
      · subst i
        cases hk : Kst s u with
        | false => exact hK.symm
        | true => have := Kst_sound hk; simp [hK] at this
      · exact hT s hs i (by omega)
    | true =>
      obtain ⟨s1, hs1⟩ := Kst_complete hK
      refine ⟨max T s1, fun s hs i hi => ?_⟩
      by_cases hiu : i = u
      · subst i
        rw [hK]
        exact Kst_mono (le_trans (le_max_right T s1) hs) hs1
      · exact hT s (le_trans (le_max_left T s1) hs) i (by omega)

def limStr (s L : ℕ) : List Bool := (List.range L).map (Kst s)

def limPred (reader : Code) (e x s k : ℕ) : Bool :=
  (run reader e (limStr s (Nat.unpair k).1) x (Nat.unpair k).2).isSome

def limOut (reader : Code) (e x s : ℕ) : Option ℕ :=
  ((List.range (s + 1)).find? (limPred reader e x s)).bind
    (fun k => run reader e (limStr s (Nat.unpair k).1) x (Nat.unpair k).2)

def limG (reader : Code) (e x s : ℕ) : Bool := decide (limOut reader e x s = some 1)

theorem limStr_primrec : Primrec₂ limStr := by
  have hr : Primrec (fun a : ℕ × ℕ => List.range a.2) :=
    Primrec.list_range.comp Primrec.snd
  have hk : Primrec₂ (fun a : ℕ × ℕ => Kst a.1) :=
    Kst_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.list_map hr hk

theorem limRun_primrec (reader : Code) (e : ℕ) :
    Primrec₂ (fun a : ℕ × ℕ => fun k =>
      run reader e (limStr a.2 (Nat.unpair k).1) a.1 (Nat.unpair k).2) := by
  have hk : Primrec (fun z : (ℕ × ℕ) × ℕ => Nat.unpair z.2) :=
    Primrec.unpair.comp Primrec.snd
  have hp := limStr_primrec.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp hk)
  have hargs : Primrec (fun z : (ℕ × ℕ) × ℕ =>
      (((e, limStr z.1.2 (Nat.unpair z.2).1), z.1.1), (Nat.unpair z.2).2)) :=
    (((Primrec.const e).pair hp).pair (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp hk)
  exact (runOn_primrec reader).comp hargs

theorem limG_computable (reader : Code) (e : ℕ) : Computable₂ (limG reader e) := by
  have hr := limRun_primrec reader e
  have hp : Primrec₂ (fun a : ℕ × ℕ => limPred reader e a.1 a.2) :=
    Primrec.option_isSome.comp hr
  have hfind := Friedberg.primrec_find?_range (Primrec.succ.comp Primrec.snd) hp
  have hout : Primrec (fun a : ℕ × ℕ => limOut reader e a.1 a.2) :=
    Primrec.option_bind hfind hr
  exact (Primrec.eq.comp hout (Primrec.const (some 1))).decide.to_comp.to₂

theorem limStr_stable {s L u : ℕ}
    (h : ∀ i, i < u → Kst s i = ordinaryKOracle i) (hL : L ≤ u) :
    limStr s L = (List.range L).map ordinaryKOracle := by
  unfold limStr
  apply List.map_congr_left
  intro i hi
  exact h i (lt_of_lt_of_le (List.mem_range.mp hi) hL)

theorem limit_of_le_K (X : ℕ → Bool) (h : TuringReducible (chi X) ordinaryKPF) :
    ∃ g : ℕ → ℕ → Bool, Computable₂ g ∧ ∀ x, ∃ s0, ∀ s, s0 ≤ s → g x s = X x := by
  obtain ⟨reader, hreader⟩ := reader_exists
  obtain ⟨c, hc⟩ := coverage ordinaryKPF (RecursiveIn.iff_nat.mp h)
  let e := Encodable.encode c
  refine ⟨limG reader e, limG_computable reader e, fun x => ?_⟩
  have htotal : bitNat (X x) ∈ oeval (chi ordinaryKOracle) (Code.ofNatCode e) x := by
    change bitNat (X x) ∈ oeval ordinaryKPF (Code.ofNatCode (Encodable.encode c)) x
    rw [code_roundtrip, hc]
    simp [chi]
  obtain ⟨p, _, hag, hfin⟩ := finite_complete (n := 0) htotal
  obtain ⟨fuel, hfuel⟩ := (run_spec reader hreader e p x _).mp hfin
  have hp := prefix_eq_of_agrees hag
  let kstar := Nat.pair p.length fuel
  obtain ⟨T, hT⟩ := Kst_stable kstar
  refine ⟨max T kstar, fun s hs => ?_⟩
  have hstr (L : ℕ) (hL : L ≤ kstar) :
      limStr s L = (List.range L).map ordinaryKOracle :=
    limStr_stable (hT s (le_trans (le_max_left T kstar) hs)) hL
  have hpred : limPred reader e x s kstar = true := by
    have hlen : p.length ≤ kstar := Nat.left_le_pair _ _
    simp only [limPred, kstar, Nat.unpair_pair]
    rw [hstr p.length hlen, ← hp, hfuel]
    rfl
  have hlt : kstar < s + 1 := by
    have := le_trans (le_max_right T kstar) hs
    omega
  obtain ⟨k, hk, hkle⟩ := find?_range_le hlt hpred
  have hkp := (find?_range_spec hk).1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hkp
  have hrun : run reader e ((List.range (Nat.unpair k).1).map ordinaryKOracle)
      x (Nat.unpair k).2 = some v := by
    rw [← hstr _ (le_trans (Nat.unpair_left_le k) hkle)]
    exact hv
  have hmem := (run_spec reader hreader e _ x v).mpr ⟨_, hrun⟩
  have hval := finite_sound hmem (agrees_range ordinaryKOracle _)
  have hvX : v = bitNat (X x) := Part.mem_unique hval htotal
  have hout : limOut reader e x s = some (bitNat (X x)) := by
    simp [limOut, hk, hv, hvX]
  cases hx : X x <;> simp [limG, hout, bitNat, hx]

def unstable (g : ℕ → ℕ → Bool) (k : ℕ) : Prop :=
  ∃ t, (Nat.unpair k).2 ≤ t ∧ g (Nat.unpair k).1 t ≠ g (Nat.unpair k).1 (Nat.unpair k).2

theorem unstable_re (g : ℕ → ℕ → Bool) (hg : Computable₂ g) : REPred (unstable g) := by
  let q : ℕ → ℕ → Bool := fun k t => decide ((Nat.unpair k).2 ≤ t) &&
    !(g (Nat.unpair k).1 t == g (Nat.unpair k).1 (Nat.unpair k).2)
  have hu : Primrec (fun z : ℕ × ℕ => Nat.unpair z.1) :=
    Primrec.unpair.comp Primrec.fst
  have hleft := (Primrec.fst.comp hu).to_comp
  have htime := (Primrec.snd.comp hu).to_comp
  have hle : Computable (fun z : ℕ × ℕ => decide ((Nat.unpair z.1).2 ≤ z.2)) :=
    (Primrec.nat_le.comp (Primrec.snd.comp hu) Primrec.snd).decide.to_comp
  have hg1 := hg.comp hleft Computable.snd
  have hg2 := hg.comp hleft htime
  have hq : Computable₂ q :=
    (Primrec.and.to_comp.comp hle
      (Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp hg1 hg2))).to₂
  apply (re_iff_sigma1 _).mpr
  refine ⟨q, hq, fun k => ?_⟩
  simp [unstable, q]

theorem le_K_of_limit (X : ℕ → Bool) (g : ℕ → ℕ → Bool) (hg : Computable₂ g)
    (hlim : ∀ x, ∃ s0, ∀ s, s0 ≤ s → g x s = X x) :
    TuringReducible (chi X) ordinaryKPF := by
  obtain ⟨fD, hfD, _, hfDspec⟩ := K_complete (unstable g) (unstable_re g hg)
  let q : ℕ → ℕ → Bool := fun x s =>
    decide (bitNat (ordinaryKOracle (fD (Nat.pair x s))) = 0)
  have hq (x s : ℕ) : q x s = true ↔ ∀ t, s ≤ t → g x t = g x s := by
    have he := (hfDspec (Nat.pair x s)).trans (ordinaryKOracle_spec _)
    cases hb : ordinaryKOracle (fD (Nat.pair x s)) <;>
      simp_all [q, bitNat, unstable]
  have htest : TotIn {ordinaryKPF} (fun w => bitNat (ordinaryKOracle (fD w))) :=
    totIn_comp ordinaryKPF_totIn (computable_totIn hfD)
  have hsearch : Nat.RecursiveIn {ordinaryKPF}
      (fun x => Nat.rfind fun s => (Part.some (q x s) : Part Bool)) := by
    apply Nat.RecursiveIn.of_eq (Nat.RecursiveIn.rfind htest)
    intro x
    apply congrArg Nat.rfind
    funext s
    exact map_decide_some _
  have hdom (x : ℕ) : (Nat.rfind fun s => (Part.some (q x s) : Part Bool)).Dom := by
    obtain ⟨s0, hs0⟩ := hlim x
    apply (rfind_some_dom _).mpr
    refine ⟨s0, (hq x s0).mpr ?_⟩
    intro t ht
    rw [hs0 t ht, hs0 s0 le_rfl]
  let select : ℕ → ℕ := fun x => (Nat.rfind fun s =>
    (Part.some (q x s) : Part Bool)).get (hdom x)
  have hselect : TotIn {ordinaryKPF} select :=
    Nat.RecursiveIn.of_eq_tot hsearch (fun x => Part.get_mem (hdom x))
  have hstable (x : ℕ) : ∀ t, select x ≤ t → g x t = g x (select x) :=
    (hq x (select x)).mp (rfind_some_mem (Part.get_mem (hdom x)))
  have hval (x : ℕ) : g x (select x) = X x := by
    obtain ⟨s0, hs0⟩ := hlim x
    calc
      g x (select x) = g x (max (select x) s0) :=
        (hstable x _ (le_max_left _ _)).symm
      _ = X x := hs0 _ (le_max_right _ _)
  have hbit : Computable (fun w : ℕ => bitNat (g (Nat.unpair w).1 (Nat.unpair w).2)) :=
    (Primrec.dom_bool bitNat).to_comp.comp
      (hg.comp (Primrec.fst.comp Primrec.unpair).to_comp (Primrec.snd.comp Primrec.unpair).to_comp)
  have hout := totIn_comp (computable_totIn (O := {ordinaryKPF}) hbit)
    (totIn_pair (computable_totIn Primrec.id.to_comp) hselect)
  apply RecursiveIn.iff_nat.mpr
  apply Nat.RecursiveIn.of_eq hout
  intro x
  simp [chi, hval]

theorem limit_lemma (X : ℕ → Bool) : TuringReducible (chi X) ordinaryKPF ↔
    ∃ g : ℕ → ℕ → Bool, Computable₂ g ∧ ∀ x, ∃ s0, ∀ s, s0 ≤ s → g x s = X x :=
  ⟨limit_of_le_K X, fun ⟨g, hg, hl⟩ => le_K_of_limit X g hg hl⟩

theorem limit_lemma_jump (X : ℕ → Bool) :
    TuringReducible (chi X) (chi (jump fun _ => false)) ↔
      ∃ g : ℕ → ℕ → Bool, Computable₂ g ∧ ∀ x, ∃ s0, ∀ s, s0 ≤ s → g x s = X x := by
  rw [← limit_lemma]
  exact ⟨fun h => h.trans jump_empty_equiv.1, fun h => h.trans jump_empty_equiv.2⟩

def REIn (O : Set PF) (p : ℕ → Prop) : Prop :=
  ∃ f : PF, Nat.RecursiveIn O f ∧ ∀ n, p n ↔ (f n).Dom

def innerArg (z k : ℕ) : ℕ := Nat.pair (Nat.unpair z).1 ((Nat.unpair z).2 + k)

theorem innerArg_primrec : Primrec₂ innerArg :=
  Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
    (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd)

theorem shifted_eq (F : PF) (z : ℕ) :
    shifted F z =
      (Nat.rfind fun k => (fun v => decide (v = 0)) <$> F (innerArg z k)).map
        (fun k => (Nat.unpair z).2 + k) := by
  rcases hz : Nat.unpair z with ⟨a, m⟩
  simp only [shifted, innerArg, hz]

theorem shifted_recursiveIn {O : Set PF} {F : PF} (hF : Nat.RecursiveIn O F) :
    Nat.RecursiveIn O (shifted F) := by
  have hA : Computable (fun w : ℕ => innerArg (Nat.unpair w).1 (Nat.unpair w).2) :=
    (innerArg_primrec.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair)).to_comp
  have h1 : Nat.RecursiveIn O (fun w => F (innerArg (Nat.unpair w).1 (Nat.unpair w).2)) :=
    Nat.RecursiveIn.of_eq (Nat.RecursiveIn.comp hF (computable_totIn hA))
      (fun _ => by simp)
  have h2 := Nat.RecursiveIn.rfind h1
  have h2' : Nat.RecursiveIn O
      (fun z => Nat.rfind fun k => (fun v => decide (v = 0)) <$> F (innerArg z k)) :=
    Nat.RecursiveIn.of_eq h2 (fun _ => by simp only [Nat.unpair_pair])
  have h3 := Nat.RecursiveIn.pair (computable_totIn (O := O) Primrec.id.to_comp) h2'
  have hB : Computable (fun u : ℕ =>
      (Nat.unpair (Nat.unpair u).1).2 + (Nat.unpair u).2) :=
    (Primrec.nat_add.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec.snd.comp Primrec.unpair)).to_comp
  have h4 := Nat.RecursiveIn.comp (computable_totIn (O := O) hB) h3
  apply Nat.RecursiveIn.of_eq h4
  intro z
  rw [shifted_eq]
  apply Part.ext
  intro v
  simp [Seq.seq, Part.mem_bind_iff, Part.mem_map_iff, eq_comm]

theorem oeval_recursiveIn (Q : PF) (c : Code) : Nat.RecursiveIn {Q} (oeval Q c) := by
  induction c with
  | zero => exact Nat.RecursiveIn.zero
  | succ => exact Nat.RecursiveIn.succ
  | left => exact Nat.RecursiveIn.left
  | right => exact Nat.RecursiveIn.right
  | pair c d hc hd =>
    apply Nat.RecursiveIn.of_eq (Nat.RecursiveIn.pair hc hd)
    intro x
    change Nat.pair <$> oeval Q c x <*> oeval Q d x =
      ((oeval Q c x).bind fun u => (oeval Q d x).bind fun v => Part.some (Nat.pair u v))
    exact (pair_part _ _).symm
  | comp c d hc hd => exact Nat.RecursiveIn.of_eq (Nat.RecursiveIn.comp hc hd) (fun _ => rfl)
  | prec c d hc hd =>
    apply Nat.RecursiveIn.of_eq (Nat.RecursiveIn.prec hc hd)
    intro z
    rw [oeval_prec]
    rcases hz : Nat.unpair z with ⟨a, n⟩
    simp [pprec, hz]
  | rfind' c hc =>
    by_cases h : c.encodeCode = 0
    · have he : oeval Q (Code.rfind' c) = Q := by funext z; simp [oeval, h]
      rw [he]
      exact Nat.RecursiveIn.oracle Q (Set.mem_singleton Q)
    · have he : oeval Q (Code.rfind' c) = shifted (oeval Q c) := by
        funext z
        simp [oeval, h]
      rw [he]
      exact shifted_recursiveIn hc

theorem recursiveIn_iff_oeval (Q g : PF) :
    Nat.RecursiveIn {Q} g ↔ ∃ c : Code, oeval Q c = g :=
  ⟨coverage Q, fun ⟨c, hc⟩ => hc ▸ oeval_recursiveIn Q c⟩

def prefixNat (X : ℕ → Bool) (L : ℕ) : ℕ := Encodable.encode ((List.range L).map X)

def appendCode (w : ℕ) : ℕ :=
  Encodable.encode ((Encodable.decode (α := List Bool) (Nat.unpair (Nat.unpair w).1).2).getD []
    ++ [decide ((Nat.unpair w).2 = 1)])

theorem appendCode_primrec : Primrec appendCode := by
  have hu : Primrec (fun w : ℕ => Nat.unpair w) := Primrec.unpair
  have hi : Primrec (fun w : ℕ => Nat.unpair (Nat.unpair w).1) :=
    Primrec.unpair.comp (Primrec.fst.comp hu)
  have hl := Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp hi))
    (Primrec.const ([] : List Bool))
  have hb := (Primrec.eq.comp (Primrec.snd.comp hu) (Primrec.const 1)).decide
  exact Primrec.encode.comp (Primrec.list_append.comp hl
    (Primrec.list_cons.comp hb (Primrec.const ([] : List Bool))))

def prefixUpd (X : ℕ → Bool) (z : ℕ) : ℕ :=
  appendCode (Nat.pair z (bitNat (X (Nat.unpair z).1)))

theorem prefixNat_iter (X : ℕ → Bool) (L : ℕ) :
    iterateNat (Encodable.encode ([] : List Bool)) (prefixUpd X) L = prefixNat X L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [iterateNat, ih]
    simp only [prefixUpd, appendCode, prefixNat, Nat.unpair_pair, Encodable.encodek,
      Option.getD_some, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    cases X L <;> rfl

theorem prefixNat_totIn (X : ℕ → Bool) : TotIn {chi X} (prefixNat X) := by
  have hin : TotIn {chi X} (fun z => Nat.pair z (bitNat (X (Nat.unpair z).1))) :=
    totIn_pair (computable_totIn Primrec.id.to_comp)
      (totIn_comp (oracle_totIn X) (computable_totIn (Primrec.fst.comp Primrec.unpair).to_comp))
  have hu : TotIn {chi X} (prefixUpd X) := by
    change TotIn {chi X} (fun z => appendCode (Nat.pair z (bitNat (X (Nat.unpair z).1))))
    exact totIn_comp (computable_totIn appendCode_primrec.to_comp) hin
  have ht := iterate_totIn (O := {chi X}) (Encodable.encode ([] : List Bool)) hu
  exact Nat.RecursiveIn.of_eq ht (fun L => by rw [prefixNat_iter])

theorem jump_iff_run {reader : Code}
    (hreader : reader.eval = fun z => (readOpt z : Part ℕ)) (X : ℕ → Bool) (n : ℕ) :
    jump X n = true ↔ ∃ L f, (run reader n ((List.range L).map X) n f).isSome = true := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((jump_spec X n).mp h)
    obtain ⟨p, _, hag, hfin⟩ := finite_complete (n := 0) hy
    obtain ⟨f, hf⟩ := (run_spec reader hreader n p n y).mp hfin
    refine ⟨p.length, f, ?_⟩
    rw [← prefix_eq_of_agrees hag, hf]
    rfl
  · rintro ⟨L, f, h⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
    have hfin := (run_spec reader hreader n _ n y).mpr ⟨f, hy⟩
    exact (jump_spec X n).mpr (Part.dom_iff_mem.mpr ⟨y, finite_sound hfin (agrees_range X L)⟩)

def jumpRunPost (reader : Code) (v : ℕ) : ℕ :=
  bif (runOn reader
    ((((Nat.unpair (Nat.unpair v).1).1,
      (Encodable.decode (α := List Bool) (Nat.unpair v).2).getD []),
      (Nat.unpair (Nat.unpair v).1).1),
      (Nat.unpair (Nat.unpair (Nat.unpair v).1).2).2)).isSome then 0 else 1

theorem jumpRunPost_computable (reader : Code) : Computable (jumpRunPost reader) := by
  have hu : Primrec (fun v : ℕ => Nat.unpair v) := Primrec.unpair
  have hi : Primrec (fun v : ℕ => Nat.unpair (Nat.unpair v).1) :=
    Primrec.unpair.comp (Primrec.fst.comp hu)
  have hk : Primrec (fun v : ℕ => Nat.unpair (Nat.unpair (Nat.unpair v).1).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hi)
  have hn := Primrec.fst.comp hi
  have hp := Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp hu))
    (Primrec.const ([] : List Bool))
  have args := ((hn.pair hp).pair hn).pair (Primrec.snd.comp hk)
  have ht := Primrec.option_isSome.comp ((runOn_primrec reader).comp args)
  exact (Primrec.cond ht (Primrec.const 0) (Primrec.const 1)).to_comp

theorem jump_reIn (X : ℕ → Bool) : REIn {chi X} (fun n => jump X n = true) := by
  obtain ⟨reader, hreader⟩ := reader_exists
  have hlen : Computable (fun w : ℕ => (Nat.unpair (Nat.unpair w).2).1) :=
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).to_comp
  have hin : TotIn {chi X} (fun w =>
      Nat.pair w (prefixNat X (Nat.unpair (Nat.unpair w).2).1)) :=
    totIn_pair (computable_totIn Primrec.id.to_comp)
      (totIn_comp (prefixNat_totIn X) (computable_totIn hlen))
  have ht := totIn_comp (computable_totIn (jumpRunPost_computable reader)) hin
  refine ⟨_, Nat.RecursiveIn.rfind ht, fun n => ?_⟩
  simp only [map_decide_some, rfind_some_dom]
  rw [jump_iff_run hreader X n]
  constructor
  · rintro ⟨L, f, h⟩
    refine ⟨Nat.pair L f, ?_⟩
    simp [jumpRunPost, runOn, prefixNat, h]
  · rintro ⟨k, hk⟩
    refine ⟨(Nat.unpair k).1, (Nat.unpair k).2, ?_⟩
    cases hr : run reader n ((List.range (Nat.unpair k).1).map X) n (Nat.unpair k).2 <;>
      simp [jumpRunPost, runOn, prefixNat, hr] at hk ⊢

theorem reIn_iff_le1_jump (X : ℕ → Bool) (p : ℕ → Prop) :
    REIn {chi X} p ↔ OneOneReducible p (fun n => jump X n = true) := by
  constructor
  · rintro ⟨f, hf, hpf⟩
    obtain ⟨c, hc⟩ := coverage (chi X) hf
    refine ⟨haltIndex c, (primrec_haltIndex c).to_comp, haltIndex_injective c, fun n => ?_⟩
    change p n ↔ jump X (haltIndex c n) = true
    rw [hpf, jump_spec]
    change (f n).Dom ↔ (oeval (chi X)
      (Code.ofNatCode (Encodable.encode (Code.comp c (Code.const n)))) (haltIndex c n)).Dom
    rw [code_roundtrip, oeval_comp_const, hc]
  · rintro ⟨g, hg, _, hpg⟩
    obtain ⟨F, hF, hFj⟩ := jump_reIn X
    refine ⟨fun n => F (g n),
      Nat.RecursiveIn.of_eq (Nat.RecursiveIn.comp hF (computable_totIn hg))
        (fun n => by simp), fun n => ?_⟩
    rw [hpg, hFj]

end CETheory
-- END PART V

