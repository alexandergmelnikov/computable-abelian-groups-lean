import AbelianCC.CompStructure
import RecTheBasics.Part5_RelativeCE

/-!
# A forth criterion for relative computable categoricity

The algorithm in the paper's proof of Theorem `thm:W`(d) (which the proof of Theorem
`thm:Gomega` applies "verbatim"), proved once in an abstract form.

Setting: a group `G` with finitely many named parameters `params` and generators `gen i`
(`i : ℕ`; for `W` and `G_ω`, `gen i` is the paper's `y_{i+1}`). An element `w` is *admissible
of index `i`* if `c i • w = Σ_k (d i)_k • params_k` (for `W`: `p^{2(i+1)} w = p^{i+1} b`; for
`G_ω`: `p^{2(i+1)} w = p^{i+1} b + a`). Hypotheses:
* `hgen`: each `gen i` is admissible of index `i`;
* `hext` (the extension property): any admissible `w 0, …, w (j-1)` (of indices
  `0, …, j-1`) are the images of `gen 0, …, gen (j-1)` under one automorphism of `G` that fixes
  the parameters;
* a computable copy `e₀` of `G` in which every element comes with computable coordinates:
  natural coefficients `pcp n` and `pcn n` on the parameters (positive and negative parts) and
  `gc n` on `gen 0, gen 1, …`; the computations of `c` and `d` are computable as well.

Conclusion: the expanded structure `(G, params)` is relatively computably categorical.

The proof is the paper's algorithm. Given a copy `e` (in which the parameters sit at
`e⁻¹ params`), stage `s` extends a finite list of admissible elements of the copy: it searches,
relative to the addition table of `e`, for further admissible elements and for coefficients that
put the element `s` of the copy into the span of the parameters and the list. The extension
property guarantees that the search succeeds. In the limit, `gen i ↦ w i` is an automorphism
fixing the parameters, and the resulting isomorphism from `e₀` onto `e` is computable relative to
the addition table of `e`.
-/

open KPComplete

namespace AbelianCC
namespace Forth

/-- relative computability of a function between `Primcodable` types, via codes -/
def RC (O : Set (ℕ →. ℕ)) {α β : Type} [Primcodable α] [Primcodable β] (f : α → β) : Prop :=
  ∃ g : ℕ → ℕ, TotIn O g ∧ ∀ a, g (Encodable.encode a) = Encodable.encode (f a)

variable {O : Set (ℕ →. ℕ)} {α β γ δ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
  [Primcodable δ]

theorem RC.of_computable {f : α → β} (hf : Computable f) : RC O f := by
  have h1 : Computable (fun n : ℕ => ((Encodable.decode (α := α) n).map
      (fun a => Encodable.encode (f a))).getD 0) :=
    Computable.option_getD (Computable.option_map Computable.decode
      ((Computable.encode_iff.2 hf).comp Computable.snd).to₂) (Computable.const 0)
  refine ⟨_, computable_totIn h1, fun a => ?_⟩
  simp

theorem RC.comp {f : β → γ} {g : α → β} (hf : RC O f) (hg : RC O g) :
    RC O (fun a => f (g a)) := by
  obtain ⟨f', hf', hf''⟩ := hf
  obtain ⟨g', hg', hg''⟩ := hg
  exact ⟨_, totIn_comp hf' hg', fun a => by simp [hg'', hf'']⟩

theorem RC.pair {f : α → β} {g : α → γ} (hf : RC O f) (hg : RC O g) :
    RC O (fun a => (f a, g a)) := by
  obtain ⟨f', hf', hf''⟩ := hf
  obtain ⟨g', hg', hg''⟩ := hg
  exact ⟨_, totIn_pair hf' hg', fun a => by simp [hg'', hf'', Encodable.encode_prod_val]⟩


/-- primitive recursion with a parameter -/
def recFn (g : α → β) (h : α × ℕ × β → β) (a : α) : ℕ → β
  | 0 => g a
  | n + 1 => h (a, n, recFn g h a n)

theorem RC.rec {g : α → β} {h : α × ℕ × β → β} (hg : RC O g) (hh : RC O h) :
    RC O (fun p : α × ℕ => recFn g h p.1 p.2) := by
  obtain ⟨g', hg', hg''⟩ := hg
  obtain ⟨h', hh', hh''⟩ := hh
  let F : PF := fun x => Part.some (g' x)
  let H : PF := fun x => Part.some (h' x)
  have hF : Nat.RecursiveIn O F := hg'
  have hH : Nat.RecursiveIn O H := hh'
  have hRec := Nat.RecursiveIn.prec hF hH
  refine ⟨fun z => (Nat.rec (g' (Nat.unpair z).1) (fun y IH => h' (Nat.pair (Nat.unpair z).1
    (Nat.pair y IH))) (Nat.unpair z).2 : ℕ), ?_, ?_⟩
  · apply Nat.RecursiveIn.of_eq hRec
    intro z
    have key : ∀ a n : ℕ, (Nat.rec (motive := fun _ => Part ℕ) (F a)
        (fun y IH => IH.bind (fun i => H (Nat.pair a (Nat.pair y i)))) n) =
        Part.some (Nat.rec (g' a) (fun y IH => h' (Nat.pair a (Nat.pair y IH))) n) := by
      intro a n
      induction n with
      | zero => rfl
      | succ n ih =>
        show (Nat.rec (motive := fun _ => Part ℕ) (F a)
          (fun y IH => IH.bind (fun i => H (Nat.pair a (Nat.pair y i)))) n).bind _ = _
        rw [ih, Part.bind_some]
    rcases hz : Nat.unpair z with ⟨a, n⟩
    simp only [hz]
    exact key a n
  · rintro ⟨a, n⟩
    simp only [Encodable.encode_prod_val, Nat.unpair_pair]
    induction n with
    | zero => simpa [recFn] using hg'' a
    | succ n ih =>
      simp only [recFn]
      have := hh'' (a, n, recFn g h a n)
      simp only [Encodable.encode_prod_val] at this
      rw [← ih] at this
      simpa [Encodable.encode_nat] using this


/-- least witness, `0` if there is none -/
noncomputable def findOr (q : ℕ → Bool) : ℕ := by
  classical
  exact if h : ∃ n, q n = true then Nat.find h else 0

theorem findOr_spec {q : ℕ → Bool} (h : ∃ n, q n = true) :
    q (findOr q) = true ∧ ∀ m < findOr q, q m = false := by
  classical
  have : findOr q = Nat.find h := by simp [findOr, h]
  rw [this]
  refine ⟨Nat.find_spec h, fun m hm => ?_⟩
  have := Nat.find_min h hm
  simpa using this

theorem RC.find {q : α × ℕ → Bool} (hq : RC O q) (hex : ∀ a, ∃ n, q (a, n) = true) :
    RC O (fun a => findOr (fun n => q (a, n))) := by
  have h2 : RC O (fun p : α × ℕ => bif q p then 0 else 1) :=
    (RC.of_computable (f := fun b : Bool => bif b then 0 else 1)
      (Primrec.to_comp (Primrec.cond Primrec.id (Primrec.const 0) (Primrec.const 1)))).comp hq
  obtain ⟨g, hg, hg'⟩ := h2
  -- guard: non-codes are sent to `0`
  let ok : ℕ → Bool := fun x => decide ((Encodable.decode (α := α) x).map Encodable.encode = some x)
  have hok : Primrec ok := by
    have h1 : Primrec (fun x : ℕ => (Encodable.decode (α := α) x).map Encodable.encode) :=
      Primrec.option_map Primrec.decode (Primrec.encode.comp Primrec.snd).to₂
    exact (Primrec.eq.comp h1 (Primrec.option_some.comp Primrec.id)).decide
  let sel : ℕ → ℕ := fun w => bif ok (Nat.unpair (Nat.unpair w).2).1 then (Nat.unpair w).1 else 0
  have hsel : Computable sel := by
    have : Primrec sel :=
      Primrec.cond (hok.comp (Primrec.fst.comp (Primrec.unpair.comp
        (Primrec.snd.comp Primrec.unpair)))) (Primrec.fst.comp Primrec.unpair) (Primrec.const 0)
    exact this.to_comp
  let g2 : ℕ → ℕ := fun z => sel (Nat.pair (g z) z)
  have hg2 : TotIn O g2 :=
    totIn_comp (computable_totIn hsel) (totIn_pair hg (computable_totIn Computable.id))
  have hF : Nat.RecursiveIn O (fun x => Part.some (g2 x)) := hg2
  have hR := Nat.RecursiveIn.rfind hF
  have hex2 : ∀ x, ∃ n, decide (g2 (Nat.pair x n) = 0) = true := by
    intro x
    by_cases hx : ok x = true
    · have hx' : (Encodable.decode (α := α) x).map Encodable.encode = some x := by
        simpa [ok] using hx
      obtain ⟨a, ha⟩ : ∃ a, Encodable.decode (α := α) x = some a := by
        cases hd : Encodable.decode (α := α) x with
        | none => simp [hd] at hx'
        | some a => exact ⟨a, rfl⟩
      have hxa : Encodable.encode a = x := by
        rw [ha] at hx'; simpa using hx'
      subst hxa
      obtain ⟨n, hn⟩ := hex a
      refine ⟨n, ?_⟩
      have := hg' (a, n)
      simp only [Encodable.encode_prod_val, Encodable.encode_nat] at this
      simp [g2, sel, hx, Nat.unpair_pair, this, hn]
    · exact ⟨0, by simp [g2, sel, Nat.unpair_pair, hx]⟩
  refine ⟨fun x => findOr (fun n => decide (g2 (Nat.pair x n) = 0)), ?_, ?_⟩
  · refine Nat.RecursiveIn.of_eq_tot hR (fun x => ?_)
    obtain ⟨hy, hlt⟩ := findOr_spec (hex2 x)
    refine Nat.mem_rfind.mpr ⟨?_, ?_⟩
    · simpa using hy
    · intro m hm
      simpa using hlt m hm
  · intro a
    have hok' : ok (Encodable.encode a) = true := by simp [ok]
    have hq : ∀ n, decide (g2 (Nat.pair (Encodable.encode a) n) = 0) = q (a, n) := by
      intro n
      have := hg' (a, n)
      simp only [Encodable.encode_prod_val, Encodable.encode_nat] at this
      cases hqq : q (a, n) <;> simp [g2, sel, hok', Nat.unpair_pair, this, hqq]
    simp only [hq, Encodable.encode_nat]


/-! ### The concrete functions -/

/-- the oracle of a table `A` -/
def tabOracle (A : ℕ → ℕ → ℕ) : ℕ →. ℕ := fun k => Part.some (A k.unpair.1 k.unpair.2)

theorem RC.table (A : ℕ → ℕ → ℕ) : RC {tabOracle A} (fun p : ℕ × ℕ => A p.1 p.2) :=
  ⟨fun k => A k.unpair.1 k.unpair.2, Nat.RecursiveIn.oracle _ (Set.mem_singleton _),
    fun ⟨a, b⟩ => by simp [Encodable.encode_prod_val]⟩

section defs

variable (A : ℕ → ℕ → ℕ) (z : ℕ)

/-- `smulC x k`: the `k`-fold sum of `x` in the copy, starting from `z`. -/
def smulC (x k : ℕ) : ℕ :=
  recFn (fun _ : ℕ => z) (fun q : ℕ × ℕ × ℕ => A q.2.2 q.1) x k

def linAcc (cs xs : List ℕ) (n : ℕ) : ℕ :=
  recFn (fun _ : List ℕ × List ℕ => z)
    (fun q : (List ℕ × List ℕ) × ℕ × ℕ =>
      A q.2.2 (smulC A z (q.1.2.getD q.2.1 0) (q.1.1.getD q.2.1 0))) (cs, xs) n

/-- the linear combination `Σ cs_i • xs_i` in the copy -/
def linC (cs xs : List ℕ) : ℕ := linAcc A z cs xs (min cs.length xs.length)

variable (P : List ℕ) (c : ℕ → ℕ) (d : ℕ → List ℕ)

/-- all entries of `L` are admissible -/
def goodC (L : List ℕ) : Bool :=
  recFn (fun _ : List ℕ => true)
    (fun q : List ℕ × ℕ × Bool =>
      q.2.2 && decide (smulC A z (q.1.getD q.2.1 0) (c q.2.1) = linC A z (d q.2.1) P)) L L.length



end defs

section rc

variable (A : ℕ → ℕ → ℕ) (z : ℕ)

theorem rc_smulC : RC {tabOracle A} (fun p : ℕ × ℕ => smulC A z p.1 p.2) := by
  refine RC.rec (g := fun _ : ℕ => z) (h := fun q : ℕ × ℕ × ℕ => A q.2.2 q.1)
    (RC.of_computable (Computable.const z)) ?_
  exact (RC.table A).comp ((RC.of_computable (Computable.snd.comp Computable.snd)).pair
    (RC.of_computable Computable.fst))

theorem rc_linAcc :
    RC {tabOracle A} (fun p : (List ℕ × List ℕ) × ℕ => linAcc A z p.1.1 p.1.2 p.2) := by
  refine RC.rec (g := fun _ : List ℕ × List ℕ => z)
    (h := fun q : (List ℕ × List ℕ) × ℕ × ℕ =>
      A q.2.2 (smulC A z (q.1.2.getD q.2.1 0) (q.1.1.getD q.2.1 0)))
    (RC.of_computable (Computable.const z)) ?_
  have h1 : Computable (fun q : (List ℕ × List ℕ) × ℕ × ℕ => q.1.2.getD q.2.1 0) :=
    (Primrec.list_getD 0).to_comp.comp (Computable.snd.comp Computable.fst)
      (Computable.fst.comp Computable.snd)
  have h2 : Computable (fun q : (List ℕ × List ℕ) × ℕ × ℕ => q.1.1.getD q.2.1 0) :=
    (Primrec.list_getD 0).to_comp.comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd)
  exact (RC.table A).comp ((RC.of_computable (Computable.snd.comp Computable.snd)).pair
    ((rc_smulC A z).comp ((RC.of_computable h1).pair (RC.of_computable h2))))


theorem rc_linC : RC {tabOracle A} (fun p : List ℕ × List ℕ => linC A z p.1 p.2) := by
  have h : Computable (fun p : List ℕ × List ℕ => (p, min p.1.length p.2.length)) :=
    Computable.id.pair ((Primrec.nat_min.to_comp).comp
      (Computable.list_length.comp Computable.fst)
      (Computable.list_length.comp Computable.snd))
  exact (rc_linAcc A z).comp (RC.of_computable h)

variable (P : List ℕ) (c : ℕ → ℕ) (d : ℕ → List ℕ) (hc : Computable c) (hd : Computable d)

include hc hd in
theorem rc_goodC : RC {tabOracle A} (fun L : List ℕ => goodC A z P c d L) := by
  have hrec : RC {tabOracle A} (fun p : List ℕ × ℕ => recFn (fun _ : List ℕ => true)
    (fun q : List ℕ × ℕ × Bool =>
      q.2.2 && decide (smulC A z (q.1.getD q.2.1 0) (c q.2.1) = linC A z (d q.2.1) P)) p.1
          p.2) := by
    refine RC.rec (g := fun _ : List ℕ => true)
      (h := fun q : List ℕ × ℕ × Bool =>
        q.2.2 && decide (smulC A z (q.1.getD q.2.1 0) (c q.2.1) = linC A z (d q.2.1) P))
      (RC.of_computable (Computable.const true)) ?_
    have h1 : Computable (fun q : List ℕ × ℕ × Bool => q.1.getD q.2.1 0) :=
      (Primrec.list_getD 0).to_comp.comp Computable.fst (Computable.fst.comp Computable.snd)
    have h2 : Computable (fun q : List ℕ × ℕ × Bool => c q.2.1) :=
      hc.comp (Computable.fst.comp Computable.snd)
    have h3 : Computable (fun q : List ℕ × ℕ × Bool => d q.2.1) :=
      hd.comp (Computable.fst.comp Computable.snd)
    have h4 :
        RC {tabOracle A} (fun q : List ℕ × ℕ × Bool => smulC A z (q.1.getD q.2.1 0) (c q.2.1)) :=
      (rc_smulC A z).comp ((RC.of_computable h1).pair (RC.of_computable h2))
    have h5 : RC {tabOracle A} (fun q : List ℕ × ℕ × Bool => linC A z (d q.2.1) P) :=
      (rc_linC A z).comp ((RC.of_computable h3).pair (RC.of_computable (Computable.const P)))
    have h6 : Computable (fun r : Bool × ℕ × ℕ => r.1 && decide (r.2.1 = r.2.2)) :=
      (Primrec.and.comp Primrec.fst
        (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.snd.comp Primrec.snd)).decide).to_comp
    exact (RC.of_computable h6).comp ((RC.of_computable (Computable.snd.comp Computable.snd)).pair
      (h4.pair h5))
  have hlen : Computable (fun L : List ℕ => (L, L.length)) :=
    Computable.id.pair Computable.list_length
  exact hrec.comp (RC.of_computable hlen)


end rc

section defs2

variable (A : ℕ → ℕ → ℕ) (z : ℕ) (P : List ℕ) (c : ℕ → ℕ) (d : ℕ → List ℕ)

/-- candidates: new elements, and coefficients `pp`, `pn` (on `P`) and `gp` (on the list) -/
abbrev Cand := List ℕ × List ℕ × List ℕ × List ℕ

def candOf (n : ℕ) : Cand := (Encodable.decode (α := Cand) n).getD ([], [], [], [])

def validC (W : List ℕ) (s : ℕ) (cand : Cand) : Bool :=
  goodC A z P c d (W ++ cand.1) && !decide (cand.1 = []) &&
    decide (A s (linC A z cand.2.2.1 P) =
      A (linC A z cand.2.1 P) (linC A z cand.2.2.2 (W ++ cand.1)))

def qC (W : List ℕ) (s n : ℕ) : Bool :=
  !(goodC A z P c d W) || validC A z P c d W s (candOf n)

noncomputable def stepC (W : List ℕ) (s : ℕ) : List ℕ :=
  W ++ (candOf (findOr (fun n => qC A z P c d W s n))).1

noncomputable def stageC (s : ℕ) : List ℕ :=
  recFn (fun _ : Unit => ([] : List ℕ)) (fun q : Unit × ℕ × List ℕ => stepC A z P c d q.2.2 q.2.1)
      () s

variable (pcp pcn gc : ℕ → List ℕ)

noncomputable def fC (n : ℕ) : ℕ :=
  findOr (fun y => decide (A y (linC A z (pcn n) P) =
    A (linC A z (pcp n) P) (linC A z (gc n) (stageC A z P c d (gc n).length))))

end defs2

section rc2

variable (A : ℕ → ℕ → ℕ) (z : ℕ) (P : List ℕ) (c : ℕ → ℕ) (d : ℕ → List ℕ)
  (hc : Computable c) (hd : Computable d)

include hc hd in
theorem rc_validC : RC {tabOracle A}
    (fun p : (List ℕ × ℕ) × Cand => validC A z P c d p.1.1 p.1.2 p.2) := by
  have hW : Computable (fun p : (List ℕ × ℕ) × Cand => p.1.1 ++ p.2.1) :=
    Computable.list_append.comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd)
  have h1 := (rc_goodC A z P c d hc hd).comp (RC.of_computable hW)
  have h2 : RC {tabOracle A} (fun p : (List ℕ × ℕ) × Cand => linC A z p.2.2.2.1 P) :=
    (rc_linC A z).comp ((RC.of_computable (Computable.fst.comp (Computable.snd.comp
      (Computable.snd.comp Computable.snd)))).pair (RC.of_computable (Computable.const P)))
  have h2' : RC {tabOracle A} (fun p : (List ℕ × ℕ) × Cand => linC A z p.2.2.1 P) :=
    (rc_linC A z).comp ((RC.of_computable (Computable.fst.comp (Computable.snd.comp
      Computable.snd))).pair (RC.of_computable (Computable.const P)))
  have h3 : RC {tabOracle A} (fun p : (List ℕ × ℕ) × Cand => linC A z p.2.2.2.2 (p.1.1 ++ p.2.1)) :=
    (rc_linC A z).comp ((RC.of_computable (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp Computable.snd)))).pair (RC.of_computable hW))
  have h4 : RC {tabOracle A} (fun p : (List ℕ × ℕ) × Cand =>
      A p.1.2 (linC A z p.2.2.2.1 P)) :=
    (RC.table A).comp ((RC.of_computable (Computable.snd.comp Computable.fst)).pair h2)
  have h5 : RC {tabOracle A} (fun p : (List ℕ × ℕ) × Cand =>
      A (linC A z p.2.2.1 P) (linC A z p.2.2.2.2 (p.1.1 ++ p.2.1))) :=
    (RC.table A).comp (h2'.pair h3)
  have hnil : Computable (fun p : (List ℕ × ℕ) × Cand => !decide (p.2.1 = [])) :=
    (Primrec.not.comp (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.const [])).decide).to_comp
  have hfin :
      Computable (fun r : Bool × Bool × ℕ × ℕ => r.1 && r.2.1 && decide (r.2.2.1 = r.2.2.2)) :=
    (Primrec.and.comp (Primrec.and.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).decide).to_comp
  exact (RC.of_computable hfin).comp (h1.pair ((RC.of_computable hnil).pair (h4.pair h5)))


theorem computable_candOf : Computable candOf :=
  Computable.option_getD Computable.decode (Computable.const _)

include hc hd in
theorem rc_qC : RC {tabOracle A}
    (fun p : (List ℕ × ℕ) × ℕ => qC A z P c d p.1.1 p.1.2 p.2) := by
  have h1 : RC {tabOracle A} (fun p : (List ℕ × ℕ) × ℕ => goodC A z P c d p.1.1) :=
    (rc_goodC A z P c d hc hd).comp (RC.of_computable (Computable.fst.comp Computable.fst))
  have h2 : RC {tabOracle A} (fun p : (List ℕ × ℕ) × ℕ =>
      validC A z P c d p.1.1 p.1.2 (candOf p.2)) :=
    (rc_validC A z P c d hc hd).comp ((RC.of_computable Computable.fst).pair
      (RC.of_computable (computable_candOf.comp Computable.snd)))
  have h3 : Computable (fun r : Bool × Bool => !r.1 || r.2) :=
    (Primrec.or.comp (Primrec.not.comp Primrec.fst) Primrec.snd).to_comp
  exact (RC.of_computable h3).comp (h1.pair h2)

include hc hd in
theorem rc_stepC (hex : ∀ W s, ∃ n, qC A z P c d W s n = true) :
    RC {tabOracle A} (fun p : List ℕ × ℕ => stepC A z P c d p.1 p.2) := by
  have hf := RC.find (rc_qC A z P c d hc hd) (fun a => hex a.1 a.2)
  have h2 : Computable (fun r : List ℕ × ℕ => r.1 ++ (candOf r.2).1) :=
    Computable.list_append.comp Computable.fst
      (Computable.fst.comp (computable_candOf.comp Computable.snd))
  exact (RC.of_computable h2).comp ((RC.of_computable Computable.fst).pair hf)

include hc hd in
theorem rc_stageC (hex : ∀ W s, ∃ n, qC A z P c d W s n = true) :
    RC {tabOracle A} (fun s : ℕ => stageC A z P c d s) := by
  have hrec : RC {tabOracle A} (fun p : Unit × ℕ => recFn (fun _ : Unit => ([] : List ℕ))
      (fun q : Unit × ℕ × List ℕ => stepC A z P c d q.2.2 q.2.1) p.1 p.2) := by
    refine RC.rec (g := fun _ : Unit => ([] : List ℕ))
      (h := fun q : Unit × ℕ × List ℕ => stepC A z P c d q.2.2 q.2.1)
      (RC.of_computable (Computable.const [])) ?_
    exact (rc_stepC A z P c d hc hd hex).comp ((RC.of_computable (Computable.snd.comp
      Computable.snd)).pair (RC.of_computable (Computable.fst.comp Computable.snd)))
  exact hrec.comp (RC.of_computable ((Computable.const ()).pair Computable.id))


include hc hd in
theorem rc_fC (pcp pcn gc : ℕ → List ℕ) (hpcp : Computable pcp) (hpcn : Computable pcn)
    (hgc : Computable gc) (hex : ∀ W s, ∃ n, qC A z P c d W s n = true)
    (hex2 : ∀ n, ∃ y, decide (A y (linC A z (pcn n) P) =
      A (linC A z (pcp n) P) (linC A z (gc n) (stageC A z P c d (gc n).length))) = true) :
    RC {tabOracle A} (fun n : ℕ => fC A z P c d pcp pcn gc n) := by
  have hq : RC {tabOracle A} (fun p : ℕ × ℕ => decide (A p.2 (linC A z (pcn p.1) P) =
      A (linC A z (pcp p.1) P) (linC A z (gc p.1) (stageC A z P c d (gc p.1).length)))) := by
    have h1 : RC {tabOracle A} (fun p : ℕ × ℕ => linC A z (pcn p.1) P) :=
      (rc_linC A z).comp ((RC.of_computable (hpcn.comp Computable.fst)).pair
        (RC.of_computable (Computable.const P)))
    have h2 : RC {tabOracle A} (fun p : ℕ × ℕ => linC A z (pcp p.1) P) :=
      (rc_linC A z).comp ((RC.of_computable (hpcp.comp Computable.fst)).pair
        (RC.of_computable (Computable.const P)))
    have h3 : RC {tabOracle A} (fun p : ℕ × ℕ =>
        stageC A z P c d (gc p.1).length) :=
      (rc_stageC A z P c d hc hd hex).comp (RC.of_computable
        (Computable.list_length.comp (hgc.comp Computable.fst)))
    have h4 : RC {tabOracle A} (fun p : ℕ × ℕ =>
        linC A z (gc p.1) (stageC A z P c d (gc p.1).length)) :=
      (rc_linC A z).comp ((RC.of_computable (hgc.comp Computable.fst)).pair h3)
    have h5 : RC {tabOracle A} (fun p : ℕ × ℕ => A p.2 (linC A z (pcn p.1) P)) :=
      (RC.table A).comp ((RC.of_computable Computable.snd).pair h1)
    have h6 : RC {tabOracle A} (fun p : ℕ × ℕ =>
        A (linC A z (pcp p.1) P) (linC A z (gc p.1) (stageC A z P c d (gc p.1).length))) :=
      (RC.table A).comp (h2.pair h4)
    have h7 : Computable (fun r : ℕ × ℕ => decide (r.1 = r.2)) :=
      Primrec.eq.decide.to_comp
    exact (RC.of_computable h7).comp (h5.pair h6)
  exact RC.find hq hex2

end rc2

theorem RC.computableIn {f : ℕ → ℕ} (h : RC O f) : ComputableIn O f := by
  obtain ⟨g, hg, hg'⟩ := h
  have : g = f := funext fun n => by simpa using hg' n
  subst this
  unfold ComputableIn
  exact (RecursiveIn.iff_nat (f := fun n => Part.some (g n))).2 hg



section copy

variable {G : Type*} [AddCommGroup G] (e : ℕ ≃ G)

theorem e_smulC (x k : ℕ) : e (smulC (addTable e) (e.symm 0) x k) = k • e x := by
  induction k with
  | zero => simp [smulC, recFn]
  | succ k ih =>
    have : smulC (addTable e) (e.symm 0) x (k + 1) =
        addTable e (smulC (addTable e) (e.symm 0) x k) x := rfl
    rw [this, addTable_spec, ih, succ_nsmul]

theorem e_linAcc (cs xs : List ℕ) (n : ℕ) :
    e (linAcc (addTable e) (e.symm 0) cs xs n) =
      ∑ i ∈ Finset.range n, cs.getD i 0 • e (xs.getD i 0) := by
  induction n with
  | zero => simp [linAcc, recFn]
  | succ n ih =>
    have : linAcc (addTable e) (e.symm 0) cs xs (n + 1) =
        addTable e (linAcc (addTable e) (e.symm 0) cs xs n)
          (smulC (addTable e) (e.symm 0) (xs.getD n 0) (cs.getD n 0)) := rfl
    rw [this, addTable_spec, ih, e_smulC, Finset.sum_range_succ]

theorem linN_eq_sum (cs : List ℕ) (gs : List G) :
    linN cs gs = ∑ i ∈ Finset.range (min cs.length gs.length), cs.getD i 0 • gs.getD i 0 := by
  induction cs generalizing gs with
  | nil => simp
  | cons c cs ih =>
    cases gs with
    | nil => simp
    | cons g gs =>
      rw [linN_cons_cons, ih]
      simp only [List.length_cons, Nat.add_min_add_right]
      rw [Finset.sum_range_succ']
      simp [add_comm]

theorem e_linC (cs xs : List ℕ) :
    e (linC (addTable e) (e.symm 0) cs xs) = linN cs (xs.map e) := by
  rw [linC, e_linAcc, linN_eq_sum]
  simp only [List.length_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < xs.length := lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_right _ _)
  simp [List.getD_eq_getElem?_getD, hi']



theorem goodC_iff (A : ℕ → ℕ → ℕ) (z : ℕ) (P : List ℕ) (c : ℕ → ℕ) (d : ℕ → List ℕ) (L : List ℕ) :
    goodC A z P c d L = true ↔
      ∀ i < L.length, smulC A z (L.getD i 0) (c i) = linC A z (d i) P := by
  have key : ∀ n, recFn (fun _ : List ℕ => true)
      (fun q : List ℕ × ℕ × Bool =>
        q.2.2 && decide (smulC A z (q.1.getD q.2.1 0) (c q.2.1) = linC A z (d q.2.1) P)) L n = true
      ↔ ∀ i < n, smulC A z (L.getD i 0) (c i) = linC A z (d i) P := by
    intro n
    induction n with
    | zero => simp [recFn]
    | succ n ih =>
      simp only [recFn, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact h1 i h
        · subst h; exact h2
      · intro h
        exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩
  exact key L.length

end copy


/-! ### Linear combinations -/

section lin

variable {G : Type*} [AddCommGroup G]

theorem linN_congr {cs : List ℕ} {gs hs : List G} (h1 : cs.length ≤ gs.length)
    (h2 : cs.length ≤ hs.length) (h : ∀ i < cs.length, gs.getD i 0 = hs.getD i 0) :
    linN cs gs = linN cs hs := by
  rw [linN_eq_sum, linN_eq_sum, min_eq_left h1, min_eq_left h2]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem linN_map_range (cs : List ℕ) (gs : List G) (f : ℕ → G) (h1 : cs.length ≤ gs.length)
    (h : ∀ i < cs.length, gs.getD i 0 = f i) :
    linN cs gs = linN cs ((List.range cs.length).map f) := by
  refine linN_congr h1 (by simp) fun i hi => ?_
  rw [h i hi]
  simp [List.getD_eq_getElem?_getD, hi]

theorem linN_range_trunc (cs : List ℕ) (f : ℕ → G) {L N : ℕ} (hL : cs.length ≤ L) (hN : L ≤ N) :
    linN cs ((List.range N).map f) = linN cs ((List.range L).map f) := by
  refine linN_congr (by simpa using hL.trans hN) (by simpa using hL) fun i hi => ?_
  have h1 : i < L := lt_of_lt_of_le hi hL
  have h2 : i < N := lt_of_lt_of_le h1 hN
  simp [List.getD_eq_getElem?_getD, h1, h2]

/-- A `params`-fixing additive map fixes combinations of `params`. -/
theorem map_linN_params (σ : G ≃+ G) {params : List G} (hσ : ∀ g ∈ params, σ g = g)
    (cs : List ℕ) : σ (linN cs params) = linN cs params := by
  have := map_linN σ.toAddMonoidHom cs params
  have h2 : params.map (⇑σ) = params := by
    conv_rhs => rw [← List.map_id params]
    exact List.map_congr_left fun g hg => hσ g hg
  simpa [h2] using this

theorem map_lin_gen (σ : G ≃+ G) (pp pn gp : List ℕ) (params : List G) (hσ : ∀ g ∈ params, σ g = g)
    (gen : ℕ → G) (L : ℕ) :
    σ (linN pp params - linN pn params + linN gp ((List.range L).map gen)) =
      linN pp params - linN pn params + linN gp ((List.range L).map (fun i => σ (gen i))) := by
  have h := map_linN σ.toAddMonoidHom gp ((List.range L).map gen)
  rw [map_add, map_sub, map_linN_params σ hσ, map_linN_params σ hσ]
  congr 1
  simpa [List.map_map, Function.comp_def] using h

end lin


section sem

variable {G : Type*} [AddCommGroup G] (params : List G) (c : ℕ → ℕ) (d : ℕ → List ℕ)
  (e : ℕ ≃ G)

omit [AddCommGroup G] in
theorem map_e_params : (params.map e.symm).map e = params := by simp [List.map_map]

theorem e_goodC (L : List ℕ) :
    goodC (addTable e) (e.symm 0) (params.map e.symm) c d L = true ↔
      ∀ i < L.length, c i • e (L.getD i 0) = linN (d i) params := by
  rw [goodC_iff]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [← e.injective.eq_iff, e_smulC, e_linC, map_e_params]

theorem validC_iff (W : List ℕ) (s : ℕ) (cand : Cand) :
    validC (addTable e) (e.symm 0) (params.map e.symm) c d W s cand = true ↔
      (∀ i < (W ++ cand.1).length, c i • e ((W ++ cand.1).getD i 0) = linN (d i) params) ∧
      cand.1 ≠ [] ∧
      e s + linN cand.2.2.1 params =
        linN cand.2.1 params + linN cand.2.2.2 ((W ++ cand.1).map e) := by
  unfold validC
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    e_goodC, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← e.injective.eq_iff, addTable_spec, addTable_spec]
  simp only [e_linC, map_e_params]

end sem


section exist

variable {G : Type*} [AddCommGroup G]

theorem getD_map_e (e : ℕ ≃ G) (S : List ℕ) {i : ℕ} (hi : i < S.length) :
    (S.map e).getD i 0 = e (S.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, hi]

variable (params : List G) (gen : ℕ → G) (c : ℕ → ℕ) (d : ℕ → List ℕ)
  (hgen : ∀ i, c i • gen i = linN (d i) params)
  (hext : ∀ (j : ℕ) (w : ℕ → G), (∀ i < j, c i • w i = linN (d i) params) →
      ∃ σ : G ≃+ G, (∀ g ∈ params, σ g = g) ∧ ∀ i < j, σ (gen i) = w i)
  (e e₀ : ℕ ≃ G) (pcp pcn gc : ℕ → List ℕ)
  (hcoord : ∀ n, e₀ n = linN (pcp n) params - linN (pcn n) params +
      linN (gc n) ((List.range (gc n).length).map gen))

include hgen hext hcoord in
theorem exists_valid (W : List ℕ) (hW : ∀ i < W.length, c i • e (W.getD i 0) = linN (d i) params)
    (s : ℕ) : ∃ cand : Cand,
      (∀ i < (W ++ cand.1).length, c i • e ((W ++ cand.1).getD i 0) = linN (d i) params) ∧
      cand.1 ≠ [] ∧
      e s + linN cand.2.2.1 params =
        linN cand.2.1 params + linN cand.2.2.2 ((W ++ cand.1).map e) := by
  obtain ⟨σ, hσp, hσg⟩ := hext W.length (fun i => e (W.getD i 0)) hW
  obtain ⟨m, hm⟩ : ∃ m, e₀ m = σ.symm (e s) := ⟨e₀.symm (σ.symm (e s)), by simp⟩
  have hcm := hcoord m
  rw [hm] at hcm
  set L := (gc m).length with hL
  set N := max L (W.length + 1) with hN
  let new : List ℕ := (List.range (N - W.length)).map (fun k => e.symm (σ (gen (W.length + k))))
  have hlen : (W ++ new).length = N := by
    simp only [new, List.length_append, List.length_map, List.length_range]
    omega
  have hget : ∀ i < N, e ((W ++ new).getD i 0) = σ (gen i) := by
    intro i hi
    by_cases h : i < W.length
    · rw [List.getD_append _ _ _ _ h, hσg i h]
    · have h' : W.length ≤ i := not_lt.mp h
      rw [List.getD_append_right _ _ _ _ h']
      have : i - W.length < N - W.length := by omega
      simp [new, List.getD_eq_getElem?_getD, this, Nat.add_sub_cancel' h']
  have hadm : ∀ i, c i • σ (gen i) = linN (d i) params := fun i => by
    rw [← map_nsmul, hgen i, map_linN_params σ hσp]
  refine ⟨(new, pcp m, pcn m, gc m), ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    rw [hget i hi, hadm]
  · intro h
    have h' : new = [] := h
    have : new.length = 0 := by rw [h']; rfl
    simp only [new, List.length_map, List.length_range] at this
    omega
  · show e s + linN (pcn m) params = linN (pcp m) params + linN (gc m) ((W ++ new).map e)
    have h1 : e s = σ (linN (pcp m) params - linN (pcn m) params +
        linN (gc m) ((List.range L).map gen)) := by rw [← hcm]; simp
    rw [map_lin_gen σ _ _ _ params hσp] at h1
    have h2 : linN (gc m) ((W ++ new).map e) =
        linN (gc m) ((List.range L).map (fun i => σ (gen i))) := by
      rw [linN_map_range (gc m) ((W ++ new).map e) (fun i => σ (gen i))
          (by rw [List.length_map, hlen]; exact le_max_left _ _)]
      intro i hi
      have hi' : i < N := lt_of_lt_of_le hi (le_max_left _ _)
      rw [getD_map_e e _ (by rw [hlen]; exact hi'), hget i hi']
    rw [h2, h1]
    abel

end exist


section stages

variable {G : Type*} [AddCommGroup G]

/-- the stages for the copy `e` -/
noncomputable abbrev stageE (params : List G) (c : ℕ → ℕ) (d : ℕ → List ℕ) (e : ℕ ≃ G) (s : ℕ) :
    List ℕ :=
  stageC (addTable e) (e.symm 0) (params.map e.symm) c d s

/-- all entries of `W` are admissible of the right index -/
def GoodL (params : List G) (c : ℕ → ℕ) (d : ℕ → List ℕ) (e : ℕ ≃ G) (W : List ℕ) : Prop :=
  ∀ i < W.length, c i • e (W.getD i 0) = linN (d i) params

variable (params : List G) (gen : ℕ → G) (c : ℕ → ℕ) (d : ℕ → List ℕ)
  (hgen : ∀ i, c i • gen i = linN (d i) params)
  (hext : ∀ (j : ℕ) (w : ℕ → G), (∀ i < j, c i • w i = linN (d i) params) →
      ∃ σ : G ≃+ G, (∀ g ∈ params, σ g = g) ∧ ∀ i < j, σ (gen i) = w i)
  (e e₀ : ℕ ≃ G) (pcp pcn gc : ℕ → List ℕ)
  (hcoord : ∀ n, e₀ n = linN (pcp n) params - linN (pcn n) params +
      linN (gc n) ((List.range (gc n).length).map gen))

include hgen hext hcoord in
theorem qE_ex (W : List ℕ) (s : ℕ) :
    ∃ n, qC (addTable e) (e.symm 0) (params.map e.symm) c d W s n = true := by
  by_cases hW : GoodL params c d e W
  · obtain ⟨cand, h1, h2, h3⟩ := exists_valid params gen c d hgen hext e e₀ pcp pcn gc hcoord W hW s
    refine ⟨Encodable.encode cand, ?_⟩
    have hc : candOf (Encodable.encode cand) = cand := by
      unfold candOf; rw [Encodable.encodek]; rfl
    simp only [qC, hc, Bool.or_eq_true]
    exact Or.inr ((validC_iff params c d e W s cand).mpr ⟨h1, h2, h3⟩)
  · refine ⟨0, ?_⟩
    have : goodC (addTable e) (e.symm 0) (params.map e.symm) c d W = false := by
      cases h : goodC (addTable e) (e.symm 0) (params.map e.symm) c d W
      · rfl
      · exact absurd ((e_goodC params c d e W).mp h) hW
    simp [qC, this]

theorem step_spec (hex : ∀ W s, ∃ n, qC (addTable e) (e.symm 0) (params.map e.symm) c d W s n =
    true) (W : List ℕ) (hW : GoodL params c d e W) (s : ℕ) :
    ∃ cand : Cand, stepC (addTable e) (e.symm 0) (params.map e.symm) c d W s = W ++ cand.1 ∧
      GoodL params c d e (W ++ cand.1) ∧ cand.1 ≠ [] ∧
      e s + linN cand.2.2.1 params =
        linN cand.2.1 params + linN cand.2.2.2 ((W ++ cand.1).map e) := by
  have h := (findOr_spec (hex W s)).1
  have hg : goodC (addTable e) (e.symm 0) (params.map e.symm) c d W = true :=
    (e_goodC params c d e W).mpr hW
  simp only [qC, hg, Bool.not_true, Bool.false_or] at h
  obtain ⟨h1, h2, h3⟩ := (validC_iff params c d e W s _).mp h
  exact ⟨_, rfl, h1, h2, h3⟩


theorem stage_succ_eq (s : ℕ) : ∃ new : List ℕ,
    stageE params c d e (s + 1) = stageE params c d e s ++ new := ⟨_, rfl⟩

theorem stage_prefix {s t : ℕ} (h : s ≤ t) :
    stageE params c d e s <+: stageE params c d e t := by
  induction t, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ t _ ih =>
    obtain ⟨new, hnew⟩ := stage_succ_eq params c d e t
    rw [hnew]
    exact ih.trans (List.prefix_append _ _)

theorem stage_inv (hex : ∀ W s, ∃ n, qC (addTable e) (e.symm 0) (params.map e.symm) c d W s n =
    true) (s : ℕ) : GoodL params c d e (stageE params c d e s) ∧ s ≤
    (stageE params c d e s).length := by
  induction s with
  | zero => simp [GoodL, stageE, stageC, recFn]
  | succ s ih =>
    obtain ⟨cand, h1, h2, h3, -⟩ := step_spec params c d e hex _ ih.1 s
    have : stageE params c d e (s + 1) = stageE params c d e s ++ cand.1 := h1
    rw [this]
    refine ⟨h2, ?_⟩
    have : 0 < cand.1.length := List.length_pos_iff.mpr h3
    simp only [List.length_append]
    omega

/-- the `i`-th generator image -/
noncomputable def wE (i : ℕ) : ℕ := (stageE params c d e (i + 1)).getD i 0

theorem stage_getD (hex : ∀ W s, ∃ n, qC (addTable e) (e.symm 0) (params.map e.symm) c d W s n =
    true) (s i : ℕ) (hi : i < (stageE params c d e s).length) :
    (stageE params c d e s).getD i 0 = wE params c d e i := by
  have hi1 : i < (stageE params c d e (i + 1)).length :=
    lt_of_lt_of_le (Nat.lt_succ_self i) (stage_inv params c d e hex (i + 1)).2
  have hpre : ∀ {a b : ℕ}, a ≤ b → ∀ j < (stageE params c d e a).length,
      (stageE params c d e a).getD j 0 = (stageE params c d e b).getD j 0 := by
    intro a b hab j hj
    obtain ⟨t, ht⟩ := stage_prefix params c d e hab
    rw [← ht, List.getD_append _ _ _ _ hj]
  have h1 := hpre (le_max_left s (i + 1)) i hi
  have h2 := hpre (le_max_right s (i + 1)) i hi1
  rw [h1, wE, h2]

theorem stage_eq_range (hex : ∀ W s, ∃ n, qC (addTable e) (e.symm 0) (params.map e.symm) c d W s n =
    true) (s : ℕ) :
    stageE params c d e s = (List.range (stageE params c d e s).length).map (wE params c d e) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have := stage_getD params c d e hex s i h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
  simp [this]

theorem wE_adm (hex : ∀ W s, ∃ n, qC (addTable e) (e.symm 0) (params.map e.symm) c d W s n = true)
    (i : ℕ) : c i • e (wE params c d e i) = linN (d i) params := by
  have hi1 : i < (stageE params c d e (i + 1)).length :=
    lt_of_lt_of_le (Nat.lt_succ_self i) (stage_inv params c d e hex (i + 1)).2
  exact (stage_inv params c d e hex (i + 1)).1 i hi1


/-- the value that the limit automorphism takes at the element `m` of the copy `e₀` -/
noncomputable def PhiE (pcp pcn gc : ℕ → List ℕ) (m : ℕ) : G :=
  linN (pcp m) params - linN (pcn m) params +
    linN (gc m) ((List.range (gc m).length).map (fun i => e (wE params c d e i)))

include hext hcoord in
theorem exists_aut
    (hex : ∀ W s, ∃ n, qC (addTable e) (e.symm 0) (params.map e.symm) c d W s n = true) :
    ∃ σ : G ≃+ G, (∀ g ∈ params, σ g = g) ∧
      ∀ m, σ (e₀ m) = PhiE params c d e pcp pcn gc m := by
  have hσ : ∀ N, ∃ σ : G ≃+ G, (∀ g ∈ params, σ g = g) ∧ ∀ i < N, σ (gen i) =
      e (wE params c d e i) :=
    fun N => hext N (fun i => e (wE params c d e i)) (fun i _ => wE_adm params c d e hex i)
  choose σ hσp hσg using hσ
  have hstab : ∀ m N, (gc m).length ≤ N → σ N (e₀ m) = PhiE params c d e pcp pcn gc m := by
    intro m N hN
    rw [hcoord m, map_lin_gen (σ N) _ _ _ params (hσp N) gen, PhiE]
    congr 2
    exact List.map_congr_left fun i hi => hσg N i (lt_of_lt_of_le (List.mem_range.mp hi) hN)
  let f : G → G := fun g => PhiE params c d e pcp pcn gc (e₀.symm g)
  let Lg : G → ℕ := fun g => (gc (e₀.symm g)).length
  have hf : ∀ g N, Lg g ≤ N → σ N g = f g := fun g N hN => by
    simpa using hstab (e₀.symm g) N hN
  have hadd : ∀ g g', f (g + g') = f g + f g' := by
    intro g g'
    have h1 := hf (g + g') (max (Lg (g + g')) (max (Lg g) (Lg g'))) (le_max_left _ _)
    have h2 := hf g (max (Lg (g + g')) (max (Lg g) (Lg g')))
      ((le_max_left _ _).trans (le_max_right _ _))
    have h3 := hf g' (max (Lg (g + g')) (max (Lg g) (Lg g')))
      ((le_max_right _ _).trans (le_max_right _ _))
    rw [← h1, ← h2, ← h3, map_add]
  let φ : G →+ G := AddMonoidHom.mk' f hadd
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have : σ (Lg g) g = 0 := by rw [hf g (Lg g) le_rfl]; exact hg
    exact (map_eq_zero_iff _ (σ (Lg g)).injective).mp this
  have hsurj : Function.Surjective φ := by
    intro t
    obtain ⟨s, rfl⟩ := e.surjective t
    obtain ⟨cand, h1, -, -, h3⟩ := step_spec params c d e hex _ (stage_inv params c d e hex s).1 s
    have h1' : stageE params c d e (s + 1) = stageE params c d e s ++ cand.1 := h1
    rw [← h1'] at h3
    set ℓ := (stageE params c d e (s + 1)).length with hℓ
    set g : G := linN cand.2.1 params - linN cand.2.2.1 params +
      linN cand.2.2.2 ((List.range ℓ).map gen) with hg
    refine ⟨g, ?_⟩
    have hN := hf g (max ℓ (Lg g)) (le_max_right _ _)
    show f g = e s
    rw [← hN, hg, map_lin_gen (σ _) _ _ _ params (hσp _) gen]
    have h4 : linN cand.2.2.2 ((List.range ℓ).map fun i => σ (max ℓ (Lg g)) (gen i)) =
        linN cand.2.2.2 ((stageE params c d e (s + 1)).map e) := by
      rw [stage_eq_range params c d e hex (s + 1), ← hℓ, List.map_map]
      congr 1
      exact List.map_congr_left fun i hi => hσg _ i (lt_of_lt_of_le (List.mem_range.mp hi)
        (le_max_left _ _))
    rw [h4]
    have h5 : e s = linN cand.2.1 params + linN cand.2.2.2 ((stageE params c d e (s + 1)).map e)
      - linN cand.2.2.1 params := by rw [← h3]; abel
    rw [h5]; abel
  refine ⟨AddEquiv.ofBijective φ ⟨hinj, hsurj⟩, ?_, ?_⟩
  · intro p hp
    show f p = p
    rw [← hf p (Lg p) le_rfl, hσp _ p hp]
  · intro m
    show f (e₀ m) = _
    simp [f]


/-- the defining condition of `fC`, in `G` -/
theorem fC_cond (hex : ∀ W s, ∃ n, qC (addTable e) (e.symm 0) (params.map e.symm) c d W s n = true)
    (σ : G ≃+ G) (hσ : ∀ m, σ (e₀ m) = PhiE params c d e pcp pcn gc m) (n y : ℕ) :
    decide (addTable e y (linC (addTable e) (e.symm 0) (pcn n) (params.map e.symm)) =
      addTable e (linC (addTable e) (e.symm 0) (pcp n) (params.map e.symm))
        (linC (addTable e) (e.symm 0) (gc n)
          (stageC (addTable e) (e.symm 0) (params.map e.symm) c d (gc n).length))) = true ↔
      y = e.symm (σ (e₀ n)) := by
  rw [decide_eq_true_eq, ← e.injective.eq_iff, addTable_spec, addTable_spec]
  simp only [e_linC, map_e_params]
  have hS : linN (gc n) ((stageE params c d e (gc n).length).map e) =
      linN (gc n) ((List.range (gc n).length).map (fun i => e (wE params c d e i))) := by
    rw [linN_map_range (gc n) _ (fun i => e (wE params c d e i))
      (by simpa using (stage_inv params c d e hex (gc n).length).2)]
    intro i hi
    rw [getD_map_e e _
        (lt_of_lt_of_le hi (by simpa using (stage_inv params c d e hex (gc n).length).2)),
      stage_getD params c d e hex _ i (lt_of_lt_of_le hi
        (stage_inv params c d e hex (gc n).length).2)]
  have hS' : linN (gc n) ((stageC (addTable e) (e.symm 0) (params.map e.symm) c d
      (gc n).length).map e) = _ := hS
  rw [hS', Equiv.eq_symm_apply, hσ n, PhiE]
  constructor
  · intro h
    rw [show e y = (e y + linN (pcn n) params) - linN (pcn n) params by abel, h]
    abel
  · intro h
    rw [h]
    abel


end stages

end Forth

/-- The forth criterion: the hypotheses of the algorithm of Theorem `thm:W`(d) give relative
computable categoricity of `(G, params)`. -/
theorem isRelCompCatOver_of_forth {G : Type*} [AddCommGroup G]
    (params : List G) (gen : ℕ → G)
    (c : ℕ → ℕ) (d : ℕ → List ℕ) (hc : Computable c) (hd : Computable d)
    (hgen : ∀ i, c i • gen i = linN (d i) params)
    (hext : ∀ (j : ℕ) (w : ℕ → G), (∀ i < j, c i • w i = linN (d i) params) →
      ∃ σ : G ≃+ G, (∀ g ∈ params, σ g = g) ∧ ∀ i < j, σ (gen i) = w i)
    (e₀ : ℕ ≃ G) (he₀ : IsComputableCopy e₀)
    (pcp pcn gc : ℕ → List ℕ) (hpcp : Computable pcp) (hpcn : Computable pcn)
    (hgc : Computable gc)
    (hcoord : ∀ n, e₀ n = linN (pcp n) params - linN (pcn n) params +
      linN (gc n) ((List.range (gc n).length).map gen)) :
    IsRelCompCatOver G params := by
  refine isRelCompCatOver_of_forall_copy e₀ he₀ (fun e => ?_)
  have hex := Forth.qE_ex params gen c d hgen hext e e₀ pcp pcn gc hcoord
  obtain ⟨σ, hσp, hσ⟩ := Forth.exists_aut params gen c d hext e e₀ pcp pcn gc hcoord (hex := hex)
  refine ⟨σ, hσp, ?_⟩
  have hfun : (fun n => e.symm (σ (e₀ n))) =
      fun n => Forth.fC (addTable e) (e.symm 0) (params.map e.symm) c d pcp pcn gc n := by
    funext n
    have hspec := Forth.fC_cond params c d e e₀ pcp pcn gc hex σ hσ n
    have hexn : ∃ y,
        decide (addTable e y (Forth.linC (addTable e) (e.symm 0) (pcn n) (params.map e.symm)) =
      addTable e (Forth.linC (addTable e) (e.symm 0) (pcp n) (params.map e.symm))
        (Forth.linC (addTable e) (e.symm 0) (gc n)
          (Forth.stageC (addTable e) (e.symm 0) (params.map e.symm) c d (gc n).length))) = true :=
      ⟨_, (hspec _).mpr rfl⟩
    have := (Forth.findOr_spec hexn).1
    exact ((hspec _).mp this).symm
  rw [hfun]
  have hex2 : ∀ n, ∃ y,
      decide (addTable e y (Forth.linC (addTable e) (e.symm 0) (pcn n) (params.map e.symm)) =
      addTable e (Forth.linC (addTable e) (e.symm 0) (pcp n) (params.map e.symm))
        (Forth.linC (addTable e) (e.symm 0) (gc n)
          (Forth.stageC (addTable e) (e.symm 0) (params.map e.symm) c d (gc n).length))) = true :=
    fun n => ⟨_, (Forth.fC_cond params c d e e₀ pcp pcn gc hex σ hσ n _).mpr rfl⟩
  exact (Forth.rc_fC (addTable e) (e.symm 0) (params.map e.symm) c d hc hd pcp pcn gc hpcp hpcn hgc
    hex hex2).computableIn

end AbelianCC
