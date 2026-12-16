import AbelianCC.ForthCriterion
import AbelianCC.WComputable
import AbelianCC.GOmegaComp

/-!
# `W` and `G_ω` are relatively computably categorical

Source: the paper, Theorem `thm:W`(a) and (d), and Theorem `thm:Gomega`.
* `W` is a computable group, and it is relatively computably categorical with `b` as the only
  parameter: `GroupW.isRelCompCatOver`.
* `G_ω` is a computable group, and it is relatively computably categorical with parameters `b`
  and `a`: `GroupGOmega.isRelCompCatOver`.
Both follow from the forth criterion `isRelCompCatOver_of_forth` (the paper's algorithm), the
extension properties (`GroupW.extension`, `GroupGOmega.extension`) and the computable copies
with coordinates (`GroupW.exists_copy_coords`, `GroupGOmega.exists_copy_coords`). Forgetting the
parameters gives relative computable categoricity (`isRelCompCat`).
-/

namespace AbelianCC

/-- `i ↦ p ^ (i + 1)` is primitive recursive. -/
theorem primrec_pow_succ (p : ℕ) : Primrec fun i : ℕ => p ^ (i + 1) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const p) Primrec.succ

/-- `i ↦ p ^ (2 * (i + 1))` is primitive recursive. -/
theorem primrec_pow_two_mul_succ (p : ℕ) : Primrec fun i : ℕ => p ^ (2 * (i + 1)) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const p)
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.succ)

namespace GroupW

variable (p : ℕ) [Fact p.Prime]

/-- Theorem `thm:W`(d): `(W, b)` is relatively computably categorical. -/
theorem isRelCompCatOver : IsRelCompCatOver (W p) [b p] := by
  obtain ⟨e₀, pcp, pcn, gc, he₀, hpcp, hpcn, hgc, hcoord⟩ := exists_copy_coords p
  refine isRelCompCatOver_of_forth [b p] (y p) (fun i => p ^ (2 * (i + 1)))
    (fun i => [p ^ (i + 1)]) (primrec_pow_two_mul_succ p).to_comp
    (Primrec.list_cons.comp (primrec_pow_succ p) (Primrec.const [])).to_comp
    (fun i => by simpa using relation p i) (fun j w hw => ?_) e₀ he₀ pcp pcn gc hpcp hpcn hgc
    hcoord
  obtain ⟨σ, hb, hy, -⟩ := extension p j w (fun i hi => by simpa using hw i hi)
  exact ⟨σ, by simpa using hb, hy⟩

/-- `W` is relatively computably categorical. -/
theorem isRelCompCat : IsRelCompCat (W p) := (isRelCompCatOver p).isRelCompCat

end GroupW

namespace GroupGOmega

variable (p : ℕ) [Fact p.Prime]

/-- Theorem `thm:Gomega`: `(G_ω, b, a)` is relatively computably categorical. -/
theorem isRelCompCatOver : IsRelCompCatOver (Gω p) [b p, a p] := by
  obtain ⟨e₀, pcp, pcn, gc, he₀, hpcp, hpcn, hgc, hcoord⟩ := exists_copy_coords p
  refine isRelCompCatOver_of_forth [b p, a p] (y p) (fun i => p ^ (2 * (i + 1)))
    (fun i => [p ^ (i + 1), 1]) (primrec_pow_two_mul_succ p).to_comp
    (Primrec.list_cons.comp (primrec_pow_succ p) (Primrec.const [1])).to_comp
    (fun i => by simpa using relation_y p i) (fun j w hw => ?_) e₀ he₀ pcp pcn gc hpcp hpcn hgc
    hcoord
  obtain ⟨σ, hb, ha, hy, -⟩ := extension p j w (fun i hi => by simpa using hw i hi)
  exact ⟨σ, by simp [hb, ha], hy⟩

/-- `G_ω` is relatively computably categorical. -/
theorem isRelCompCat : IsRelCompCat (Gω p) := (isRelCompCatOver p).isRelCompCat

end GroupGOmega

end AbelianCC
