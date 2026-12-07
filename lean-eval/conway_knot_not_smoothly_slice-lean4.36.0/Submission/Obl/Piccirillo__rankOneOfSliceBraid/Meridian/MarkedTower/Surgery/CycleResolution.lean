-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/CycleResolution.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/CycleResolution.lean.
-- Adapted from LOT o011, branch x0254, d94b553, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/CycleResolution.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.PrismCycle
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.ResolveCross

/-! The replacement annuli in the tube of a transverse double curve. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function
open Piccirillo__collarTriangulatedRegion (Formulas)

noncomputable section

theorem branch_bounds {r w ε : ℝ} (hr : r ≤ ε) (hw : |w| ≤ ε) (s : Bool) :
    |(crossingBranch r s w).1| ≤ ε ∧ |(crossingBranch r s w).2| ≤ ε := by
  have h : max r |w| ≤ ε := max_le hr hw
  have h₁ : w ≤ max r |w| := (le_abs_self w).trans (le_max_right ..)
  have h₂ : -w ≤ max r |w| := (neg_le_abs w).trans (le_max_right ..)
  have both : |(cornerArc r w).1| ≤ ε ∧ |(cornerArc r w).2| ≤ ε := by
    simp only [cornerArc,abs_le]
    constructor <;> constructor <;> linarith
  cases s
  · simpa [crossingBranch] using both
  · exact both

namespace SpatialPrism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Within one edge cell the two annular strips use the same longitudinal
parameter and the separated, signed corners in every normal section. -/
def annulus (C : SpatialPrism E) (ε r : ℝ) (s : Bool) (wt : ℝ × ℝ) : E :=
  C.cell ε (crossingBranch r s wt.1,wt.2)

theorem continuous_annulus (C : SpatialPrism E) (ε r : ℝ) (s : Bool) : Continuous (C.annulus ε r s) := by
  have h : Continuous (fun w : ℝ × ℝ => cornerArc r w.1) :=
    continuous_cornerArc.comp (continuous_const.prodMk continuous_fst)
  have hb : Continuous (fun w : ℝ × ℝ => crossingBranch r s w.1) := by
    cases s
    · exact h.neg
    · exact h
  exact Continuous.comp (g := fun z : ℝ × PrismCoordinates => C.cell z.1 z.2)
    (f := fun w : ℝ × ℝ => (ε,crossingBranch r s w.1,w.2)) C.continuous_cell
    (continuous_const.prodMk (hb.prodMk continuous_snd))

theorem formulas_annulus (C : SpatialPrism E) (ε r : ℝ) (s : Bool) : Formulas (C.annulus ε r s) :=
  (C.formulas_cell ε).comp (((crossingBranch_formulas s).comp
    ((Formulas.const r).pair (Formulas.id.fst : Formulas (Prod.fst : ℝ × ℝ → ℝ)))).pair Formulas.id.snd)

theorem annulus_fixed (C : SpatialPrism E) {ε r : ℝ} (s : Bool) (w t : ℝ) (outside : r ≤ |w|) :
    C.annulus ε r s (w,t) = C.annulus ε 0 s (w,t) :=
  congrArg (fun uv => C.cell ε (uv,t)) (branch_fixed outside s)

theorem annulus_join {C D : SpatialPrism E} (h : C.Follows D) {ε r : ℝ} (s : Bool)
    (w : ℝ) (hr : r ≤ ε) (hw : |w| ≤ ε) :
    C.annulus ε r s (w,1) = D.annulus ε r s (w,0) := by
  have bound := branch_bounds hr hw s
  rcases eq : crossingBranch r s w with ⟨u,v⟩
  rw [eq] at bound
  unfold annulus cell
  simp only [eq,C.frame.prism_end bound.1 bound.2,D.frame.prism_start]
  exact h.face (u,v)

/-- In the whole cycle the two annuli miss each other, and the only
repetitions of a point in one annulus are the common ends of its cells. -/
theorem annuli_embedded {I : Type*} {next : I → I} {C : I → SpatialPrism E} {ε r : ℝ}
    (positive : 0 < r) (thin : r ≤ ε)
    (tube : ∀ (i j : I) (p q : PrismCoordinates), inBox ε p → inBox ε q →
      (C i).cell ε p = (C j).cell ε q →
      (i = j ∧ p = q) ∨ (next i = j ∧ p.2 = 1 ∧ q.2 = 0 ∧ p.1 = q.1) ∨
      (next j = i ∧ q.2 = 1 ∧ p.2 = 0 ∧ q.1 = p.1))
    {i j : I} {s k : Bool} {w x t u : ℝ} (hw : |w| ≤ ε) (hx : |x| ≤ ε)
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (eq : (C i).annulus ε r s (w,t) = (C j).annulus ε r k (x,u)) :
    s = k ∧ w = x ∧ ((i = j ∧ t = u) ∨ (next i = j ∧ t = 1 ∧ u = 0) ∨
      (next j = i ∧ u = 1 ∧ t = 0)) := by
  have hit := tube i j (crossingBranch r s w,t) (crossingBranch r k x,u)
    ⟨ht,branch_bounds thin hw s⟩ ⟨hu,branch_bounds thin hx k⟩ eq
  have marked (h : crossingBranch r s w = crossingBranch r k x) : s = k ∧ w = x :=
    Prod.mk.inj (branch_injective positive (a₁ := (s,w)) (a₂ := (k,x)) h)
  rcases hit with ⟨rfl,edge⟩ | ⟨near,last,first,edge⟩ | ⟨near,last,first,edge⟩
  · exact ⟨(marked (congrArg Prod.fst edge)).1,(marked (congrArg Prod.fst edge)).2,
      Or.inl ⟨rfl,congrArg Prod.snd edge⟩⟩
  · exact ⟨(marked edge).1,(marked edge).2,Or.inr (Or.inl ⟨near,last,first⟩)⟩
  · exact ⟨(marked edge.symm).1,(marked edge.symm).2,Or.inr (Or.inr ⟨near,last,first⟩)⟩

end SpatialPrism
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
