import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderSector
import Submission.Lib.CubicalGraphStokes

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, PairCalculus.lean. -/

/-!
# Closed graph products of smooth pair forms

The exterior derivative on distinct pairs determines closedness of the
physical graph independently of the tangential forms on its boundary.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.DiskGraphCalculus Submission.Lib.CubicalGraphStokes
open Set NormedSpace
open scoped ContDiff

noncomputable section

def PairFormClosed (A : ThreeForm (ℝ × PolarChart)) : Prop :=
  ∀ z : ℝ × PairChart, z.1 ∈ Icc 0 1 → z.2.1 ∈ square → z.2.2.1 ≠ z.2.2.2 →
    extDeriv (pairForm A) z = 0

theorem smoothAt_pairForm {A : ThreeForm (ℝ × PolarChart)} (hA : PolarFormSmooth A) {z : ℝ × PairChart}
    (ht : z.1 ∈ Icc 0 1) (hb : z.2.1 ∈ square) (hd : z.2.2.1 ≠ z.2.2.2) :
    ContDiffAt ℝ ∞ (pairForm A) z := by
  let f (y : ℝ × PairChart) := (y.1,pairToPolar y.2)
  have hn := sub_ne_zero.mpr hd.symm
  have hf : ContDiffAt ℝ ∞ f z := contDiffAt_fst.prodMk ((smooth_pairToPolar hn).comp z contDiffAt_snd)
  exact smoothAt_pull hf (hA z.1 ht (pairToPolar z.2) hb (norm_nonneg _) (norm_normalize_eq_one_iff.mpr hn))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem smoothAt_numberedProduct {k n : ℕ} (num : Fin k × Fin 3 ≃ Fin n) {x : P}
    (B : Fin k → ThreeForm P) (hB : ∀ e, ContDiffAt ℝ ∞ (B e) x) :
    ContDiffAt ℝ ∞ (fun y ↦ numberedEdgeWedge num (B · y)) x :=
  (reindexSlots (P := P) num).contDiff.contDiffAt.comp x (smoothAt_edge_product B hB)

theorem graphForm_closed_of_regular {A : ThreeForm (ℝ × PolarChart)} (hA : PolarFormSmooth A)
    (hc : PairFormClosed A) (f : Fin 6 → P → ℝ × PairChart) {x : P}
    (hf : ∀ e, ContDiffAt ℝ ∞ (f e) x) (hp : ∀ e, (f e x).1 ∈ Icc 0 1 ∧
      (f e x).2.1 ∈ square ∧ (f e x).2.2.1 ≠ (f e x).2.2.2) :
    DifferentiableAt ℝ (cylinderGraphForm A f) x ∧ extDeriv (cylinderGraphForm A f) x = 0 := by
  let B (e : Fin 6) := pull (f e) (pairForm A)
  have hs (e) := smoothAt_pairForm hA (hp e).1 (hp e).2.1 (hp e).2.2
  have hB (e : Fin 6) : ContDiffAt ℝ ∞ (B e) x := smoothAt_pull (hf e) (hs e)
  constructor
  · exact (smoothAt_numberedProduct (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18) B hB).differentiableAt (by simp)
  · apply extDeriv_numberedEdgeWedge (n := 17) finProdFinEquiv B (fun e ↦ (hB e).differentiableAt (by simp))
    intro e
    change extDeriv (fun y ↦ (pairForm A (f e y)).compContinuousLinearMap (fderiv ℝ (f e) y)) x = 0
    rw [extDeriv_pullback ((hs e).differentiableAt (by simp)) (hf e) (by simp),hc _ (hp e).1 (hp e).2.1 (hp e).2.2]
    ext
    rfl

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
