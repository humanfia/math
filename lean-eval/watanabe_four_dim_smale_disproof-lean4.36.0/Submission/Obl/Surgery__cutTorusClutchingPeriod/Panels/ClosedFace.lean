import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.ProperFace
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.ClosedFace
import Submission.Lib.GraphCutoffFlux

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, ClosedFace.lean. -/

/-!
# Signed normal coefficients on closed sector boxes

Projection to a coordinate face fixes every tangential basis vector. The
proper and total trace theorems give vanishing on the relative interiors.
Continuity along a segment in the face gives the same value at every corner.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.DiskGraphCalculus Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open Set Filter Topology Function
open scoped ContDiff

noncomputable section

export Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
  (eraseCoordinate eraseCoordinate_apply eraseCoordinate_eq_self eraseCoordinate_frame
   tangential_coefficient_zero face_zero_of_positive)

private theorem continuousOn_normalCoefficient {n : ℕ} {K : Set (Coord (n+1))}
    {A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ} (hA : ContinuousOn A K) (i : Fin (n+1)) :
    ContinuousOn (normalCoefficients A i) K :=
  continuousOn_const.mul ((ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth coordinateFrame)).continuous.comp_continuousOn hA)

namespace CylinderSector

variable (s : CylinderSector (Coord 19))

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderSector (numberedGraph)

theorem smoothAt_numberedGraph_of_regular {A : ThreeForm (ℝ × PolarChart)} (hA : PolarFormSmooth A) {x : Coord 19} (hx : s.valid x) :
    ContDiffAt ℝ ∞ (s.numberedGraph A) x :=
  (reindexSlots (P := Coord 19) (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)).contDiff.contDiffAt.comp x (s.smoothAt_graph_of_regular hA hx)

def TotalFaceVanishes (A : ThreeForm (ℝ × PolarChart)) : Prop :=
  ∀ {g : Coord 19 → Coord 19} {x : Coord 19}, DifferentiableAt ℝ g x → s.valid (g x) →
    (∀ y, s.ratios (g y) 0 = 0) → (∀ k ≠ 0, 0 < s.ratios (g x) k) →
    (s.graph A (g x)).compContinuousLinearMap (fderiv ℝ g x) = 0

private theorem normalCoefficient_regular {A : ThreeForm (ℝ × PolarChart)} (hsym : PairFormSymmetric A)
    (htotal : s.TotalFaceVanishes A) (slots : Fin 3 ↪ Fin 19)
    (hr : ∀ x l, s.ratios x l = x (slots l)) {k : Fin 3} {x : Coord 19} (hx : s.valid x)
    (hzero : x (slots k) = 0) (hpos : ∀ l ≠ k, 0 < s.ratios x l) :
    normalCoefficients (s.numberedGraph A) (slots k) x = 0 := by
  let L := eraseCoordinate (slots k)
  have hL : L x = x := eraseCoordinate_eq_self _ hzero
  have hx' : s.valid (L x) := by rwa [hL]
  have hface (y) : s.ratios (L y) k = 0 := by simp [hr,L,eraseCoordinate_apply]
  have Ht : (s.graph A (L x)).compContinuousLinearMap (fderiv ℝ L x) = 0 := by
    by_cases hk : k = 0
    · subst k
      exact htotal L.differentiableAt hx' hface (by simpa only [hL] using hpos)
    · apply s.graph_trace_radial_of_symmetric hsym L.differentiableAt hx' hface
      simpa only [hL] using hpos 0 (Ne.symm hk)
  rw [hL,L.fderiv] at Ht
  unfold normalCoefficients numberedGraph
  rw [tangential_coefficient_zero _ _ Ht,mul_zero]

/-- Signed face coefficients in the exact format of
GraphCutoffFlux.bounded_sectorLog_flux. This covers all closed-box corners. -/
theorem normalCoefficient_zero_of_traces {A : ThreeForm (ℝ × PolarChart)} (hA : PolarFormSmooth A)
    (hsym : PairFormSymmetric A) (htotal : s.TotalFaceVanishes A) (slots : Fin 3 ↪ Fin 19)
    (hr : ∀ x l, s.ratios x l = x (slots l)) {a b : Coord 19}
    (ha : ∀ k, a (slots k) = 0) (hb : ∀ k, 0 < b (slots k))
    (hdom : ∀ x ∈ Icc a b, s.valid x) (k : Fin 3) {x : Coord 19} (hx : x ∈ Icc a b) (hz : x (slots k) = 0) :
    normalCoefficients (s.numberedGraph A) (slots k) x = 0 := by
  apply face_zero_of_positive slots ha hb k _ _ hx hz
  · exact continuousOn_normalCoefficient (fun y hy ↦
      (s.smoothAt_numberedGraph_of_regular hA (hdom y hy)).continuousAt.continuousWithinAt) _
  · intro y hy h0 hp
    exact s.normalCoefficient_regular hsym htotal slots hr (hdom y hy) h0 (fun l hl ↦ hr y l ▸ hp l hl)

end CylinderSector

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
