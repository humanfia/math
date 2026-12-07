-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/NormalizedCurvature.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/NormalizedCurvature.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.NormalizedCharts
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.PulledCurvature

/-! # Radial gauge for the physical curvature in normalized coordinates -/

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedMonopole Submission.Lib.ReebFlow Submission.Lib.RadialGauge
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 4

/-- Pull a varying bilinear form through the fixed linear part of the affine
normalization at one center. -/
def affineBilinearMap (L : HeatSpace →L[ℝ] BoxSpace) : BilinearForm BoxSpace →L[ℝ] BilinearForm HeatSpace :=
  LinearMap.toContinuousLinearMap {
    toFun := fun F ↦ F.bilinearComp L L
    map_add' := fun _ _ ↦ by apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v; rfl
    map_smul' := fun _ _ ↦ by apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v; rfl }

theorem affineBilinearMap_norm (L : HeatSpace →L[ℝ] BoxSpace) : ‖affineBilinearMap L‖ ≤ ‖L‖^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro F
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  calc
    _ ≤ ‖F‖*‖L v‖*‖L w‖ := F.le_opNorm₂ .. 
    _ ≤ ‖F‖*(‖L‖*‖v‖)*(‖L‖*‖w‖) := mul_le_mul
      (mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg F)) (L.le_opNorm _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

def normalizedPotential (f : Frame I M) (e : BoxSpace → M) (P : OneForm I (M := M)) (p : BoxSpace)
    (z : HeatSpace) : Covector HeatSpace :=
  (pullOne I e P (chartPlace f e p z)).comp (centerFrameMap f e p)

def normalizedCurvature (f : Frame I M) (e : BoxSpace → M) (F : TwoForm I (M := M)) (p : BoxSpace)
    (z : HeatSpace) : BilinearForm HeatSpace :=
  affineBilinearMap (centerFrameMap f e p) (chartCurvature e F (chartPlace f e p z))

theorem normalizedPotential_smoothAt (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) (P : OneForm I (M := M)) (p : BoxSpace) {z : HeatSpace}
    (hz : chartPlace f e p z ∈ box) : ContDiffAt ℝ ∞ (normalizedPotential f e P p) z := by
  have hplace : ContDiff ℝ ∞ (chartPlace f e p) := contDiff_const.add (centerFrameMap f e p).contDiff
  exact ((pullOne_smoothAt P (he _ (box_in_double hz)).2.1).comp z hplace.contDiffAt).clm_comp contDiffAt_const

variable [T2Space M]

theorem normalizedCurvature_smoothAt (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {P : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (hd : IsExteriorDerivative I P F) (p : BoxSpace) {z : HeatSpace}
    (hz : chartPlace f e p z ∈ box) : ContDiffAt ℝ ∞ (normalizedCurvature f e F p) z := by
  have hplace : ContDiff ℝ ∞ (chartPlace f e p) := contDiff_const.add (centerFrameMap f e p).contDiff
  exact (affineBilinearMap (centerFrameMap f e p)).contDiff.comp_contDiffAt z
    ((chartCurvature_smoothAt f he hd hz).comp z hplace.contDiffAt)

theorem normalized_curv_eq (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {P : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (hd : IsExteriorDerivative I P F) (p : BoxSpace) {z : HeatSpace}
    (hz : chartPlace f e p z ∈ box) (v w : HeatSpace) :
    curv (normalizedPotential f e P p) z v w = normalizedCurvature f e F p z v w := by
  let L := centerFrameMap f e p
  let A := pullOne I e P
  let q := chartPlace f e p z
  let R := (ContinuousLinearMap.compL ℝ HeatSpace BoxSpace ℝ).flip L
  have hA := (pullOne_smoothAt P (he q (box_in_double hz)).2.1).differentiableAt (by simp)
  have h := R.hasFDerivAt.comp z (hA.hasFDerivAt.comp z (chartPlace_hasFDerivAt f e p z))
  change HasFDerivAt (normalizedPotential f e P p) _ z at h
  rw [curv,h.fderiv]
  exact chart_curvature he hd hz (L v) (L w)

theorem normalized_curvature_skew (f : Frame I M) (e : BoxSpace → M)
    {P : OneForm I (M := M)} {F : TwoForm I (M := M)} (hd : IsExteriorDerivative I P F)
    (p : BoxSpace) (z v w : HeatSpace) :
    normalizedCurvature f e F p z v w = -normalizedCurvature f e F p z w v :=
  exteriorDerivative_skew hd _ _ _

theorem normalizedCurvature_jet (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {P : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (hd : IsExteriorDerivative I P F) (p : BoxSpace) {z : HeatSpace}
    (hz : chartPlace f e p z ∈ box) {m B J : ℝ} (hJ : 0 ≤ J)
    (hL : ‖centerFrameMap f e p‖ ≤ m)
    (hn : ‖chartCurvature e F (chartPlace f e p z)‖ ≤ B)
    (hDn : ‖fderiv ℝ (chartCurvature e F) (chartPlace f e p z)‖ ≤ J) :
    ‖normalizedCurvature f e F p z‖ ≤ m^2*B ∧ ‖fderiv ℝ (normalizedCurvature f e F p) z‖ ≤ m^3*J := by
  let L := centerFrameMap f e p
  let A := affineBilinearMap L
  let q := chartPlace f e p z
  have ha : ‖A‖ ≤ m^2 := (affineBilinearMap_norm L).trans (pow_le_pow_left₀ (norm_nonneg L) hL 2)
  have hh := ((chartCurvature_smoothAt f he hd hz).differentiableAt (by simp)).hasFDerivAt
  have h := A.hasFDerivAt.comp z (hh.comp z (chartPlace_hasFDerivAt f e p z))
  change HasFDerivAt (normalizedCurvature f e F p) _ z at h
  refine ⟨(A.le_opNorm _).trans (mul_le_mul ha hn (norm_nonneg _) (sq_nonneg m)),?_⟩
  rw [h.fderiv]
  apply (A.opNorm_comp_le _).trans
  have hinner := ((fderiv ℝ (chartCurvature e F) q).opNorm_comp_le L).trans
    (mul_le_mul hDn hL (norm_nonneg _) hJ)
  exact (mul_le_mul ha hinner (norm_nonneg _) (sq_nonneg m)).trans_eq (by ring)

omit [T2Space M] in
/-- The frozen magnetic vector of the normalized curvature is exactly the
physical vector against which the variation of the connection is traced. -/
theorem normalizedCurvature_center (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) (F : TwoForm I (M := M)) (p : BoxSpace) (hp : p ∈ box)
    (i j : Fin 3) :
    normalizedCurvature f e F p 0 ((EuclideanSpace.basisFun (Fin 3) ℝ) i)
      ((EuclideanSpace.basisFun (Fin 3) ℝ) j) = F (e p) (f.vec i (e p)) (f.vec j (e p)) := by
  let L := centerFrameMap f e p
  let D := mfderiv 𝓘(ℝ,BoxSpace) I e p
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hL (k : Fin 3) : L (b k) = boxFrameVector f e k p := by
    change centerFrameMap f e p (b k) = _
    rw [centerFrameMap_apply]
    simp [b,EuclideanSpace.basisFun_apply,PiLp.single_apply,EuclideanSpace.single]
  have hD (k : Fin 3) : D (L (b k)) = f.vec k (e p) := by
    rw [hL]
    exact ((chart_invertible he hp).inverse_apply_eq.mp rfl).symm
  have hq : chartPlace f e p 0 = p := by simp [chartPlace]
  change F (e (chartPlace f e p 0)) (mfderiv 𝓘(ℝ,BoxSpace) I e (chartPlace f e p 0) (L (b i)))
    (mfderiv 𝓘(ℝ,BoxSpace) I e (chartPlace f e p 0) (L (b j))) = _
  rw [hq]
  change F (e p) (D (L (b i))) (D (L (b j))) = _
  rw [hD,hD]

end
end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
