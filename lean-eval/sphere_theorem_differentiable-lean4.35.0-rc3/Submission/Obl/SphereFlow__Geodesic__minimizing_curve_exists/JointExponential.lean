import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.LocalExponential
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.LocalInverse

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateSpray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Subtract the base point so that the differential of the joint endpoint map is the identity
on the zero section. -/
noncomputable def jointExponential (f : E × E → E × E) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (p : E × E) : E × E :=
  (p.1, exponential f hf hc p.1 p.2 - p.1)

theorem jointExponential_contDiff (f : E × E → E × E) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ContDiff ℝ ∞ (jointExponential f hf hc) :=
  contDiff_fst.prodMk
    ((contDiff_fst.comp (StaticFlow.spatial_contDiff f hf hc 1 ⟨zero_le_one, le_rfl⟩)).sub
      contDiff_fst)

theorem jointExponential_hasFDerivAt_zero
    (f : E × E → E × E) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (q : E) (hzero : f (q, 0) = 0)
    (hd : HasFDerivAt f zeroVelocityLinearization (q, 0)) :
    HasFDerivAt (jointExponential f hf hc) (ContinuousLinearMap.id ℝ (E × E)) (q, 0) := by
  have hF := ((StaticFlow.spatial_contDiff f hf hc 1 ⟨zero_le_one, le_rfl⟩).differentiable
    (by simp) (q, 0)).hasFDerivAt
  rw [StaticFlow.fderiv_fixed_square_zero f hf hc (q, 0) hzero
    zeroVelocityLinearization hd.fderiv linearization_square_zero 1 ⟨zero_le_one, le_rfl⟩,
    one_smul] at hF
  have hp : HasFDerivAt (Prod.fst : E × E → E) (ContinuousLinearMap.fst ℝ E E) (q, 0) :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
  have h := hp.prodMk (hF.fst.sub hp)
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro p
  change (p.1, (p + zeroVelocityLinearization p).1 - p.1) = p
  change (p.1, p.1 + p.2 - p.1) = p
  simp


/-- The logarithm can be constructed simultaneously for all sufficiently close base points.
This is the uniform inverse-function input for short-segment regularity. -/
theorem exists_joint_exponential_inverse
    (f : E × E → E × E) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (q : E) (hzero : f (q, 0) = 0)
    (hd : HasFDerivAt f zeroVelocityLinearization (q, 0)) :
    ∃ e : OpenPartialHomeomorph (E × E) (E × E),
      (e : E × E → E × E) = jointExponential f hf hc ∧ (q, 0) ∈ e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target :=
  exists_smooth_local_inverse (jointExponential_contDiff f hf hc)
    (jointExponential_hasFDerivAt_zero f hf hc q hzero hd)

end CoordinateSpray
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
