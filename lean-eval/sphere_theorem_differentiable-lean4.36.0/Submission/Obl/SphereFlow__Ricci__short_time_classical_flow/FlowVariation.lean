import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SmoothGauge

/-! The variational equation and metric pullback derivative for the actual Euclidean flow. -/

open Set
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace EuclideanGauge

open EulerSmoothBanachFlow EulerContinuousTimeIntegral EulerVolterraConvolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)

/-- The Jacobian of the constructed flow solves the linearized ODE, including at t=0. -/
theorem flow_jacobian_hasDerivWithinAt (x : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => fderiv ℝ ((flowData T hT A).forward s) x)
      ((fderiv ℝ (A.field t : E → E) ((flowData T hT A).forward t x)).comp
        (fderiv ℝ ((flowData T hT A).forward t) x)) (Icc (0 : ℝ) T) t := by
  have h := (jacobianEvolution T hT A x).derivative t
  simp only [SmoothTimeField.superposition_apply, SmoothTimeField.derivative,
    SmoothTimeField.derivativeField_eq, pathFamily_apply] at h
  have h' : HasDerivWithinAt
      (fun s => fderiv ℝ ((flowData T hT A).forward s) x)
      ((fderiv ℝ (A.field t : E → E) ((flowData T hT A).forward t x)).comp
        ((jacobianEvolution T hT A x).forward t)) (Icc (0 : ℝ) T) t := by
    apply h.congr_of_mem _ t.property
    intro s hs
    rw [forward_fderiv T hT A ⟨s, hs⟩]
    simp only [extendPath, projIcc_of_mem hT hs]
  simpa only [forward_fderiv] using h'

/-- The transported tangent vector solves the variational equation. -/
theorem flow_tangent_hasDerivWithinAt (x v : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => fderiv ℝ ((flowData T hT A).forward s) x v)
      (fderiv ℝ (A.field t : E → E) ((flowData T hT A).forward t x)
        (fderiv ℝ ((flowData T hT A).forward t) x v)) (Icc (0 : ℝ) T) t := by
  simpa using (flow_jacobian_hasDerivWithinAt T hT A x t).clm_apply
    (hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) T) v)

lemma bilinear_apply_hasDerivWithinAt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {D : Set ℝ} {t : ℝ}
    {B : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {B' : V →L[ℝ] V →L[ℝ] ℝ}
    {v w : ℝ → V} {v' w' : V}
    (hB : HasDerivWithinAt B B' D t)
    (hv : HasDerivWithinAt v v' D t) (hw : HasDerivWithinAt w w' D t) :
    HasDerivWithinAt (fun s => B s (v s) (w s))
      (B' (v t) (w t) + B t v' (w t) + B t (v t) w') D t := by
  convert (hB.clm_apply hv).clm_apply hw using 1

/-- Chain and product rules give the exact coordinate metric evolution under the flow.
The spacetime derivative of the coefficient is within the closed slab. -/
theorem flow_metric_hasDerivWithinAt
    (B : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (x v w : E) (t : Icc (0 : ℝ) T)
    (B' : (ℝ × E) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (hB : HasFDerivWithinAt B B' (Icc (0 : ℝ) T ×ˢ univ)
      (t, (flowData T hT A).forward t x)) :
    HasDerivWithinAt
      (fun s => B (s, (flowData T hT A).forward s x)
        (fderiv ℝ ((flowData T hT A).forward s) x v)
        (fderiv ℝ ((flowData T hT A).forward s) x w))
      (B' (1, A.field t ((flowData T hT A).forward t x))
          (fderiv ℝ ((flowData T hT A).forward t) x v)
          (fderiv ℝ ((flowData T hT A).forward t) x w) +
        B (t, (flowData T hT A).forward t x)
          (fderiv ℝ (A.field t : E → E) ((flowData T hT A).forward t x)
            (fderiv ℝ ((flowData T hT A).forward t) x v))
          (fderiv ℝ ((flowData T hT A).forward t) x w) +
        B (t, (flowData T hT A).forward t x)
          (fderiv ℝ ((flowData T hT A).forward t) x v)
          (fderiv ℝ (A.field t : E → E) ((flowData T hT A).forward t x)
            (fderiv ℝ ((flowData T hT A).forward t) x w))) (Icc (0 : ℝ) T) t := by
  have hp : HasDerivWithinAt (fun s => (s, (flowData T hT A).forward s x))
      (1, A.field t ((flowData T hT A).forward t x)) (Icc (0 : ℝ) T) t :=
    (hasDerivWithinAt_id (t : ℝ) (Icc (0 : ℝ) T)).prodMk
      (flow_hasDerivWithinAt T hT A x t)
  have hBc := HasFDerivWithinAt.comp_hasDerivWithinAt
    (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ) (F := ℝ × E)
    (l := B) (l' := B') (t : ℝ) hB hp
    (show MapsTo (fun s => (s, (flowData T hT A).forward s x))
      (Icc (0 : ℝ) T) (Icc (0 : ℝ) T ×ˢ univ) from fun s hs => ⟨hs, mem_univ _⟩)
  exact bilinear_apply_hasDerivWithinAt hBc
    (flow_tangent_hasDerivWithinAt T hT A x v t)
    (flow_tangent_hasDerivWithinAt T hT A x w t)

end EuclideanGauge
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
