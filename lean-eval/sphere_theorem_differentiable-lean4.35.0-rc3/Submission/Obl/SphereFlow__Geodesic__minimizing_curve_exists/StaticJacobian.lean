import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.StaticFlow

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace StaticFlow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)

/-- The first variation of the autonomous flow is the constructed linear evolution. -/
noncomputable def jacobian (x : E) (t : ℝ) : E →L[ℝ] E :=
  (EulerSmoothBanachFlow.jacobianEvolution 1 zero_le_one (field f hf hcompact) x).forward
    (projIcc 0 1 zero_le_one t)

theorem jacobian_initial (x : E) :
    jacobian f hf hcompact x 0 = ContinuousLinearMap.id ℝ E := by
  unfold jacobian EulerSmoothBanachFlow.jacobianEvolution
  rw [projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)]
  exact EulerLinearDuhamel.constructedEvolution_initial _ _ _

theorem hasFDerivAt_label (x : E) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasFDerivAt (flow f hf hcompact t) (jacobian f hf hcompact x t) x := by
  unfold flow jacobian
  rw [projIcc_of_mem zero_le_one ht]
  exact EulerSmoothBanachFlow.forward_hasFDerivAt_label 1 zero_le_one
    (field f hf hcompact) ⟨t, ht⟩ x

theorem linearCoefficient (x : E) (t : Icc (0 : ℝ) 1) :
    ((field f hf hcompact).derivative.superposition
      (EulerSmoothBanachFlow.pathFamily 1 zero_le_one (field f hf hcompact) x)) t =
        fderiv ℝ f (flow f hf hcompact t x) := by
  change (field f hf hcompact).derivativeField t (flow f hf hcompact t x) = _
  rw [SmoothTimeField.derivativeField_eq]
  rfl

/-- The variation field satisfies the linearized autonomous equation. -/
theorem jacobian_hasDerivWithinAt (x v : E) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => jacobian f hf hcompact x s v)
      (fderiv ℝ f (flow f hf hcompact t x) (jacobian f hf hcompact x t v))
      (Icc (0 : ℝ) 1) t := by
  let A := field f hf hcompact
  let U := EulerSmoothBanachFlow.jacobianEvolution 1 zero_le_one A x
  have h := (U.derivative ⟨t, ht⟩).clm_apply
    ((hasDerivAt_const t v).hasDerivWithinAt (s := Icc (0 : ℝ) 1))
  have hb := linearCoefficient f hf hcompact x ⟨t, ht⟩
  change (A.derivative.superposition (EulerSmoothBanachFlow.pathFamily 1 zero_le_one A x))
    ⟨t, ht⟩ = fderiv ℝ f (flow f hf hcompact t x) at hb
  simp only [map_zero, add_zero, ContinuousLinearMap.comp_apply, hb] at h
  simpa only [jacobian, EulerVolterraConvolution.extendPath,
    projIcc_of_mem zero_le_one ht] using h

/-- At a stationary point with square-zero linearization the Jacobian is `id + t N`. -/
theorem fderiv_fixed_square_zero (x : E) (hx : f x = 0)
    (N : E →L[ℝ] E) (hN : fderiv ℝ f x = N) (hNN : ∀ v, N (N v) = 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    fderiv ℝ (flow f hf hcompact t) x = ContinuousLinearMap.id ℝ E + t • N := by
  let A := field f hf hcompact
  let U := EulerSmoothBanachFlow.jacobianEvolution 1 zero_le_one A x
  have hB (s : Icc (0 : ℝ) 1) :
      (A.derivative.superposition (EulerSmoothBanachFlow.pathFamily 1 zero_le_one A x)) s = N := by
    rw [linearCoefficient f hf hcompact, fixed f hf hcompact x hx, hN]
  rw [show fderiv ℝ (flow f hf hcompact t) x = U.forward ⟨t, ht⟩ from
    EulerSmoothBanachFlow.forward_fderiv 1 zero_le_one A ⟨t, ht⟩ x]
  ext v
  have hder (s : Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun r : ℝ => v + r • N v)
        ((A.derivative.superposition (EulerSmoothBanachFlow.pathFamily 1 zero_le_one A x)) s
          (v + (s : ℝ) • N v) + (0 : C(Icc (0 : ℝ) 1, E)) s) (Icc (0 : ℝ) 1) s := by
    simpa only [hB, map_add, map_smul, hNN, smul_zero, add_zero,
      ContinuousMap.zero_apply, one_smul, id_eq] using
      (((hasDerivAt_id (s : ℝ)).smul_const (N v)).const_add v).hasDerivWithinAt
  have hu := U.solution_unique 0 v (fun r : ℝ => v + r • N v) hder (by simp) ⟨t, ht⟩
  rw [U.solution_eq_operators, map_zero, add_zero] at hu
  have heval := congrArg (fun L : E →L[ℝ] E => L v)
    (EulerSmoothBanachFlow.initialOperator_evaluation 1 zero_le_one A x ⟨t, ht⟩)
  change U.initialOperator v ⟨t, ht⟩ = U.forward ⟨t, ht⟩ v at heval
  simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply] using (hu.trans heval).symm

end StaticFlow
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
