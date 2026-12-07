import Mathlib.Analysis.ODE.ExistUnique

open Function intervalIntegral MeasureTheory Metric Set
open scoped Nat NNReal Topology

namespace Submission.ODELocalFlow

noncomputable section

open ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ x : E}
  {a r L K : ℝ≥0}

theorem IsPicardLindelof.exists_localFlow_continuousOn_mem_closedBall
    (hf : IsPicardLindelof f t₀ x₀ a r L K) :
    ∃ α : E × ℝ → E,
      (∀ x ∈ closedBall x₀ r,
        α (x, t₀) = x ∧
        (∀ t ∈ Icc tmin tmax,
          HasDerivWithinAt (α ⟨x, ·⟩) (f t (α ⟨x, t⟩)) (Icc tmin tmax) t) ∧
        ∀ t ∈ Icc tmin tmax, α (x, t) ∈ closedBall x₀ a) ∧
      ContinuousOn α (closedBall x₀ r ×ˢ Icc tmin tmax) := by
  classical
  have (x) (hx : x ∈ closedBall x₀ r) := FunSpace.exists_isFixedPt_next hf hx
  choose curve hcurve using this
  set solution := fun (x : E) => if hx : x ∈ closedBall x₀ r then
    (curve x hx).compProj else 0 with hsolution_def
  have hsolution (x : E) (hx : x ∈ closedBall x₀ r) :
      solution x = (curve x hx).compProj := by
    rw [hsolution_def]
    beta_reduce
    rw [dif_pos hx]
  have hinitial (x : E) (hx : x ∈ closedBall x₀ r) : solution x t₀ = x := by
    rw [hsolution x hx, FunSpace.compProj_val, ← hcurve, FunSpace.next_apply₀]
  have hderiv (x : E) (hx : x ∈ closedBall x₀ r) (t : ℝ) (ht : t ∈ Icc tmin tmax) :
      HasDerivWithinAt (solution x) (f t (solution x t)) (Icc tmin tmax) t := by
    rw [hsolution x hx, FunSpace.compProj_apply]
    apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
      ((curve x hx).continuous_compProj.continuousOn)
      (fun _ ht' => (curve x hx).compProj_mem_closedBall hf.mul_max_le)
      x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hcurve]
    rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]
  have hrange (x : E) (hx : x ∈ closedBall x₀ r) (t : ℝ) (ht : t ∈ Icc tmin tmax) :
      solution x t ∈ closedBall x₀ a := by
    rw [hsolution x hx]
    exact (curve x hx).compProj_mem_closedBall hf.mul_max_le
  obtain ⟨L', hlipschitz⟩ := FunSpace.exists_forall_closedBall_funSpace_dist_le_mul hf
  have hsolution_lipschitz (t : ℝ) (ht : t ∈ Icc tmin tmax) :
      LipschitzOnWith L' (solution · t) (closedBall x₀ r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [hsolution x hx, hsolution y hy, FunSpace.compProj_apply, FunSpace.compProj_apply,
      ← FunSpace.toContinuousMap_apply_eq_apply, ← FunSpace.toContinuousMap_apply_eq_apply]
    have : Nonempty (Icc tmin tmax) := ⟨t₀⟩
    apply ContinuousMap.dist_le_iff_of_nonempty.mp
    exact hlipschitz x y hx hy (curve x hx) (curve y hy) (hcurve x hx) (hcurve y hy)
  refine ⟨uncurry solution, ?_, ?_⟩
  · intro x hx
    exact ⟨hinitial x hx, hderiv x hx, hrange x hx⟩
  · apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ L' _ hsolution_lipschitz
    intro x hx
    exact HasDerivWithinAt.continuousOn (hderiv x hx)

end

end Submission.ODELocalFlow
