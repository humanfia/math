import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_polyhedral_shell_pi1_retraction
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_shell_pi1_retraction.euclideanThreeHalfSpaceChart, obligation o321, Submission/Obl/hs_polyhedral_shell_pi1_retraction/HalfSpaceModel.lean:27-62, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o240/x0452, commit 8aa70b35a8d1ed9ca899a21ad980547fcb3fd766,
--     Submission/Obl/hs_separator_product_region/HalfSpaceModel.lean.
--   where it stands there: namespace Submission.Obl.hs_polyhedral_shell_pi1_retraction | open Set Topology
/-- Euclidean three-space is the interior of the half-space model, with the
normal coordinate exponentiated. -/
noncomputable def euclideanThreeHalfSpaceChart :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 3) where
  toFun x := ⟨WithLp.toLp 2 ![Real.exp (x 0), x 1, x 2], (Real.exp_pos _).le⟩
  invFun y := WithLp.toLp 2 ![Real.log (y.val 0), y.val 1, y.val 2]
  source := univ
  target := {y | 0 < y.val 0}
  map_source' x _ := Real.exp_pos _
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    ext i
    fin_cases i <;> simp
  right_inv' y hy := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [Real.exp_log hy]
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := by
    apply Continuous.continuousOn
    fun_prop
  continuousOn_invFun := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.comp
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · change ContinuousAt (fun z : EuclideanHalfSpace 3 => Real.log (z.val 0)) y
      have h0 : ContinuousAt (fun z : EuclideanHalfSpace 3 => z.val 0) y := by fun_prop
      exact h0.log (ne_of_gt hy)
    · change ContinuousAt (fun z : EuclideanHalfSpace 3 => z.val 1) y
      fun_prop
    · change ContinuousAt (fun z : EuclideanHalfSpace 3 => z.val 2) y
      fun_prop

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_polyhedral_shell_pi1_retraction
end

end
