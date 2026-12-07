import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ReversedSamples
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.LipschitzPolygonStability
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.InverseDisplacement

open Set Function Metric Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__projectVertexStep Submission.Obl.Piccirillo__inscribedPolygonRoundings
open Submission.Lib.KnotMotion Submission.Lib.PolygonalMoves
open scoped NNReal Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- Sufficiently small ambient displacement in position and Lipschitz norm
preserves the sampled knot type in a prescribed open set. The new rim may
be given by any continuous, simple clock with the correct image. -/
theorem sample_inverse_perturbation_in_open {f : ℝ → R3} (reg : RegularParameter f)
    {W : Set R3} (ow : IsOpen W) (inW : range f ⊆ W) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ H : R3 ≃ₜ R3,
      (∀ x, dist (H x) x ≤ ε) → LipschitzWith ε (fun x => H x-x) →
      ∀ g : ℝ → R3, Continuous g → Periodic g period → InjOn g (Ico 0 period) →
      range g = H ⁻¹' range f → SampleEquivalenceIn W f g := by
  have compact : IsCompact (range f) := by
    rw [← Periodic.image_Icc reg.per period_pos 0]
    exact isCompact_Icc.image reg.cont
  obtain ⟨r,hr,guard⟩ := compact.exists_cthickening_subset_open ow inW
  obtain ⟨k,hk,perturb⟩ := projected_lipschitz_motion reg
  let b : ℝ≥0 := ⟨r,hr.le⟩
  let ε : ℝ≥0 := min (min (1/2) (k/2)) b
  have he : 0 < ε := lt_min (lt_min (by norm_num) (half_pos hk)) (show 0 < b from hr)
  have half : ε ≤ 1/2 := (min_le_left ..).trans (min_le_left ..)
  have small : 2*ε ≤ k := by
    have h : ε ≤ k/2 := (min_le_left ..).trans (min_le_right ..)
    calc
      2*ε ≤ 2*(k/2) := mul_le_mul_right h _
      _ = k := by rw [mul_comm,div_mul_cancel₀ _ (by norm_num)]
  refine ⟨ε,he,half,fun H dis lip g cg pg ig eq => ?_⟩
  let w (x : R3) := H.symm x-x
  let F (t : unitInterval) (s : ℝ) := f s+(t:ℝ) • w (f s)
  have pF : ProjectedFamily F := perturb w ((inverse_lipschitz_displacement H half lip).2.weaken small)
  have endpoint : range g = range (F 1) := by
    have pre : H ⁻¹' range f = H.symm '' range f := (H.toEquiv.image_symm_eq_preimage _).symm
    rw [eq,pre,←range_comp]
    congr 1
    funext s
    simp [F,w]
  have start : F 0 = f := by funext s; simp [F]
  rw [←start]
  apply pF.match_samples_in_open ow _ cg pg ig endpoint
  intro t s
  apply guard
  apply mem_cthickening_of_dist_le _ _ _ (range f) (mem_range_self s)
  have bound : ‖w (f s)‖ ≤ (ε:ℝ) := by
    rw [show ‖w (f s)‖ = dist (f s) (H.symm (f s)) from (dist_eq_norm' ..).symm]
    simpa only [H.apply_symm_apply] using dis (H.symm (f s))
  calc
    dist (F t s) (f s) = (t:ℝ)*‖w (f s)‖ := by simp [F,dist_eq_norm,norm_smul,abs_of_nonneg t.2.1]
    _ ≤ ‖w (f s)‖ := mul_le_of_le_one_left (norm_nonneg _) t.2.2
    _ ≤ ε := bound
    _ ≤ r := show (ε:ℝ) ≤ (b:ℝ) from NNReal.coe_le_coe.mpr (min_le_right ..)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
