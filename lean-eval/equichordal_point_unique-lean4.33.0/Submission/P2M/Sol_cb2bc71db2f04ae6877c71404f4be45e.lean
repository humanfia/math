import Submission.P2M.Context_ec30222d32394ec3862b5366ea77657b
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic
                                         
                                                   
                                                         
                                       
                                            
                                                 
                     

open Topology Filter Metric Set

namespace Geometry.Equichordal

private theorem iteratedDeriv_line_eq
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) (y : E) (n : ℕ) :
    iteratedDeriv n (fun t : ℂ ↦ f (x + t • y)) 0 =
      iteratedFDeriv ℂ n f x (fun _ ↦ y) := by
  rcases hf with ⟨p, r, hp⟩
  let u : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight y
  have hpShift : HasFPowerSeriesAt (fun z ↦ f (z - (-x))) p (x + (-x)) :=
    hp.hasFPowerSeriesAt.comp_sub (-x)
  have hpShift' : HasFPowerSeriesAt (fun z ↦ f (z + x)) p 0 := by
    simpa only [sub_neg_eq_add, add_neg_cancel] using hpShift
  have hpShiftAt : HasFPowerSeriesAt (fun z ↦ f (z + x)) p (u 0) := by
    simpa [u] using hpShift'
  have hpLine : HasFPowerSeriesAt
      ((fun z ↦ f (z + x)) ∘ u) (p.compContinuousLinearMap u) 0 := by
    exact hpShiftAt.compContinuousLinearMap (u := u) (x := (0 : ℂ))
  rcases hpLine with ⟨r', hpLine⟩
  rw [iteratedDeriv_eq_iteratedFDeriv]
  calc
    iteratedFDeriv ℂ n (fun t : ℂ ↦ f (x + t • y)) 0 (fun _ ↦ 1) =
        iteratedFDeriv ℂ n ((fun z ↦ f (z + x)) ∘ u) 0 (fun _ ↦ 1) := by
      congr 2
      funext t
      simp [u]
      abel_nf
    _ = n.factorial • (p.compContinuousLinearMap u n) (fun _ ↦ 1) := by
      rw [hpLine.factorial_smul (1 : ℂ) n]
    _ = n.factorial • p n (fun _ ↦ y) := by
      congr 1
      rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
      congr 1
      funext i
      simp [u]
    _ = iteratedFDeriv ℂ n f x (fun _ ↦ y) := hp.factorial_smul y n

end Geometry.Equichordal

open Geometry.Equichordal

theorem _root_.P2M_Sol_cb2bc71db2f04ae6877c71404f4be45e.solution
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {x y : E} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall x R))
    (hy : 2 * ‖y‖ ≤ R) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ •
      iteratedFDeriv ℂ n f x (fun _ ↦ y)) (f (x + y)) := by
  let φ : ℂ → F := fun t ↦ f (x + t • y)
  have hmap : MapsTo (fun t : ℂ ↦ x + t • y)
      (Metric.closedBall 0 2) (Metric.closedBall x R) := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_smul]
    calc
      ‖t‖ * ‖y‖ ≤ 2 * ‖y‖ :=
        mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ ≤ R := hy
  have hφDiff : DifferentiableOn ℂ φ (Metric.closedBall 0 2) := by
    intro t ht
    exact ((hf _ (hmap ht)).differentiableAt.comp t
      (by fun_prop)).differentiableWithinAt
  have hpower := hφDiff.hasFPowerSeriesOnBall
    (R := (2 : NNReal)) (by norm_num)
  have hsum := hpower.hasSum_iteratedFDeriv
    (show (1 : ℂ) ∈ Metric.eball 0 ((2 : NNReal) : ENNReal) by
      norm_num [Metric.mem_eball])
  convert hsum using 1
  · funext n
    rw [← iteratedDeriv_eq_iteratedFDeriv]
    exact congrArg ((n.factorial : ℂ)⁻¹ • ·)
      (iteratedDeriv_line_eq
        (hf _ (Metric.mem_closedBall_self hR.le)) y n).symm
  · simp [φ]

