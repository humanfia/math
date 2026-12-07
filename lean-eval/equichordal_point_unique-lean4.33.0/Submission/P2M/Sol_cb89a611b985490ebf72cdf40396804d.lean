import Submission.P2M.Context_1eb5442bee1b45948debee3973eba804
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic
                                                   
                                      
                                                                
                     

open Topology Filter Metric Set
set_option autoImplicit false

private noncomputable def complexifiedScalarSeries
    (p : FormalMultilinearSeries ℝ ℝ ℝ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ
    (fun n => Complex.ofReal (p.coeff n))

private theorem complexifiedScalarSeries_norm
    (p : FormalMultilinearSeries ℝ ℝ ℝ) (n : ℕ) :
    ‖complexifiedScalarSeries p n‖ = ‖p n‖ := by
  simp [complexifiedScalarSeries,
    FormalMultilinearSeries.norm_apply_eq_norm_coef]

private theorem complexifiedScalarSeries_radius
    (p : FormalMultilinearSeries ℝ ℝ ℝ) :
    (complexifiedScalarSeries p).radius = p.radius := by
  apply le_antisymm
  · apply FormalMultilinearSeries.radius_le_of_le
    intro n
    rw [complexifiedScalarSeries_norm]
  · apply FormalMultilinearSeries.radius_le_of_le
    intro n
    rw [complexifiedScalarSeries_norm]

theorem _root_.P2M_Sol_cb89a611b985490ebf72cdf40396804d.solution
    {f : ℝ → ℝ} {t₀ : ℝ} (hf : AnalyticAt ℝ f t₀) :
    ∃ ε > 0, ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (Metric.ball (t₀ : ℂ) ε) ∧
      (∀ t : ℝ, (t : ℂ) ∈ Metric.ball (t₀ : ℂ) ε →
        F t = Complex.ofReal (f t)) := by
  rcases hf with ⟨p, r, hp⟩
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos with ⟨ε, hε0, hεr⟩
  let q := complexifiedScalarSeries p
  have hqr : (ε : ENNReal) < q.radius := by
    rw [complexifiedScalarSeries_radius]
    exact hεr.trans_le hp.r_le
  have hq0 : 0 < q.radius := lt_of_lt_of_le (by simpa using hε0) hqr.le
  refine ⟨(ε : ℝ), by exact_mod_cast hε0,
    fun z => q.sum (z - (t₀ : ℂ)), ?_, ?_⟩
  · intro z hz
    apply (q.hasFPowerSeriesOnBall hq0).comp_sub (t₀ : ℂ) |>.analyticAt_of_mem
    apply Metric.eball_subset_eball hqr.le
    simpa only [zero_add, Metric.eball_coe] using hz
  · intro t ht
    have htreal : t - t₀ ∈ Metric.eball (0 : ℝ) r := by
      apply Metric.eball_subset_eball hεr.le
      rw [Metric.eball_coe]
      have htnorm : ‖(t : ℂ) - (t₀ : ℂ)‖ < (ε : ℝ) := by
        simpa [Metric.mem_ball, dist_eq_norm] using ht
      rw [← Complex.ofReal_sub, Complex.norm_real] at htnorm
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs] using htnorm
    have htcomplex : (t : ℂ) - (t₀ : ℂ) ∈
        Metric.eball (0 : ℂ) q.radius := by
      apply Metric.eball_subset_eball hqr.le
      rw [Metric.eball_coe]
      simpa [Metric.mem_ball, dist_eq_norm] using ht
    have hpSum : HasSum
        (fun n => p n (fun _ => t - t₀)) (f t) := by
      have heq : t₀ + (t - t₀) = t := by ring
      simpa only [heq] using hp.hasSum htreal
    have hpComplex := Complex.ofRealCLM.hasSum hpSum
    have hqSum := q.hasSum htcomplex
    apply hqSum.unique
    apply hpComplex.congr
    intro n
    simp [q, complexifiedScalarSeries]


