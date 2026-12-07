import Submission.P2M.Context_1e7d9b4af74e449582847b082223d454
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic
                                      
                                     
                                              
                                           
                     

open Filter Topology Metric Set

private theorem analytic_power_bound (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (n : ℕ)
    (ho : (n : ℕ∞) ≤ analyticOrderAt f 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z‖ ≤ C * ‖z‖ ^ n := by
  obtain ⟨g, hg, hfg⟩ := (natCast_le_analyticOrderAt hf).mp ho
  let C := ‖g 0‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hmem : Set.Iio C ∈ 𝓝 ‖g 0‖ := Iio_mem_nhds (by dsimp [C]; linarith)
  have hgb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖g z‖ < C :=
    hg.continuousAt.norm.preimage_mem_nhds hmem
  refine ⟨C, hC, ?_⟩
  filter_upwards [hfg, hgb] with z hfac hgz
  calc
    ‖f z‖ = ‖z‖ ^ n * ‖g z‖ := by rw [hfac]; simp
    _ ≤ ‖z‖ ^ n * C := mul_le_mul_of_nonneg_left hgz.le (by positivity)
    _ = C * ‖z‖ ^ n := mul_comm _ _

theorem _root_.P2M_Sol_3dea61b42f844744bb9e2cd39b97a6c4.solution (c : ℂ) (φ : ℂ → ℂ × ℂ)
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = (c, 0)) (hx : (deriv φ 0).1 = 0) :
    ∃ P Q r : ℝ, 0 < P ∧ 0 < Q ∧ 0 < r ∧
      AnalyticOnNhd ℂ φ (ball 0 r) ∧
      ∀ z : ℂ, ‖z‖ < r → ‖(φ z).1 - c‖ ≤ P * ‖z‖ ^ 2 ∧ ‖(φ z).2‖ ≤ Q * ‖z‖ := by
  let f := fun z : ℂ ↦ (φ z).1 - c
  let g := fun z : ℂ ↦ (φ z).2
  have hfst : AnalyticAt ℂ (fun z ↦ (φ z).1) 0 :=
    analyticAt_fst.comp hφ
  have hf : AnalyticAt ℂ f 0 := hfst.sub analyticAt_const
  have hg : AnalyticAt ℂ g 0 :=
    analyticAt_snd.comp hφ
  have hfzero : f 0 = 0 := by simp [f, hφ0]
  have hfderiv : deriv f 0 = 0 := by
    have H : HasDerivAt f (deriv φ 0).1 0 :=
      hφ.differentiableAt.hasFDerivAt.fst.hasDerivAt.sub_const c
    simpa [hx] using H.deriv
  have hfo : (2 : ℕ∞) ≤ analyticOrderAt f 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr
    intro i hi
    interval_cases i
    · simpa using hfzero
    · simpa using hfderiv
  have hgo : (1 : ℕ∞) ≤ analyticOrderAt g 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg).mpr
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simp [g, hφ0]
  obtain ⟨P, hP, hfb⟩ := analytic_power_bound f hf 2 hfo
  obtain ⟨Q, hQ, hgb⟩ := analytic_power_bound g hg 1 hgo
  have H := hφ.eventually_analyticAt.and (hfb.and hgb)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp H
  refine ⟨P, Q, r, hP, hQ, hr, ?_, ?_⟩
  · intro z hz
    exact (hball hz).1
  · intro z hz
    have hzball : z ∈ ball (0 : ℂ) r := by simpa only [mem_ball, dist_zero_right] using hz
    simpa [f, g] using (hball hzball).2

