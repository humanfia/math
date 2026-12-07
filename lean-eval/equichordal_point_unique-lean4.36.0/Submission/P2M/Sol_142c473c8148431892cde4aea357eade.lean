import Submission.P2M.Context_c7eb0888659e4fde82b8a64d6e81b475
import Submission.Theorems.Thm_Geometry_Equichordal_fanPredecessor_analytic_derivative
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_iff_slope_recurrence
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
                                                                           
                                                                              
                                                
                                           
                                          
                     

open Geometry.Equichordal ContinuousLinearMap Topology Filter Metric Set

theorem _root_.P2M_Sol_142c473c8148431892cde4aea357eade.solution (b μ x : ℂ) (s : Bool) (φ : ℂ → ℂ × ℂ)
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = (x, 0))
    (hx : x + b ≠ 0) (hsx : (if s then 1 else -1) - x - b ≠ 0) :
    let ψ := fun z : ℂ => fanPredecessor b s (φ (μ * z))
    ψ 0 = ((if s then 1 else -1) - x, 0) ∧
    HasDerivAt ψ
      (-μ * (deriv φ 0).1, fanTransverseFactor b μ x * (deriv φ 0).2) 0 ∧
    ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ ψ (ball 0 r) ∧
      ∀ z ∈ ball 0 r,
        φ (μ * z) ∈ fanPredecessorDomain b ∧
        (ψ z).1 - b ≠ 0 ∧
        CartesianAffineRelation b (semiProjectivePoint b (ψ z).1 (ψ z).2)
          (semiProjectivePoint b (φ (μ * z)).1 (φ (μ * z)).2) := by
  let g : ℂ → ℂ × ℂ := fun z => φ (μ * z)
  let ψ : ℂ → ℂ × ℂ := fun z => fanPredecessor b s (g z)
  change ψ 0 = _ ∧ HasDerivAt ψ _ 0 ∧ ∃ r : ℝ, _
  obtain ⟨hopen, han, haxis⟩ := fanPredecessor_analytic_derivative b s
  obtain ⟨hdom0, hcenter, hderiv⟩ := haxis x hx
  have hg0 : g 0 = (x, 0) := by simp [g, hφ0]
  have hg : AnalyticAt ℂ g 0 := by
    have hh : AnalyticAt ℂ φ (μ * 0) := by simpa using hφ
    exact hh.comp (analyticAt_const.mul analyticAt_id)
  have hψ0 : ψ 0 = ((if s then 1 else -1) - x, 0) := by
    change fanPredecessor b s (g 0) = _
    rw [hg0, hcenter]
  have hψ : AnalyticAt ℂ ψ 0 := by
    have hh : AnalyticAt ℂ (fanPredecessor b s) (g 0) := by
      rw [hg0]
      exact han _ hdom0
    exact hh.comp hg
  refine ⟨hψ0, ?_, ?_⟩
  · have hscale : HasDerivAt (fun z : ℂ => μ * z) μ 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul μ
    have hdg : HasDerivAt g (μ • deriv φ 0) 0 :=
      hφ.differentiableAt.hasDerivAt.scomp_of_eq 0 hscale (by simp)
    have hdψ := hderiv.comp_hasDerivAt_of_eq 0 hdg hg0.symm
    exact hdψ.congr_deriv (by
      apply Prod.ext
      · change -(μ * (deriv φ 0).1) = -μ * (deriv φ 0).1
        ring
      · change fanSlopeTransfer b x * (μ * (deriv φ 0).2) =
          fanTransverseFactor b μ x * (deriv φ 0).2
        unfold fanTransverseFactor
        ring)
  · have hdom : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ fanPredecessorDomain b :=
      hg.continuousAt.eventually (by
        rw [hg0]
        exact hopen.mem_nhds hdom0)
    have hne : ∀ᶠ z in 𝓝 (0 : ℂ), (ψ z).1 - b ≠ 0 :=
      (hψ.continuousAt.fst.sub continuousAt_const).eventually_ne (by
        change (ψ 0).1 - b ≠ 0
        rw [hψ0]
        exact hsx)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (hdom.and (hne.and hψ.eventually_analyticAt))
    refine ⟨r, hr, fun z hz => (hball z hz).2.2, ?_⟩
    intro z hz
    obtain ⟨hgz, hnz, _⟩ := hball z hz
    refine ⟨hgz, hnz, ?_⟩
    exact (cartesian_affine_iff_slope_recurrence b (ψ z).1 (ψ z).2
      (g z).1 (g z).2 hnz hgz.1 hgz.2).2 ⟨rfl, s, rfl⟩

