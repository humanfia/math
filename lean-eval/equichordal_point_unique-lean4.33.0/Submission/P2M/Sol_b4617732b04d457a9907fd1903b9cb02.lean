import Submission.P2M.Context_49251037f480477b832cdb0897b6794a
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_exists_primitive_parametrization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Hausdorff
                                                                                    
                                          
                                              
                                               
                                            

open Geometry.Equichordal
open Topology Filter Metric Set

private theorem derivative_eventually_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hnonconst : ¬ ∀ᶠ z in 𝓝 a, f z = f a) :
    ∀ᶠ z in 𝓝[≠] a, deriv f z ≠ 0 := by
  apply hf.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro hzero
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and hzero)
  have heq : EqOn f (fun _ => f a) (ball a r) :=
    isOpen_ball.eqOn_of_deriv_eq isPreconnected_ball
      (fun z hz => (hball hz).1.differentiableAt.differentiableWithinAt)
      (differentiableOn_const _) (fun z hz => by simp [(hball hz).2])
      (mem_ball_self hr) rfl
  apply hnonconst
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
  exact heq hz

theorem _root_.P2M_Sol_b4617732b04d457a9907fd1903b9cb02.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ → E) (a : ℂ) (hf : AnalyticAt ℂ f a)
    (hnonconst : ¬ ∀ᶠ z in 𝓝 a, f z = f a) :
    ∃ r > 0, ∃ ψ : ℂ → E,
      AnalyticOnNhd ℂ ψ (closedBall 0 r) ∧
      Topology.IsClosedEmbedding (fun z : closedBall (0 : ℂ) r => ψ z) ∧
      ψ 0 = f a ∧ Filter.map ψ (𝓝 0) = Filter.map f (𝓝 a) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, z ≠ 0 → deriv ψ z ≠ 0) := by
  obtain ⟨d, hd, _, R, hR, φ, ψ, _, _, _, _, _, hψan, hψinj, hψ0, _, _, hψmap⟩ :=
    analyticAt_exists_primitive_parametrization f a hf hnonconst univ (by simp)
  have hRpow : 0 < R ^ d := pow_pos hR d
  have hnψ : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), ψ z = ψ 0 := by
    intro h
    have heq : ∀ᶠ z in 𝓝 (0 : ℂ), z = 0 := by
      filter_upwards [h, isOpen_ball.mem_nhds (mem_ball_self hRpow)] with z hz hzb
      exact hψinj hzb (mem_ball_self hRpow) hz
    have heq' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z = 0 :=
      heq.filter_mono nhdsWithin_le_nhds
    obtain ⟨z, hz, hz0⟩ := (heq'.and
      (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0)).exists
    exact hz0 hz
  have hderiv := derivative_eventually_ne_zero (hψan 0 (mem_ball_self hRpow)) hnψ
  have hderiv' : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → deriv ψ z ≠ 0 :=
    eventually_nhdsWithin_iff.mp hderiv
  obtain ⟨s, hs, hsmall⟩ := Metric.mem_nhds_iff.mp
    ((show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) (R ^ d) from
      isOpen_ball.mem_nhds (mem_ball_self hRpow)).and hderiv')
  have hsub : closedBall (0 : ℂ) (s / 2) ⊆ ball (0 : ℂ) s :=
    closedBall_subset_ball (by linarith)
  have hsource : closedBall (0 : ℂ) (s / 2) ⊆ ball (0 : ℂ) (R ^ d) :=
    fun z hz => (hsmall (hsub hz)).1
  have han := hψan.mono hsource
  refine ⟨s / 2, half_pos hs, ψ, han, ?_, hψ0, hψmap,
    fun z hz => (hsmall (hsub hz)).2⟩
  have hcont : Continuous (fun z : closedBall (0 : ℂ) (s / 2) => ψ z) :=
    continuousOn_iff_continuous_domRestrict.mp han.continuousOn
  apply hcont.isClosedEmbedding
  intro z w hzw
  exact Subtype.ext (hψinj (hsource z.property) (hsource w.property) hzw)

