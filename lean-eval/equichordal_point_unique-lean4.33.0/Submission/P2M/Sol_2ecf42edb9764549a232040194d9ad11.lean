import Submission.P2M.Context_33c99f1256df40a1afad3780fcaaa4af
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_bounded_disk_subsequence
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic
                                                                             
                                           
                                                      
                     

open Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_2ecf42edb9764549a232040194d9ad11.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] (f : ℕ → ℂ → E) (g : ℂ → E) (R r s M : ℝ)
    (hr : 0 < r) (hrR : r < R) (hs : 0 < s)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 R))
    (hg : AnalyticOnNhd ℂ g (ball 0 R))
    (hM : ∀ n, ∀ z ∈ ball (0 : ℂ) R, ‖f n z‖ ≤ M)
    (hlocal : TendstoUniformlyOn f g atTop (ball 0 s)) :
    TendstoUniformlyOn f g atTop (closedBall 0 r) := by
  classical
  let t := (r + R) / 2
  have hrt : r < t := by dsimp [t]; linarith
  have htR : t < R := by dsimp [t]; linarith
  have ht : 0 < t := hr.trans hrt
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hfail
  have hbad : ∃ᶠ n in atTop, ∃ z ∈ closedBall (0 : ℂ) r,
      ε ≤ dist (g z) (f n z) := by
    change ¬ ∀ᶠ n in atTop, ¬ ∃ z ∈ closedBall (0 : ℂ) r,
      ε ≤ dist (g z) (f n z)
    simpa only [not_exists, not_and, not_le] using hfail
  obtain ⟨τ, hτ, hτbad⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨σ, G, hσ, hG, hlimit⟩ := holomorphic_bounded_disk_subsequence
    (fun n => f (τ n)) R t M ht htR (fun n => hf (τ n)) (fun n => hM (τ n))
  have hGg : G =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (lt_min hs ht)] with z hz
    have hzs : z ∈ ball (0 : ℂ) s := ball_subset_ball (min_le_left _ _) hz
    have hzt : z ∈ closedBall (0 : ℂ) t :=
      ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hz)
    exact tendsto_nhds_unique (hlimit.tendsto_at hzt)
      (((hlocal.tendsto_at hzs).comp hτ.tendsto_atTop).comp hσ.tendsto_atTop)
  have heq : EqOn G g (ball (0 : ℂ) t) :=
    hG.eqOn_of_preconnected_of_eventuallyEq
      (hg.mono (ball_subset_ball htR.le)) (convex_ball (0 : ℂ) t).isPreconnected
      (mem_ball_self ht) hGg
  have hgood : TendstoUniformlyOn (fun n => f (τ (σ n))) g atTop (closedBall 0 r) :=
    (hlimit.mono (closedBall_subset_closedBall hrt.le)).congr_right
      (fun z hz => heq (closedBall_subset_ball hrt hz))
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hgood ε hε).exists
  obtain ⟨z, hz, hlarge⟩ := hτbad (σ n)
  exact not_lt_of_ge hlarge (hn z hz)

