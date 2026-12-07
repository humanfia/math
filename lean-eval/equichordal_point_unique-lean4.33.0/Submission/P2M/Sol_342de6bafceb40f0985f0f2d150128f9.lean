import Submission.P2M.Context_4f359fb8678b45e08f4ba29dcf9fec10
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_of_tendstoUniformlyOn_closedBall
import Submission.Theorems.Thm_Geometry_Equichordal_norm_fderiv_sub_le_of_closedBall
import Mathlib.Tactic
                                                                                    
                                                                         
                     

open Geometry.Equichordal
open Topology Filter Metric Set

theorem _root_.P2M_Sol_342de6bafceb40f0985f0f2d150128f9.solution
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℕ → E → F} {g : E → F} {U : Set E}
    (hU : IsOpen U) (hf : ∀ n, AnalyticOnNhd ℂ (f n) U)
    (hfg : TendstoLocallyUniformlyOn f g atTop U) :
    AnalyticOnNhd ℂ g U ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℂ (f n)) (fderiv ℂ g) atTop U := by
  have hcompact : ∀ K : Set E, K ⊆ U → IsCompact K →
      TendstoUniformlyOn f g atTop K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hfg
  have hg : AnalyticOnNhd ℂ g U := by
    intro x hx
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp hU x hx
    have hsub : closedBall x (ρ / 2) ⊆ U := by
      intro y hy
      apply hρsub
      rw [mem_ball]
      exact (mem_closedBall.mp hy).trans_lt (by linarith)
    exact analyticAt_of_tendstoUniformlyOn_closedBall (half_pos hρ)
      (fun n => (hf n).mono hsub)
      (hcompact _ hsub (isCompact_closedBall _ _))
  refine ⟨hg, tendstoLocallyUniformlyOn_of_forall_exists_nhds ?_⟩
  intro x hx
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp hU x hx
  let R : ℝ := ρ / 3
  have hR : 0 < R := by dsimp [R]; positivity
  have hsub : closedBall x (2 * R) ⊆ U := by
    intro y hy
    apply hρsub
    rw [mem_ball]
    exact (mem_closedBall.mp hy).trans_lt (by dsimp [R]; linarith)
  have hballs : ∀ y ∈ ball x R, closedBall y R ⊆ closedBall x (2 * R) := by
    intro y hy z hz
    rw [mem_ball] at hy
    rw [mem_closedBall] at hz ⊢
    calc
      dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
      _ ≤ R + R := add_le_add hz hy.le
      _ = 2 * R := by ring
  refine ⟨ball x R, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hR), ?_⟩
  have hconv := hcompact _ hsub (isCompact_closedBall x (2 * R))
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  intro ε hε
  have hC : 0 < ε * R / 2 := by positivity
  filter_upwards [hconv (ε * R / 2) hC] with n hn
  intro y hy
  rw [dist_eq_norm]
  have hb := norm_fderiv_sub_le_of_closedBall hR
    (hg.mono ((hballs y hy).trans hsub))
    ((hf n).mono ((hballs y hy).trans hsub))
    (fun z hz => by simpa only [dist_eq_norm] using (hn z (hballs y hy hz)).le)
    hC.le
  calc
    ‖fderiv ℂ g y - fderiv ℂ (f n) y‖ ≤ (ε * R / 2) / R := hb
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

