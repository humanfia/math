import Submission.P2M.Context_7ee1019382ac4b2ab82ed380a1ae1b5f
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_local_power_normal_form
import Submission.Theorems.Thm_Geometry_Equichordal_analyticOnNhd_exists_power_descent
import Mathlib.Analysis.Complex.OpenMapping
                                                                           
                                                                           
                                           

open Geometry.Equichordal Topology Filter Metric Set

theorem _root_.P2M_Sol_dec88b3d43184e1696f93b18721151d9.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : ℂ → ℂ) (g : ℂ → E) (a : ℂ)
    (hf : AnalyticAt ℂ f a) (hnon : ¬ ∀ᶠ z in 𝓝 a, f z = f a)
    (hcomp : AnalyticAt ℂ (g ∘ f) a) : AnalyticAt ℂ g (f a) := by
  obtain ⟨n, hn, _, e, hae, _, hea, hean, heinv, heq⟩ :=
    analyticAt_local_power_normal_form f a hf hnon univ univ_mem
  have he0 : (0 : ℂ) ∈ e.target := hea ▸ e.map_source hae
  let G : ℂ → E := (g ∘ f) ∘ (e.symm : ℂ → ℂ)
  have hG : AnalyticAt ℂ G 0 := by
    have h0 : e.symm 0 = a := by rw [← hea, e.left_inv hae]
    exact (h0.symm ▸ hcomp).comp (heinv 0 he0)
  have hform : ∀ z ∈ e.target, G z = g (f a + z ^ n) := by
    intro z hz
    dsimp only [G, Function.comp_apply]
    rw [heq (e.symm z) (e.map_target hz), e.right_inv hz]
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ e.target ∧ AnalyticAt ℂ G z := by
    filter_upwards [e.open_target.mem_nhds he0,
      (isOpen_analyticAt ℂ G).eventually_mem hG] with z hz han
    exact ⟨hz, han⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hev
  obtain ⟨H, hH, _, hHpow, _, _, _⟩ := analyticOnNhd_exists_power_descent G r hr n hn
    (fun z hz => (hsub hz).2) (by
      intro z hz w hw hzw
      rw [hform z (hsub hz).1, hform w (hsub hw).1, hzw])
  have hgH : (fun w => g (f a + w)) =ᶠ[𝓝 (0 : ℂ)] H := by
    haveI : NeZero n := ⟨hn.ne'⟩
    have hp : Filter.map (fun z : ℂ => z ^ n) (𝓝 0) = 𝓝 (0 : ℂ) := by
      simpa only [zero_pow hn.ne'] using (Complex.isOpenQuotientMap_pow n).isOpenMap.map_nhds_eq
        (continuous_pow n).continuousAt (x := (0 : ℂ))
    rw [← hp]
    change ∀ᶠ z in 𝓝 (0 : ℂ), g (f a + z ^ n) = H (z ^ n)
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
    exact (hform z (hsub hz).1).symm.trans (hHpow z hz).symm
  have hga : AnalyticAt ℂ (fun w => g (f a + w)) 0 :=
    (hH 0 (mem_ball_self (pow_pos hr n))).congr hgH.symm
  have hshift : AnalyticAt ℂ (fun z : ℂ => z - f a) (f a) :=
    analyticAt_id.sub analyticAt_const
  have hfinal := hga.comp_of_eq hshift (by simp)
  simpa only [Function.comp_def, add_sub_cancel, sub_self] using hfinal

