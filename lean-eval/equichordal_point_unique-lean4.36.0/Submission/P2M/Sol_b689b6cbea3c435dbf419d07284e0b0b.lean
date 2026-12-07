import Submission.P2M.Context_30b8d05330c3431a88d54c45e64aee03
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_exists_common_nonconstant_scalar_projection
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_local_power_normal_form
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_power_curve_germs_eq_or_isolated
                                                                                               
                                                                           
                                                                                     

open Geometry.Equichordal Topology Filter Metric Set

theorem _root_.P2M_Sol_b689b6cbea3c435dbf419d07284e0b0b.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : ℂ → E) (a b : ℂ) (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g b)
    (hnf : ¬ ∀ᶠ z in 𝓝 a, f z = f a) (hng : ¬ ∀ᶠ z in 𝓝 b, g z = g b)
    (hbase : f a = g b) :
    Filter.map f (𝓝 a) = Filter.map g (𝓝 b) ∨
      ∃ U V : Set ℂ, IsOpen U ∧ a ∈ U ∧ IsOpen V ∧ b ∈ V ∧
        ∀ s ∈ U, ∀ t ∈ V, (f s = g t ↔ s = a ∧ t = b) := by
  obtain ⟨L, hLf, hLg⟩ := analyticAt_exists_common_nonconstant_scalar_projection
    f g a b hf hg hnf hng
  obtain ⟨m, hm, hmf, e, hae, heU, he0, hean, heinv, hef⟩ :=
    analyticAt_local_power_normal_form (fun z => L (f z)) a
      ((L.analyticAt _).comp hf) hLf univ univ_mem
  obtain ⟨n, hn, hng, d, hbd, hdV, hd0, hdan, hdinv, hdg⟩ :=
    analyticAt_local_power_normal_form (fun z => L (g z)) b
      ((L.analyticAt _).comp hg) hLg univ univ_mem
  have he0t : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source hae
  have hd0t : (0 : ℂ) ∈ d.target := hd0 ▸ d.map_source hbd
  have hei0 : e.symm (0 : ℂ) = a := by rw [← he0, e.left_inv hae]
  have hdi0 : d.symm (0 : ℂ) = b := by rw [← hd0, d.left_inv hbd]
  let F : ℂ → E := f ∘ e.symm
  let G : ℂ → E := g ∘ d.symm
  have hF : AnalyticAt ℂ F 0 := by
    apply AnalyticAt.comp _ (heinv _ he0t)
    simpa only [hei0] using hf
  have hG : AnalyticAt ℂ G 0 := by
    apply AnalyticAt.comp _ (hdinv _ hd0t)
    simpa only [hdi0] using hg
  have hF0 : F 0 = f a := by simp only [F, Function.comp_apply, hei0]
  have hG0 : G 0 = g b := by simp only [G, Function.comp_apply, hdi0]
  have hFG : F 0 = G 0 := by rw [hF0, hG0, hbase]
  have hFp : ∀ᶠ z in 𝓝 (0 : ℂ), L (F z) = L (F 0) + z ^ m := by
    filter_upwards [e.open_target.mem_nhds he0t] with z hz
    change L (f (e.symm z)) = L (F 0) + z ^ m
    rw [hef _ (e.map_target hz), e.right_inv hz, hF0]
  have hGp : ∀ᶠ z in 𝓝 (0 : ℂ), L (G z) = L (G 0) + z ^ n := by
    filter_upwards [d.open_target.mem_nhds hd0t] with z hz
    change L (g (d.symm z)) = L (G 0) + z ^ n
    rw [hdg _ (d.map_target hz), d.right_inv hz, hG0]
  have hmapF : Filter.map F (𝓝 0) = Filter.map f (𝓝 a) := by
    dsimp only [F]
    rw [← Filter.map_map, e.symm.map_nhds_eq he0t, hei0]
  have hmapG : Filter.map G (𝓝 0) = Filter.map g (𝓝 b) := by
    dsimp only [G]
    rw [← Filter.map_map, d.symm.map_nhds_eq hd0t, hdi0]
  rcases holomorphic_power_curve_germs_eq_or_isolated F G hF hG L m n hm hn hFG hFp hGp with
    hsame | ⟨U, V, hU, h0U, hV, h0V, hiso⟩
  · left
    rwa [hmapF, hmapG] at hsame
  · right
    have heUevent : ∀ᶠ z in 𝓝 a, e z ∈ U := by
      have h := (e.continuousAt hae).tendsto
      rw [he0] at h
      exact h (hU.mem_nhds h0U)
    have hdVevent : ∀ᶠ z in 𝓝 b, d z ∈ V := by
      have h := (d.continuousAt hbd).tendsto
      rw [hd0] at h
      exact h (hV.mem_nhds h0V)
    obtain ⟨r, hr, hrball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (e.open_source.mem_nhds hae) heUevent)
    obtain ⟨s, hs, hsball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (d.open_source.mem_nhds hbd) hdVevent)
    refine ⟨ball a r, ball b s, isOpen_ball, mem_ball_self hr,
      isOpen_ball, mem_ball_self hs, ?_⟩
    intro z hz w hw
    constructor
    · intro hzw
      have hzS := (hrball hz).1
      have hwS := (hsball hw).1
      have hFGzw : F (e z) = G (d w) := by
        dsimp only [F, G, Function.comp_apply]
        rw [e.left_inv hzS, d.left_inv hwS]
        exact hzw
      obtain ⟨hez, hdw⟩ := (hiso _ (hrball hz).2 _ (hsball hw).2).mp hFGzw
      exact ⟨e.injOn hzS hae (hez.trans he0.symm), d.injOn hwS hbd (hdw.trans hd0.symm)⟩
    · rintro ⟨rfl, rfl⟩
      exact hbase

