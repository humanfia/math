import Submission.P2M.Context_7a6e63ffeb6e483099983cc806762967
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Basic
                                             
                                                     
                                               
                                                      
                                     

open Filter Topology Set Metric

private theorem punctured_ball_connected (a : ℂ) (r : ℝ) (hr : 0 < r) :
    IsConnected (ball a r \ {a}) := by
  let e := OpenPartialHomeomorph.univBall (E := ℂ) a r
  have hc : IsConnected ({0}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 0
  have he : e '' ({0}ᶜ : Set ℂ) = ball a r \ {a} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hws : w ∈ e.source := by simp [e]
      refine ⟨?_, ?_⟩
      · simpa [e, OpenPartialHomeomorph.univBall_target a hr] using e.map_source hws
      · intro hwa
        have heq : e w = e 0 := by simpa [e] using hwa
        exact hw (e.injOn hws (by simp [e]) heq)
    · rintro ⟨hz, hza⟩
      have hzt : z ∈ e.target := by simpa [e, OpenPartialHomeomorph.univBall_target a hr] using hz
      refine ⟨e.symm z, ?_, e.right_inv hzt⟩
      intro hw
      apply hza
      change e.symm z = 0 at hw
      rw [← e.right_inv hzt, hw]
      simp [e]
  rw [← he]
  apply hc.image e
  exact e.continuousOn.mono (by simp [e])

theorem _root_.P2M_Sol_93d0b124553f469fac6aa368c2cba3db.solution {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (a : M) :
    (𝓝[≠] a).NeBot ∧
      ∀ U ∈ 𝓝[≠] a, ∃ V ∈ 𝓝[≠] a, V ⊆ U ∧ IsConnected V := by
  let e := chartAt ℂ a
  have ha : a ∈ e.source := mem_chart_source ℂ a
  have hta : e a ∈ e.target := e.map_source ha
  have hmap : Tendsto e.symm (𝓝[≠] (e a)) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(e.tendsto_symm ha).mono_left nhdsWithin_le_nhds, ?_⟩
    simpa only [e.left_inv ha, mem_compl_iff, mem_singleton_iff]
      using e.symm.eventually_ne_nhdsWithin hta
  refine ⟨hmap.neBot, ?_⟩
  intro U hU
  have hpull : e.symm ⁻¹' U ∈ 𝓝[≠] (e a) := hmap.eventually hU
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhdsWithin_iff.mp hpull
  obtain ⟨s, hs, hsT⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hta)
  let t := min r s
  have ht : 0 < t := lt_min hr hs
  have htT : ball (e a) t ⊆ e.target :=
    (ball_subset_ball (min_le_right r s)).trans hsT
  let W := ball (e a) t \ {e a}
  have hW : W ∈ 𝓝[≠] (e a) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ ht)) self_mem_nhdsWithin
  have heq : map e.symm (𝓝[≠] (e a)) = 𝓝[≠] a := by
    apply le_antisymm hmap
    have hf : Tendsto e (𝓝[≠] a) (𝓝[≠] (e a)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(e.continuousAt ha).mono_left nhdsWithin_le_nhds, e.eventually_ne_nhdsWithin ha⟩
    have hi : Tendsto (e.symm ∘ e) (𝓝[≠] a) (map e.symm (𝓝[≠] (e a))) :=
      tendsto_map.comp hf
    have hid : e.symm ∘ e =ᶠ[𝓝[≠] a] id :=
      (e.eventually_left_inverse ha).filter_mono nhdsWithin_le_nhds
    simpa only [tendsto_id'] using hi.congr' hid
  refine ⟨e.symm '' W, ?_, ?_, ?_⟩
  · rw [← heq]
    exact image_mem_map hW
  · rintro x ⟨z, hz, rfl⟩
    exact hrU ⟨(ball_subset_ball (min_le_left r s)) hz.1, hz.2⟩
  · exact (punctured_ball_connected (e a) t ht).image e.symm
      (e.continuousOn_symm.mono (sdiff_subset.trans htT))

