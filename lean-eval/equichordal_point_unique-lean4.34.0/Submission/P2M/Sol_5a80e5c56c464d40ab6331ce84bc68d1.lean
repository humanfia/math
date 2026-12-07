import Submission.P2M.Context_f0814e7778b24321a8f3b94affa9841f
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_exists_open_primitive_factorization
import Submission.Theorems.Thm_Geometry_Equichordal_primitive_image_germ_biholomorphic_unique
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
                                                                                       
                                                                                  
                                                        

open Geometry.Equichordal Topology Filter Metric Set

theorem _root_.P2M_Sol_5a80e5c56c464d40ab6331ce84bc68d1.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f g : ℂ → E) (a b : ℂ)
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g b)
    (hnf : ¬ ∀ᶠ z in 𝓝 a, f z = f a) (hng : ¬ ∀ᶠ z in 𝓝 b, g z = g b)
    (hbase : f a = g b) (hgerm : Filter.map f (𝓝 a) = Filter.map g (𝓝 b)) :
    ∃ U V : Set ℂ, IsOpen U ∧ a ∈ U ∧ IsOpen V ∧ b ∈ V ∧
      ∀ s ∈ U, ∀ t ∈ V, f s = g t →
        Filter.map f (𝓝 s) = Filter.map g (𝓝 t) := by
  obtain ⟨r, hr, ψ, h, U, hU, haU, hψ, hψinj, hψ0, hha, hh, hhmem,
    hfac, _, hfmap⟩ := analyticAt_exists_open_primitive_factorization f a hf hnf
  obtain ⟨r', hr', χ, k, V, hV, hbV, hχ, hχinj, hχ0, hkb, hk, hkmem,
    gfac, _, hgmap⟩ := analyticAt_exists_open_primitive_factorization g b hg hng
  have hcenter : ψ 0 = χ 0 := hψ0.trans (hbase.trans hχ0.symm)
  have himage : Filter.map ψ (𝓝 0) = Filter.map χ (𝓝 0) := by
    simpa only [hha, hkb] using (hfmap a haU).symm.trans (hgerm.trans (hgmap b hbV))
  obtain ⟨e, he0, hesub, hezero, hetsub, _, _, hefactor, _⟩ :=
    primitive_image_germ_biholomorphic_unique ψ χ 0 0
      (hψ 0 (mem_closedBall_self hr.le)) (hχ 0 (mem_closedBall_self hr'.le))
      (closedBall 0 r) (closedBall 0 r') (closedBall_mem_nhds 0 hr)
      (closedBall_mem_nhds 0 hr') hψinj hχinj hcenter himage
  have haev : {z | z ∈ U ∧ h z ∈ e.source} ∈ 𝓝 a := by
    exact inter_mem (hU.mem_nhds haU)
      ((hh a haU).continuousAt (by simpa only [hha] using e.open_source.mem_nhds he0))
  obtain ⟨A, hAsub, hA, haA⟩ := _root_.mem_nhds_iff.mp haev
  refine ⟨A, V, hA, haA, hV, hbV, ?_⟩
  intro s hs t ht heq
  have hsU := (hAsub hs).1
  have hse := (hAsub hs).2
  have hehk : e (h s) = k t := hχinj (hetsub (e.map_source hse))
    (ball_subset_closedBall (hkmem ht))
    ((hefactor _ hse).trans ((hfac s hsU).symm.trans (heq.trans (gfac t ht))))
  have hefg : ψ =ᶠ[𝓝 (h s)] χ ∘ (e : ℂ → ℂ) := by
    filter_upwards [e.open_source.mem_nhds hse] with z hz
    exact (hefactor z hz).symm
  calc
    Filter.map f (𝓝 s) = Filter.map ψ (𝓝 (h s)) := hfmap s hsU
    _ = Filter.map (χ ∘ (e : ℂ → ℂ)) (𝓝 (h s)) := Filter.map_congr hefg
    _ = Filter.map χ (𝓝 (e (h s))) := by rw [← Filter.map_map, e.map_nhds_eq hse]
    _ = Filter.map χ (𝓝 (k t)) := by rw [hehk]
    _ = Filter.map g (𝓝 t) := (hgmap t ht).symm

