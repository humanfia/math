import Submission.P2M.Context_4208141b971a45248ed30777c95c399d
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
                                               
                                                 
                                      
                     

open Topology Filter Metric Set

theorem _root_.P2M_Sol_185355ad1df047bfbccd1d1f804645f7.solution
    {f : ℝ → ℝ} {a : ℝ} (hf : Continuous f)
    (hinj : ∃ U ∈ nhds a, Set.InjOn f U) :
    Filter.map f (nhds a) = nhds (f a) := by
  apply le_antisymm hf.continuousAt
  rw [Filter.le_def]
  intro s hs
  rw [Filter.mem_map] at hs
  obtain ⟨U, hU, hUinj⟩ := hinj
  have hpre : U ∩ f ⁻¹' s ∈ nhds a := inter_mem hU hs
  rw [Metric.mem_nhds_iff] at hpre
  obtain ⟨ε, hε0, hε⟩ := hpre
  let δ : ℝ := ε / 2
  have hδ0 : 0 < δ := div_pos hε0 (by norm_num)
  have hclosed : Metric.closedBall a δ ⊆ U ∩ f ⁻¹' s := by
    intro y hy
    apply hε
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    exact hy.trans_lt (by dsimp [δ]; linarith)
  have hIcc : Icc (a - δ) (a + δ) ⊆ U ∩ f ⁻¹' s := by
    simpa only [← Real.closedBall_eq_Icc] using hclosed
  have hIinj : Set.InjOn f (Icc (a - δ) (a + δ)) :=
    hUinj.mono (fun y hy ↦ (hIcc hy).1)
  have hab : a - δ < a + δ := by linarith
  rcases hf.continuousOn.strictMonoOn_of_injOn_Icc' hab.le hIinj with hmono | hanti
  · have himage := hf.continuousOn.image_Ioo_of_strictMonoOn hab.le hmono
    have hnhds : Ioo (f (a - δ)) (f (a + δ)) ∈ nhds (f a) :=
      Ioo_mem_nhds
        (hmono (by constructor <;> linarith) (by constructor <;> linarith)
          (by linarith))
        (hmono (by constructor <;> linarith) (by constructor <;> linarith)
          (by linarith))
    apply mem_of_superset hnhds
    rw [← himage]
    rintro _ ⟨y, hy, rfl⟩
    exact (hIcc (Ioo_subset_Icc_self hy)).2
  · have himage := hf.continuousOn.image_Ioo_of_strictAntiOn hab.le hanti
    have hnhds : Ioo (f (a + δ)) (f (a - δ)) ∈ nhds (f a) :=
      Ioo_mem_nhds
        (hanti (by constructor <;> linarith) (by constructor <;> linarith)
          (by linarith))
        (hanti (by constructor <;> linarith) (by constructor <;> linarith)
          (by linarith))
    apply mem_of_superset hnhds
    rw [← himage]
    rintro _ ⟨y, hy, rfl⟩
    exact (hIcc (Ioo_subset_Icc_self hy)).2


