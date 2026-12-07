import Submission.P2M.Context_04f5908ee62d43568cad4c4c6592c781
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
                                         
                                     
                     

open Filter Topology

theorem _root_.P2M_Sol_5f58e5d175264e3aa71542d5fc1894e2.solution (f : ℂ → ℂ) (c : ℂ) (hc : c ≠ 0) (n : ℤ)
    (hf : MeromorphicAt f 0)
    (ho : meromorphicOrderAt f 0 = (n : WithTop ℤ)) :
    Tendsto (fun z => f (c * z) / f z) (𝓝[≠] (0 : ℂ)) (𝓝 (c ^ n)) := by
  obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).mp ho
  have hscale : Tendsto (fun z : ℂ => c * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : ContinuousAt (fun z : ℂ => c * z) 0 := by fun_prop
      simpa only [mul_zero] using ht.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_ne_zero hc hz
  have heq : (fun z => f (c * z) / f z) =ᶠ[𝓝[≠] 0]
      (fun z => c ^ n * g (c * z) / g z) := by
    filter_upwards [hfg, hscale.eventually hfg, self_mem_nhdsWithin] with z hz hcz hz0
    simp only [sub_zero, smul_eq_mul] at hz hcz
    rw [hcz, hz, mul_zpow]
    have hzn : z ^ n ≠ 0 := zpow_ne_zero n hz0
    field_simp
  have hgT : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hgcT : Tendsto (fun z => g (c * z)) (𝓝[≠] 0) (𝓝 (g 0)) :=
    hgT.comp hscale
  have ht : Tendsto (fun z => c ^ n * g (c * z) / g z) (𝓝[≠] 0)
      (𝓝 (c ^ n * g 0 / g 0)) :=
    (tendsto_const_nhds.mul hgcT).div hgT hg0
  simpa only [mul_div_cancel_right₀ _ hg0] using ht.congr' heq.symm

