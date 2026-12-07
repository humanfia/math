import Submission.P2M.Context_334370e33ba847d188f9269499f252ed
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_exists_nth_root_of_ne_zero
import Mathlib.Analysis.Meromorphic.Order
                                                                              
                                         

open Geometry.Equichordal Filter Topology

theorem _root_.P2M_Sol_77aed74465e142109392fac24cfe7f65.solution (f : ℂ → ℂ) (a : ℂ) (m : ℤ)
    (hf : MeromorphicAt f a) (hm : meromorphicOrderAt f a = (m : WithTop ℤ)) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      (∀ z, u (-z) = u z) ∧
      MeromorphicAt (fun z => z ^ m * u z) 0 ∧
      meromorphicOrderAt (fun z => z ^ m * u z) 0 = (m : WithTop ℤ) ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), (z ^ m * u z) ^ 2 = f (a + z ^ 2) := by
  obtain ⟨v, hv, hv0, hfv⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hm
  let c : ℂ := (v a) ^ ((2 : ℂ)⁻¹)
  have hc : c ^ 2 = v a := Complex.cpow_nat_inv_pow _ (by decide)
  obtain ⟨w, hw, hwa, hwv⟩ :=
    analyticAt_exists_nth_root_of_ne_zero v a c 2 hv hv0 (by decide) hc
  have hc0 : c ≠ 0 := by
    intro he
    apply hv0
    simpa [he] using hc.symm
  let u : ℂ → ℂ := fun z => w (a + z ^ 2)
  have hparam : AnalyticAt ℂ (fun z : ℂ => a + z ^ 2) 0 := by fun_prop
  have hu : AnalyticAt ℂ u 0 :=
    (show AnalyticAt ℂ w (a + (0 : ℂ) ^ 2) by simpa using hw).comp
      (f := fun z : ℂ => a + z ^ 2) (x := 0) hparam
  have hu0 : u 0 ≠ 0 := by simpa [u, hwa] using hc0
  have hr : MeromorphicAt (fun z => z ^ m * u z) 0 :=
    ((MeromorphicAt.id 0).zpow m).mul hu.meromorphicAt
  refine ⟨u, hu, hu0, ?_, hr, ?_, ?_⟩
  · intro z
    simp [u]
  · exact (meromorphicOrderAt_eq_int_iff hr).mpr
      ⟨u, hu, hu0, Filter.Eventually.of_forall (by intro z; simp)⟩
  · have ht : Tendsto (fun z : ℂ => a + z ^ 2) (𝓝 0) (𝓝 a) := by
      simpa using hparam.continuousAt.tendsto
    have ht' : Tendsto (fun z : ℂ => a + z ^ 2) (𝓝[≠] 0) (𝓝[≠] a) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨ht.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using (pow_ne_zero 2 hz : z ^ 2 ≠ 0)
    filter_upwards [ht'.eventually hfv,
      (ht.eventually hwv).filter_mono nhdsWithin_le_nhds] with z hz hwz
    dsimp [u]
    rw [mul_pow, hwz, hz]
    simp only [add_sub_cancel_left, smul_eq_mul]
    congr 1
    simp only [← zpow_natCast, ← zpow_mul, mul_comm]

