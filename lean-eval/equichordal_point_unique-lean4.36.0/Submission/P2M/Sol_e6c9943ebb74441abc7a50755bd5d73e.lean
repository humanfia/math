import Submission.P2M.Context_0ed0e1fa048e487a99e9e680c2ae7b40
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
                                         
                                     
                                       
                                   
                              
                          

open Filter Topology

theorem _root_.P2M_Sol_e6c9943ebb74441abc7a50755bd5d73e.solution (f g : ℂ → ℂ) (a : ℂ)
    (hf : MeromorphicAt f a) (hg : MeromorphicAt g a) :
    ∃ v : ℂ → Fin 3 → ℂ, AnalyticAt ℂ v a ∧ v a ≠ 0 ∧
      (∀ᶠ z in 𝓝 a, v z ≠ 0) ∧
      ∀ᶠ z in 𝓝[≠] a,
        v z 2 ≠ 0 ∧ f z = v z 0 / v z 2 ∧ g z = v z 1 / v z 2 := by
  obtain ⟨nf, hnf⟩ := hf
  obtain ⟨ng, hng⟩ := hg
  let W : ℂ → Fin 3 → ℂ := fun z =>
    ![(z - a) ^ ng * ((z - a) ^ nf * f z),
      (z - a) ^ nf * ((z - a) ^ ng * g z), (z - a) ^ (nf + ng)]
  have hnf' : AnalyticAt ℂ (fun z => (z - a) ^ nf * f z) a := by
    simpa only [smul_eq_mul] using hnf
  have hng' : AnalyticAt ℂ (fun z => (z - a) ^ ng * g z) a := by
    simpa only [smul_eq_mul] using hng
  have hW : AnalyticAt ℂ W a := by
    apply AnalyticAt.pi
    intro i
    fin_cases i
    · exact ((analyticAt_id.sub analyticAt_const).pow ng).mul hnf'
    · exact ((analyticAt_id.sub analyticAt_const).pow nf).mul hng'
    · exact (analyticAt_id.sub analyticAt_const).pow (nf + ng)
  have hnonzero : ¬ ∀ᶠ z in 𝓝 a, W z = 0 := by
    intro he
    have he' : ∀ᶠ z in 𝓝[≠] a, W z = 0 ∧ z ≠ a :=
      (he.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨z, hz, hza⟩ := he'.exists
    have hlast : (z - a) ^ (nf + ng) = 0 := congrFun hz 2
    exact pow_ne_zero _ (sub_ne_zero.mpr hza) hlast
  obtain ⟨k, v, hv, hva, hfactor⟩ :=
    hW.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnonzero
  refine ⟨v, hv, hva, hv.continuousAt.eventually_ne hva, ?_⟩
  filter_upwards [hfactor.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with z hz hza
  have hs : z - a ≠ 0 := sub_ne_zero.mpr hza
  have hn : (z - a) ^ (nf + ng) ≠ 0 := pow_ne_zero _ hs
  have hk : (z - a) ^ k ≠ 0 := pow_ne_zero _ hs
  have h0 : (z - a) ^ (nf + ng) * f z = (z - a) ^ k * v z 0 := by
    have he := congrFun hz 0
    simpa [W, pow_add, mul_left_comm, mul_assoc] using he
  have h1 : (z - a) ^ (nf + ng) * g z = (z - a) ^ k * v z 1 := by
    have he := congrFun hz 1
    simpa [W, pow_add, mul_assoc] using he
  have h2 : (z - a) ^ (nf + ng) = (z - a) ^ k * v z 2 := congrFun hz 2
  have hv2 : v z 2 ≠ 0 := by
    intro he
    exact hn (by simpa [he] using h2)
  refine ⟨hv2, (eq_div_iff hv2).mpr ?_, (eq_div_iff hv2).mpr ?_⟩
  · apply (mul_left_cancel₀ hk)
    rw [← h0, ← mul_assoc, mul_comm ((z - a) ^ k) (f z), mul_assoc, ← h2]
    exact mul_comm _ _
  · apply (mul_left_cancel₀ hk)
    rw [← h1, ← mul_assoc, mul_comm ((z - a) ^ k) (g z), mul_assoc, ← h2]
    exact mul_comm _ _

