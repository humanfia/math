import Submission.P2M.Context_490487c4082c4bb88af9662352d00172
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
                                           
                                           
                                     
                     

open Filter Topology Set

theorem _root_.P2M_Sol_b15e22bfa2a64527979b193f71c897bc.solution (f : ℂ → ℂ) (hf : Meromorphic f)
    (hinf : MeromorphicAt (fun z => f z⁻¹) 0) :
    (MeromorphicOn.divisor f univ).support.Finite := by
  let D := MeromorphicOn.divisor f univ
  have ha : ∀ᶠ z in Bornology.cobounded ℂ, AnalyticAt ℂ f z := by
    filter_upwards [tendsto_inv₀_cobounded'.eventually hinf.eventually_analyticAt,
      tendsto_inv₀_cobounded'.eventually self_mem_nhdsWithin] with z hz hzne
    have hz0 : z ≠ 0 := by simpa using hzne
    have := hz.comp (analyticAt_id.inv hz0)
    simpa only [Function.comp_def, inv_inv] using this
  have hD : ∀ᶠ z in Bornology.cobounded ℂ, D z = 0 := by
    rcases hinf.eventually_eq_zero_or_eventually_ne_zero with hz | hz
    · have hzinf : ∀ᶠ z in cocompact ℂ, f z = 0 := by
        simpa only [inv_inv, Metric.cobounded_eq_cocompact] using
          tendsto_inv₀_cobounded'.eventually hz
      obtain ⟨K, hK, hKsub⟩ := mem_cocompact.mp hzinf
      rw [Metric.cobounded_eq_cocompact]
      filter_upwards [hK.compl_mem_cocompact] with z hzK
      have hevent : f =ᶠ[𝓝 z] 0 :=
        mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hzK) hKsub
      simp [D, hf.meromorphicOn, meromorphicOrderAt_eq_top_iff.mpr
        (hevent.filter_mono nhdsWithin_le_nhds)]
    · filter_upwards [ha, tendsto_inv₀_cobounded'.eventually hz] with z haz hne
      have hne' : f z ≠ 0 := by simpa only [inv_inv] using hne
      simp [D, hf.meromorphicOn, haz.meromorphicOrderAt_eq, haz.analyticOrderAt_eq_zero.mpr hne']
  have hcompact : IsCompact D.support := by
    have hDc : IsClosed D.support := D.closedSupport isClosed_univ
    have hbound : Bornology.IsBounded D.support := by
      change ∀ᶠ z in Bornology.cobounded ℂ, z ∉ D.support
      filter_upwards [hD] with z hz
      simpa only [Function.mem_support, not_not] using hz
    exact (Metric.isCompact_iff_isClosed_bounded).mpr ⟨hDc, hbound⟩
  exact hcompact.finite D.discreteSupport

