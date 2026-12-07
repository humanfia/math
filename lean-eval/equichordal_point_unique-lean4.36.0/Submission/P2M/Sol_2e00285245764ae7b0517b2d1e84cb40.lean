import Submission.P2M.Context_7e4b3be8160846bfbbbf464458472aee
import Submission.Theorems.Thm_Geometry_Equichordal_coprime_monomial_curve_normalization
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_of_continuous_germ_pow
                                                                             
                                                                          

open Geometry.Equichordal Set Filter Topology

theorem _root_.P2M_Sol_2e00285245764ae7b0517b2d1e84cb40.solution (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n)
    (q : ℂ → ℂ × ℂ) (a : ℂ) (hq : AnalyticAt ℂ q a)
    (hrel : ∀ᶠ z in 𝓝 a, (q z).1 ^ n = (q z).2 ^ m) :
    ∃ t : ℂ → ℂ, AnalyticAt ℂ t a ∧
      (∀ᶠ z in 𝓝 a, q z = (t z ^ m, t z ^ n)) ∧
      ∀ r : ℂ → ℂ,
        (∀ᶠ z in 𝓝 a, q z = (r z ^ m, r z ^ n)) →
        ∀ᶠ z in 𝓝 a, r z = t z := by
  classical
  obtain ⟨_, he, hrange, _⟩ := coprime_monomial_curve_normalization m n hm hn hcop
  let g : ℂ → ℂ × ℂ := fun t => (t ^ m, t ^ n)
  let t : ℂ → ℂ := fun z => if hz : q z ∈ range g then hz.choose else 0
  have heq : (g ∘ t) =ᶠ[𝓝 a] q := by
    filter_upwards [hrel] with z hz
    have hmem : q z ∈ range g := by rw [hrange]; exact hz
    change g (t z) = q z
    simp only [t, dif_pos hmem]
    exact hmem.choose_spec
  have hcont : ∀ᶠ z in 𝓝 a, ContinuousAt t z := by
    filter_upwards [hq.eventually_analyticAt, heq.eventuallyEq_nhds] with z hz hzeq
    apply he.isEmbedding.isInducing.continuousAt_iff.mpr
    exact hz.continuousAt.congr hzeq.symm
  have hpow : AnalyticAt ℂ (fun z => t z ^ m) a := by
    apply (analyticAt_fst.comp hq).congr
    filter_upwards [heq] with z hz
    exact (congrArg Prod.fst hz).symm
  refine ⟨t, analyticAt_of_continuous_germ_pow t a m hm hcont hpow, heq.symm, ?_⟩
  intro r hr
  filter_upwards [hr, heq] with z hrz htz
  exact he.isEmbedding.injective (hrz.symm.trans htz.symm)

