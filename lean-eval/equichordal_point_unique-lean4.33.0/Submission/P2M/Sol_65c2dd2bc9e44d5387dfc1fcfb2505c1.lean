import Submission.P2M.Context_cb534b8e1a004f82a1531e7fcf04539c
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic
                                         
                                         
                     

open Filter Topology Set

private theorem constant_of_removable_at_infinity {f : ℂ → ℂ}
    (hf : Differentiable ℂ f)
    (h : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      (fun z => f z⁻¹) =ᶠ[𝓝[≠] 0] g) :
    ∃ c : ℂ, ∀ z, f z = c := by
  obtain ⟨g, hg, heq⟩ := h
  have ht : Tendsto f (Bornology.cobounded ℂ) (𝓝 (g 0)) := by
    have ht := hg.continuousAt.tendsto.comp
      (tendsto_inv₀_cobounded (α := ℂ))
    apply ht.congr'
    filter_upwards [tendsto_inv₀_cobounded'.eventually heq] with z hz
    simpa only [inv_inv, Function.comp_apply] using hz.symm
  exact ⟨g 0, fun z => hf.apply_eq_of_tendsto_cocompact z
    (by simpa only [Metric.cobounded_eq_cocompact] using ht)⟩

/- The order at infinity selects which of the two entire functions
   has a finite cocompact limit; inversion recovers the other. -/
theorem _root_.P2M_Sol_65c2dd2bc9e44d5387dfc1fcfb2505c1.solution (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hzero : ∀ z, f z ≠ 0)
    (hinf : MeromorphicAt (fun z => f z⁻¹) 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, f z = c := by
  by_cases horder : 0 ≤ meromorphicOrderAt (fun z => f z⁻¹) 0
  · obtain ⟨c, hc⟩ := constant_of_removable_at_infinity hf
      (hinf.meromorphicOrderAt_nonneg_iff.mp horder)
    exact ⟨c, (hc 0) ▸ hzero 0, hc⟩
  · have hiorder : 0 ≤ meromorphicOrderAt (fun z => (f z⁻¹)⁻¹) 0 := by
      change 0 ≤ meromorphicOrderAt ((fun z : ℂ => f z⁻¹)⁻¹) 0
      rw [meromorphicOrderAt_inv]
      cases ho : meromorphicOrderAt (fun z => f z⁻¹) 0 with
      | top => simp [ho] at horder
      | coe n =>
        have hn : n < 0 := by simpa [ho] using horder
        simpa only [← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_nonneg]
          using (neg_nonneg.mpr hn.le)
    obtain ⟨c, hc⟩ := constant_of_removable_at_infinity (hf.inv hzero)
      (hinf.inv.meromorphicOrderAt_nonneg_iff.mp hiorder)
    refine ⟨c⁻¹, ?_, fun z => ?_⟩
    · exact inv_ne_zero ((hc 0) ▸ inv_ne_zero (hzero 0))
    · simpa only [Pi.inv_apply, inv_inv] using congrArg Inv.inv (hc z)

