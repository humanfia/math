import Submission.Obl.iharm_propagation_envelope_tests.Continuity
import Submission.Obl.iharm_propagation_envelope_tests.ZeroLimit
import Submission.Obl.iharm_constant_slope_comparison.Reflection
import Submission.Obl.iharm_quadratic_envelopes_limit.Convergence

namespace Submission.Obl.iharm_propagation_envelope_tests

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem backward_reflect (v : E × ℝ → ℝ) (r : ℝ) (z : E × ℝ) :
    Menv r v z = -Penv r (fun w => -v (w.1, -w.2)) (z.1, -z.2) := by
  rw [Menv, iharm_quadratic_envelopes_limit.sInf_range_eq_neg_sSup_neg]
  apply congrArg (fun k : E → ℝ => -sSup (range k))
  funext y
  dsimp [Penv]
  rw [show -(-z.2 + r) = z.2 - r by ring]
  ring

/-- The fixed-length backward envelope is continuous in its center. -/
theorem Menv_continuous {v : E × ℝ → ℝ} (hc : Continuous v) (hg : Growth v)
    {r : ℝ} (hr : 0 < r) : Continuous (Menv r v) := by
  have hgn : Growth (fun w : E × ℝ => -v (w.1, -w.2)) :=
    iharm_constant_slope_comparison.HasLogGrowth.time_reverse_neg hg
  have hcn : Continuous (fun w : E × ℝ => -v (w.1, -w.2)) := by fun_prop
  have hh := ((Penv_continuous hcn hgn hr).neg).comp
    (show Continuous (fun z : E × ℝ => (z.1, -z.2)) by fun_prop)
  change Continuous (fun z : E × ℝ => Menv r v z)
  simpa only [Function.comp_def, Pi.neg_apply, backward_reflect] using hh

/-- Backward envelopes also converge uniformly on compact sets. -/
theorem Menv_tendstoUniformlyOn {v : E × ℝ → ℝ} (hc : Continuous v) (hg : Growth v)
    {S : Set (E × ℝ)} (hS : IsCompact S) :
    TendstoUniformlyOn (fun r => Menv r v) v (𝓝[>] 0) S := by
  let q : E × ℝ → E × ℝ := fun z => (z.1, -z.2)
  let w : E × ℝ → ℝ := fun z => -v (q z)
  have hq : Continuous q := by fun_prop
  have hgn : Growth w := iharm_constant_slope_comparison.HasLogGrowth.time_reverse_neg hg
  have hcw : Continuous w := by dsimp [w]; fun_prop
  have hcn : ContinuousOn w {z : E × ℝ | z.2 ∈ (univ : Set ℝ)} := by
    simpa using hcw
  have hh := Penv_tendstoUniformlyOn isOpen_univ hcn hgn.subquadratic (hS.image hq)
    (fun _ _ => mem_univ _)
  have hSsub : S ⊆ q ⁻¹' (q '' S) := fun z hz => mem_image_of_mem q hz
  have hh' := ((hh.comp q).mono hSsub).neg
  change TendstoUniformlyOn (fun r z => -Penv r w (q z))
    (fun z => -w (q z)) (𝓝[>] 0) S at hh'
  change TendstoUniformlyOn (fun r z => Menv r v z) (fun z => v z) (𝓝[>] 0) S
  simpa only [backward_reflect, w, q, neg_neg, Prod.mk.eta] using hh'

/-- The mixed numerator converges uniformly to the contact defect. -/
theorem mixed_numerator_tendstoUniformlyOn {v W : E × ℝ → ℝ} {κ : ℝ}
    (hc : Continuous v) (hg : Growth v)
    (hWc : ContinuousOn W {z : E × ℝ | 0 < z.2})
    (hW : ∀ z : E × ℝ, 0 < z.2 → v z - κ ^ 2 * z.2 / 2 ≤ W z ∧ W z ≤ v z)
    {S : Set (E × ℝ)} (hS : IsCompact S) (hSI : ∀ z ∈ S, 0 < z.2) :
    TendstoUniformlyOn (fun r z => Penv r W z - Menv r v z)
      (fun z => W z - v z) (𝓝[>] 0) S := by
  have hWg : Subquadratic W (Ioi 0) := by
    apply hg.subquadratic.sandwich (c := κ ^ 2 / 2) (by positivity)
    intro z hz
    obtain ⟨hlo, hhi⟩ := hW z hz
    rw [abs_of_pos hz]
    constructor
    · nlinarith only [hlo]
    · exact hhi
  have hp := Penv_tendstoUniformlyOn isOpen_Ioi hWc hWg hS hSI
  exact hp.sub (Menv_tendstoUniformlyOn hc hg hS)

/-- The scaled mixed slope converges uniformly to the contact defect. -/
theorem scaled_mixed_tendstoUniformlyOn
    {P M : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ}
    {v W : E × ℝ → ℝ} {κ : ℝ} {J : ℝ → E × ℝ → ℝ}
    (hP : ∀ r f z, P r f z = Penv r f z)
    (hM : ∀ r f z, M r f z = Menv r f z)
    (hc : Continuous v) (hg : Growth v)
    (hWc : ContinuousOn W {z : E × ℝ | 0 < z.2})
    (hW : ∀ z : E × ℝ, 0 < z.2 → v z - κ ^ 2 * z.2 / 2 ≤ W z ∧ W z ≤ v z)
    (hJ : ∀ ε z, J ε z = (P ε W z - M ε v z) / (2 * ε))
    {S : Set (E × ℝ)} (hS : IsCompact S) (hSI : ∀ z ∈ S, 0 < z.2) :
    TendstoUniformlyOn (fun ε z => 2 * ε * J ε z) (fun z => W z - v z) (𝓝[>] 0) S := by
  apply (mixed_numerator_tendstoUniformlyOn hc hg hWc hW hS hSI).congr
  filter_upwards [self_mem_nhdsWithin] with r hr
  intro z hz
  change Penv r W z - Menv r v z = 2 * r * J r z
  rw [hJ, hP, hM]
  change 0 < r at hr
  field_simp


end Submission.Obl.iharm_propagation_envelope_tests
