import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.Realization
import Submission.Obl.root_characteristic_loop_common_access.Unbranched

open Set Filter Topology Function Metric

namespace Submission.Obl.root_characteristic_loop_common_access

/-- A sufficiently short initial segment of an access stays in any prescribed
neighborhood of its landing point. The parameter remains strictly positive away from zero. -/
lemma curve_prefix_in_nhds (δ : C(unitInterval, ℂ)) {V : Set ℂ}
    (hV : V ∈ 𝓝 (δ 0)) :
    ∃ t : unitInterval, t ≠ 0 ∧ ∀ s : unitInterval, δ (t * s) ∈ V := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (δ.continuous.continuousAt hV)
  let t : unitInterval := ⟨min (ε / 2) (1 / 2),
    le_min (by linarith) (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  have ht : (0 : ℝ) < t := lt_min (by linarith) (by norm_num)
  have hte : (t : ℝ) < ε := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨t, fun hz => (ne_of_gt ht) (congrArg Subtype.val hz), fun s => ?_⟩
  apply hball
  change |(t : ℝ) * (s : ℝ) - 0| < ε
  rw [sub_zero, abs_of_nonneg (mul_nonneg t.2.1 s.2.1)]
  exact (mul_le_of_le_one_right t.2.1 s.2.2).trans_lt hte

/-- All positive parameters of an access lie in a single actual path component. -/
lemma curve_mem_pathComponentIn {E : Set ℂ} (δ : C(unitInterval, ℂ))
    (hδ : ∀ s : unitInterval, s ≠ 0 → δ s ∈ E)
    {s : unitInterval} (hs : s ≠ 0) : δ s ∈ pathComponentIn E (δ 1) := by
  have hs0 : 0 < s := unitInterval.pos_iff_ne_zero.mpr hs
  let η : Path (δ s) (δ 1) :=
    { toFun := fun t => δ (Set.Icc.convexComb s 1 t)
      continuous_toFun := δ.continuous.comp (Set.Icc.continuous_convexComb s 1)
      source' := by simp
      target' := by simp }
  apply JoinedIn.symm
  refine ⟨η, fun t => ?_⟩
  apply hδ
  exact (ne_of_gt (hs0.trans_le (Set.Icc.le_convexComb (unitInterval.le_one s) t)))

lemma accessible_component_of_curve {E : Set ℂ} {p : ℂ} (δ : C(unitInterval, ℂ))
    (hδ0 : δ 0 = p) (hδ : ∀ s : unitInterval, s ≠ 0 → δ s ∈ E) :
    Accessible (pathComponentIn E (δ 1)) p :=
  ⟨δ, hδ0, fun _ hs => curve_mem_pathComponentIn δ hδ hs⟩

/-- Lift a dynamical access using a local inverse of the entire repelling chart.
The result includes the landing point and belongs to one specified path component. -/
lemma RepellingData.lift_access {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) {p : ℂ}
    (hp : repellingExtension c ψ R p ∉
      range (fun n : ℕ => (LeanEval.ComplexAnalysis.Tantibar c)^[n] c))
    (ha : Accessible (filledSet c)ᶜ (repellingExtension c ψ R p)) :
    ∃ a ∈ escapingCoordinates c ψ R,
      Accessible (pathComponentIn (escapingCoordinates c ψ R) a) p := by
  obtain ⟨q, hq0, hqA, hqr, -⟩ := h.extension_local_inverse hp
  obtain ⟨δ, hδ0, hδ⟩ := ha
  obtain ⟨ε, hε, hεq⟩ := Metric.eventually_nhds_iff.mp
    (hqA.eventually_analyticAt.and hqr)
  have hV : ball (repellingExtension c ψ R p) ε ∈ 𝓝 (δ 0) := by
    rw [hδ0]
    exact ball_mem_nhds _ hε
  obtain ⟨t, ht, hprefix⟩ := curve_prefix_in_nhds δ hV
  have hne {s : unitInterval} (hs : s ≠ 0) : t * s ≠ 0 := by
    apply unitInterval.coe_ne_zero.mp
    exact mul_ne_zero (unitInterval.coe_ne_zero.mpr ht) (unitInterval.coe_ne_zero.mpr hs)
  let β : C(unitInterval, ℂ) :=
    ⟨fun s => q (δ (t * s)), continuous_iff_continuousAt.mpr fun s =>
      ContinuousAt.comp (f := fun u : unitInterval => δ (t * u))
        ((hεq (hprefix s)).1.continuousAt)
        ((δ.continuous.comp (continuous_const.mul continuous_id)).continuousAt)⟩
  have hβ0 : β 0 = p := by
    change q (δ (t * 0)) = p
    rw [mul_zero, hδ0, hq0]
  have hβ : ∀ s : unitInterval, s ≠ 0 → β s ∈ escapingCoordinates c ψ R := by
    intro s hs
    rw [h.escapingCoordinates_eq_preimage]
    change repellingExtension c ψ R (q (δ (t * s))) ∉ filledSet c
    rw [(hεq (hprefix s)).2]
    exact hδ _ (hne hs)
  exact ⟨β 1, hβ 1 one_ne_zero, accessible_component_of_curve β hβ0 hβ⟩

end Submission.Obl.root_characteristic_loop_common_access
