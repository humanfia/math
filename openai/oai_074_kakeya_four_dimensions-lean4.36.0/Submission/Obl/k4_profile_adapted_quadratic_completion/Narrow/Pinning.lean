import Mathlib

/-!
# Density pinning for sub-populations

The two-sided profile of the problem only controls the density of the WHOLE observation law
`μ.map obs = λ.withDensity g`. A sub-population `μc ≤ μ` (an intercept class of an atlas
fragment, restricted to `H`) has an observation density `gc ≤ g`, but no lower bound in general.

The lemmas below give the lower bound on most of a sub-population's mass, with the loss paid by
the WHOLE law: the part of `μc` observed where its share `gc / g` is below `ε` has mass at most
`ε μ(univ)`. Summed over a family of sub-populations that covers each observation at most `M`
times, the total low-share mass is at most `ε M μ(univ)`. Combined with the atlas floor (the
fragments carry at least `N^(-α) κ⁻¹ / 16` of `H`), the class densities are pinned within
`N^(O(α + σ + τ))` of the profile density on most of the class mass.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {X O : Type*} [MeasurableSpace X] [MeasurableSpace O]

/-- The observation density of a sub-population of an absolutely continuous observation law. -/
def subDensity (μc : Measure X) (obs : X → O) (lam : Measure O) : O → ℝ≥0∞ :=
  (μc.map obs).rnDeriv lam

/-- A sub-population of an absolutely continuous observation law is absolutely continuous with
its own Radon-Nikodym density. -/
theorem map_eq_withDensity_subDensity {μ μc : Measure X} (hμc : μc ≤ μ) {obs : X → O}
    (hobs : Measurable obs) {lam : Measure O} [SigmaFinite lam] [IsFiniteMeasure μc]
    {g : O → ℝ≥0∞} (hmap : μ.map obs = lam.withDensity g) :
    μc.map obs = lam.withDensity (subDensity μc obs lam) := by
  have hle : μc.map obs ≤ μ.map obs := Measure.map_mono hμc hobs
  have hac : μc.map obs ≪ lam := by
    have h1 : μc.map obs ≪ μ.map obs := Measure.absolutelyContinuous_of_le hle
    rw [hmap] at h1
    exact h1.trans (withDensity_absolutelyContinuous _ _)
  exact (Measure.withDensity_rnDeriv_eq _ _ hac).symm

/-- **Low share costs the whole law.** The part of a sub-population observed where its share of
the observation density is below `ε` has mass at most `ε` times the whole mass. -/
theorem low_share_mass_le {μ μc : Measure X} (hμc : μc ≤ μ) {obs : X → O} (hobs : Measurable obs)
    {lam : Measure O} [SigmaFinite lam] [IsFiniteMeasure μc] {g : O → ℝ≥0∞} (hg : Measurable g)
    (hmap : μ.map obs = lam.withDensity g) (ε : ℝ≥0∞) :
    μc (obs ⁻¹' {o | subDensity μc obs lam o < ε * g o}) ≤ ε * μ univ := by
  have hgc : Measurable (subDensity μc obs lam) := Measure.measurable_rnDeriv _ _
  have hS : MeasurableSet {o | subDensity μc obs lam o < ε * g o} :=
    measurableSet_lt hgc (hg.const_mul ε)
  have hsub := map_eq_withDensity_subDensity hμc hobs hmap
  calc μc (obs ⁻¹' {o | subDensity μc obs lam o < ε * g o})
      = (μc.map obs) {o | subDensity μc obs lam o < ε * g o} := (Measure.map_apply hobs hS).symm
    _ = ∫⁻ o in {o | subDensity μc obs lam o < ε * g o}, subDensity μc obs lam o ∂lam := by
        rw [hsub, withDensity_apply _ hS]
    _ ≤ ∫⁻ o in {o | subDensity μc obs lam o < ε * g o}, ε * g o ∂lam :=
        setLIntegral_mono (hg.const_mul ε) (fun o ho => le_of_lt ho)
    _ ≤ ∫⁻ o, ε * g o ∂lam := setLIntegral_le_lintegral _ _
    _ = ε * ∫⁻ o, g o ∂lam := lintegral_const_mul ε hg
    _ = ε * μ univ := by
        congr 1
        have h := congrArg (fun m : Measure O => m univ) hmap
        simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
        rw [← h, Measure.map_apply hobs MeasurableSet.univ, preimage_univ]

/-- **Pinned sub-density.** Off a set of `μc`-mass at most `ε μ(univ)` plus the whole-law mass
where the profile density falls below `floor`, the sub-population's density is at least
`ε * floor`. -/
theorem pinned_subDensity_mass {μ μc : Measure X} (hμc : μc ≤ μ) {obs : X → O}
    (hobs : Measurable obs) {lam : Measure O} [SigmaFinite lam] [IsFiniteMeasure μc]
    {g : O → ℝ≥0∞} (hg : Measurable g) (hmap : μ.map obs = lam.withDensity g)
    (ε floor : ℝ≥0∞) :
    μc (obs ⁻¹' {o | subDensity μc obs lam o < ε * floor}) ≤
      ε * μ univ + μ (obs ⁻¹' {o | g o < floor}) := by
  have hsplit : obs ⁻¹' {o | subDensity μc obs lam o < ε * floor} ⊆
      obs ⁻¹' {o | subDensity μc obs lam o < ε * g o} ∪ obs ⁻¹' {o | g o < floor} := by
    intro x hx
    simp only [mem_preimage, mem_ofPred_eq, mem_union] at hx ⊢
    by_cases hlow : g (obs x) < floor
    · exact Or.inr hlow
    · left
      exact lt_of_lt_of_le hx (mul_le_mul_right (not_lt.mp hlow) ε)
  calc μc (obs ⁻¹' {o | subDensity μc obs lam o < ε * floor})
      ≤ μc (obs ⁻¹' {o | subDensity μc obs lam o < ε * g o} ∪ obs ⁻¹' {o | g o < floor}) :=
        measure_mono hsplit
    _ ≤ μc (obs ⁻¹' {o | subDensity μc obs lam o < ε * g o}) +
          μc (obs ⁻¹' {o | g o < floor}) := measure_union_le _ _
    _ ≤ ε * μ univ + μ (obs ⁻¹' {o | g o < floor}) :=
        add_le_add (low_share_mass_le hμc hobs hg hmap ε) (hμc _)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
