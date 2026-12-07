import Submission.Port.RealIrreducible
import Submission.Obl.wake_marked_germ_geometry.DirectFromSplit108
import Submission.Obl.relative_characteristic_wake.CharacteristicSide
import Submission.Obl.relative_characteristic_wake.CharacteristicOddPeriod
import Submission.Obl.relative_characteristic_wake.CycleMultiplier
import Submission.Obl.relative_characteristic_wake.Landing
import Submission.Obl.relative_characteristic_wake.BottcherRays

-- v4.36 port: noncomputable section
noncomputable section


/-!
# o005 directly from the region covers o115-o118 (the split of o108)

o108 (`marked_attachment_localization`, the localization of o064's split) was split by x0335
into four region covers o115-o118: every Mandelbar parameter of a closed region is within `1/100`
of `cW`, or its 371-landing is repelling, or the rays 371 and 404 land apart near it.
`localization_of_regions` is o108's glue, ported from x0335's split (o108.git, commit a827704,
files `marked_attachment_localization.lean` and `RelativeNonRepelling.lean`) into this
namespace with the four frozen statements as hypotheses: at an attachment point the canonical
371-ray lands at a non-repelling point (repelling landing is stable, so the common-landing label
would be locally constant), which leaves only the first alternative.
`wake_of_region_split` then proves o005 from o115-o118, o109, o110 and o111 (all frozen
statements), skipping the o108, o064, o032 and o015 glue.
-/

namespace Submission.Obl.wake_marked_germ_geometry

open Complex Set Filter Topology Function
open LeanEval.ComplexAnalysis
open Submission.Obl.relative_characteristic_wake

/-- The frozen statement of o115 (`characteristic_ray_cover_lower_half`). -/
def LowerHalfCoverStatement : Prop :=
  ∀ (c : ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) (r : OpenPartialHomeomorph ℂ ℂ → ℤ → ℝ → ℂ) => (fun (D : ℂ → OpenPartialHomeomorph ℂ ℂ → Prop) => c ∈ LeanEval.ComplexAnalysis.Mandelbar → Complex.im c ≤ 0 → (‖c - Complex.mk (-5883 / 5000) (447 / 2500)‖ ≤ 1 / 100 ∨ (∀ b : OpenPartialHomeomorph ℂ ℂ, D c b → ∀ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) → 1 < ‖deriv (F c 10) p‖) ∨ Filter.Eventually (fun a : ℂ => a ∈ LeanEval.ComplexAnalysis.Mandelbar → ∀ b : OpenPartialHomeomorph ℂ ℂ, D a b → ∀ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) → ¬ Filter.Tendsto (r b 404) Filter.atBot (nhds p)) (nhds c))) (fun (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) => b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (F c 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ)))) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) (fun (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) => b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) + Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I)))

/-- The frozen statement of o116 (`characteristic_ray_cover_second_quadrant`). -/
def SecondQuadrantCoverStatement : Prop :=
  ∀ (c : ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) (r : OpenPartialHomeomorph ℂ ℂ → ℤ → ℝ → ℂ) => (fun (D : ℂ → OpenPartialHomeomorph ℂ ℂ → Prop) => c ∈ LeanEval.ComplexAnalysis.Mandelbar → Complex.re c ≤ 0 → 0 ≤ Complex.im c → (‖c - Complex.mk (-5883 / 5000) (447 / 2500)‖ ≤ 1 / 100 ∨ (∀ b : OpenPartialHomeomorph ℂ ℂ, D c b → ∀ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) → 1 < ‖deriv (F c 10) p‖) ∨ Filter.Eventually (fun a : ℂ => a ∈ LeanEval.ComplexAnalysis.Mandelbar → ∀ b : OpenPartialHomeomorph ℂ ℂ, D a b → ∀ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) → ¬ Filter.Tendsto (r b 404) Filter.atBot (nhds p)) (nhds c))) (fun (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) => b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (F c 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ)))) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) (fun (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) => b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) + Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I)))

/-- The frozen statement of o117 (`characteristic_ray_cover_first_quadrant_low`). -/
def FirstQuadrantLowCoverStatement : Prop :=
  ∀ (c : ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) (r : OpenPartialHomeomorph ℂ ℂ → ℤ → ℝ → ℂ) => (fun (D : ℂ → OpenPartialHomeomorph ℂ ℂ → Prop) => c ∈ LeanEval.ComplexAnalysis.Mandelbar → 0 ≤ Complex.re c → 0 ≤ Complex.im c → Complex.im c ≤ 1 → (‖c - Complex.mk (-5883 / 5000) (447 / 2500)‖ ≤ 1 / 100 ∨ (∀ b : OpenPartialHomeomorph ℂ ℂ, D c b → ∀ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) → 1 < ‖deriv (F c 10) p‖) ∨ Filter.Eventually (fun a : ℂ => a ∈ LeanEval.ComplexAnalysis.Mandelbar → ∀ b : OpenPartialHomeomorph ℂ ℂ, D a b → ∀ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) → ¬ Filter.Tendsto (r b 404) Filter.atBot (nhds p)) (nhds c))) (fun (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) => b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (F c 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ)))) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) (fun (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) => b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) + Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I)))

/-- The frozen statement of o118 (`characteristic_ray_cover_first_quadrant_high`). -/
def FirstQuadrantHighCoverStatement : Prop :=
  ∀ (c : ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) (r : OpenPartialHomeomorph ℂ ℂ → ℤ → ℝ → ℂ) => (fun (D : ℂ → OpenPartialHomeomorph ℂ ℂ → Prop) => c ∈ LeanEval.ComplexAnalysis.Mandelbar → 0 ≤ Complex.re c → 1 ≤ Complex.im c → (‖c - Complex.mk (-5883 / 5000) (447 / 2500)‖ ≤ 1 / 100 ∨ (∀ b : OpenPartialHomeomorph ℂ ℂ, D c b → ∀ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) → 1 < ‖deriv (F c 10) p‖) ∨ Filter.Eventually (fun a : ℂ => a ∈ LeanEval.ComplexAnalysis.Mandelbar → ∀ b : OpenPartialHomeomorph ℂ ℂ, D a b → ∀ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) → ¬ Filter.Tendsto (r b 404) Filter.atBot (nhds p)) (nhds c))) (fun (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) => b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (F c 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ)))) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) (fun (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) => b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) + Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I)))

/-- The common-landing set of o108's statement, written with o104's `Bottcher` and `ray`
(x0335's `FrozenCommon`). -/
def RegionCommon : Set ℂ :=
  {a : ℂ | a ∈ Mandelbar ∧ ∃ b : OpenPartialHomeomorph ℂ ℂ, Bottcher a b ∧
    ∃ p : ℂ, Tendsto (ray b 371) atBot (𝓝 p) ∧ Tendsto (ray b 404) atBot (𝓝 p)}

/-- Common landing does not depend on the Böttcher chart of a Mandelbar parameter. -/
lemma mem_regionCommon_iff {a : ℂ} :
    a ∈ RegionCommon ↔ a ∈ Mandelbar ∧ CharacteristicCommonLanding a := by
  constructor
  · rintro ⟨ha, b, hb, p, h₁, h₂⟩
    rw [ray_eq_bchart_ray ha hb 371] at h₁
    rw [ray_eq_bchart_ray ha hb 404] at h₂
    exact ⟨ha, p, h₁, h₂⟩
  · rintro ⟨ha, p, h₁, h₂⟩
    exact ⟨ha, bchart a, bchart_bottcher ha, p, h₁, h₂⟩

/-- **Relative non-repelling** (x0335): at a Mandelbar point in the closure of the common-landing
set and in the closure of the Mandelbar set minus that closure, the canonical 371-ray lands at a
fixed point of the tenth iterate whose multiplier has norm at most one. -/
theorem region_landing_not_repelling {c : ℂ} (hc : c ∈ Mandelbar)
    (hleft : c ∈ closure RegionCommon)
    (hright : c ∈ closure (Mandelbar \ closure RegionCommon)) :
    ∃ p : ℂ, Tendsto (ray (bchart c) 371) atBot (𝓝 p) ∧ (Tantibar c)^[10] p = p ∧
      ‖deriv ((Tantibar c)^[10]) p‖ ≤ 1 := by
  obtain ⟨p, hp, hl⟩ := (bchart_bottcher hc).ray_lands 371
  refine ⟨p, hl, hp, le_of_not_gt fun hrep => ?_⟩
  have hl₂ := characteristic_second_lands_at_five hc hl
  obtain ⟨hp₂, hrep₂⟩ := repelling_iterate hp hrep 5
  have hn := common_landing_near_repelling hc hl hl₂ hp hp₂ hrep hrep₂
  by_cases heq : p = (Tantibar c)^[5] p
  · obtain ⟨a, ha, hnear⟩ := ((mem_closure_iff_frequently.mp hright).and_eventually hn).exists
    exact ha.2 (subset_closure (mem_regionCommon_iff.mpr ⟨ha.1, (hnear ha.1).mpr heq⟩))
  · obtain ⟨a, ha, hnear⟩ := ((mem_closure_iff_frequently.mp hleft).and_eventually hn).exists
    obtain ⟨haM, hac⟩ := mem_regionCommon_iff.mp ha
    exact heq ((hnear haM).mp hac)

/-- The three alternatives of the region covers, written with o104's `Bottcher` and `ray`. -/
def RegionAlternatives (c : ℂ) : Prop :=
  ‖c - Complex.mk (-5883 / 5000) (447 / 2500)‖ ≤ 1 / 100 ∨
    (∀ b : OpenPartialHomeomorph ℂ ℂ, Bottcher c b → ∀ p : ℂ,
      Tendsto (ray b 371) atBot (𝓝 p) → 1 < ‖deriv ((Tantibar c)^[10]) p‖) ∨
    ∀ᶠ a in 𝓝 c, a ∈ Mandelbar → ∀ b : OpenPartialHomeomorph ℂ ℂ, Bottcher a b → ∀ p : ℂ,
      Tendsto (ray b 371) atBot (𝓝 p) → ¬ Tendsto (ray b 404) atBot (𝓝 p)

/-- The four region covers together cover every Mandelbar parameter. -/
theorem regionAlternatives_of_covers (h115 : LowerHalfCoverStatement)
    (h116 : SecondQuadrantCoverStatement) (h117 : FirstQuadrantLowCoverStatement)
    (h118 : FirstQuadrantHighCoverStatement) {c : ℂ} (hc : c ∈ Mandelbar) :
    RegionAlternatives c := by
  rcases le_total (Complex.im c) 0 with him | him
  · exact h115 c hc him
  · rcases le_total (Complex.re c) 0 with hre | hre
    · exact h116 c hc hre him
    · rcases le_total (Complex.im c) 1 with him' | him'
      · exact h117 c hc hre him him'
      · exact h118 c hc hre him'

/-- **o108 from the region covers** (x0335's glue). -/
theorem localization_of_regions (h115 : LowerHalfCoverStatement)
    (h116 : SecondQuadrantCoverStatement) (h117 : FirstQuadrantLowCoverStatement)
    (h118 : FirstQuadrantHighCoverStatement) : LocalizationStatement := by
  intro L c hL hc hA
  change L = closure RegionCommon at hL
  subst hL
  obtain ⟨hleft, hright⟩ := hA
  obtain ⟨p, hl, -, hμ⟩ := region_landing_not_repelling hc hleft hright
  rcases regionAlternatives_of_covers h115 h116 h117 h118 hc with hT | hR | hN
  · exact hT
  · exact absurd (hR (bchart c) (bchart_bottcher hc) p hl) (not_lt.mpr hμ)
  · exfalso
    obtain ⟨a, ha, hNa⟩ := ((mem_closure_iff_frequently.mp hleft).and_eventually hN).exists
    obtain ⟨haM, b, hb, q, h₁, h₂⟩ := ha
    exact hNa haM b hb q h₁ h₂

/-- **o005 from the region covers o115-o118 and o109, o110, o111.** -/
theorem wake_of_region_split (h115 : LowerHalfCoverStatement)
    (h116 : SecondQuadrantCoverStatement) (h117 : FirstQuadrantLowCoverStatement)
    (h118 : FirstQuadrantHighCoverStatement) (h109 : LocalizedNeutralStatement)
    (h110 : LocalizedSimpleStatement) (h111 : AttachmentAccessStatement) :
    ∃ B : Set ℂ, ∃ c z : ℂ, IsOpen B ∧ Complex.mk (-5883 / 5000) (447 / 2500) ∈ B ∧ (0 : ℂ) ∉ closure B ∧ Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z ∧ (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 ∧ deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) ∧ (∀ c₀ ∈ frontier B ∩ LeanEval.ComplexAnalysis.Mandelbar, ∀ (γ : C(unitInterval, ℂ)) (t₀ : unitInterval), (∀ t, γ t ∈ LeanEval.ComplexAnalysis.Mandelbar) → γ t₀ = c₀ → t₀ < 1 → (∀ t, t₀ < t → γ t ∉ closure B) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = starRingEnd ℂ z ∧ Filter.Eventually (fun w : ℂ => h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10) (w)) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) (10) (h w)) (nhds z) ∧ (∃ N : ℕ, ∀ n : ℕ, N ≤ n → h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) = starRingEnd ℂ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)))) :=
  wake_of_localized_split (localization_of_regions h115 h116 h117 h118) h109 h110 h111

end Submission.Obl.wake_marked_germ_geometry
