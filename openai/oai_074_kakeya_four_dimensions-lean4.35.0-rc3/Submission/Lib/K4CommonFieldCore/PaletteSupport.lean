/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/PaletteSupport.lean.
Earlier internal-tree provenance is retained below. -/
import Submission.Lib.K4OutputReferenceMenus

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set
open scoped ENNReal

/-- Renew the palette bound after changing observations, then integrate the
per-velocity lists. The retained finite support has no dependence on the total
number of velocity bins, and uses the original history reference budget. -/
theorem pruned_palette_support {Ω J I V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    [MeasurableSpace V] [Fintype J]
    (μ θ : Measure Ω) [IsFiniteMeasure θ] (hθ : θ ≤ μ)
    (E : J → Set Ω) (state : Ω → I) (hstate : Measurable state)
    (control : Ω → V) (π : Measure V) [IsProbabilityMeasure π]
    (menus : J → Finset I) (w : J → ℝ≥0∞) (C δ L : ℝ≥0∞)
    (hδ0 : δ ≠ 0) (hδtop : δ ≠ ⊤) (D : ℕ)
    (hcard : ∀ j, (menus j).card ≤ D)
    (hcover : ∀ᵐ p ∂θ, ∃ j, p ∈ E j)
    (hmenu : ∀ᵐ p ∂θ, ∀ j, p ∈ E j → state p ∈ menus j)
    (hcap : ∀ j (A : Set V), MeasurableSet A →
      μ {p | p ∈ E j ∧ control p ∈ A} ≤ C * w j * π A)
    (F : Finset I) (hF : ∀ᵐ p ∂θ, state p ∈ F)
    (compat : I → Set V) (hcompatMeas : ∀ i ∈ F, MeasurableSet (compat i))
    (hcompat : ∀ᵐ p ∂θ, control p ∈ compat (state p))
    (hlist : ∀ v, ((Submission.Lib.K4OutputReferenceMenus.paletteStates F compat v).card : ℝ≥0∞) ≤ L) :
    ∃ (θ' : Measure Ω) (S : Finset I), θ' ≤ θ ∧
      θ univ ≤ θ' univ + δ * ((D : ℝ≥0∞) * ∑ j, w j) ∧
      (S.card : ℝ≥0∞) ≤ (C / δ) * L ∧ ∀ᵐ p ∂θ', state p ∈ S := by
  classical
  obtain ⟨θ', hle, hmass, hnewcap⟩ :=
    Submission.Lib.K4OutputReferenceMenus.exists_pruned_output_palette μ θ hθ E state hstate
      control π menus w C δ hδ0 hδtop D hcard hcover hmenu hcap
  have : IsFiniteMeasure θ' := isFiniteMeasure_of_le θ hle
  let S : Finset I := F.filter (fun i => θ' {p | state p = i} ≠ 0)
  have hSF : S ⊆ F := Finset.filter_subset _ _
  have hpositive : ∀ i ∈ S, θ' {p | state p = i} ≠ 0 :=
    fun i hi => (Finset.mem_filter.mp hi).2
  have hFsupp : ∀ᵐ p ∂θ', state p ∈ F := ae_mono hle hF
  have havoid : ∀ᵐ p ∂θ', ∀ i : I, θ' {p | state p = i} = 0 → state p ≠ i := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : θ' {p | state p = i} = 0
    · have hh : ∀ᵐ p ∂θ', state p ≠ i := by
        apply ae_iff.mpr
        simpa only [not_not] using hi
      exact hh.mono (fun p hp _ => hp)
    · exact Filter.Eventually.of_forall (fun p hp => (hi hp).elim)
  have hsupp : ∀ᵐ p ∂θ', state p ∈ S := by
    filter_upwards [hFsupp, havoid] with p hp hz
    exact Finset.mem_filter.mpr ⟨hp, fun hzero => hz (state p) hzero rfl⟩
  have hcount : (S.card : ℝ≥0∞) ≤ (C / δ) * L := by
    apply Submission.Lib.K4OutputReferenceMenus.palette_support_count_of_caps θ' π state control
      S compat (fun i hi => hcompatMeas i (hSF hi)) (C / δ) L
      (fun i hi => hnewcap i (compat i) (hcompatMeas i (hSF hi)))
      (ae_mono hle hcompat) hpositive
    intro v
    refine (show ((Submission.Lib.K4OutputReferenceMenus.paletteStates S compat v).card : ℝ≥0∞) ≤
      ((Submission.Lib.K4OutputReferenceMenus.paletteStates F compat v).card : ℝ≥0∞) from ?_).trans (hlist v)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hSF)
  exact ⟨θ', S, hle, hmass, hcount, hsupp⟩

end Submission.Lib.K4CommonFieldCore
