import Submission.Lib.K4RefinedLabelFloors
import Submission.Lib.K4FinitePlankAtlases.DensityFloors

/-!
Original whole-cell certificates remain usable after arbitrary measurable source
cuts. Only the earlier geometric class law is averaged. The current source needs
a floor for that earlier law's density, not regularity of its own density.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open scoped ENNReal
open Submission.Lib.K4RefinedLabelFloors
open Submission.Lib.K4FinitePlankAtlases

noncomputable section

/-- Transfer an earlier class's quantitative approximation into original
whole-cell floors for a later dominated source. The two density-floor errors and
the one cell-certification error are charged before the later selection. -/
theorem original_cell_certificates_of_dominated_source
    {Z X I : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    (old current : Measure Z) [IsFiniteMeasure old]
    (hdom : current ≤ old) (lam : Measure X)
    (obs : Z → X) (hobs : Measurable obs)
    (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x)
    (hlaw : old.map obs = lam.withDensity (fun x => ENNReal.ofReal (f x)))
    (F : Finset I) (cells : I → Set X)
    (hcells : ∀ i ∈ F, MeasurableSet (cells i))
    (hdisj : (↑F : Set I).PairwiseDisjoint cells)
    (a v : I → ℝ) (hv : ∀ i ∈ F, 0 ≤ v i)
    (hvolume : ∀ i ∈ F, lam (cells i) = ENNReal.ofReal (v i))
    (hconstant : ∀ i ∈ F, ∀ x ∈ cells i, g x = a i)
    {floor : ℝ} (hfloor : 0 ≤ floor)
    (hsource : ∀ᵐ z ∂current, obs z ∈ ⋃ i ∈ F, cells i ∧ floor ≤ f (obs z)) :
    ∃ Good : Finset I, Good ⊆ F ∧
      (∀ i ∈ Good, ENNReal.ofReal (floor * v i / 4) ≤
        old (obs ⁻¹' cells i)) ∧
      current (obs ⁻¹' (⋃ i ∈ Good, cells i))ᶜ ≤
        3 * ∫⁻ x, ENNReal.ofReal |f x - g x| ∂lam := by
  classical
  have : IsFiniteMeasure (lam.withDensity (fun x => ENNReal.ofReal (f x))) := by
    rw [← hlaw]
    infer_instance
  obtain ⟨Good, hGood, hcert, herr⟩ := exists_original_cell_certificates
    lam f g hf hf0 F cells hcells hdisj a hconstant
    (show 0 ≤ floor / 2 by positivity) v hv hvolume
  refine ⟨Good, hGood, ?_, ?_⟩
  · intro i hi
    have h := hcert i hi
    rw [← hlaw, Measure.map_apply hobs (hcells i (hGood hi))] at h
    convert h using 1
    congr 1
    ring
  · let B₀ : Set X := {x | floor ≤ f x ∧ g x < floor / 2}
    let B₁ : Set X := {x | x ∈ ⋃ i ∈ F, cells i ∧
      floor / 2 ≤ g x ∧ x ∉ ⋃ i ∈ Good, cells i}
    have hB₀ : MeasurableSet B₀ :=
      (measurableSet_le measurable_const hf).inter (measurableSet_lt hg measurable_const)
    have hB₁ : MeasurableSet B₁ :=
      (MeasurableSet.biUnion F.countable_toSet hcells).inter
        ((measurableSet_le measurable_const hg).inter
          (MeasurableSet.biUnion Good.countable_toSet
            (fun i hi => hcells i (hGood hi))).compl)
    have hsub : (obs ⁻¹' (⋃ i ∈ Good, cells i))ᶜ ≤ᵐ[current]
        (obs ⁻¹' B₀) ∪ (obs ⁻¹' B₁) := by
      filter_upwards [hsource] with z hz hnot
      by_cases hlow : g (obs z) < floor / 2
      · exact Or.inl ⟨hz.2, hlow⟩
      · exact Or.inr ⟨hz.1, le_of_not_gt hlow, hnot⟩
    calc
      _ ≤ current ((obs ⁻¹' B₀) ∪ (obs ⁻¹' B₁)) := measure_mono_ae hsub
      _ ≤ current (obs ⁻¹' B₀) + current (obs ⁻¹' B₁) := measure_union_le _ _
      _ ≤ old (obs ⁻¹' B₀) + old (obs ⁻¹' B₁) :=
        add_le_add (hdom _) (hdom _)
      _ = (lam.withDensity (fun x => ENNReal.ofReal (f x))) B₀ +
          (lam.withDensity (fun x => ENNReal.ofReal (f x))) B₁ := by
        rw [← hlaw, Measure.map_apply hobs hB₀, Measure.map_apply hobs hB₁]
      _ ≤ 2 * (∫⁻ x, ENNReal.ofReal |f x - g x| ∂lam) +
          ∫⁻ x, ENNReal.ofReal |f x - g x| ∂lam :=
        add_le_add (density_floor_transfer lam f g hf hg floor) herr
      _ = _ := by ring

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
