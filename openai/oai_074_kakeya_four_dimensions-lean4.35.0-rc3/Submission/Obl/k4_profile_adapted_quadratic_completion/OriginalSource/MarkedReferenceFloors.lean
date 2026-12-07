import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.SourceSlices

/-!
# Full original floors for finite actual native-core marks

The finite marks may encode an original quadratic branch, a safe native core, a refined
hidden-derivative sign core, and original profile-cap events. Their cost is their actual
finite cardinality times the original pair budget. They never encode an intercept class.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

abbrev MarkedOriginalPair {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (Nk L α : ℝ) (ι : Type*) := OriginalPair (a := a) (Nk := Nk) (L := L) (α := α) × ι

def originalMarkedPairEvent {W : ℕ} {p : OriginalPath W} {a : AtlasData p} {Nk L α : ℝ}
    {ι : Type*} (marks : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α) → ι → Set Incidence)
    (z : MarkedOriginalPair a Nk L α ι) : Set (Fin a.n × Incidence) :=
  originalPairEvent z.1 ∩ Prod.snd ⁻¹' marks z.1 z.2

section

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df q α e H)
    {ι : Type*} [Fintype ι]
    (marks : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α) → ι → Set Incidence)
    (hmarks : ∀ b i, MeasurableSet (marks b i))

include hp hmarks in
theorem originalMarkedPairEvent_measurable (z : MarkedOriginalPair a Nk L α ι) :
    MeasurableSet (originalMarkedPairEvent marks z) :=
  (originalPairEvent_measurable hp z.1).inter ((hmarks z.1 z.2).preimage measurable_snd)

include hp ha in
/-- Only the actual finite number of marks repeats each FULL original reference. -/
theorem marked_original_pair_reference_budget (hNk : 0 ≤ Nk)
    (hν : ∀ w, IsProbabilityMeasure (ν w)) (hω : ∀ w, 0 ≤ ω w)
    (hω1 : ∑ w, ω w = 1) :
    (∑ z : MarkedOriginalPair a Nk L α ι, originalReference p ω ν z.1.1) ≤
      (Fintype.card ι : ENNReal) * (ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ)) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  exact mul_le_mul' le_rfl (original_pair_reference_budget hp ha hNk hν hω hω1)

include hp ha hmarks in
/-- Simultaneously restore every actually sampled marked original reference. The cut can be
performed after the derivative cuts and before the final observation-share pinning. -/
theorem exists_complete_marked_original_floors (hNk : 0 ≤ Nk)
    (hν : ∀ w, IsProbabilityMeasure (ν w)) (hω : ∀ w, 0 ≤ ω w)
    (hω1 : ∑ w, ω w = 1) (μ : Measure (Fin a.n × Incidence)) (θ : ENNReal) :
    ∃ ρ : Measure (Fin a.n × Incidence), ρ ≤ μ ∧
      μ univ ≤ ρ univ + (Fintype.card ι : ENNReal) * θ *
        (ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ)) ∧
      ∀ z : MarkedOriginalPair a Nk L α ι, ρ (originalMarkedPairEvent marks z) = 0 ∨
        θ * originalReference p ω ν z.1.1 ≤ ρ (originalMarkedPairEvent marks z) := by
  obtain ⟨ρ, hρ, hmass, hfloor⟩ :=
    Submission.Lib.K4FinalLawSelection.exists_simultaneous_floor_measure Finset.univ
      (originalMarkedPairEvent marks) (originalMarkedPairEvent_measurable hp marks hmarks)
      (fun z => θ * originalReference p ω ν z.1.1) μ
  refine ⟨ρ, hρ, hmass.trans ?_, fun z => hfloor z (Finset.mem_univ _)⟩
  apply add_le_add le_rfl
  rw [← Finset.mul_sum]
  calc
    _ ≤ θ * ((Fintype.card ι : ENNReal) *
        (ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ))) :=
      mul_le_mul' le_rfl (marked_original_pair_reference_budget hp ha hNk hν hω hω1 (ι := ι))
    _ = _ := by ring

include hp hmarks in
/-- Each marked tagged component is dominated by the SAME original marked counted packet. -/
theorem originalSourceLaw_marked_pair_le (z : MarkedOriginalPair a Nk L α ι) :
    a.originalSourceLaw ω ν H (originalMarkedPairEvent marks z) ≤
      ENNReal.ofReal (ω (p.world z.1.1)) * ((ν (p.world z.1.1)).prod volume)
        (p.counted z.1.1 ∩ marks z.1 z.2) := by
  have hmem := z.1.2.property
  simp only [AtlasData.originalMenus, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hw : p.world (a.original z.1.2) = p.world z.1.1 := hmem.2.1
  have hS : MeasurableSet (p.counted z.1.1 ∩ marks z.1 z.2) :=
    (hp.counted_measurable _).inter (hmarks _ _)
  have hevent : originalMarkedPairEvent marks z = {z.1.2.val} ×ˢ
      (p.counted z.1.1 ∩ marks z.1 z.2) := by
    ext x
    simp only [originalMarkedPairEvent, originalPairEvent,
      Submission.Obl.k4_general_compared_layers_velocity_lists.sliceEvent,
      mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod]
    tauto
  rw [hevent, ← sourceSlice_apply _ _ hS, a.originalSourceLaw_slice,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS, hw]
  exact mul_le_mul' le_rfl (measure_mono inter_subset_left)

include hp hmarks in
/-- A.e. surviving actual source points carry the genuine full-reference core floor. No
floor is asserted on null marks or relative to a reweighted intercept-class prior. -/
theorem sampled_marked_original_floors (ρ : Measure (Fin a.n × Incidence))
    (hρ : ρ ≤ a.originalSourceLaw ω ν H) (θ : ENNReal)
    (hfloor : ∀ z : MarkedOriginalPair a Nk L α ι, ρ (originalMarkedPairEvent marks z) = 0 ∨
      θ * originalReference p ω ν z.1.1 ≤ ρ (originalMarkedPairEvent marks z)) :
    ∀ᵐ x ∂ρ, ∀ z : MarkedOriginalPair a Nk L α ι, x ∈ originalMarkedPairEvent marks z →
      θ * originalReference p ω ν z.1.1 ≤
        ENNReal.ofReal (ω (p.world z.1.1)) * ((ν (p.world z.1.1)).prod volume)
          (p.counted z.1.1 ∩ marks z.1 z.2) := by
  apply ae_all_iff.mpr
  intro z
  rcases hfloor z with hz | hz
  · have hnot : ∀ᵐ x ∂ρ, x ∉ originalMarkedPairEvent marks z := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hz
    exact hnot.mono (fun _ hx hmem => (hx hmem).elim)
  · exact Filter.Eventually.of_forall (fun _ _ => hz.trans
      ((hρ _).trans (originalSourceLaw_marked_pair_le hp marks hmarks z)))

end

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
