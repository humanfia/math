-- Adapted from: here:o012
import Submission.Lib.PhaseFlows.Slopes

namespace Submission.Lib.PhaseFlows

open Submission.Lib.RankedDilation Set MeasureTheory Filter Function
open BoundedContinuousFunction

noncomputable section

private abbrev Freq := ℕ →₀ ℤ

private def mode (γ : Freq) : Phase →ᵇ ℂ :=
  mkOfCompact ⟨fun z ↦ (AddCircle.toCircle (characterValue γ z) : ℂ),
    (continuous_subtype_val.comp AddCircle.continuous_toCircle).comp (continuous_characterValue γ)⟩

private theorem mode_zero : mode 0 = 1 := by
  ext z
  change ((characterValue 0 z).toCircle : ℂ) = 1
  simp [characterValue]

private theorem mode_add (γ η : Freq) : mode (γ + η) = mode γ * mode η := by
  ext z
  have h : characterValue (γ + η) z = characterValue γ z + characterValue η z :=
    Finsupp.sum_add_index' (fun _ ↦ zero_zsmul _) (fun _ _ _ ↦ add_zsmul _ _ _)
  change ((characterValue (γ + η) z).toCircle : ℂ) = _ * _
  rw [h, AddCircle.toCircle_add]
  rfl

private theorem mode_neg (γ : Freq) : mode (-γ) = star (mode γ) := by
  ext z
  have hadd : characterValue (-γ + γ) z = characterValue (-γ) z + characterValue γ z :=
    Finsupp.sum_add_index' (fun _ ↦ zero_zsmul _) (fun _ _ _ ↦ add_zsmul _ _ _)
  have hn : characterValue (-γ) z = -characterValue γ z := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hadd, neg_add_cancel]
    simp [characterValue]
  change ((characterValue (-γ) z).toCircle : ℂ) = star _
  rw [hn, AddCircle.toCircle_neg]
  exact Circle.coe_inv_eq_conj _

-- The trigonometric polynomial algebra here is the phase-only version of the
-- Stone–Weierstrass argument in the supplied Erdos197/Analysis/Fourier/PhasePolynomial.
private def polynomials : StarSubalgebra ℂ (Phase →ᵇ ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range mode)
  star_mem' := by
    change Algebra.adjoin ℂ (range mode) ≤ star (Algebra.adjoin ℂ (range mode))
    apply Algebra.adjoin_le
    rintro _ ⟨γ, rfl⟩
    exact Algebra.subset_adjoin ⟨-γ, mode_neg γ⟩

private theorem poly_span : polynomials.toSubalgebra.toSubmodule =
    Submodule.span ℂ (range mode) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine subset_trans (fun x hx ↦ Submonoid.closure_induction (fun _ ↦ id) ⟨0, mode_zero⟩ ?_ hx)
    Submodule.subset_span
  rintro _ _ _ _ ⟨γ,rfl⟩ ⟨η,rfl⟩
  exact ⟨γ + η, mode_add γ η⟩

private theorem separates : (polynomials.map (toContinuousMapStarₐ ℂ)).SeparatesPoints := by
  intro z w hz
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  let γ : Freq := Finsupp.single i 1
  use (mode γ).toContinuousMap
  simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
    SetLike.mem_coe, exists_exists_and_eq_and, ne_eq]
  have hm : mode γ ∈ polynomials := Algebra.subset_adjoin (show mode γ ∈ range mode from mem_range_self γ)
  refine ⟨⟨mode γ, hm, rfl⟩, ?_⟩
  intro h
  apply hi
  have hangle := AddCircle.injective_toCircle (show (1 : ℝ) ≠ 0 by norm_num) (Subtype.ext h)
  simpa [mode, γ, characterValue] using hangle

private theorem measures_eq_of_modes {μ ν : Measure Phase} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ γ, ∫ p, mode γ p ∂μ = ∫ p, mode γ p ∂ν) : μ = ν := by
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish separates
  intro f hf
  have hs : f ∈ polynomials.toSubalgebra.toSubmodule := hf
  clear hf
  rw [poly_span] at hs
  induction hs using Submodule.span_induction with
  | mem x hx => obtain ⟨γ, rfl⟩ := hx; exact h γ
  | zero => simp
  | add f g _ _ h₁ h₂ =>
    simp only [add_apply, integral_add (f.integrable _) (g.integrable _), h₁, h₂]
  | smul a f _ h₁ =>
    simp only [smul_apply, smul_eq_mul, integral_const_mul, h₁]

private theorem integral_mode_translate (μ : Measure Phase) (p : Phase) (γ : Freq) :
    ∫ z, mode γ z ∂μ.map (fun z ↦ z + p) = mode γ p * ∫ z, mode γ z ∂μ := by
  rw [integral_map (measurable_add_const _).aemeasurable (mode γ).continuous.measurable.aestronglyMeasurable,
    ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    change ((characterValue γ (z+p)).toCircle : ℂ) = _ * _
    rw [characterValue_add_phase, AddCircle.toCircle_add, Circle.coe_mul, mul_comm]
    rfl

/-- An annihilating translation preserves Haar measure. The Fourier integral vanishes
for each character which is nontrivial on the subgroup. -/
theorem preserving_of_annihilators (G : AddSubgroup Phase) (μ : Measure Phase) [IsFiniteMeasure μ]
    (hinv : ∀ z ∈ G, μ.map (fun p ↦ z+p) = μ) (a : Phase)
    (ha : ∀ γ : Freq, (∀ z ∈ G, characterValue γ z = 0) → characterValue γ a = 0) :
    MeasurePreserving (fun z ↦ z + a) μ μ := by
  refine ⟨measurable_add_const _, measures_eq_of_modes (fun γ ↦ ?_)⟩
  rw [integral_mode_translate]
  by_cases h : ∀ z ∈ G, characterValue γ z = 0
  · have h1 : mode γ a = 1 := by
      change ((characterValue γ a).toCircle : ℂ) = 1
      simp [ha γ h]
    rw [h1, one_mul]
  · push Not at h
    obtain ⟨z, hz, hne⟩ := h
    have h1 : mode γ z ≠ 1 := by
      intro hz1
      apply hne
      apply AddCircle.injective_toCircle one_ne_zero
      apply Subtype.ext
      change ((characterValue γ z).toCircle : ℂ) = 1 at hz1
      simpa using hz1
    have hi := integral_mode_translate μ z γ
    rw [show (fun p : Phase ↦ p + z) = (fun p ↦ z + p) by funext p; exact add_comm _ _, hinv z hz] at hi
    have hz0 : ∫ p, mode γ p ∂μ = 0 := by
      by_contra! h₀
      exact h1 (mul_right_cancel₀ h₀ (by simpa only [one_mul] using hi.symm))
    rw [hz0, mul_zero]

/-- The set of times preserving a given finite phase law is closed along a continuous flow. -/
theorem preserving_flow_of_rat (ν : Measure Phase) [IsFiniteMeasure ν]
    (u : ℝ →+ Phase) (hu : Continuous u)
    (h : ∀ q : ℚ, MeasurePreserving (fun z ↦ z + u q) ν ν) (t : ℝ) :
    MeasurePreserving (fun z ↦ z + u t) ν ν := by
  refine ⟨measurable_add_const _, measures_eq_of_modes (fun γ ↦ ?_)⟩
  rw [integral_mode_translate]
  have eqrat (q : ℚ) : mode γ (u q) * (∫ p, mode γ p ∂ν) = ∫ p, mode γ p ∂ν := by
    rw [← integral_mode_translate, (h q).map_eq]
  exact Rat.denseRange_cast.induction_on t
    (isClosed_eq (((mode γ).continuous.comp hu).mul continuous_const) continuous_const) eqrat

end
end Submission.Lib.PhaseFlows
