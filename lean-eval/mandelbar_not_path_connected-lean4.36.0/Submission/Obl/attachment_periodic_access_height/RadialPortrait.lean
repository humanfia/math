import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.LandingSlitArc
import Submission.Obl.attachment_periodic_access_height.ItineraryInverseWord

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Continued radial portraits

This packages the finite family of radial landing paths supplied by
repelling continuation, and connects it to both itinerary implications.
-/

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate unitInterval
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

def RadialLandingPortrait (c : ℂ) (k : ℤ) (p : ℂ) (S : ℝ) : Prop :=
  (Tantibar c)^[10] p = p ∧ ∀ i < 10, ∃ r : ℝ → ℂ,
    ContinuousOn r (Icc 0 S) ∧ r 0 = (Tantibar c)^[i] p ∧
    (∀ u ∈ Icc 0 S, green c (r u) = u) ∧
    ∀ u ∈ Ioc (green c 0) S, r u = bpt c u ((portraitNumerator k i : ℝ) / 1023)

lemma RadialLandingPortrait.green_zero {c p : ℂ} {k : ℤ} {S : ℝ}
    (h : RadialLandingPortrait c k p S) : green c p = 0 := by
  have hh := green_iterate c p 10
  rw [h.1] at hh
  norm_num at hh
  linarith

lemma RadialLandingPortrait.mono {c p : ℂ} {k : ℤ} {S T : ℝ}
    (h : RadialLandingPortrait c k p S) (hT : T ≤ S) : RadialLandingPortrait c k p T := by
  refine ⟨h.1, ?_⟩
  intro i hi
  obtain ⟨r, hr, h₀, hG, he⟩ := h.2 i hi
  exact ⟨r, hr.mono (Icc_subset_Icc le_rfl hT), h₀,
    fun u hu => hG u ⟨hu.1, hu.2.trans hT⟩,
    fun u hu => he u ⟨hu.1, hu.2.trans hT⟩⟩

lemma RadialLandingPortrait.slit_paths {c p : ℂ} {k : ℤ} {S φ T : ℝ}
    (h : RadialLandingPortrait c k p S) (hc : c ∉ Mandelbar)
    (hS : green c 0 < S) (hT : 2 * S < T) (hφ : ppar c = rpt (2 * green c 0) φ)
    (hn : ∀ i < 10, ∀ m : ℤ, -2 * ((portraitNumerator k i : ℝ) / 1023) - φ ≠ m) :
    ∀ i < 10, ∃ γ : C(unitInterval, ℂ), γ 0 = (Tantibar c)^[i] p ∧
      γ 1 = bpt c S ((portraitNumerator k i : ℝ) / 1023) ∧
      ∀ t, Tantibar c (γ t) ∈ criticalSlitDomain c T := by
  intro i hi
  obtain ⟨r, hr, h₀, hG, he⟩ := h.2 i hi
  obtain ⟨γ, hγ₀, hγ₁, hγ⟩ := exists_slit_landing_arc hc hS hT hφ (hn i hi) hr hG he
  exact ⟨γ, hγ₀.trans h₀, hγ₁, hγ⟩

/-- Common landing in a continued characteristic portrait forces the
parameter angle into its characteristic interval. -/
theorem common_radial_portrait_parameter_angle {c p : ℂ} (hc : c ∉ Mandelbar)
    {S φ : ℝ} (hS : green c 0 < S) (hφ : ppar c = rpt (2 * green c 0) φ)
    (hφrange : φ ∈ Icc (0 : ℝ) 1)
    (hp₁ : RadialLandingPortrait c 371 p S) (hp₂ : RadialLandingPortrait c 404 p S)
    (hn : ∀ i < 10, (∀ m : ℤ, -2 * ((portraitNumerator 371 i : ℝ) / 1023) - φ ≠ m) ∧
      ∀ m : ℤ, -2 * ((portraitNumerator 404 i : ℝ) / 1023) - φ ≠ m) :
    (371 : ℝ) / 1023 < φ ∧ φ < 404 / 1023 := by
  have hT : 2 * S < 2 * S + 1 := by linarith
  have hpaths₁ := hp₁.slit_paths hc hS hT hφ (fun i hi => (hn i hi).1)
  have hpaths₂ := hp₂.slit_paths hc hS hT hφ (fun i hi => (hn i hi).2)
  apply critical_interval_of_same_itinerary hφrange
  intro n
  let i := n % 10
  have hi : i < 10 := Nat.mod_lt _ (by norm_num)
  obtain ⟨γ₁, hstart₁, hend₁, hγ₁⟩ := hpaths₁ i hi
  obtain ⟨γ₂, hstart₂, hend₂, hγ₂⟩ := hpaths₂ i hi
  have hh := same_landing_paths_same_side hc hS hφ hT hφrange
    (portrait_angle_mem_Ico 371 i) (portrait_angle_mem_Ico 404 i)
    (hn i hi).1 (hn i hi).2 γ₁ γ₂ (hstart₁.trans hstart₂.symm) hend₁ hend₂ hγ₁ hγ₂
  rw [portraitNumerator_mod_ten 371 n, portraitNumerator_mod_ten 404 n]
  exact hh

/-- Conversely, in the characteristic interval the two landing points of
continued radial portraits are fixed by one holomorphic compact-image map. -/
theorem common_inverse_word_of_radial_portraits {c p q : ℂ} (hc : c ∉ Mandelbar)
    {S φ : ℝ} (hS : green c 0 < S) (hφ : ppar c = rpt (2 * green c 0) φ)
    (hinterval : (371 : ℝ) / 1023 < φ ∧ φ < 404 / 1023)
    (hp : RadialLandingPortrait c 371 p S) (hq : RadialLandingPortrait c 404 q S) :
    ∃ F : ℂ → ℂ, ∃ K : Set ℂ,
      DifferentiableOn ℂ F (criticalSublevel c) ∧ IsCompact K ∧ K ⊆ criticalSublevel c ∧
      MapsTo F (criticalSublevel c) K ∧ F p = p ∧ F q = q := by
  have hT : 2 * S < 2 * S + 1 := by linarith
  apply common_inverse_word_of_characteristic_paths hc hS hφ hT hinterval
    hp.green_zero hq.green_zero hp.1 hq.1
  intro i hi
  obtain ⟨γ₁, hstart₁, hend₁, hγ₁⟩ := hp.slit_paths hc hS hT hφ
    (fun j _ => (characteristic_noncritical_angles hinterval j).1) i hi
  obtain ⟨γ₂, hstart₂, hend₂, hγ₂⟩ := hq.slit_paths hc hS hT hφ
    (fun j _ => (characteristic_noncritical_angles hinterval j).2) i hi
  exact ⟨γ₁, γ₂, hstart₁, hstart₂, hend₁, hend₂, hγ₁, hγ₂⟩

end Submission.Obl.attachment_periodic_access_height
