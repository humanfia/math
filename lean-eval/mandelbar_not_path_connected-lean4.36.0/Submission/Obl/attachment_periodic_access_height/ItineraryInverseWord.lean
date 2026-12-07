import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.InverseWords
import Submission.Obl.attachment_periodic_access_height.EscapingAnglePartition

/-!
# A common inverse word for the characteristic itinerary
-/

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate unitInterval
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

lemma characteristic_noncritical_angles {φ : ℝ}
    (hφ : (371 : ℝ) / 1023 < φ ∧ φ < 404 / 1023) (n : ℕ) :
    (∀ m : ℤ, -2 * ((portraitNumerator 371 n : ℝ) / 1023) - φ ≠ m) ∧
    (∀ m : ℤ, -2 * ((portraitNumerator 404 n : ℝ) / 1023) - φ ≠ m) := by
  have hφ0 : 0 < φ := by linarith [hφ.1]
  have hφ1 : φ < 1 := by linarith [hφ.2]
  have key (k : ℤ) (hk : k = 371 ∨ k = 404) (m : ℤ) :
      -2 * ((portraitNumerator k n : ℝ) / 1023) - φ ≠ m := by
    intro he
    have hr := portrait_angle_mem_Ico k n
    have hm₁ : (-3 : ℝ) < m := by linarith [hr.2]
    have hm₂ : (m : ℝ) < 0 := by linarith [hr.1]
    have hm₁' : (-3 : ℤ) < m := by exact_mod_cast hm₁
    have hm₂' : m < (0 : ℤ) := by exact_mod_cast hm₂
    rw [portraitNumerator_mod_ten] at he
    have hmod : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
    generalize hj : n % 10 = j at he
    rw [hj] at hmod
    rcases hk with rfl | rfl <;> interval_cases j <;> interval_cases m <;>
      norm_num [portraitNumerator] at he <;> linarith [hφ.1, hφ.2]
  exact ⟨key 371 (Or.inl rfl), key 404 (Or.inr rfl)⟩

/-- If the continued characteristic rays land on two ten-periodic orbits,
an angle in the characteristic interval forces both landing points to be
fixed by one compact-image holomorphic inverse word. -/
theorem common_inverse_word_of_characteristic_paths {c : ℂ} (hc : c ∉ Mandelbar)
    {u φ T : ℝ} (hu : green c 0 < u) (hφ : ppar c = rpt (2 * green c 0) φ)
    (hT : 2 * u < T) (hinterval : (371 : ℝ) / 1023 < φ ∧ φ < 404 / 1023)
    {p q : ℂ} (hp : green c p = 0) (hq : green c q = 0)
    (hpfix : (Tantibar c)^[10] p = p) (hqfix : (Tantibar c)^[10] q = q)
    (hpaths : ∀ i < 10, ∃ γ₁ γ₂ : C(unitInterval, ℂ),
      γ₁ 0 = (Tantibar c)^[i] p ∧ γ₂ 0 = (Tantibar c)^[i] q ∧
      γ₁ 1 = bpt c u ((portraitNumerator 371 i : ℝ) / 1023) ∧
      γ₂ 1 = bpt c u ((portraitNumerator 404 i : ℝ) / 1023) ∧
      (∀ t, Tantibar c (γ₁ t) ∈ criticalSlitDomain c T) ∧
      ∀ t, Tantibar c (γ₂ t) ∈ criticalSlitDomain c T) :
    ∃ F : ℂ → ℂ, ∃ K : Set ℂ,
      DifferentiableOn ℂ F (criticalSublevel c) ∧ IsCompact K ∧ K ⊆ criticalSublevel c ∧
      MapsTo F (criticalSublevel c) K ∧ F p = p ∧ F q = q := by
  obtain ⟨s, hs, he⟩ := exists_critical_slit_sqrt hc T
  have hD : criticalSublevel c ⊆ criticalSlitDomain c T :=
    criticalSublevel_subset_slit (by linarith)
  have hφrange : φ ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hinterval.1, hinterval.2]
  apply exists_common_fixed_inverse_word hc (hs.mono hD) (fun z hz => he z (hD hz))
    (n := 5) (by norm_num) hp hq hpfix hqfix
  intro i hi
  obtain ⟨γ₁, γ₂, hstart₁, hstart₂, hend₁, hend₂, hγ₁, hγ₂⟩ := hpaths i hi
  have h₁ := sqrt_choice_constant_along_path hc hs.continuousOn he γ₁ hγ₁ 0 1
  have h₂ := sqrt_choice_constant_along_path hc hs.continuousOn he γ₂ hγ₂ 0 1
  rw [hstart₁, hend₁, ← Function.iterate_succ_apply' (Tantibar c) i p] at h₁
  rw [hstart₂, hend₂, ← Function.iterate_succ_apply' (Tantibar c) i q] at h₂
  have hside := same_itinerary_of_critical_interval hinterval i
  have hsame := (external_same_choice_iff_same_side hu hφ hT hφrange hs.continuousOn he
    (portrait_angle_mem_Ico _ _) (portrait_angle_mem_Ico _ _)
    (characteristic_noncritical_angles hinterval i).1
    (characteristic_noncritical_angles hinterval i).2).mpr hside
  exact h₁.trans (hsame.trans h₂.symm)

end Submission.Obl.attachment_periodic_access_height
