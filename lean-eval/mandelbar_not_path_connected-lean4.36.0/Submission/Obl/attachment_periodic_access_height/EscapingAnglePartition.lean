import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.EscapingRayCoordinates
import Submission.Obl.attachment_periodic_access_height.CharacteristicItinerary

-- v4.36 port: noncomputable section
noncomputable section


/-!
# External angles and the two inverse branches

A square-root branch on the critical slit has constant choice on each
open critical half-circle. The choices on the two half-circles are opposite.
The choice is also constant along any continuous lift staying off the cut.
-/

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate Real unitInterval
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

lemma square_root_choice_constant {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {f g : X → ℂ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hsq : EqOn (f ^ 2) (g ^ 2) S) (hne : ∀ x ∈ S, g x ≠ 0)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : (f x = g x ↔ f y = g y) := by
  rcases hS.eq_or_eq_neg_of_sq_eq hf hg hsq (fun hz => hne _ hz) with h | h
  · exact iff_of_true (h hx) (h hy)
  · have hn (z : X) (hz : z ∈ S) : f z ≠ g z := by
      intro he
      have hh : g z = -g z := he.symm.trans (h hz)
      apply hne z hz
      linear_combination (1 / 2 : ℂ) * hh
    exact iff_of_false (hn x hx) (hn y hy)

def externalSqrtChoice (c : ℂ) (s : ℂ → ℂ) (u θ : ℝ) : Prop :=
  s (Tantibar c (bpt c u θ)) = conj (bpt c u θ)

lemma nonintegral_critical_angle_of_side {φ θ : ℝ} (hθ : criticalAngleSide φ θ) :
    ∀ n : ℤ, -2 * θ - φ ≠ n := by
  intro n hn
  obtain ⟨hl, hu⟩ := hθ
  have hn₁ : (-2 : ℝ) < n := by linarith
  have hn₂ : (n : ℝ) < -1 := by linarith
  have hn₁' : (-2 : ℤ) < n := by exact_mod_cast hn₁
  have hn₂' : n < (-1 : ℤ) := by exact_mod_cast hn₂
  omega

lemma external_sqrt_choice_same_side {c : ℂ} {s : ℂ → ℂ} {u φ T θ₁ θ₂ : ℝ}
    (hu : green c 0 < u) (hφ : ppar c = rpt (2 * green c 0) φ) (hT : 2 * u < T)
    (hs : ContinuousOn s (criticalSlitDomain c T))
    (he : ∀ z ∈ criticalSlitDomain c T, s z ^ 2 = z - c)
    (hθ₁ : criticalAngleSide φ θ₁) (hθ₂ : criticalAngleSide φ θ₂) :
    (externalSqrtChoice c s u θ₁ ↔ externalSqrtChoice c s u θ₂) := by
  have hf : Continuous (Tantibar c) := by unfold Tantibar; fun_prop
  have hb := continuous_bpt_angle_of_green_lt hu
  have hmap : MapsTo (fun θ => Tantibar c (bpt c u θ))
      (Ioo ((1 - φ) / 2) (1 - φ / 2)) (criticalSlitDomain c T) := by
    intro θ hθ
    exact tantibar_bpt_mem_slit_of_angle hu hφ hT (nonintegral_critical_angle_of_side hθ)
  apply square_root_choice_constant isPreconnected_Ioo
    (hs.comp (hf.comp hb).continuousOn hmap)
    (Complex.continuous_conj.comp hb).continuousOn _ _ hθ₁ hθ₂
  · intro θ hθ
    change s (Tantibar c (bpt c u θ)) ^ 2 = conj (bpt c u θ) ^ 2
    rw [he _ (hmap hθ)]
    simp [Tantibar]
  · intro θ _
    simpa using bpt_ne_zero_of_green_lt hu θ

lemma external_sqrt_choice_add_half {c : ℂ} {s : ℂ → ℂ} {u φ T θ : ℝ}
    (hu : green c 0 < u) (hφ : ppar c = rpt (2 * green c 0) φ) (hT : 2 * u < T)
    (he : ∀ z ∈ criticalSlitDomain c T, s z ^ 2 = z - c)
    (hθ : criticalAngleSide φ θ) :
    (externalSqrtChoice c s u (θ + 1 / 2) ↔ ¬ externalSqrtChoice c s u θ) := by
  have hz := tantibar_bpt_mem_slit_of_angle hu hφ hT (nonintegral_critical_angle_of_side hθ)
  have hsq : s (Tantibar c (bpt c u θ)) ^ 2 = conj (bpt c u θ) ^ 2 := by
    rw [he _ hz]
    simp [Tantibar]
  have hn : conj (bpt c u θ) ≠ 0 := by simpa using bpt_ne_zero_of_green_lt hu θ
  unfold externalSqrtChoice
  rw [bpt_add_half hu]
  have hneg (z : ℂ) : Tantibar c (-z) = Tantibar c z := by simp [Tantibar]
  rw [hneg, map_neg]
  constructor
  · intro h h'
    apply hn
    have hh := h'.symm.trans h
    linear_combination (1 / 2 : ℂ) * hh
  · intro h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left h

/-- On one full turn avoiding its critical endpoints, inverse-branch choice
agrees with the critical half-circle partition, up to a fixed exchange of labels. -/
theorem external_sqrt_choice_orientation {c : ℂ} {s : ℂ → ℂ} {u φ T : ℝ}
    (hu : green c 0 < u) (hφ : ppar c = rpt (2 * green c 0) φ) (hT : 2 * u < T)
    (hs : ContinuousOn s (criticalSlitDomain c T))
    (he : ∀ z ∈ criticalSlitDomain c T, s z ^ 2 = z - c) :
    ∃ P : Prop, ∀ θ : ℝ, (1 - φ) / 2 < θ → θ < (1 - φ) / 2 + 1 → θ ≠ 1 - φ / 2 →
      (externalSqrtChoice c s u θ ↔ (θ < 1 - φ / 2 ↔ P)) := by
  let θ₀ : ℝ := (1 - φ) / 2 + 1 / 4
  have hθ₀ : criticalAngleSide φ θ₀ := by dsimp [criticalAngleSide, θ₀]; constructor <;> linarith
  refine ⟨externalSqrtChoice c s u θ₀, ?_⟩
  intro θ hθl hθu hθne
  by_cases hθ : θ < 1 - φ / 2
  · have hh := external_sqrt_choice_same_side hu hφ hT hs he ⟨hθl, hθ⟩ hθ₀
    simpa only [hθ, true_iff] using hh
  · have hshift : criticalAngleSide φ (θ - 1 / 2) := by
      dsimp [criticalAngleSide]
      constructor <;> rcases lt_or_gt_of_ne hθne with h | h <;> linarith
    have hh := external_sqrt_choice_same_side hu hφ hT hs he hshift hθ₀
    have hflip := external_sqrt_choice_add_half hu hφ hT he hshift
    rw [sub_add_cancel] at hflip
    simpa only [hθ, false_iff] using hflip.trans (not_congr hh)

lemma external_sqrt_choice_add_one (c : ℂ) (s : ℂ → ℂ) (u θ : ℝ) :
    externalSqrtChoice c s u (θ + 1) ↔ externalSqrtChoice c s u θ := by
  simp only [externalSqrtChoice, bpt, rpt_add_one]

/-- The same orientation statement for angles in the usual interval `[0,1)`.
Only the two critical angles are excluded. -/
theorem external_sqrt_choice_orientation_unit {c : ℂ} {s : ℂ → ℂ} {u φ T : ℝ}
    (hu : green c 0 < u) (hφ : ppar c = rpt (2 * green c 0) φ) (hT : 2 * u < T)
    (hφrange : φ ∈ Icc (0 : ℝ) 1)
    (hs : ContinuousOn s (criticalSlitDomain c T))
    (he : ∀ z ∈ criticalSlitDomain c T, s z ^ 2 = z - c) :
    ∃ P : Prop, ∀ θ ∈ Ico (0 : ℝ) 1, (∀ n : ℤ, -2 * θ - φ ≠ n) →
      (externalSqrtChoice c s u θ ↔ (criticalAngleSide φ θ ↔ P)) := by
  obtain ⟨P, hP⟩ := external_sqrt_choice_orientation hu hφ hT hs he
  refine ⟨P, ?_⟩
  intro θ hθ hn
  by_cases hl : (1 - φ) / 2 < θ
  · have hne : θ ≠ 1 - φ / 2 := by
      intro heq
      apply hn (-2)
      push_cast
      linarith
    have hh := hP θ hl (by linarith [hφrange.2, hθ.2]) hne
    simpa only [criticalAngleSide, hl, true_and] using hh
  · have hlt : θ < (1 - φ) / 2 := by
      apply lt_of_le_of_ne (le_of_not_gt hl)
      intro heq
      apply hn (-1)
      push_cast
      linarith
    have hne : θ + 1 ≠ 1 - φ / 2 := by
      intro heq
      apply hn 0
      push_cast
      linarith
    have hh := hP (θ + 1) (by linarith [hφrange.1, hθ.1]) (by linarith) hne
    have hfalse : ¬ θ + 1 < 1 - φ / 2 := by linarith [hφrange.1, hθ.1]
    rw [external_sqrt_choice_add_one] at hh
    simpa only [criticalAngleSide, hl, false_and, hfalse, false_iff] using hh

/-- Two external angles select the same inverse branch precisely when they
lie on the same side of the critical diameter. -/
theorem external_same_choice_iff_same_side {c : ℂ} {s : ℂ → ℂ} {u φ T θ₁ θ₂ : ℝ}
    (hu : green c 0 < u) (hφ : ppar c = rpt (2 * green c 0) φ) (hT : 2 * u < T)
    (hφrange : φ ∈ Icc (0 : ℝ) 1)
    (hs : ContinuousOn s (criticalSlitDomain c T))
    (he : ∀ z ∈ criticalSlitDomain c T, s z ^ 2 = z - c)
    (hθ₁ : θ₁ ∈ Ico (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Ico (0 : ℝ) 1)
    (hn₁ : ∀ n : ℤ, -2 * θ₁ - φ ≠ n) (hn₂ : ∀ n : ℤ, -2 * θ₂ - φ ≠ n) :
    ((externalSqrtChoice c s u θ₁ ↔ externalSqrtChoice c s u θ₂) ↔
      (criticalAngleSide φ θ₁ ↔ criticalAngleSide φ θ₂)) := by
  obtain ⟨P, hP⟩ := external_sqrt_choice_orientation_unit hu hφ hT hφrange hs he
  rw [hP θ₁ hθ₁ hn₁, hP θ₂ hθ₂ hn₂]
  tauto

/-- A continuous lifted arc cannot change its square-root choice while its
forward image avoids the critical-value cut. -/
lemma sqrt_choice_constant_along_path {c : ℂ} (hc : c ∉ Mandelbar) {s : ℂ → ℂ} {T : ℝ}
    (hs : ContinuousOn s (criticalSlitDomain c T))
    (he : ∀ z ∈ criticalSlitDomain c T, s z ^ 2 = z - c)
    (γ : C(unitInterval, ℂ)) (hγ : ∀ t, Tantibar c (γ t) ∈ criticalSlitDomain c T)
    (a b : unitInterval) :
    (s (Tantibar c (γ a)) = conj (γ a) ↔ s (Tantibar c (γ b)) = conj (γ b)) := by
  have hf : Continuous (Tantibar c) := by unfold Tantibar; fun_prop
  have hcCut : c ∈ criticalCut c := by
    simpa only [criticalOutward_zero hc] using (criticalOutward_mem_cut hc (u := 0) le_rfl)
  apply square_root_choice_constant isPreconnected_univ
    ((hs.comp_continuous (hf.comp γ.continuous) hγ).continuousOn)
    ((Complex.continuous_conj.comp γ.continuous).continuousOn) _ _ (mem_univ a) (mem_univ b)
  · intro t _
    change s (Tantibar c (γ t)) ^ 2 = conj (γ t) ^ 2
    rw [he _ (hγ t)]
    simp [Tantibar]
  · intro t _
    have hn : γ t ≠ 0 := by
      intro ht
      have hh := (hγ t).2
      simp only [ht, Tantibar, map_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hh
      exact hh hcCut
    simpa using hn

/-- Two cut-avoiding arcs from the same landing point to the external collar
must have their external angles in the same critical half-circle. -/
theorem same_landing_paths_same_side {c : ℂ} (hc : c ∉ Mandelbar) {u φ T θ₁ θ₂ : ℝ}
    (hu : green c 0 < u) (hφ : ppar c = rpt (2 * green c 0) φ) (hT : 2 * u < T)
    (hφrange : φ ∈ Icc (0 : ℝ) 1)
    (hθ₁ : θ₁ ∈ Ico (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Ico (0 : ℝ) 1)
    (hn₁ : ∀ n : ℤ, -2 * θ₁ - φ ≠ n) (hn₂ : ∀ n : ℤ, -2 * θ₂ - φ ≠ n)
    (γ₁ γ₂ : C(unitInterval, ℂ)) (hstart : γ₁ 0 = γ₂ 0)
    (hend₁ : γ₁ 1 = bpt c u θ₁) (hend₂ : γ₂ 1 = bpt c u θ₂)
    (hγ₁ : ∀ t, Tantibar c (γ₁ t) ∈ criticalSlitDomain c T)
    (hγ₂ : ∀ t, Tantibar c (γ₂ t) ∈ criticalSlitDomain c T) :
    criticalAngleSide φ θ₁ ↔ criticalAngleSide φ θ₂ := by
  obtain ⟨s, hs, he⟩ := exists_critical_slit_sqrt hc T
  apply (external_same_choice_iff_same_side hu hφ hT hφrange hs.continuousOn he
    hθ₁ hθ₂ hn₁ hn₂).mp
  have h₁ := sqrt_choice_constant_along_path hc hs.continuousOn he γ₁ hγ₁ 0 1
  have h₂ := sqrt_choice_constant_along_path hc hs.continuousOn he γ₂ hγ₂ 0 1
  rw [hstart, hend₁] at h₁
  rw [hend₂] at h₂
  exact h₁.symm.trans h₂

lemma portrait_angle_mem_Ico (k : ℤ) (n : ℕ) :
    (portraitNumerator k n : ℝ) / 1023 ∈ Ico (0 : ℝ) 1 := by
  have hlo : 0 ≤ portraitNumerator k n := Int.emod_nonneg _ (by norm_num)
  have hhi : portraitNumerator k n < 1023 := Int.emod_lt_of_pos _ (by norm_num)
  constructor
  · exact div_nonneg (by exact_mod_cast hlo) (by norm_num)
  · rw [div_lt_one (by norm_num : (0 : ℝ) < 1023)]
    exact_mod_cast hhi

/-- The finite characteristic-angle calculation applies to a cycle of
common-landing arcs once all their forward images avoid the critical cut. -/
theorem characteristic_landing_paths_parameter_angle {c : ℂ} (hc : c ∉ Mandelbar)
    {u φ T : ℝ} (hu : green c 0 < u) (hφ : ppar c = rpt (2 * green c 0) φ)
    (hT : 2 * u < T) (hφrange : φ ∈ Icc (0 : ℝ) 1)
    (hn : ∀ n : ℕ, (∀ m : ℤ, -2 * ((portraitNumerator 371 n : ℝ) / 1023) - φ ≠ m) ∧
      ∀ m : ℤ, -2 * ((portraitNumerator 404 n : ℝ) / 1023) - φ ≠ m)
    (hpaths : ∀ n : ℕ, ∃ γ₁ γ₂ : C(unitInterval, ℂ), γ₁ 0 = γ₂ 0 ∧
      γ₁ 1 = bpt c u ((portraitNumerator 371 n : ℝ) / 1023) ∧
      γ₂ 1 = bpt c u ((portraitNumerator 404 n : ℝ) / 1023) ∧
      (∀ t, Tantibar c (γ₁ t) ∈ criticalSlitDomain c T) ∧
      ∀ t, Tantibar c (γ₂ t) ∈ criticalSlitDomain c T) :
    (371 : ℝ) / 1023 < φ ∧ φ < 404 / 1023 := by
  apply critical_interval_of_same_itinerary hφrange
  intro n
  obtain ⟨γ₁, γ₂, hstart, h₁, h₂, hγ₁, hγ₂⟩ := hpaths n
  exact same_landing_paths_same_side hc hu hφ hT hφrange
    (portrait_angle_mem_Ico _ _) (portrait_angle_mem_Ico _ _)
    (hn n).1 (hn n).2 γ₁ γ₂ hstart h₁ h₂ hγ₁ hγ₂

end Submission.Obl.attachment_periodic_access_height
