/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/RealClockMenus.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/RealClockMenus.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshMenus

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset

noncomputable def roundedClockStages {k : ℕ} (ρ : ℝ) (u : Fin (k + 1) → ℝ) :
    Fin (k + 1) → Option ℕ := fun i =>
  if i = Fin.last k then none else some (dyadicTimeLevel ρ (u i))

theorem roundedClockStages_bounds {k : ℕ} {ρ : ℝ} {u : Fin (k + 1) → ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hu : ∀ i, 0 ≤ u i) (hu1 : u (Fin.last k) = 1)
    (i : Fin (k + 1)) :
    u i - Real.log 2 / Real.log (1 / ρ) ≤ stageDuration ρ (roundedClockStages ρ u i) ∧
      stageDuration ρ (roundedClockStages ρ u i) ≤ u i := by
  classical
  by_cases hi : i = Fin.last k
  · subst i
    simp only [roundedClockStages, ite_true, stageDuration, hu1]
    have hh : 0 ≤ Real.log 2 / Real.log (1 / ρ) := div_nonneg
      (Real.log_nonneg (by norm_num)) (Real.log_pos ((one_lt_div hρ).mpr hρ1)).le
    constructor <;> linarith only [hh]
  · simp only [roundedClockStages, hi, ite_false, stageDuration]
    have hh := dyadicTimeDepth_level_bounds hρ hρ1 (hu i)
    exact ⟨by linarith only [hh.2.2], hh.2.1⟩

/-- Rounding a fixed real time menu once into the original binary
filtration retains uniform positive durations and all its positive gaps. -/
noncomputable def realClockMenu {k : ℕ} {ρ τ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hτ : 0 < τ) (u : Fin (k + 1) → ℝ) (hu : StrictMono u)
    (hu1 : u (Fin.last k) = 1) (hlower : ∀ i, 4 * τ ≤ u i)
    (hgap : ∀ i j, i < j → 4 * τ ≤ u j - u i)
    (herr : Real.log 2 / Real.log (1 / ρ) ≤ τ) : ClockMenu ρ τ k := by
  classical
  have hupos (i : Fin (k + 1)) : 0 ≤ u i := (by positivity : (0 : ℝ) ≤ 4 * τ).trans (hlower i)
  have hubound (i : Fin (k + 1)) : u i ≤ 1 := by
    simpa only [hu1] using hu.monotone (Fin.le_last i)
  have hd := roundedClockStages_bounds hρ hρ1 hupos hu1
  have hactualgap (i j : Fin (k + 1)) (hij : i < j) :
      τ ≤ stageDuration ρ (roundedClockStages ρ u j) -
        stageDuration ρ (roundedClockStages ρ u i) := by
    linarith only [(hd j).1, (hd i).2, hgap i j hij, herr, hτ]
  refine {
    stage := roundedClockStages ρ u
    terminal := by simp only [roundedClockStages, ite_true]
    sorted := ?_
    duration := fun i => ⟨by linarith only [(hd i).1, hlower i, herr, hτ],
      (hd i).2.trans (hubound i)⟩
    gap := hactualgap }
  intro i j hij
  have hi : i ≠ Fin.last k := by
    intro heq
    exact not_lt_of_ge (Fin.le_last j) (heq ▸ hij)
  by_cases hj : j = Fin.last k
  · simp only [roundedClockStages, hi, hj, ite_false, ite_true, StageLT]
  · simp only [roundedClockStages, hi, hj, ite_false, StageLT]
    by_contra! hle
    have hdepth : dyadicTimeDepth ρ (dyadicTimeLevel ρ (u j)) ≤
        dyadicTimeDepth ρ (dyadicTimeLevel ρ (u i)) := by
      unfold dyadicTimeDepth
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (Real.log_nonneg (by norm_num)))
        (Real.log_pos ((one_lt_div hρ).mpr hρ1)).le
    have hg := hactualgap i j hij
    simp only [roundedClockStages, hi, hj, ite_false, stageDuration] at hg
    linarith only [hg, hdepth, hτ]

end Submission.Obl.br3_selected_profile_affine_block_laws
