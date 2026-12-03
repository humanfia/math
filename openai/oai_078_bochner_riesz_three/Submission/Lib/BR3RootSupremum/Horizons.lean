/-
Adapted from: here:o063
Finite root suprema, conditional compositions, and limiting saturation.
Written in this workspace. No saturated predecessor or coherent path is asserted.
-/

import Submission.Lib.BR3CapRoot

namespace Submission.Lib.BR3RootSupremum

open Finset
open Submission.Lib.BR3Transport

/-- Enlarging the permitted root horizon increases the family of tests. -/
theorem rootBound_mono_horizon {n : ℕ} {ρ γ L₁ L₂ h : ℝ}
    {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (hL : L₁ ≤ L₂) (Hroot : RootBound ρ γ L₂ μ V A₀ h) :
    RootBound ρ γ L₁ μ V A₀ h := by
  intro k q b a r z w hq hrow hshape hcompat
  exact Hroot k q b a r z w hq hrow
    (fun j => ⟨(hshape j).1, (hshape j).2.1, (hshape j).2.2.1.trans hL,
      (hshape j).2.2.2⟩) hcompat

/-- Clipping both depths to a shorter horizon loses at most twice the
change of horizon in the cap weight. -/
theorem apertureWeight_truncate_loss {γ L₁ L₂ b a : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hL : L₁ ≤ L₂) (hb : b ≤ a) (ha : a ≤ L₂) :
    apertureWeight γ b a ≤ apertureWeight γ (min b L₁) (min a L₁) + 2 * (L₂ - L₁) := by
  have hbclip : b - min b L₁ ≤ L₂ - L₁ := by
    rcases le_total b L₁ with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have haclip : a - min a L₁ ≤ L₂ - L₁ := by
    rcases le_total a L₁ with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have h₁ := mul_le_mul_of_nonneg_left hbclip (show 0 ≤ 1 + γ by linarith)
  have h₂ := mul_le_mul_of_nonneg_left haclip (show 0 ≤ 1 - γ by linarith)
  unfold apertureWeight
  nlinarith only [h₁, h₂]

/-- A stochastic root bound extends to a longer horizon with the explicit
loss `2 * (L₂-L₁)`, uniformly in the finite alphabets. -/
theorem rootBound_extend_horizon {n : ℕ} {ρ γ L₁ L₂ h : ℝ}
    {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hL₁ : 0 ≤ L₁) (hL : L₁ ≤ L₂) (hμsum : ∑ i, μ i = 1)
    (Hroot : RootBound ρ γ L₁ μ V A₀ h) :
    RootBound ρ γ L₂ μ V A₀ (h + 2 * (L₂ - L₁)) := by
  intro k q b a r z w hq hrow hshape hcompat
  have hclipshape (j : Fin k) :
      0 ≤ min (b j) L₁ ∧ min (b j) L₁ ≤ min (a j) L₁ ∧
      min (a j) L₁ ≤ L₁ ∧ ‖r j‖ = 1 :=
    ⟨le_min (hshape j).1 hL₁, min_le_min_right L₁ (hshape j).2.1,
      min_le_right _ _, (hshape j).2.2.2⟩
  have hclipcompat (i : Fin n) (j : Fin k) (hij : 0 < q i j) :
      InRectangle (V i) (z j) (r j) (ρ ^ min (b j) L₁) (ρ ^ min (a j) L₁) ∧
      InRectangle (A₀ i) (w j) (r j) (ρ ^ min (b j) L₁) (ρ ^ min (a j) L₁) := by
    obtain ⟨hV, hA⟩ := hcompat i j hij
    have hbwidth := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (min_le_left (b j) L₁)
    have hawidth := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (min_le_left (a j) L₁)
    exact ⟨⟨hV.1.trans hbwidth, hV.2.trans hawidth⟩,
      ⟨hA.1.trans hbwidth, hA.2.trans hawidth⟩⟩
  have hh := Hroot k q (fun j => min (b j) L₁) (fun j => min (a j) L₁)
    r z w hq hrow hclipshape hclipcompat
  have hpoint (i : Fin n) (j : Fin k) :
      q i j * (apertureWeight γ (b j) (a j) -
        Real.log (q i j / (μ i * ∑ l, q l j)) / Real.log (1 / ρ)) ≤
      q i j * (apertureWeight γ (min (b j) L₁) (min (a j) L₁) -
        Real.log (q i j / (μ i * ∑ l, q l j)) / Real.log (1 / ρ)) +
      q i j * (2 * (L₂ - L₁)) := by
    have hw := apertureWeight_truncate_loss hγ hγ1 hL (hshape j).2.1 (hshape j).2.2.1
    have hm := mul_le_mul_of_nonneg_left hw (hq i j)
    nlinarith only [hm]
  have hsum := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => hpoint i j))
  simp_rw [sum_add_distrib, ← sum_mul] at hsum
  rw [show (∑ i, ∑ j, q i j) = 1 by simp_rw [hrow]; exact hμsum, one_mul] at hsum
  exact hsum.trans (add_le_add hh le_rfl)

end Submission.Lib.BR3RootSupremum
