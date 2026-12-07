-- Packaged from this workspace: origin/x0093-affine_lib, commit 24b3c6c64b85, Submission/Lib/BR3AffineFurstenberg/Epsilon.lean.
-- Adapted from this tree, o005 branches x0093/x0114.
import Submission.Lib.BR3AffineGain.Affine.BushInput

attribute [local simp]
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_one
  Submission.Lib.BR3AffineGain.Affine.NormalChart.norm_normal
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_one

namespace Submission.Lib.BR3AffineGain.Affine.NormalChart

open Submission.Lib.BR3Incidence

/-- A gain over the classical incidence exponent at point dimension one,
with the original arbitrary fiber mass retained in the conclusion. -/
def AffineGain (s e : ℝ) : Prop := by
  classical
  exact ∃ η ρ₀ c : ℝ, 0 < η ∧ 0 < ρ₀ ∧ 0 < c ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ (M : ℝ) (P : Finset Plane)
      (T : Plane → Finset Plane), Configuration ρ η s 1 M P T →
        c * ρ ^ (-s - e) * M ≤ ((P.biUnion T).card : ℝ)

/-- A unit-normal epsilon estimate implies an affine gain with arbitrary
normalized fiber mass. Global sampling is essential in this conversion. -/
theorem affine_gain_of_set_bush {s κ e R₀ : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hκ : 0 < κ) (hR₀ : 0 < R₀)
    (hinput : ∀ R : ℝ, 0 < R → R ≤ R₀ → SetBushAt R s κ e) : AffineGain s e := by
  classical
  obtain ⟨D, hD, hprep⟩ := prepare_normal_bush hs hs1 hκ
  let c := (4 : ℝ) ^ (-(2 * s) - e) / 4
  refine ⟨κ / 16, min D (R₀ / 4), c, by positivity,
    lt_min hD (by positivity), by dsimp [c]; positivity, ?_⟩
  intro ρ hρ hρ₀ M P T hc
  by_cases hM : M ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by dsimp [c]; positivity) hM).trans
      (Nat.cast_nonneg _)
  have hMpos : 0 < M := lt_of_not_ge hM
  obtain ⟨b⟩ := hprep ρ (κ / 16) M hρ (hρ₀.trans_le (min_le_left _ _))
    (by positivity) le_rfl hMpos P T hc
  have hR : 4 * ρ ≤ R₀ := by
    have h := hρ₀.trans_le (min_le_right _ _)
    linarith
  have hlow := b.sample_lower hρ hc.nonempty hc.point_bound hc.incident
    (finiteBushAt_of_set (hinput (4 * ρ) (by positivity) hR))
  let A := M * ρ ^ s / 4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hinv : A * (4 * ρ ^ (-s) / M) = 1 := by
    have hid : ρ ^ s * ρ ^ (-s) = 1 := by
      rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
    calc
      _ = ρ ^ s * ρ ^ (-s) := by dsimp [A]; field_simp
      _ = 1 := hid
  have hid : ρ ^ s * ρ ^ (-(2 * s) - e) = ρ ^ (-s - e) := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  calc
    c * ρ ^ (-s - e) * M = A * (4 * ρ) ^ (-(2 * s) - e) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hρ.le, ← hid]
      dsimp [c, A]
      ring
    _ ≤ A * (b.sample.card : ℝ) := mul_le_mul_of_nonneg_left hlow hA
    _ ≤ A * ((4 * ρ ^ (-s) / M) * (P.biUnion T).card) :=
      mul_le_mul_of_nonneg_left b.sample_card hA
    _ = ((P.biUnion T).card : ℝ) := by rw [← mul_assoc, hinv, one_mul]

/-- The uniform set-form bush input, matching the WZ frozen theorem. -/
def SetBushInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ e κ R₀ : ℝ, 0 < e ∧ 0 < κ ∧ 0 < R₀ ∧
    ∀ R s : ℝ, 0 < R → R ≤ R₀ → 1 / 4 ≤ s → s ≤ 1 - ε → SetBushAt R s κ e

/-- The imported unit-normal bush improvement gives a proportional-mass
affine epsilon improvement throughout its slope-dimension range. -/
theorem affine_epsilon_improvement_of_bush (h : SetBushInput)
    {s : ℝ} (hs : 0 < s) (hslo : 1 / 4 ≤ s) (hs1 : s < 1) :
    ∃ e : ℝ, 0 < e ∧ AffineGain s e := by
  obtain ⟨e, κ, R₀, he, hκ, hR₀, hest⟩ := h ((1 - s) / 2) (by positivity)
  exact ⟨e, he, affine_gain_of_set_bush hs hs1.le hκ hR₀
    (fun R hR hRR₀ => hest R s hR hRR₀ hslo (by linarith))⟩

end Submission.Lib.BR3AffineGain.Affine.NormalChart
