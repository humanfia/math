/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/ReferenceGeometry.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/ReferenceGeometry.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.OriginalFloors

/-! Saturation compares actual base volumes to the unchanged full original prior. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

section Original

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp in
/-- The original saturation supplies the geometric budget needed to
cancel the native normalization Jacobian, against the FULL original prior. -/
theorem original_reference_geometric_budget (hNk : 0 < Nk) (b : Fin p.C) :
    ENNReal.ofReal (ω (p.world b)) * ENNReal.ofReal (Nk ^ (-f (p.r (p.lev b)))) *
      ENNReal.ofReal (((2 : ℝ) ^ p.T (p.lev b))⁻¹ * |(p.frame b).det|) ≤
        ENNReal.ofReal p.κ * originalReference p ω ν b := by
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hsat : ENNReal.ofReal (ω (p.world b)) * ENNReal.ofReal
      (Nk ^ (-f (p.r (p.lev b))) * |(p.frame b).det| /
        ((2 : ℝ) ^ p.T (p.lev b) * p.κ)) ≤ originalReference p ω ν b := by
    apply mul_le_mul' le_rfl
    apply (hp.saturation b).1.trans
    apply measure_mono
    intro z hz
    exact ⟨(hp.counted_support b z hz).2.1,(hp.counted_support b z hz).2.2.1⟩
  have heq : p.κ * (Nk ^ (-f (p.r (p.lev b))) * |(p.frame b).det| /
        ((2 : ℝ) ^ p.T (p.lev b) * p.κ)) =
      Nk ^ (-f (p.r (p.lev b))) *
        (((2 : ℝ) ^ p.T (p.lev b))⁻¹ * |(p.frame b).det|) := by
    field_simp [hκ.ne']
  calc
    _ = ENNReal.ofReal (ω (p.world b)) * ENNReal.ofReal
        (Nk ^ (-f (p.r (p.lev b))) * (((2 : ℝ) ^ p.T (p.lev b))⁻¹ * |(p.frame b).det|)) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hNk.le _)]
      ac_rfl
    _ = ENNReal.ofReal p.κ * (ENNReal.ofReal (ω (p.world b)) * ENNReal.ofReal
        (Nk ^ (-f (p.r (p.lev b))) * |(p.frame b).det| /
          ((2 : ℝ) ^ p.T (p.lev b) * p.κ))) := by
      rw [← heq,ENNReal.ofReal_mul hκ.le]
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl hsat

theorem originalReference_ne_top (hν : ∀ w,IsProbabilityMeasure (ν w)) (b : Fin p.C) :
    originalReference p ω ν b ≠ ⊤ := by
  have : ∀ w,IsProbabilityMeasure (ν w) := hν
  rw [originalReference_eq]
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (measure_ne_top _ _)

end Original

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
