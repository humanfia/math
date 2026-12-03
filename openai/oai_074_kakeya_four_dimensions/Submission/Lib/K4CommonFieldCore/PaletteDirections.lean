/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/PaletteDirections.lean. -/
import Submission.Lib.K4CommonFieldCore.SubprobDirections

namespace Submission.Lib.K4CommonFieldCore

open Finset
open Submission.Lib.K4ScalarActualSwitching
open scoped Classical

/-- Original joint palette ceilings force enough compatible palette mass
at the global state law. No statewise renormalization is introduced. -/
theorem compatibility_density_of_palette_caps {Q V : Type*}
    [Fintype Q] [Fintype V]
    (p : Q → ℝ) (π : V → ℝ) (w : Q → V → ℝ) (R : Q → V → Prop)
    {K : ℝ} (hK : 0 < K) (_hp : ∀ q, 0 ≤ p q) (hp1 : ∑ q, p q = 1)
    (hw : ∀ q v, 0 ≤ w q v) (hmarginal : ∀ q, ∑ v, w q v = p q)
    (hcap : ∀ q v, w q v ≤ K*p q*π v)
    (hcompatible : ∀ q v, 0 < w q v → R q v) :
    K⁻¹ ≤ gridMean p (fun q => gridMean π (fun v => if R q v then 1 else 0)) := by
  have hpoint (q : Q) (v : V) :
      w q v ≤ K*p q*(π v*(if R q v then 1 else 0)) := by
    by_cases h : R q v
    · simpa only [ite_eq_left h, mul_one] using hcap q v
    · have hz : w q v = 0 := le_antisymm
        (le_of_not_gt (fun hw' => h (hcompatible q v hw'))) (hw q v)
      simp only [ite_eq_right h, mul_zero, hz, le_refl]
  have hsum : 1 ≤ K*gridMean p
      (fun q => gridMean π (fun v => if R q v then 1 else 0)) := by
    calc 1 = ∑ q, ∑ v, w q v := by simp only [hmarginal, hp1]
      _ ≤ ∑ q, ∑ v, K*p q*(π v*(if R q v then 1 else 0)) :=
          Finset.sum_le_sum (fun q _ => Finset.sum_le_sum (fun v _ => hpoint q v))
      _ = _ := by
        simp only [gridMean, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        apply Finset.sum_congr rfl
        intro v _
        ring
  rw [inv_eq_one_div, div_le_iff₀ hK]
  simpa only [mul_comm] using hsum

/-- Two separated compatible directions follow directly from original
joint palette ceilings and a small near-direction probability. -/
theorem two_direction_witnesses_of_palette_caps {Q V : Type*}
    [Fintype Q] [Fintype V]
    (p : Q → ℝ) (π : V → ℝ) (w : Q → V → ℝ)
    (R : Q → V → Prop) (sep : V → V → Prop) {K B : ℝ}
    (hK : 0 < K) (hp : ∀ q, 0 ≤ p q) (hp1 : ∑ q, p q = 1)
    (hπ : ∀ v, 0 ≤ π v) (hπ1 : ∑ v, π v ≤ 1)
    (hw : ∀ q v, 0 ≤ w q v) (hmarginal : ∀ q, ∑ v, w q v = p q)
    (hcap : ∀ q v, w q v ≤ K*p q*π v)
    (hcompatible : ∀ q v, 0 < w q v → R q v)
    (hB0 : 0 ≤ B) (hB : B < K⁻¹ ^ 2)
    (hnear : ∀ v, gridMean π (fun u => if sep v u then 0 else 1) ≤ B) :
    ∃ v₁ v₂, sep v₁ v₂ ∧ K⁻¹ ^ 2-B ≤
      gridMean p (fun q => if R q v₁ ∧ R q v₂ then 1 else 0) :=
  two_direction_witnesses_subprob p π R sep hp hp1 hπ hπ1 (inv_pos.mpr hK).le
    hB0 hB (compatibility_density_of_palette_caps p π w R hK hp hp1 hw hmarginal hcap hcompatible)
    hnear

end Submission.Lib.K4CommonFieldCore
