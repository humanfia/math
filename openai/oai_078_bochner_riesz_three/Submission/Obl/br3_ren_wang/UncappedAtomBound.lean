import Submission.Lib.BR3AffineGain.SamplingCore.Packing
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Incidence

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.DominatedWindow

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

/-- Mere boundedness and separation give a fixed polynomial lower
bound for every original incidence atom. No sparse cardinality caps,
point lower laws or pencil lower laws are required. -/
theorem unif_ge_sixth_power {ρ : ℝ} (hρ : 0 < ρ) (hρ64 : ρ ≤ 1 / 64)
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane)
    (hP : P.Nonempty) (hm : 0 < m)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hT : ∀ x ∈ P, (T x).card = m ∧
      (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l')) :
    ρ ^ (6 : ℝ) ≤ unif P m := by
  have hρ1 : ρ ≤ 1 := by linarith only [hρ64]
  have hPcard := Submission.Lib.BR3AffineGain.SamplingCore.plane_card_le hρ hρ1 P hPbox hPsep
  obtain ⟨x, hx⟩ := hP
  have hTcard := Submission.Lib.BR3AffineGain.SamplingCore.plane_card_le hρ hρ1 (T x)
    (hT x hx).2.1 (hT x hx).2.2
  rw [(hT x hx).1] at hTcard
  have hproduct : (P.card : ℝ) * m ≤ 4096 / ρ ^ 4 := by
    have hh := mul_le_mul hPcard hTcard (Nat.cast_nonneg m) (by positivity : 0 ≤ 64 / ρ ^ 2)
    convert hh using 1 <;> ring
  have hden : (0 : ℝ) < P.card * m :=
    mul_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨x, hx⟩)) (Nat.cast_pos.mpr hm)
  unfold unif
  norm_num only [Real.rpow_ofNat]
  apply (le_div_iff₀ hden).mpr
  calc
    _ ≤ ρ ^ 6 * (4096 / ρ ^ 4) := mul_le_mul_of_nonneg_left hproduct (by positivity)
    _ = 4096 * ρ ^ 2 := by field_simp
    _ ≤ 1 := by nlinarith only [hρ64, hρ.le, sq_nonneg ρ]

end Submission.Obl.br3_ren_wang.DominatedWindow
