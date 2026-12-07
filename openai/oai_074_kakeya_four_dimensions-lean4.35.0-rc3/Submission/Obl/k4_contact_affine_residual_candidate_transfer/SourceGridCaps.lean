import Submission.Obl.k4_contact_affine_residual_candidate_transfer.SourceBounds
import Submission.Obl.k4_contact_affine_residual_candidate_transfer.NativeMeshCaps

namespace Submission.Obl.k4_contact_affine_residual_candidate_transfer

open MeasureTheory Set Filter MvPolynomial
open Submission.Lib.K4CommonLocalChoice (cell)
open Submission.Obl.k4_critical_switching_state_preparation

/-- Bounded original native values turn unit scalar-bin caps into original
base-cell caps on any one prescribed positive power mesh. -/
theorem original_base_grid_caps {α : Type} [MeasurableSpace α]
    (D : Data α) (p : Parameters D) (h1 : D.Basic) (h2 : D.Caps)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in atTop, ∀ q : Fin 3 → ℤ,
      D.μ k {x | cell (D.N k ^ (-r)) (D.x k x.1 x.2 ∘ Fin.castSucc) = q} ≤
        ENNReal.ofReal (((2 * D.K k + 5) * D.K k) * (D.N k ^ (-r)) ^ (3 : ℕ)) := by
  let R : ℝ := 2 + r + r⁻¹
  have hR : 1 < R := by dsimp [R]; linarith [inv_pos.mpr hr]
  have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR.le
  have hrR : r ≤ R := by dsimp [R]; linarith [inv_pos.mpr hr]
  have hrr : R⁻¹ ≤ r := by
    have hh : r⁻¹ ≤ R := by dsimp [R]; linarith
    simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hr) hh
  filter_upwards [h2 R hR] with k hk q
  have hN : 0 < D.N k := by linarith [p.scale k]
  have hK : 1 ≤ D.K k := p.subpower.1 k
  have hδ : 0 < D.N k ^ (-r) := Real.rpow_pos_of_pos hN _
  have he : (D.N k ^ (-r)) ^ (3 : ℕ) = D.N k ^ (-3 * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    congr 1
    ring
  have hcell (q : Fin 3 → ℤ) (j : ℤ) :
      D.μ k {x | cell (D.N k ^ (-r)) (D.x k x.1 x.2 ∘ Fin.castSucc) = q ∧
        ⌊eval (D.x k x.1 x.2) (D.P k)⌋ = j} ≤
        ENNReal.ofReal (D.K k * (D.N k ^ (-r)) ^ (3 : ℕ)) := by
    have hh := (hk r 0 1 hrr hrR (by norm_num) (by linarith) hRinv hR.le).2.1 true q j
    simpa [data_z_eq_cell, he] using hh
  have hh := original_base_cap_from_native_unit_bins (D.μ k)
    (fun x => cell (D.N k ^ (-r)) (D.x k x.1 x.2 ∘ Fin.castSucc))
    (fun x => eval (D.x k x.1 x.2) (D.P k)) (show 0 ≤ D.K k by linarith)
    (ENNReal.ofReal (D.K k * (D.N k ^ (-r)) ^ (3 : ℕ))) hcell
    ((basic_native_value_bounds D h1 k).mono fun _ hx => hx.1) q
  apply hh.trans_eq
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * D.K k + 5)]
  congr 1
  ring

end Submission.Obl.k4_contact_affine_residual_candidate_transfer
