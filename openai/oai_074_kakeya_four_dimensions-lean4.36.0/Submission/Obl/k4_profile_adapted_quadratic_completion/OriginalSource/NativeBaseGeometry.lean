/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/NativeBaseGeometry.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/NativeBaseGeometry.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NormalizedPacketVolume
import Submission.Lib.K4PolynomialGeometry.Frame
import Submission.Lib.K4ChartLifting.Bounds
import Submission.Lib.K4XInterface.Charts

/-! Literal bounded support in the original native base coordinates. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Obl.k4_clean_cover_graph_atlas

noncomputable section

/-- The inverse moving frame reads the actual original normalized time
and the actual projected displacement, with no incidence selection. -/
theorem originalBaseEncoding_apply {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (z : Incidence) :
    originalBaseEncoding p b hQ (basePoint z) = WithLp.toLp 2
      ![((2 : ℝ) ^ p.T (p.lev b)) * z.2 - (p.bin b : ℝ),
        (Matrix.toEuclideanLin (p.frame b)⁻¹
          (planarPoint z.1 z.2 - p.center b - z.2 • p.velocity b)) 0,
        (Matrix.toEuclideanLin (p.frame b)⁻¹
          (planarPoint z.1 z.2 - p.center b - z.2 • p.velocity b)) 1] := by
  let e := Submission.Obl.k4_dyadic_crop_affine_laws.Framework.chartBaseEquiv
    ((p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b))
    (((2 : ℝ) ^ p.T (p.lev b))⁻¹) (p.center b) (p.velocity b) (p.frame b)
    (by positivity) hQ
  change e.symm (basePoint z) = _
  apply e.injective
  rw [e.apply_symm_apply]
  change basePoint z =
    Submission.Obl.k4_dyadic_crop_affine_laws.Framework.chartBaseEquiv _ _ _ _ _ _ _ _
  rw [Submission.Obl.k4_dyadic_crop_affine_laws.Framework.chartBaseEquiv_apply]
  have ht : (p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b) +
      ((2 : ℝ) ^ p.T (p.lev b))⁻¹ *
        (((2 : ℝ) ^ p.T (p.lev b)) * z.2 - (p.bin b : ℝ)) = z.2 := by
    field_simp
    <;> ring
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at ht ⊢
  rw [ht]
  have hcancel := Submission.Lib.K4XInterface.toEuclideanLin_inv_cancel (p.frame b) hQ
    (planarPoint z.1 z.2 - p.center b - z.2 • p.velocity b)
  have hcancel₀ := congrArg (fun v : Plane => v 0) hcancel
  have hcancel₁ := congrArg (fun v : Plane => v 1) hcancel
  simp only [Submission.Lib.K4XInterface.toEuclideanLin_apply_fin2,
    PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at hcancel₀ hcancel₁
  ext j
  fin_cases j
  · rfl
  · change (planarPoint z.1 z.2) 0 = (p.center b) 0 + z.2 * (p.velocity b) 0 +
      (p.frame b) 0 0 * (Matrix.toEuclideanLin (p.frame b)⁻¹
        (planarPoint z.1 z.2 - p.center b - z.2 • p.velocity b)) 0 +
      (p.frame b) 0 1 * (Matrix.toEuclideanLin (p.frame b)⁻¹
        (planarPoint z.1 z.2 - p.center b - z.2 • p.velocity b)) 1
    simp only [Submission.Lib.K4XInterface.toEuclideanLin_apply_fin2,
      PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    linarith only [hcancel₀]
  · change (planarPoint z.1 z.2) 1 = (p.center b) 1 + z.2 * (p.velocity b) 1 +
      (p.frame b) 1 0 * (Matrix.toEuclideanLin (p.frame b)⁻¹
        (planarPoint z.1 z.2 - p.center b - z.2 • p.velocity b)) 0 +
      (p.frame b) 1 1 * (Matrix.toEuclideanLin (p.frame b)⁻¹
        (planarPoint z.1 z.2 - p.center b - z.2 • p.velocity b)) 1
    simp only [Submission.Lib.K4XInterface.toEuclideanLin_apply_fin2,
      PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    linarith only [hcancel₁]

section Original

variable {d : ProblemData} {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)}
    {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)

include hp in
/-- Every counted native base point lies in the original normalized cube;
the cube's size is only the ORIGINAL path slack. -/
theorem original_counted_normalized_base_mem (b : Fin p.C) (z : Incidence)
    (hz : z ∈ p.counted b) :
    originalBaseEncoding p b (hp.chart b).1 (basePoint z) ∈
      Submission.Lib.K4PolynomialGeometry.coordinateCube p.κ := by
  have hs := hp.counted_support b z hz
  have hwhole := ((hp.chart b).2.2.2.2.2.2.2.2.2.1 z.1 hs.2.1).2.2 z.2 hs.2.2.1
  have hpow : 0 < (2 : ℝ) ^ p.T (p.lev b) := by positivity
  have htime₀ : 0 ≤ (2 : ℝ) ^ p.T (p.lev b) * z.2 - (p.bin b : ℝ) := by
    have hh := (div_le_iff₀ hpow).mp hs.2.2.1.1
    linarith only [hh]
  have htime₁ : (2 : ℝ) ^ p.T (p.lev b) * z.2 - (p.bin b : ℝ) ≤ 1 := by
    have hh := (le_div_iff₀ hpow).mp hs.2.2.1.2
    linarith only [hh]
  rw [originalBaseEncoding_apply]
  apply Set.mem_univ_pi.mpr
  intro i
  have hκ : 0 ≤ p.κ := le_trans (by norm_num) hp.one_le_slack
  fin_cases i
  · change -p.κ ≤ (2 : ℝ) ^ p.T (p.lev b) * z.2 - (p.bin b : ℝ) ∧
      (2 : ℝ) ^ p.T (p.lev b) * z.2 - (p.bin b : ℝ) ≤ p.κ
    exact ⟨(neg_nonpos.mpr hκ).trans htime₀,htime₁.trans hp.one_le_slack⟩
  · exact abs_le.mp ((Submission.Lib.K4ChartLifting.plane_abs_le_norm _ 0).trans hwhole.1)
  · exact abs_le.mp ((Submission.Lib.K4ChartLifting.plane_abs_le_norm _ 1).trans hwhole.1)

end Original

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
