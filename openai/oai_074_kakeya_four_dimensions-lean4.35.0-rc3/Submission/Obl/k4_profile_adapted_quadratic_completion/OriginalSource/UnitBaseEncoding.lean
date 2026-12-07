/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/UnitBaseEncoding.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/UnitBaseEncoding.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeBaseGeometry

/-! Exact volume and support for the original normalized cube sent to the unit box. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Obl.k4_dyadic_crop_affine_laws.Framework

noncomputable section

def cubeBaseEquiv (κ : ℝ) (hκ : 0 < κ) : Base ≃ᵐ Base :=
  chartBaseEquiv (-κ) (2 * κ) (WithLp.toLp 2 ![-κ,-κ]) 0
    ((2 * κ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (by positivity) (by simp [Matrix.det_smul]; positivity)

theorem cubeBaseEquiv_apply (κ : ℝ) (hκ : 0 < κ) (x : Base) :
    cubeBaseEquiv κ hκ x = WithLp.toLp 2 (fun j => 2 * κ * x j - κ) := by
  rw [cubeBaseEquiv,chartBaseEquiv_apply]
  ext j
  fin_cases j <;> simp [Matrix.smul_apply,Matrix.one_apply] <;> ring

/-- Unit-box coordinates of a native cube of radius kappa. -/
def unitBaseEncoding (κ : ℝ) (hκ : 0 < κ) : Base ≃ᵐ (Fin 3 → ℝ) :=
  (cubeBaseEquiv κ hκ).symm.trans
    (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).toMeasurableEquiv

theorem unitBaseEncoding_apply (κ : ℝ) (hκ : 0 < κ) (x : Base) (j : Fin 3) :
    unitBaseEncoding κ hκ x j = (x j + κ) / (2 * κ) := by
  have heq : (cubeBaseEquiv κ hκ).symm x =
      WithLp.toLp 2 (fun j => (x j + κ) / (2 * κ)) := by
    apply (cubeBaseEquiv κ hκ).injective
    rw [MeasurableEquiv.apply_symm_apply,cubeBaseEquiv_apply]
    ext j
    change x j = 2 * κ * ((x j + κ) / (2 * κ)) - κ
    field_simp
    <;> ring
  change ((cubeBaseEquiv κ hκ).symm x) j = _
  rw [heq]

theorem unitBaseEncoding_symm_apply (κ : ℝ) (hκ : 0 < κ) (x : Fin 3 → ℝ) :
    (unitBaseEncoding κ hκ).symm x = WithLp.toLp 2 (fun j => 2 * κ * x j - κ) := by
  change cubeBaseEquiv κ hκ (WithLp.toLp 2 x) = _
  exact cubeBaseEquiv_apply κ hκ _

/-- The Jacobian is paid exactly, including the Euclidean/product-volume change. -/
theorem unitBaseEncoding_map_volume (κ : ℝ) (hκ : 0 < κ) :
    (volume : Measure Base).map (unitBaseEncoding κ hκ) =
      ENNReal.ofReal ((2 * κ) ^ 3) • (volume : Measure (Fin 3 → ℝ)) := by
  change (volume : Measure Base).map (WithLp.ofLp ∘ (cubeBaseEquiv κ hκ).symm) = _
  rw [← Measure.map_map (by fun_prop) (cubeBaseEquiv κ hκ).symm.measurable]
  have heq := map_chartBaseEquiv_symm (-κ) (2 * κ) (WithLp.toLp 2 ![-κ,-κ]) 0
    ((2 * κ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (by positivity)
    (by simp [Matrix.det_smul]; positivity)
  change (volume : Measure Base).map (cubeBaseEquiv κ hκ).symm = _ at heq
  rw [heq,Measure.map_smul _ (by fun_prop),(PiLp.volume_preserving_ofLp (Fin 3)).map_eq]
  congr 1
  congr 1
  rw [Matrix.det_smul]
  simp only [Fintype.card_fin,Matrix.det_one,mul_one,abs_pow,abs_of_pos (by positivity : 0 < 2 * κ)]
  ring

theorem unitBaseEncoding_mem_unit (κ : ℝ) (hκ : 0 < κ) {x : Base}
    (hx : x ∈ Submission.Lib.K4PolynomialGeometry.coordinateCube κ) :
    unitBaseEncoding κ hκ x ∈ Icc (0 : Fin 3 → ℝ) 1 := by
  constructor
  · intro j
    rw [unitBaseEncoding_apply]
    exact div_nonneg (by have hh := Set.mem_univ_pi.mp hx j; change -κ ≤ x j ∧ x j ≤ κ at hh; linarith) (by positivity)
  · intro j
    rw [unitBaseEncoding_apply]
    apply (div_le_one (by positivity : 0 < 2 * κ)).mpr
    have hh := Set.mem_univ_pi.mp hx j
    change -κ ≤ x j ∧ x j ≤ κ at hh
    linarith

/-- An original normalized base cap transports with its exact cube Jacobian. -/
theorem unit_base_cap (κ : ℝ) (hκ : 0 < κ) (μ : Measure Base) (C : ENNReal)
    (hcap : μ ≤ C • volume) :
    μ.map (unitBaseEncoding κ hκ) ≤
      (C * ENNReal.ofReal ((2 * κ) ^ 3)) • volume := by
  calc
    _ ≤ (C • (volume : Measure Base)).map (unitBaseEncoding κ hκ) :=
      Measure.map_mono hcap (unitBaseEncoding κ hκ).measurable
    _ = _ := by rw [Measure.map_smul _ (unitBaseEncoding κ hκ).measurable.aemeasurable,
      unitBaseEncoding_map_volume,smul_smul]

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
