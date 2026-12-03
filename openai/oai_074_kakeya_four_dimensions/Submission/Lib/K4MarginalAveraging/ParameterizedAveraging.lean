/- Adapted from: here:o009
Original hidden-marginal averaging proofs developed in this workspace. -/

import Submission.Lib.K4ModelReduction.SupportedAveraging

/-! Coordinate averaging with arbitrary additional measurable parameters. -/

namespace Submission.Lib.K4MarginalAveraging

open MeasureTheory
open scoped ENNReal
open Submission.Lib.K4ModelReduction

def parameterCoordinateSplit {Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (i : Fin (n + 1)) :
    (Y × (Fin (n + 1) → ℝ)) ≃ᵐ (Y × (Fin n → ℝ)) × ℝ :=
  ((MeasurableEquiv.refl Y).prodCongr (coordinateSplit i)).trans
    MeasurableEquiv.prodAssoc.symm

theorem parameterCoordinateSplit_measurePreserving {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ] {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (parameterCoordinateSplit (Y := Y) i) (μ.prod volume)
      ((μ.prod (volume : Measure (Fin n → ℝ))).prod volume) := by
  exact (MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc μ volume volume)).comp
      ((MeasurePreserving.id μ).prod (coordinateSplit_measurePreserving i))

theorem parameter_coordinate_error_eq {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ] {n : ℕ}
    (f : Y → (Fin (n + 1) → ℝ) → ℝ)
    (i : Fin (n + 1)) (ρ : ℝ) :
    (∫⁻ z : Y × (Fin (n + 1) → ℝ), ENNReal.ofReal
      |meshAverage (fun t => f z.1 (Function.update z.2 i t)) ρ (z.2 i) - f z.1 z.2|
      ∂μ.prod volume) =
    ∫⁻ z : (Y × (Fin n → ℝ)) × ℝ, ENNReal.ofReal
      |meshAverage (fun t => f z.1.1 (i.insertNth t z.1.2)) ρ z.2 -
        f z.1.1 (i.insertNth z.2 z.1.2)| ∂(μ.prod volume).prod volume := by
  let e := parameterCoordinateSplit (Y := Y) i
  have he := parameterCoordinateSplit_measurePreserving μ i
  have hh := (MeasurePreserving.symm e he).lintegral_comp_emb e.symm.measurableEmbedding
    (fun z : Y × (Fin (n + 1) → ℝ) => ENNReal.ofReal
      |meshAverage (fun t => f z.1 (Function.update z.2 i t)) ρ (z.2 i) - f z.1 z.2|)
  have heval (z : (Y × (Fin n → ℝ)) × ℝ) :
      e.symm z = (z.1.1, i.insertNth z.2 z.1.2) := rfl
  simpa only [heval, Fin.insertNth_apply_same, Fin.update_insertNth] using hh.symm

theorem parameter_coordinate_polynomial_error_le {Y ι : Type*}
    [MeasurableSpace Y] [Fintype ι]
    (μ : Measure Y) [SFinite μ] {n : ℕ}
    (f : Y → (Fin (n + 1) → ℝ) → ℝ)
    (hf : Measurable (Function.uncurry f))
    (M : ℝ) (D : ℕ) (hM : 0 ≤ M) (hbound : ∀ y x, |f y x| ≤ M)
    (i : Fin (n + 1))
    (S : Set (Y × (Fin n → ℝ))) (hS : MeasurableSet S)
    (p : (Y × (Fin n → ℝ)) → ι → Polynomial ℝ)
    (hsupport : ∀ z ∉ S, ∀ t, f z.1 (i.insertNth t z.2) = 0)
    (hdepend : ∀ z ∈ S, ∀ t t',
      (∀ j, (p z j).eval t ≤ 0 ↔ (p z j).eval t' ≤ 0) →
        f z.1 (i.insertNth t z.2) = f z.1 (i.insertNth t' z.2))
    (hdegree : ∀ z ∈ S, ∑ j, (p z j).natDegree ≤ D)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (∫⁻ z : Y × (Fin (n + 1) → ℝ), ENNReal.ofReal
      |meshAverage (fun t => f z.1 (Function.update z.2 i t)) ρ (z.2 i) - f z.1 z.2|
      ∂μ.prod volume) ≤
      ENNReal.ofReal (4 * M * (D : ℝ) * ρ) * (μ.prod volume) S := by
  rw [parameter_coordinate_error_eq]
  apply polynomial_cell_averaging_supported_product (μ.prod volume) S hS p
    (fun z t => f z.1 (i.insertNth t z.2)) M D _ hM
    (fun z t => hbound z.1 _) hsupport hdepend hdegree hρ
  exact hf.comp (parameterCoordinateSplit (Y := Y) i).symm.measurable

end Submission.Lib.K4MarginalAveraging
