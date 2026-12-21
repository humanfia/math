import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ForgetCellTags

/-!
Manufacture the finite catalog and old physical-cell witnesses directly from
bounded native incidences. Hidden labels are integrated out before the T1
table is counted. A later source cut only incurs the averaging L1 bill.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Obl.k4_horizon_light_cell_mass
open Submission.Obl.k4_native_base_flattening (baseCoordinates)
open Submission.Obl.k4_initial_horizon_bound (actualBaseCell)

noncomputable section

def unitCellCatalog (D : ℕ) : Finset CellCode :=
  (Finset.Icc (fun _ : Fin 3 => -(D : ℤ)) (fun _ : Fin 3 => (D : ℤ))).product {0}

theorem unitCellCatalog_mem (D : ℕ) (p : State)
    (hp : ∀ i : Fin 3, |(pureMap 0 1 p).1 i| ≤ 1) :
    meshCode ![(D : ℝ)⁻¹, (D : ℝ)⁻¹, (D : ℝ)⁻¹]
      (pureMap 0 1 p) ∈ unitCellCatalog D := by
  classical
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    have hsize : ![(D : ℝ)⁻¹, (D : ℝ)⁻¹, (D : ℝ)⁻¹] i = (D : ℝ)⁻¹ := by
      fin_cases i <;> rfl
    simp only [meshCode, hsize, div_inv_eq_mul]
    have hb := (abs_le.mp (hp i)).1
    have hm := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ D by positivity)
    have hf := Int.floor_mono hm
    simp only [mul_neg, mul_one] at hf
    simpa only [Int.floor_neg, Int.ceil_natCast, mul_comm] using hf
  · intro i
    have hsize : ![(D : ℝ)⁻¹, (D : ℝ)⁻¹, (D : ℝ)⁻¹] i = (D : ℝ)⁻¹ := by
      fin_cases i <;> rfl
    simp only [meshCode, hsize, div_inv_eq_mul]
    have hb := (abs_le.mp (hp i)).2
    have hm := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ D by positivity)
    have hf := Int.floor_mono hm
    simpa only [mul_one, Int.floor_natCast, mul_comm] using hf
  · simp [meshCode, pureMap]

/-- Quantitative averaging of the OLD native class supplies the exact
physical-cell table for any dominated later source with a base-density floor.
The table's cardinality can consequently be charged to the OLD whole mass. -/
theorem physical_cell_certificates
    (old current : Measure State) [IsFiniteMeasure old] (hdom : current ≤ old)
    (D : ℕ) (hD : 1 ≤ D)
    (F g : Raw → ℝ) (hF : Measurable F) (hg : Measurable g)
    (hFi : Integrable F volume) (hF0 : ∀ x, 0 ≤ F x) (hg0 : ∀ x, 0 ≤ g x)
    (hlaw : old.map rawChart = volume.withDensity (fun x => ENNReal.ofReal (F x)))
    (hcell : ∀ x y, (∀ i ∉ baseCoordinates, x i = y i) →
      (∀ i ∈ baseCoordinates, ⌊(D : ℝ) * x i⌋ = ⌊(D : ℝ) * y i⌋) → g x = g y)
    {floor : ℝ} (hfloor : 0 ≤ floor)
    (hsource : ∀ᵐ p ∂current, (∀ i : Fin 3, |(pureMap 0 1 p).1 i| ≤ 1) ∧
      floor ≤ rawClassMarginal 0 1 F (pureMap 0 1 p)) :
    ∃ Good : Finset (ℕ × (Fin 2 → ℤ)),
      (∀ cell ∈ Good, ENNReal.ofReal (floor / (4 * (D : ℝ) ^ 3)) ≤
        old (actualBaseCell D physicalStart physicalVelocity ⁻¹' {cell})) ∧
      current {p | actualBaseCell D physicalStart physicalVelocity p ∉ Good} ≤
        3 * Submission.Lib.K4ModelReduction.densityL1Distance volume g F := by
  have hDp : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hc : ∀ x y, (∀ i ∉ baseCoordinates, x i = y i) →
      (∀ i ∈ baseCoordinates, ⌊(D : ℝ) ^ 1 * x i⌋ =
        ⌊(D : ℝ) ^ 1 * y i⌋) → g x = g y := by
    simpa only [pow_one] using hcell
  have hs : ∀ᵐ p ∂current,
      meshCode ![((D : ℝ) ^ 1)⁻¹, ((D : ℝ) ^ 1)⁻¹, ((D : ℝ) ^ 1)⁻¹]
        (pureMap 0 1 p) ∈ unitCellCatalog D ∧
          floor ≤ rawClassMarginal 0 1 F (pureMap 0 1 p) := by
    filter_upwards [hsource] with p hp
    exact ⟨by simpa only [pow_one] using unitCellCatalog_mem D p hp.1, hp.2⟩
  obtain ⟨Good, _, hcert, hbad⟩ := original_observation_cell_certificates
    old current hdom (D : ℝ) 0 1 hDp 1 F g hF hg hFi hF0 hg0 hlaw hc
    (unitCellCatalog D) hfloor hs
  simp only [pow_one] at hcert hbad
  refine ⟨Good.image forgetHiddenCell,
    physical_cell_floor_of_original_observation old D 0 1 Good _ hcert, ?_⟩
  have hf := forgotten_code_exception_le current
    (meshCode ![(D : ℝ)⁻¹, (D : ℝ)⁻¹, (D : ℝ)⁻¹] ∘ pureMap 0 1)
    forgetHiddenCell Good
  simpa only [Function.comp_apply, forgetHiddenCell_actual] using hf.trans hbad

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
