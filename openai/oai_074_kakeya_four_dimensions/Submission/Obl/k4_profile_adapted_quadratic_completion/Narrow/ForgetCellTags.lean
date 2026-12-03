import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ObservedCellCertificates
import Submission.Obl.k4_initial_horizon_bound.VisitedCells

/-! Dropping the original hidden tag preserves each original whole-cell
certificate and costs no additional mass. The resulting labels are exactly
the actual-time base cells used by the T1 mark transfer. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Obl.k4_horizon_light_cell_mass
open Submission.Obl.k4_initial_horizon_bound

noncomputable section

/-- A certified fine cell certifies its coarsened cell in the SAME old law.
Several hidden tags with the same base code need no separate count charge. -/
theorem original_cell_floor_image {X I J : Type*} [MeasurableSpace X]
    [DecidableEq J] (old : Measure X) (code : X → I) (drop : I → J)
    (Good : Finset I) (floor : ENNReal)
    (hfloor : ∀ i ∈ Good, floor ≤ old (code ⁻¹' {i})) :
    ∀ j ∈ Good.image drop, floor ≤ old ((drop ∘ code) ⁻¹' {j}) := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact (hfloor i hi).trans (measure_mono (fun x hx => congrArg drop hx))

/-- Forgetting tags can only enlarge the retained source. -/
theorem forgotten_code_exception_le {X I J : Type*} [MeasurableSpace X]
    [DecidableEq J] (μ : Measure X) (code : X → I) (drop : I → J) (Good : Finset I) :
    μ {x | drop (code x) ∉ Good.image drop} ≤ μ {x | code x ∉ Good} := by
  apply measure_mono
  intro x hx hi
  exact hx (Finset.mem_image.mpr ⟨code x, hi, rfl⟩)

def forgetHiddenCell (code : CellCode) : ℕ × (Fin 2 → ℤ) :=
  ((code.1 0).toNat, fun i => code.1 i.succ)

def physicalStart (l : ℕ × (Fin 6 → ℝ)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![l.2 0, l.2 1]

def physicalVelocity (l : ℕ × (Fin 6 → ℝ)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![l.2 3, l.2 4]

/-- The original hidden-bin observation, after dropping its hidden tag,
gives EXACTLY the actual-time physical base code used for positive marks. -/
theorem forgetHiddenCell_actual (D : ℕ) (B h : ℝ) (p : State) :
    forgetHiddenCell (meshCode ![(D : ℝ)⁻¹, (D : ℝ)⁻¹, (D : ℝ)⁻¹]
      (pureMap B h p)) = actualBaseCell D physicalStart physicalVelocity p := by
  apply Prod.ext
  · simp only [forgetHiddenCell, meshCode, pureMap, actualBaseCell,
      Matrix.cons_val_zero, div_inv_eq_mul, mul_comm, Int.floor_toNat]
  · funext i
    fin_cases i <;>
      simp [forgetHiddenCell, meshCode, pureMap, actualBaseCell,
        physicalStart, physicalVelocity, div_inv_eq_mul, mul_comm]

/-- Thus the original tagged floors yield the genuine physical table for
the plank cover, while all old lines stay in the floor witnesses. -/
theorem physical_cell_floor_of_original_observation (old : Measure State)
    (D : ℕ) (B h : ℝ) (Good : Finset CellCode) (floor : ENNReal)
    (hfloor : ∀ code ∈ Good, floor ≤ old
      ((meshCode ![(D : ℝ)⁻¹, (D : ℝ)⁻¹, (D : ℝ)⁻¹] ∘ pureMap B h) ⁻¹' {code})) :
    ∀ cell ∈ Good.image forgetHiddenCell, floor ≤
      old (actualBaseCell D physicalStart physicalVelocity ⁻¹' {cell}) := by
  intro cell hcell
  have hcert := original_cell_floor_image old
    (meshCode ![(D : ℝ)⁻¹, (D : ℝ)⁻¹, (D : ℝ)⁻¹] ∘ pureMap B h)
    forgetHiddenCell Good floor hfloor cell hcell
  convert hcert using 1
  congr 2
  funext p
  exact (forgetHiddenCell_actual D B h p).symm

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
