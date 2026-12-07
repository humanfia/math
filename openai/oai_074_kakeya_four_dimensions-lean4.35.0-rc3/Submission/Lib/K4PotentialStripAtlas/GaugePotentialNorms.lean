/- Adapted from: here:o267
   Session x0945, actual two-gauge native polynomial norm proof.
   General renaming bound extends the accepted castSucc coefficient norm
   estimate from K4ContactTransfer by using the accepted bind norm bound. -/
import Submission.Lib.K4PotentialStripAtlas.CoordinateGauges

namespace Submission.Lib.K4PotentialStripAtlas.CoordinateGauges

open Submission.Lib.K4PotentialPlaneMenus
open MvPolynomial
open Submission.Lib.K4ChartLifting
open NormalizedPotentialTests

noncomputable section

theorem coeffL1_rename_le {σ τ : Type*} (f : σ → τ) (P : MvPolynomial σ ℝ) :
    coeffL1 (rename f P) ≤ coeffL1 P := by
  have he : rename f P = bind₁ (fun i => (X (f i) : MvPolynomial τ ℝ)) P := by
    rw [rename_eq_aeval]
    rfl
  rw [he]
  simpa only [one_pow, mul_one] using coeffL1_bind₁_le
    (fun i => (X (f i) : MvPolynomial τ ℝ)) 1 le_rfl (fun i => (coeffL1_X _).le) P

theorem coeffL1_rename_equiv {σ τ : Type*} (e : σ ≃ τ) (P : MvPolynomial σ ℝ) :
    coeffL1 (rename e P) = coeffL1 P := by
  apply le_antisymm (coeffL1_rename_le e P)
  have hh := coeffL1_rename_le e.symm (rename e P)
  simpa only [rename_rename, Equiv.symm_comp_self, rename_id_apply] using hh

theorem higherPart_rename {σ τ : Type*} (f : σ → τ) (P : MvPolynomial σ ℝ) :
    PlaneTailTransport.higherPart (rename f P) = rename f (PlaneTailTransport.higherPart P) := by
  simp only [PlaneTailTransport.higherPart, PlaneTailTransport.lowQuadraticPart,
    map_sub, map_sum, rename_homogeneousComponent]

/-- The swapped chart merely permutes the TWO spatial variables of the
same actual normalized potential. -/
theorem normPotential_swapFrame (F : Frame) (P : MvPolynomial (Fin 3) ℝ) :
    normPotential (swapFrame F) P = rename (Equiv.swap (1 : Fin 3) 2) (normPotential F P) := by
  unfold normPotential
  rw [rename_bind₁]
  apply congrArg (fun f : Fin 3 → MvPolynomial (Fin 3) ℝ => bind₁ f P)
  funext i
  fin_cases i <;> simp [baseUnsubst, swapFrame, swapMatrix, Matrix.mul_apply,
    Fin.sum_univ_two, Equiv.swap_apply_def] <;> ring

/-- Both actual coordinate gauges have EXACTLY the same higher-part norm.
A one-gauge large/small split is therefore valid for both decoder calls. -/
theorem higher_mass_swapFrame (F : Frame) (P : MvPolynomial (Fin 3) ℝ) :
    coeffL1 (PlaneTailTransport.higherPart (normPotential (swapFrame F) P)) =
      coeffL1 (PlaneTailTransport.higherPart (normPotential F P)) := by
  rw [normPotential_swapFrame, higherPart_rename, coeffL1_rename_equiv]

end

end Submission.Lib.K4PotentialStripAtlas.CoordinateGauges
