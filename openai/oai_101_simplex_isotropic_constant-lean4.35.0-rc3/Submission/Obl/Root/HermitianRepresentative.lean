import Submission.Obl.Root.MeasuredSpectralIntegrability

/-! Measurable everywhere-Hermitian representatives of ae Hermitian fields. -/

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Submission.Obl.Root.HermitianRepresentative

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ

/-- Symmetrizing a strongly measurable representative preserves the ae field. -/
theorem exists_measurable_hermitian {μ : Measure Ω} {A : Ω → Mat}
    (hAm : AEStronglyMeasurable A μ) (hA : ∀ᵐ x ∂μ, (A x).IsHermitian) :
    ∃ B : Ω → Mat, (∀ i j, Measurable (fun x => B x i j)) ∧
      (∀ x, (B x).IsHermitian) ∧ B=ᵐ[μ] A := by
  let T : Mat → Mat := fun C => (1/2:ℝ) • (C+star C)
  have hT : Continuous T := by fun_prop
  let B : Ω → Mat := fun x => T (hAm.mk A x)
  have hBm : StronglyMeasurable B := hT.comp_stronglyMeasurable hAm.stronglyMeasurable_mk
  refine ⟨B,?_,?_,?_⟩
  · intro i j
    exact ((continuous_apply j).comp_stronglyMeasurable
      ((continuous_apply i).comp_stronglyMeasurable hBm)).measurable
  · intro x
    exact (IsSelfAdjoint.all (1/2:ℝ)).smul (IsSelfAdjoint.add_star_self (hAm.mk A x))
  · filter_upwards [hAm.ae_eq_mk,hA] with x hx hAx
    dsimp only [B,T]
    rw [← hx,hAx.isSelfAdjoint.star_eq]
    ext i j
    simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    ring

end Submission.Obl.Root.HermitianRepresentative
