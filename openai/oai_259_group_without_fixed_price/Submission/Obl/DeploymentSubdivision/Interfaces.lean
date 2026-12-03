import Submission.Obl.DeploymentSubdivision.Identify

namespace Submission.Obl.DeploymentSubdivision

open MeasureTheory

/-- The finite measurable sheet data required at the interface of deployment. -/
def SheetBundle {Γ X Z : Type} [Group Γ] [MulAction Γ X]
    [MeasurableSpace X] [MeasurableSpace Z] (μ : Measure X) (ν : Measure Z)
    (m : ℕ) (D : Fin m → Set Z) (V : Fin m → X → Z) (P : Z → X) : Prop :=
  (Measurable P ∧ (∀ r, MeasurableSet (D r)) ∧ (⋃ r, D r) = Set.univ ∧
    Pairwise (fun r s => Disjoint (D r) (D s)) ∧
    (∀ r, MeasurableSet (P '' D r) ∧ Measurable (V r) ∧
      Set.InvOn (V r) P (D r) (P '' D r) ∧
      MeasurePreserving P (ν.restrict (D r)) (μ.restrict (P '' D r))) ∧
    (∀ᵐ x ∂μ, ∃ z, P z = x) ∧
    (∀ (z : Z) (g : Γ), g • P z = P z → g = 1) ∧
    (∀ (z : Z) (g : Γ), ∃ w, P w = g • P z))

end Submission.Obl.DeploymentSubdivision
