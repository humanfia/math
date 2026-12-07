-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/Intersections.lean.
-- Adapted from LOT o012/x0027, 5eaff61, Submission/Obl/Surgery__nonzeroClutchedTetrahedronIntegral/Intersections.lean.
import Submission.Lib.TetrahedronLocalization.Incidence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product of the four local intersections

The vertex grouping assigns one base parameter to each of the two five-dimensional
vertex spaces. With the incidence rows in the directed tetrahedron order, both
the local integral and the signed count of a product fiber are the negative
product of the four vertex evaluations.
-/

namespace Submission.Obl.Surgery__localizedTetrahedronTori

open Set MeasureTheory Matrix
open Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronLocalization

noncomputable section

abbrev Local4 := Fin 4 → ℝ
abbrev Local5 := Fin 5 → ℝ
abbrev LocalProduct := (Local4 × Local4) × (Local5 × Local5)

/-- Order the ambient coordinates by their incident vertex. -/
def vertexChart : Total ≃ᵐ LocalProduct :=
  (MeasurableEquiv.toLp 2 (Fin 18 → ℝ)).symm |>.trans
    ((MeasurableEquiv.piCongrLeft (fun _ : VertexSlots ↦ ℝ) vertexColumns.symm).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : VertexSlots ↦ ℝ)).trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 4 ⊕ Fin 4 ↦ ℝ)).prodCongr
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 5 ⊕ Fin 5 ↦ ℝ)))))

theorem vertexChart_preserves : MeasurePreserving vertexChart :=
  ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 4 ⊕ Fin 4 ↦ ℝ)).prod
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 5 ⊕ Fin 5 ↦ ℝ))).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : VertexSlots ↦ ℝ)).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : VertexSlots ↦ ℝ) vertexColumns.symm).comp
      (PiLp.volume_preserving_ofLp (Fin 18))))

/-- The real-valued integral splits into four local integrals in the vertex coordinates. -/
theorem vertex_product_integral (a b : Local4 → ℝ) (c d : Local5 → ℝ)
    (s t : Set Local4) (u v : Set Local5) :
    (∫ z in vertexChart ⁻¹' ((s ×ˢ t) ×ˢ (u ×ˢ v)),
      (a (vertexChart z).1.1 * b (vertexChart z).1.2) *
      (c (vertexChart z).2.1 * d (vertexChart z).2.2)) =
    ((∫ x in s, a x) * ∫ x in t, b x) * ((∫ x in u, c x) * ∫ x in v, d x) := by
  rw [vertexChart_preserves.setIntegral_preimage_emb vertexChart.measurableEmbedding
    (fun q ↦ (a q.1.1 * b q.1.2) * (c q.2.1 * d q.2.2))]
  exact (setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun q : Local4 × Local4 ↦ a q.1 * b q.2) (fun q : Local5 × Local5 ↦ c q.1 * d q.2)
    (s ×ˢ t) (u ×ˢ v)).trans (congrArg₂ (· * ·)
      (setIntegral_prod_mul (μ := volume) (ν := volume) a b s t)
      (setIntegral_prod_mul (μ := volume) (ν := volume) c d u v))

end

end Submission.Obl.Surgery__localizedTetrahedronTori
