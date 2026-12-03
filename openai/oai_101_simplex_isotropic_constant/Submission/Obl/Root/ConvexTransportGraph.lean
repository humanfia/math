import Submission.Obl.Root.SubgradientMass
import Submission.Obl.Root.FenchelBasic

open Set MeasureTheory InnerProductSpace

namespace Submission.Obl.Root

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma supporting_relation_monotone {φ : E → ℝ} {p q : E × E}
    (hp : ∀ z, φ p.1 + inner ℝ p.2 (z-p.1) ≤ φ z)
    (hq : ∀ z, φ q.1 + inner ℝ q.2 (z-q.1) ≤ φ z) :
    0 ≤ inner ℝ (q.2-p.2) (q.1-p.1) := by
  have h1 := hp q.1
  have h2 := hq p.1
  simp only [inner_sub_left,inner_sub_right] at *
  linarith

/-- A convex gradient law gives a finite coupling on the complete supporting graph. -/
theorem convex_transport_graph {φ : E → ℝ} (hc : ConvexOn ℝ univ φ)
    {μ ν : Measure E} [IsFiniteMeasure μ] (hμabs : μ ≪ volume)
    (hlaw : Measure.map (gradient φ) μ = ν) :
    ∃ π : Measure (E × E), IsFiniteMeasure π ∧
      Measure.map Prod.fst π = μ ∧ Measure.map Prod.snd π = ν ∧
      ∀ᵐ p ∂π, ∀ z, φ p.1 + inner ℝ p.2 (z-p.1) ≤ φ z := by
  let G : E → E × E := fun x => (x,gradient φ x)
  have hm : Measurable G := measurable_id.prodMk
    (Submission.Lib.Brenier.ConvexGradientLaw.measurable_gradient φ)
  refine ⟨Measure.map G μ,inferInstance,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hm]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hm]
    exact hlaw
  · have hφc : Continuous φ := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
    apply (ae_map_iff hm.aemeasurable (WeakMongeAmpere.isClosed_subgradientGraph hφc).measurableSet).mpr
    have hd := hμabs.ae_le
      (Submission.Lib.Brenier.ConvexGradientLaw.ae_differentiable_convex hc volume)
    filter_upwards [hd] with x hx
    exact convex_gradient_tangent hc hx

end Submission.Obl.Root
