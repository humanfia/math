import Submission.Lib.K4PotentialStripAtlas.OriginalStripStates

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialStripAtlas
open scoped RealInnerProductSpace

/-- The complement of the ACTUAL narrow-state mask has its literal original
strip ceiling on every original cell. No later restriction is inferred broad. -/
theorem original_broad_complement_strip_cap {Ω Z : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (state : Ω → Z) (U : Set Ω)
    (vel : Ω → EuclideanSpace ℝ (Fin 2)) (width : ℝ) (θ : ENNReal)
    (z : Z) (normal : EuclideanSpace ℝ (Fin 2)) (offset : ℝ) (hn : ‖normal‖ = 1) :
    let S := U \ state ⁻¹' originalNarrowStates μ state U vel width θ
    μ ((S ∩ state ⁻¹' {z}) ∩ {x | |inner ℝ normal (vel x)-offset| ≤ width}) ≤
      θ*μ (S ∩ state ⁻¹' {z}) := by
  let Bad := originalNarrowStates μ state U vel width θ
  let S := U \ state ⁻¹' Bad
  change μ ((S ∩ state ⁻¹' {z}) ∩ _) ≤ θ*μ (S ∩ state ⁻¹' {z})
  by_cases hz : z ∈ Bad
  · have heq : S ∩ state ⁻¹' {z} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hx.1.2 (by change state x ∈ Bad; rwa [hx.2])
    simp only [heq,empty_inter,measure_empty,mul_zero,le_refl]
  · have heq : S ∩ state ⁻¹' {z} = U ∩ state ⁻¹' {z} := by
      ext x
      constructor
      · exact fun hx => ⟨hx.1.1,hx.2⟩
      · intro hx
        refine ⟨⟨hx.1,?_⟩,hx.2⟩
        change state x ∉ Bad
        rwa [hx.2]
    rw [heq]
    apply le_of_not_gt
    intro hh
    exact hz ⟨normal,offset,hn,by
      simpa only [Submission.Lib.K4VelocityStrips.affineStrip,Set.preimage_setOf_eq,real_inner_comm] using hh⟩

end Submission.Obl.k4_profile_adapted_degree_reduction
