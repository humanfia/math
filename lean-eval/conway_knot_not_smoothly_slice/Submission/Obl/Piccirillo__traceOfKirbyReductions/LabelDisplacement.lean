import Submission.Obl.Piccirillo__traceOfKirbyReductions.ProjectedDisplacement

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Filter Metric LeanEval.KnotTheory
open Submission.Lib.ProjectedCurveSmoothing Submission.Obl.Piccirillo__projectVertexStep
open scoped Topology unitInterval NNReal

noncomputable section

/-- Glue Lipschitz fields prescribed separately on finitely many disjoint
compact sets. Each component is relatively open in their union. -/
theorem extend_disjoint_fields {ι : Type*} [Finite ι] (S : ι → Set R3)
    (D : ι → R3 → R3) (compact : ∀ i, IsCompact (S i))
    (apart : Pairwise fun i j => Disjoint (S i) (S j)) {c : ι → ℝ≥0}
    (lip : ∀ i, LipschitzWith (c i) (D i)) :
    ∃ (V : R3 → R3) (C : ℝ≥0), LipschitzWith C V ∧ ∀ i, EqOn V (D i) (S i) := by
  classical
  let U := ⋃ i, S i
  let v (x : R3) := if hx : ∃ i, x ∈ S i then D hx.choose x else 0
  have vi (i) : EqOn v (D i) (S i) := by
    intro x hx
    have ex : ∃ j, x ∈ S j := ⟨i,hx⟩
    have same : ex.choose = i := by
      by_contra neq
      exact disjoint_left.mp (apart neq) ex.choose_spec hx
    simp only [v,dite_eq_left ex,same]
  have near : LocallyLipschitzOn U v := by
    rintro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    let other := ⋃ j : {j // j ≠ i}, S j.val
    have closed : IsClosed other := isClosed_iUnion_of_finite fun j => (compact j.val).isClosed
    have off : x ∈ otherᶜ := by
      rintro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (apart j.property) hj hi
    have nh : U ∩ otherᶜ ∈ 𝓝[U] x :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (closed.isOpen_compl.mem_nhds off))
    have sub : U ∩ otherᶜ ⊆ S i := by
      rintro y ⟨hy,ho⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      by_cases h : j = i
      · exact h ▸ hj
      · exact (ho (mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)).elim
    refine ⟨c i,_,nh,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro y hy z hz
    rw [vi i (sub hy),vi i (sub hz)]
    exact (lip i).dist_le_mul y z
  obtain ⟨L,hl⟩ := near.exists_lipschitzOnWith_of_compact (isCompact_iUnion compact)
  obtain ⟨V,hV,eq⟩ := hl.extend_finite_dimension
  exact ⟨V,_,hV,fun i x hx => (eq (mem_iUnion.mpr ⟨i,hx⟩)).symm.trans (vi i hx)⟩

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
