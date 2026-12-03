-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/ConvexCutoff.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.BoxCutoff

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly.Cutoff

open Set Metric

/-- The topological cutoff on a compact convex source. Both its compact
support bound and the closed complement of its open region have finite
compact convex covers, so their constants can be built by closed-cover
triangles from the finite models of the individual cells. -/
theorem exists_finite_convex_cutoff {n : ℕ} (s F V : Set (Fin n → ℝ))
    (hs : Convex ℝ s) (hsc : IsCompact s) (hF : IsCompact F)
    (hFs : F ⊆ s) (hV : IsOpen V) (hFV : F ⊆ V) :
    ∃ U C : Set (Fin n → ℝ),
      IsOpen ((Subtype.val : s → Fin n → ℝ) ⁻¹' U) ∧
      F ⊆ U ∧ U ⊆ C ∧ C ⊆ V ∧ IsCompact C ∧ C ⊆ s ∧
      (∃ A : Finset (Set (Fin n → ℝ)),
        (∀ t ∈ A, Convex ℝ t ∧ IsCompact t) ∧ (⋃ t ∈ A, t) = C) ∧
      (∃ A : Finset (Set (Fin n → ℝ)),
        (∀ t ∈ A, Convex ℝ t ∧ IsCompact t) ∧ (⋃ t ∈ A, t) = C \ U) := by
  classical
  obtain ⟨r, hr, S, hcov, hclosed⟩ := finite_ball_cutoff F V hF hV hFV
  let b : S → Fin n → ℝ := fun i => i.val.val
  let r' : S → ℝ := fun i => r i.val
  let a : S → Fin n × Bool → (Fin n → ℝ) →L[ℝ] ℝ := fun _ => boxFunctional n
  let c : S → Fin n × Bool → ℝ := fun i => boxBound (b i) (r' i)
  let U := ⋃ i : S, openCell s a c i
  let C := ⋃ i : S, closedCell s a c i
  have hU : U = ⋃ i : S, s ∩ ball (b i) (r' i) :=
    iUnion_congr fun i => openCell_box_eq s b r' i (hr i.val)
  have hC : C = ⋃ i : S, s ∩ closedBall (b i) (r' i) :=
    iUnion_congr fun i => closedCell_box_eq s b r' i (hr i.val).le
  refine ⟨U, C, open_union_relative s a c, ?_, ?_, ?_, ?_, ?_,
    finite_convex_closed_cover s hs hsc a c, finite_convex_boundary_cover s hs hsc a c⟩
  · rw [hU]
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hFs hx, hxy⟩
  · rw [hU, hC]
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, hi.1, ball_subset_closedBall hi.2⟩
  · rw [hC]
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hclosed i.val i.property hi.2
  · rw [hC]
    exact isCompact_iUnion fun _ => hsc.inter_right isClosed_closedBall
  · rw [hC]
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hi.1

end Submission.Obl.hs304_compact_source_germ_calculus.Poly.Cutoff
