-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/SeparatorCoreDiskBallSwap.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfaceFillingGraphExtension

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SeparatorCoreDiskBallSwap
section

open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_separator_core_disk_ball_swap.preconnected_subset_one_of_finite_closed_disjoint, obligation o297, Submission/Obl/hs_separator_core_disk_ball_swap/AxisIsolation.lean:9-31, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o275/x0495 at 843b508bb13943c0ad5db3021b89c53dab11638d,
--     `hs_incompressible_separator_core_disk_disjoining/AxisIsolation.lean`.
--   where it stands there: namespace Submission.Obl.hs_separator_core_disk_ball_swap | open Set Topology
/-- A connected set covered by finitely many disjoint closed sets stays
in any member that it meets. -/
theorem preconnected_subset_one_of_finite_closed_disjoint
    {X ι : Type*} [TopologicalSpace X] [Finite ι] (C : ι → Set X)
    (hC : ∀ i, IsClosed (C i)) (hpair : Pairwise fun i j => Disjoint (C i) (C j))
    {S : Set X} (hS : IsPreconnected S) (hsub : S ⊆ ⋃ i, C i)
    (i : ι) (hmeet : (S ∩ C i).Nonempty) : S ⊆ C i := by
  classical
  let T : Set X := ⋃ j : {j : ι // j ≠ i}, C j.val
  have hT : IsClosed T := isClosed_iUnion_of_finite (fun j => hC j.val)
  have hdis : Disjoint (C i) T := disjoint_iUnion_right.mpr
    (fun j => hpair j.property.symm)
  have hcover : S ⊆ C i ∪ T := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hsub hx)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion_of_mem ⟨j, hji⟩ hj)
  intro x hx
  by_contra hxi
  obtain ⟨y, _, hy, hyT⟩ := isPreconnected_closed_iff.mp hS (C i) T (hC i) hT
    hcover hmeet ⟨x, hx, (hcover hx).resolve_left hxi⟩
  exact disjoint_left.mp hdis hy hyT

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_separator_core_disk_ball_swap.Disk, obligation o297, Submission/Obl/hs_separator_core_disk_ball_swap/Certificate.lean:8-8, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_separator_core_disk_ball_swap | open Set Topology
abbrev Disk := Metric.closedBall (0 : ℂ) 1

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SeparatorCoreDiskBallSwap

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SeparatorCoreDiskBallSwap
section

open Set Metric Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_separator_core_disk_ball_swap.diskInterior, obligation o297, Submission/Obl/hs_separator_core_disk_ball_swap/DiskRemainder.lean:8-8, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_separator_core_disk_ball_swap | open Set Metric Topology
def diskInterior {X : Type*} (e : Disk → X) : Set X := e '' {z : Disk | ‖(z : ℂ)‖ < 1}

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SeparatorCoreDiskBallSwap

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SeparatorCoreDiskBallSwap
section

open Set Metric Topology
open SurfaceFillingGraphExtension

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_separator_core_disk_ball_swap.embedded_complex_disk_interior, obligation o297, Submission/Obl/hs_separator_core_disk_ball_swap/DiskSides.lean:10-20, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_separator_core_disk_ball_swap | open Set Metric Topology | open hs_surface_filling_graph_extension
theorem embedded_complex_disk_interior {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    (e : C(Disk, X)) (he : Function.Injective e) :
    diskInterior e = interior (range e) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (embedded_disk_mem_interior_iff e he z).mpr hz
  · intro hx
    obtain ⟨z, rfl⟩ := interior_subset hx
    exact ⟨z, (embedded_disk_mem_interior_iff e he z).mp hx, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_separator_core_disk_ball_swap.embedded_complex_disk_regular, obligation o297, Submission/Obl/hs_separator_core_disk_ball_swap/DiskSides.lean:22-40, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_separator_core_disk_ball_swap | open Set Metric Topology | open hs_surface_filling_graph_extension
theorem embedded_complex_disk_regular {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    (e : C(Disk, X)) (he : Function.Injective e) :
    closure (interior (range e)) = range e := by
  have hi : (Subtype.val : Disk → ℂ) '' {z : Disk | ‖(z : ℂ)‖ < 1} = ball (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact mem_ball_zero_iff.mpr hw
    · intro hz
      exact ⟨⟨z, ball_subset_closedBall hz⟩, mem_ball_zero_iff.mp hz, rfl⟩
  have hdense : closure {z : Disk | ‖(z : ℂ)‖ < 1} = univ := by
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hi,
      closure_ball (0 : ℂ) one_ne_zero]
    ext z
    simp only [mem_preimage, mem_univ, iff_true]
    exact z.property
  rw [← embedded_complex_disk_interior e he, diskInterior,
    (e.continuous.isClosedEmbedding he).closure_image_eq, hdense, image_univ]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SeparatorCoreDiskBallSwap
