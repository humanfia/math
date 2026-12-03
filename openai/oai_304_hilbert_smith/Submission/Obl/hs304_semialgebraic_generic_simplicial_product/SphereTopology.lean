import Mathlib
import Submission.Lib.HS304SphereWittInputs

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set Filter Topology
open Submission.Lib.HS304SheafWitt

/-- A finite subset of a perfect T1 space contains no nonempty open set. -/
theorem exists_mem_open_outside_finite {B : Type} [TopologicalSpace B]
    [T1Space B] [PerfectSpace B] (S : Set B) (hS : S.Finite)
    (V : TopologicalSpace.Opens B) (hV : (V : Set B).Nonempty) :
    ∃ b ∈ V, b ∉ S := by
  by_contra! hcover
  obtain ⟨b, hb⟩ := hV
  let U : Set B := (V : Set B) \ (S \ {b})
  have hU : U ∈ 𝓝 b :=
    (V.isOpen.sdiff (hS.subset sdiff_subset).isClosed).mem_nhds
      ⟨hb, by simp⟩
  have hU' : U ∩ {b}ᶜ ∈ 𝓝[≠] b :=
    inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin
  obtain ⟨y, hyU, hyb⟩ := Filter.nonempty_of_mem hU'
  exact hyU.2 ⟨hcover y hyU.1, hyb⟩

theorem nontrivial_standard_sphere (d : ℕ) : Nontrivial (TestSpace.sphere d).top := by
  let u : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  let x : (TestSpace.sphere d).top := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  let y : (TestSpace.sphere d).top := ⟨-u, mem_sphere_zero_iff_norm.mpr (by simpa using hu)⟩
  refine ⟨⟨x, y, ?_⟩⟩
  intro hxy
  have hcoord := congrArg (fun z : (TestSpace.sphere d).top => z.val 0) hxy
  norm_num [x, y, u] at hcoord

theorem connected_positive_sphere (d : ℕ) (hd : 0 < d) :
    ConnectedSpace (TestSpace.sphere d).top := by
  change ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
  apply isConnected_iff_connectedSpace.mp
  apply isConnected_sphere (x := (0 : EuclideanSpace ℝ (Fin (d + 1))))
    (r := 1) ?_ (by norm_num)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
  exact_mod_cast (show 1 < d + 1 by omega)

theorem perfect_positive_sphere (d : ℕ) (hd : 0 < d) :
    PerfectSpace (TestSpace.sphere d).top := by
  have : ConnectedSpace (TestSpace.sphere d).top := connected_positive_sphere d hd
  have : Nontrivial (TestSpace.sphere d).top := nontrivial_standard_sphere d
  have : T1Space (TestSpace.sphere d).top :=
    inferInstanceAs (T1Space (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
  infer_instance

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
