import Mathlib
import Submission.Obl.hs304_sset_realization_cw.SimplexBall
import Submission.Obl.hs304_polyhedral_primary_obstruction.SimplexQuotient
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.BasepointPath
import Submission.Obl.hs304_aspherical_singular_group_homology.TopologyTools

/-! Extension of simplex boundary maps from the vanishing homotopy group
in the boundary's dimension. The ball coordinates are imported from o089;
the sphere/cube comparison and cone extension are imported from lean-pool. -/

noncomputable section

namespace Submission.Obl.hs304_aspherical_singular_group_homology

open CategoryTheory Convexity Set Metric Topology
open scoped unitInterval

/-- Higher vanishing at the chosen point holds at every point of a path
connected space. -/
theorem higher_subsingleton_at {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) (hπ : ∀ i : ℕ, Subsingleton (HomotopyGroup.Pi (i + 2) X x))
    (i : ℕ) (y : X) : Subsingleton (HomotopyGroup.Pi (i + 2) X y) := by
  letI := hπ i
  exact Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.BasepointPath.HomotopyGroup.subsingleton_of_path
    (i + 2) (PathConnectedSpace.somePath x y)

/-- A continuous map from the boundary of an `(n+1)`-simplex extends when
the `n`th homotopy groups vanish. No local regularity of the target is used. -/
theorem exists_simplexBoundary_extension {X : Type} [TopologicalSpace X]
    (n : ℕ) (hn : 0 < n) (hπ : ∀ y : X, Subsingleton (HomotopyGroup.Pi n X y))
    (f : C(SimplexBoundary (n + 1), X)) :
    ∃ F : C(StdSimplex ℝ (Fin (n + 2)), X),
      ∀ z : SimplexBoundary (n + 1), F z.val = f z := by
  classical
  let B := Submission.Obl.hs304_sset_realization_cw.simplexBallHomeomorph (n + 1)
  let b : C(sphere (0 : Fin (n + 1) → ℝ) 1,
      SimplexBoundary (n + 1)) :=
    ⟨fun s => ⟨B ⟨s.val, sphere_subset_closedBall s.2⟩,
      (Submission.Obl.hs304_sset_realization_cw.simplexBallHomeomorph_boundary_iff
        (n + 1) ⟨s.val, sphere_subset_closedBall s.2⟩).1 s.2⟩,
      (B.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  obtain ⟨w, hw⟩ := exists_ball_extension n hn hπ (f.comp b)
  refine ⟨w.comp (B.symm : C(_, _)), fun z => ?_⟩
  let a := B.symm z.val
  have ha : a.val ∈ sphere 0 1 := by
    apply (Submission.Obl.hs304_sset_realization_cw.simplexBallHomeomorph_boundary_iff
      (n + 1) a).2
    change ∃ i, (B a).weights i = 0
    rw [show B a = z.val from B.apply_symm_apply _]
    exact z.2
  let s : sphere (0 : Fin (n + 1) → ℝ) 1 := ⟨a.val, ha⟩
  have hs : (⟨s.val, sphere_subset_closedBall s.2⟩ : closedBall (0 : Fin (n + 1) → ℝ) 1) = a :=
    Subtype.ext rfl
  have hb : b s = z := by
    apply Subtype.ext
    change B ⟨s.val, sphere_subset_closedBall s.2⟩ = z.val
    rw [hs]
    exact B.apply_symm_apply _
  change w a = f z
  rw [← hs]
  exact (hw s).trans (congrArg f hb)

/-- A compatible family of faces in dimension at least two has a filler
in a path connected aspherical space. -/
theorem exists_higher_simplex_filler {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) (hπ : ∀ i : ℕ, Subsingleton (HomotopyGroup.Pi (i + 2) X x))
    (n : ℕ) (τ : Fin (n + 4) → C(StdSimplex ℝ (Fin (n + 3)), X))
    (hτ : SimplexFacesCompatible (n + 1) τ) :
    ∃ F : C(StdSimplex ℝ (Fin (n + 4)), X),
      ∀ i : Fin (n + 4), F.comp (simplexFaceMap (n + 2) i) = τ i := by
  obtain ⟨f, hf⟩ := exists_simplexBoundary_gluing (n + 1) τ hτ
  obtain ⟨F, hF⟩ := exists_simplexBoundary_extension (n + 2) (by omega)
    (higher_subsingleton_at x hπ n) f
  refine ⟨F, fun i => ContinuousMap.ext fun s => ?_⟩
  exact (hF ⟨simplexFaceMap (n + 2) i s, simplexFaceMap_mem_boundary (n + 2) i s⟩).trans
    (hf i s)

end Submission.Obl.hs304_aspherical_singular_group_homology
