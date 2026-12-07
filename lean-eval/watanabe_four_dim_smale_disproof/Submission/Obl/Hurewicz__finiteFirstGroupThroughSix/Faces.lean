/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.FirstHurewicz1
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology4

open Set Function Filter Manifold Topology Mathoverflow1973
open scoped BigOperators CategoryTheory ContinuousMap Pointwise

universe u v

noncomputable section
namespace Submission.Obl.Hurewicz__finiteFirstGroupThroughSix

open Mathoverflow1973.FirstHurewicz

-- Adapted from LeanPool.HopfProblem, Foundations/TriangleRegularBaseFundamentalGroup.lean.

private theorem PeriodTorusLineBundle.ChernCocycle.simplexFace_comp {n : ℕ} {i j : Fin (n + 2)}
    (h : i ≤ j) :
    (FirstHurewicz.simplexFace (n + 1) j.succ).comp (FirstHurewicz.simplexFace n i) =
      (FirstHurewicz.simplexFace (n + 1) i.castSucc).comp (FirstHurewicz.simplexFace n j) := by
  have hf :
      ((SimplexCategory.δ j.succ).toOrderHom : Fin (n + 2) → Fin (n + 3)).comp
          (SimplexCategory.δ i).toOrderHom =
        ((SimplexCategory.δ i.castSucc).toOrderHom : Fin (n + 2) → Fin (n + 3)).comp
          (SimplexCategory.δ j).toOrderHom :=
    congrArg
      (fun f : (SimplexCategory.mk (n)) ⟶ (SimplexCategory.mk (n + 2)) => ⇑f.toOrderHom)
      (SimplexCategory.δ_comp_δ h)
  ext s : 1
  change SimplexSet.map (SimplexCategory.δ j.succ).toOrderHom
      (SimplexSet.map (SimplexCategory.δ i).toOrderHom s) =
    SimplexSet.map (SimplexCategory.δ i.castSucc).toOrderHom
      (SimplexSet.map (SimplexCategory.δ j).toOrderHom s)
  rw [SimplexSet.map_comp_apply, SimplexSet.map_comp_apply, hf]

private theorem PeriodTorusLineBundle.ChernCocycle.singularSimplex_face_face {X : Type*}
    [TopologicalSpace X] {n : ℕ} (σ : C(FirstHurewicz.Simplex (n + 2), X)) {i j : Fin (n + 2)}
    (h : i ≤ j) :
    (σ.comp (FirstHurewicz.simplexFace (n + 1) j.succ)).comp (FirstHurewicz.simplexFace n i) =
      (σ.comp (FirstHurewicz.simplexFace (n + 1) i.castSucc)).comp
        (FirstHurewicz.simplexFace n j) := by
  simpa only [ContinuousMap.comp_assoc] using
    congrArg (fun f : C(FirstHurewicz.Simplex n, FirstHurewicz.Simplex (n + 2)) => σ.comp f)
      (simplexFace_comp h)

-- Adapted from LeanPool.HopfProblem, HomologyTheory/FirstHurewicz2.lean.

@[simp]
private theorem FirstHurewicz.simplexFace_vertex (n : ℕ) (i : Fin (n + 2)) (k : Fin (n + 1)) :
    simplexFace n i (SimplexSet.vertex (S := ℝ) k) = SimplexSet.vertex (S := ℝ) (i.succAbove k) :=
  by rw [simplexFace_apply, SimplexSet.map_vertex]

-- Adapted from LeanPool.HopfProblem, Hurewicz/SecondHurewicz.lean.

private def
    SecondHurewicz.SimplyConnected.simplexBoundary (n : ℕ) : Set (FirstHurewicz.Simplex n) :=
  {s | ∃ i : Fin (n + 1), s i = 0}

private abbrev SecondHurewicz.SimplyConnected.SimplexBoundary (n : ℕ) :=
  ↥(simplexBoundary n)

private def SecondHurewicz.SimplyConnected.bottomOrSide (n : ℕ) :
    Set (unitInterval × FirstHurewicz.Simplex n) :=
  {u | u.1 = 0 ∨ u.2 ∈ simplexBoundary n}

private theorem SecondHurewicz.SimplyConnected.isClosed_simplexBoundary (n : ℕ) :
    IsClosed (simplexBoundary n) := by
  have h : IsClosed (⋃ i : Fin (n + 1), {s : FirstHurewicz.Simplex n | s i = 0}) :=
    isClosed_iUnion_of_finite fun i =>
      isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  simpa only [simplexBoundary, Set.ofPred_exists] using h

private theorem SecondHurewicz.SimplyConnected.simplexFace_mem_boundary (n : ℕ) (i : Fin (n + 2))
    (s : FirstHurewicz.Simplex n) : FirstHurewicz.simplexFace n i s ∈ simplexBoundary (n + 1) :=
  ⟨i, FirstHurewicz.simplexFace_apply_self n i s⟩

private def SecondHurewicz.SimplyConnected.bottomInclusion (n : ℕ) :
    C(FirstHurewicz.Simplex n, ↥(bottomOrSide n))
    where
  toFun s := ⟨(0, s), Or.inl rfl⟩
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _

private def SecondHurewicz.SimplyConnected.sideInclusion (n : ℕ) :
    C(unitInterval × SimplexBoundary n, ↥(bottomOrSide n))
    where
  toFun u := ⟨(u.1, u.2.val), Or.inr u.2.property⟩
  continuous_toFun :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

end Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
end
