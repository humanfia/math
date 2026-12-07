module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology4
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.CoherentHomotopies
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SimplexStraightening

/-! # Detection by singular triangles with collapsed boundary -/

namespace Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel

open Mathoverflow1973 FirstHurewicz SingularMayerVietoris PeriodTorusHigherHomology
open Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
open SecondHurewicz.SimplyConnected
open scoped ContinuousMap unitInterval

noncomputable section

private abbrev bd (X : Type) [TopologicalSpace X] (n : ℕ) :=
  ((singularComplex X).d (n+1) n).hom

private def edge : Chains I 1 :=
  simplexChain I 1 (pathSimplex (⟨ContinuousMap.id I,rfl,rfl⟩ : Path (0 : I) 1))

private lemma edge_bd : bd I 0 edge =
    simplexChain I 0 (ContinuousMap.const _ 1) - simplexChain I 0 (ContinuousMap.const _ 0) := by
  rw [edge, boundaryOne_simplex, pathSimplex_face_zero, pathSimplex_face_one]

private def prismModel (n : ℕ) :=
  crossProductEdge I (Simplex n) n edge (simplexChain _ n (ContinuousMap.id _))

private lemma prism_face (i : Fin 3) :
    inducedChain ((ContinuousMap.id I).prodMap (simplexFace 1 i)) 2 (prismModel 1) =
      crossProductEdge I (Simplex 2) 1 edge (simplexChain _ 1 (simplexFace 1 i)) := by
  simp only [prismModel, crossProductEdge_natural, inducedChain_id, LinearMap.id_apply,
    inducedChain_simplex, ContinuousMap.comp_id]

private lemma prism_bd :
    bd (I × Simplex 2) 2 (prismModel 2) =
      simplexChain _ 2 (crossInsertLeft (1 : I)) - simplexChain _ 2 (crossInsertLeft (0 : I)) -
      ∑ i : Fin 3, (-1 : ℤ)^i.val •
        inducedChain ((ContinuousMap.id I).prodMap (simplexFace 1 i)) 2 (prismModel 1) := by
  rw [prismModel, crossProductEdge_boundary, edge_bd, map_sub, LinearMap.sub_apply,
    crossProductZeroLeft_simplex, crossProductZeroLeft_simplex, boundary_simplex]
  simp only [map_sum, map_zsmul, ContinuousMap.id_comp, ContinuousMap.comp_id, prism_face]
  rfl

private def prismOp {X : Type} [TopologicalSpace X] (n : ℕ)
    (F : SingularSimplex X n → C(I × Simplex n, X)) :=
  chainLift X n fun tri ↦ inducedChain (F tri) (n+1) (prismModel n)

private def sliceOp {X : Type} [TopologicalSpace X]
    (G : SingularSimplex X 2 → C(I × Simplex 2, X)) (t : I) :=
  chainLift X 2 fun tri ↦ simplexChain X 2 (timeSlice (G tri) t)

private lemma prism_formula {X : Type} [TopologicalSpace X]
    {F : SingularSimplex X 1 → C(I × Simplex 1, X)}
    {G : SingularSimplex X 2 → C(I × Simplex 2, X)} (h : FaceCompatibleHomotopies 1 F G) :
    (bd X 2).comp (prismOp 2 G) = sliceOp G 1 - sliceOp G 0 - (prismOp 1 F).comp (bd X 1) := by
  apply chainMap_ext
  intro tri
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, prismOp, sliceOp, chainLift_simplex]
  rw [← inducedChain_boundary, prism_bd]
  change _ = _ - _ - chainLift X 1 _ (((singularComplex X).d 2 1) (simplexChain X 2 tri))
  rw [boundary_simplex]
  simp only [map_sub, map_sum, map_zsmul, inducedChain_simplex, chainLift_simplex]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← LinearMap.comp_apply, ← inducedChain_comp, h tri i]

private abbrev Closed {X : Type} [TopologicalSpace X] {n : ℕ} (φ : Chains X n →ₗ[ℤ] ℤ) :=
  ∀ b, φ (bd X n b) = 0

private lemma eval_prism {X : Type} [TopologicalSpace X]
    {F : SingularSimplex X 1 → C(I × Simplex 1, X)}
    {G : SingularSimplex X 2 → C(I × Simplex 2, X)} (h : FaceCompatibleHomotopies 1 F G)
    (h₀ : ∀ tri s, G tri (0,s) = tri s) (φ : Chains X 2 →ₗ[ℤ] ℤ) (hφ : Closed φ)
    (c : Chains X 2) (hc : bd X 1 c = 0) : φ (sliceOp G 1 c) = φ c := by
  have H := congrArg φ (LinearMap.congr_fun (prism_formula h) c)
  have h0 : sliceOp G 0 = LinearMap.id := by
    apply chainMap_ext
    intro tri
    rw [sliceOp, chainLift_simplex, LinearMap.id_apply]
    exact congrArg _ (ContinuousMap.ext (h₀ tri))
  simp only [LinearMap.comp_apply, hφ, LinearMap.sub_apply, h0, hc, map_zero, sub_zero,
    LinearMap.id_apply, map_sub] at H
  exact sub_eq_zero.mp H.symm

/-- A cocycle that detects a two-cycle in a simply connected space detects the
difference of one based triangle and the constant triangle. -/
private theorem detects_triangle {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) (φ : Chains X 2 →ₗ[ℤ] ℤ) (hφ : Closed φ)
    (c : Chains X 2) (hc : bd X 1 c = 0) (hne : φ c ≠ 0) :
    ∃ tri : BasedTriangle x, φ (simplexChain X 2 tri.val) ≠
      φ (simplexChain X 2 (ContinuousMap.const _ x)) := by
  let F := ThirdHurewicz.composeSimplexHomotopies (vertexStraighteningHomotopy x 1)
    (edgeStraighteningHomotopy x) (vertexStraighteningHomotopy_zero x 1)
    (edgeStraighteningHomotopy_zero x)
  let G := ThirdHurewicz.vertexEdgeTriangleHomotopy x
  have hFG : FaceCompatibleHomotopies 1 F G :=
    ThirdHurewicz.composeSimplexHomotopies_face _ _ _ _ _ _ _ _
      (vertexStraighteningHomotopy_face x 1) (triangleEdgeStraighteningHomotopy_face x)
  have he := eval_prism hFG (ThirdHurewicz.vertexEdgeTriangleHomotopy_zero x) φ hφ c hc
  by_contra! h
  let a := φ (simplexChain X 2 (ContinuousMap.const _ x))
  let ψ := chainLift X 1 fun _ ↦ a
  have hh : φ.comp (sliceOp G 1) = ψ.comp (bd X 1) := by
    apply chainMap_ext
    intro tri
    have htri : timeSlice (G tri) 1 = (normalizedTriangle x tri).val :=
      ThirdHurewicz.timeSlice_composeSimplexHomotopies_one _ _ _ _ _
    simp only [LinearMap.comp_apply, sliceOp, chainLift_simplex, htri, h, ψ, bd]
    rw [boundaryTwo_simplex]
    simp only [map_add, map_sub, chainLift_simplex, sub_self, zero_add, a]
  exact hne (he.symm.trans ((LinearMap.congr_fun hh c).trans (by simp [hc])))

end
end Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel
