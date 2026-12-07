import Submission.Lib.TetrahedronIntegral
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Vertex relabellings in the clutching chart

The two base coordinates are fixed. A permutation of the four vertices permutes
four-coordinate blocks, so preserves their orientation. On the edge forms the
only other signs come from permuting six odd-degree factors. The induced edge
permutation of a tetrahedron is even.
-/

namespace Submission.Lib.TetrahedronLocalization

open Equiv MeasureTheory
open Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronGraphs
open Submission.Lib.DiskGraphForms
open scoped ContDiff

noncomputable section

private def coordinates : Fin 2 ⊕ (Fin 4 × Fin 4) ≃ Fin 18 :=
  ((Equiv.refl (Fin 2)).sumCongr finProdFinEquiv).trans finSumFinEquiv

private def coordinatePerm (π : Perm (Fin 4)) : Perm (Fin 18) :=
  coordinates.permCongr ((Equiv.refl (Fin 2)).sumCongr (Equiv.prodCongrLeft fun _ : Fin 4 ↦ π))

/-- Relabel a configuration, putting the old vertex `π i` in position `i`. -/
def relabelVertices (π : Perm (Fin 4)) : Total ≃ₗᵢ[ℝ] Total :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (coordinatePerm π).symm

private theorem coordinatePerm_sign (π : Perm (Fin 4)) : Perm.sign (coordinatePerm π) = 1 := by
  simp [coordinatePerm, Perm.sign_prodCongrLeft, pow_succ]

private theorem coordinates_vertex (i j : Fin 4) :
    coordinates (Sum.inr (i, j)) = (⟨2 + 4 * i.val + j.val, by omega⟩ : Fin 18) := by
  apply Fin.ext
  change 2 + (j.val + 4 * i.val) = 2 + 4 * i.val + j.val
  omega

theorem parameter_relabelVertices (π : Perm (Fin 4)) (z : Total) :
    parameter (relabelVertices π z) = parameter z := by
  have h (i : Fin 2) : (relabelVertices π z) (coordinates (.inl i)) = z (coordinates (.inl i)) := by
    change z (coordinatePerm π (coordinates (.inl i))) = _
    rw [coordinatePerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  exact Prod.ext (h 0) (h 1)

theorem vertex_relabelVertices (π : Perm (Fin 4)) (z : Total) (i : Fin 4) :
    vertex (relabelVertices π z) i = vertex z (π i) := by
  apply PiLp.ext
  intro j
  change z (coordinatePerm π ⟨2 + 4 * i.val + j.val, _⟩) = z ⟨2 + 4 * (π i).val + j.val, _⟩
  rw [← coordinates_vertex i j, ← coordinates_vertex (π i) j, coordinatePerm,
    Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem relabelVertices_mem_configurations (π : Perm (Fin 4)) (z : Total) :
    relabelVertices π z ∈ configurations ↔ z ∈ configurations := by
  change parameter _ ∈ square ∧ Function.Injective (vertex _) ↔ _
  rw [parameter_relabelVertices]
  have he : vertex (relabelVertices π z) = vertex z ∘ π := funext (vertex_relabelVertices π z)
  rw [he, π.injective_comp]
  rfl

private def firstVertex : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
private def lastVertex : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

private theorem ordering_pair (i : Fin 6) : (ordering i).val = s(firstVertex i, lastVertex i) := by
  fin_cases i <;> rfl

private def edgePerm (π : Perm (Fin 4)) : Perm (Fin 6) :=
  ordering.symm.permCongr (onEdges π)

private theorem edgePerm_endpoints (π : Perm (Fin 4)) (i : Fin 6) :
    (π (firstVertex i), π (lastVertex i)) = (firstVertex (edgePerm π i), lastVertex (edgePerm π i)) ∨
      (π (firstVertex i), π (lastVertex i)) = (lastVertex (edgePerm π i), firstVertex (edgePerm π i)) := by
  apply Sym2.mk_eq_mk_iff.mp
  change s(π (firstVertex i), π (lastVertex i)) = s(firstVertex (edgePerm π i), lastVertex (edgePerm π i))
  rw [← ordering_pair]
  change _ = (ordering (ordering.symm (onEdges π (ordering i)))).val
  rw [Equiv.apply_symm_apply]
  change _ = (ordering i).val.map π
  rw [ordering_pair]
  rfl

private theorem differentiable_projection (i : Fin 6) : Differentiable ℝ (edgeProjection i) := by
  suffices h : ContDiff ℝ ∞ (edgeProjection i) from h.differentiable (by simp)
  delta edgeProjection parameter vertex
  fun_prop

private theorem pull_comp {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : X → Y} {f : Y → Z} {x : X} (hf : DifferentiableAt ℝ f (g x))
    (hg : DifferentiableAt ℝ g x) (η : ThreeForm Z) :
    pull (f ∘ g) η x = (pull f η (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
  delta pull
  rw [fderiv_comp x hf hg]
  rfl

private def reversePair (x : PairChart) : PairChart := (x.1, x.2.swap)

private theorem edge_pull_relabel {p : SmoothLoop} (w : Propagator p) (π : Perm (Fin 4))
    {z : Total} (hz : z ∈ configurations) (i : Fin 6) :
    (pull (edgeProjection i) (interior w.form) (relabelVertices π z)).compContinuousLinearMap
      (relabelVertices π).toContinuousLinearEquiv.toContinuousLinearMap =
    pull (edgeProjection (edgePerm π i)) (interior w.form) z := by
  let L := (relabelVertices π).toContinuousLinearEquiv.toContinuousLinearMap
  have h := pull_comp (g := L) (x := z) ((differentiable_projection i) _) L.differentiableAt (interior w.form)
  rw [L.fderiv] at h
  refine h.symm.trans ?_
  let j := edgePerm π i
  have eqPair (u : Total) : edgeProjection i (L u) =
      (parameter u, vertex u (π (firstVertex i)), vertex u (π (lastVertex i))) := by
    change (parameter (relabelVertices π u), vertex (relabelVertices π u) (firstVertex i),
      vertex (relabelVertices π u) (lastVertex i)) = _
    rw [parameter_relabelVertices, vertex_relabelVertices, vertex_relabelVertices]
  obtain hsame | hswap := edgePerm_endpoints π i
  · have he : edgeProjection i ∘ L = edgeProjection j := by
      funext u
      exact (eqPair u).trans (congrArg (fun ab : Fin 4 × Fin 4 ↦
        (parameter u, vertex u ab.1, vertex u ab.2)) hsame)
    rw [he]
  · have he : edgeProjection i ∘ L = reversePair ∘ edgeProjection j := by
      funext u
      exact (eqPair u).trans (congrArg (fun ab : Fin 4 × Fin 4 ↦
        (parameter u, vertex u ab.1, vertex u ab.2)) hswap)
    have hd : (edgeProjection j z).2.1 ≠ (edgeProjection j z).2.2 := by
      apply hz.2.ne
      change firstVertex j ≠ lastVertex j
      exact (by decide : ∀ k, firstVertex k ≠ lastVertex k) j
    rw [he, pull_comp (by delta reversePair Prod.swap; fun_prop) ((differentiable_projection j) z),
      show pull reversePair (interior w.form) (edgeProjection j z) = _ from w.symmetric _ hz.1 hd]
    rfl

private def coordinateFrame (i : Fin 6 × Fin 3) : Total :=
  EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i)

private theorem relabel_frame (π : Perm (Fin 4)) (i : Fin 6 × Fin 3) :
    relabelVertices π (coordinateFrame i) =
      coordinateFrame ((finProdFinEquiv.symm.permCongr (coordinatePerm π).symm) i) := by
  simp [coordinateFrame, relabelVertices, EuclideanSpace.basisFun_apply, Equiv.permCongr_apply]

private theorem wedge_relabel {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    (τ : Perm (Fin k)) (hτ : Perm.sign τ = 1) (L : P →L[ℝ] P)
    (a b : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ)
    (he : (fun i ↦ (a i).compContinuousLinearMap L) = b ∘ τ) :
    (edgeWedge a).compContinuousLinearMap L = edgeWedge b := by
  rw [← edgeWedge_pullback, he, edgeWedge_relabel, hτ, one_smul]

private theorem evaluateEdges_relabel (π : Perm (Fin 4))
    (v : Fin 6 × Fin 3 → Total) (σ : Perm (Fin 6 × Fin 3)) (hs : Perm.sign σ = 1)
    (hv : relabelVertices π ∘ v = v ∘ σ)
    (a b : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ)
    (he : (fun i ↦ (a i).compContinuousLinearMap
      (relabelVertices π).toContinuousLinearEquiv.toContinuousLinearMap) = b ∘ edgePerm π) :
    edgeWedge a v = edgeWedge b v := by
  let L := (relabelVertices π).toContinuousLinearEquiv.toContinuousLinearMap
  have hsign : Perm.sign (edgePerm π) = 1 := by simp [edgePerm, onEdges_sign]
  have hw := wedge_relabel _ hsign L a b he
  have evaluate (A B : Total [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ) (h : A.compContinuousLinearMap L = B) :
      A v = B v := by
    have hperm := A.toAlternatingMap.map_perm v σ
    rw [hs, one_smul] at hperm
    calc
      A v = A (v ∘ σ) := hperm.symm
      _ = A (L ∘ v) := congrArg A hv.symm
      _ = (A.compContinuousLinearMap L) v := rfl
      _ = B v := DFunLike.congr_fun h _
  exact evaluate (edgeWedge a) (edgeWedge b) hw

/-- The frozen scalar integrand is invariant under all 24 vertex permutations. -/
theorem density_relabelVertices {p : SmoothLoop} (w : Propagator p) (π : Perm (Fin 4))
    {z : Total} (hz : z ∈ configurations) :
    density w.form (relabelVertices π z) = density w.form z := by
  delta density
  let σ : Perm (Fin 6 × Fin 3) := finProdFinEquiv.symm.permCongr (coordinatePerm π).symm
  apply evaluateEdges_relabel π _ σ (by simp [σ, coordinatePerm_sign])
  · exact funext (relabel_frame π)
  · exact funext (edge_pull_relabel w π hz)

end

end Submission.Lib.TetrahedronLocalization
