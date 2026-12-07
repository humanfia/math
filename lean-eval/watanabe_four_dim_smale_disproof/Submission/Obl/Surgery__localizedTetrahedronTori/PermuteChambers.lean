-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/PermuteChambers.lean.
-- Adapted from LOT o003/x0008, 11ad1df, Submission/Obl/Disk__nontrivialFundamentalGroup/PermuteChambers.lean.
import Mathlib
import Submission.Obl.Surgery__localizedTetrahedronTori.SwitchSupport

/-!
# Relabelling the cut-torus integral

The coordinate and edge orders below are those of the integrated
`Submission.Lib.TetrahedronLocalization.Relabelling`. The relabelling argument
there applies to a based propagator. Here only pair exchange on the square
is assumed, so the cut-torus seams and surgery coordinates can be arbitrary.
-/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.SwitchSupport

open Submission.Lib.TetrahedronIntegral Submission.Lib.DiskGraphForms
open Submission.Lib.TetrahedronLocalization Submission.Lib.TetrahedronTorus
open Submission.Lib.TetrahedronGraphs
open Equiv Function MeasureTheory Set
open private coordinatePerm coordinatePerm_sign edgePerm edgePerm_endpoints firstVertex lastVertex
  reversePair differentiable_projection pull_comp relabel_frame evaluateEdges_relabel
  from Submission.Lib.TetrahedronLocalization.Relabelling
open private preimage_chamber chamber_pairwise from Submission.Lib.TetrahedronLocalization.Chambers

noncomputable section

def SymmetricOnSquare (A : ThreeForm PolarChart) : Prop :=
  ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    pull (fun w : PairChart ↦ (w.1,w.2.swap)) (interior A) z = interior A z

private theorem permuted_pull {A : ThreeForm PolarChart} (hA : SymmetricOnSquare A) (π : Perm (Fin 4))
    {z : Total} (hz : z ∈ configurations) (i : Fin 6) :
    (pull (edgeProjection i) (interior A) (relabelVertices π z)).compContinuousLinearMap
      (relabelVertices π).toContinuousLinearEquiv.toContinuousLinearMap =
      pull (edgeProjection (edgePerm π i)) (interior A) z := by
  let L := (relabelVertices π).toContinuousLinearEquiv.toContinuousLinearMap
  let j := edgePerm π i
  have hc := pull_comp (g := L) (x := z) (differentiable_projection i _) L.differentiableAt (interior A)
  rw [L.fderiv] at hc
  refine hc.symm.trans ?_
  have he (u : Total) : edgeProjection i (L u) =
      (parameter u,vertex u (π (firstVertex i)),vertex u (π (lastVertex i))) := by
    change (parameter (relabelVertices π u),vertex (relabelVertices π u) (firstVertex i),
      vertex (relabelVertices π u) (lastVertex i)) = _
    rw [parameter_relabelVertices,vertex_relabelVertices,vertex_relabelVertices]
  obtain h | h := edgePerm_endpoints π i
  · have hf : edgeProjection i ∘ L = edgeProjection j := funext (fun u ↦
      (he u).trans (congrArg (fun t : Fin 4 × Fin 4 ↦ (parameter u,vertex u t.1,vertex u t.2)) h))
    rw [hf]
  · have hf : edgeProjection i ∘ L = reversePair ∘ edgeProjection j := funext (fun u ↦
      (he u).trans (congrArg (fun t : Fin 4 × Fin 4 ↦ (parameter u,vertex u t.1,vertex u t.2)) h))
    have hd : (edgeProjection j z).2.1 ≠ (edgeProjection j z).2.2 := by
      apply hz.2.ne
      exact (by decide : ∀ k, firstVertex k ≠ lastVertex k) j
    rw [hf,pull_comp (by delta reversePair Prod.swap; fun_prop) (differentiable_projection j z),
      show pull reversePair (interior A) (edgeProjection j z) = _ from hA _ hz.1 hd]
    rfl

theorem density_permuted {A : ThreeForm PolarChart} (hA : SymmetricOnSquare A) (π : Perm (Fin 4))
    {z : Total} (hz : z ∈ configurations) : density A (relabelVertices π z) = density A z := by
  let σ : Perm (Fin 6 × Fin 3) := finProdFinEquiv.symm.permCongr (coordinatePerm π).symm
  unfold density
  apply evaluateEdges_relabel π _ σ (by simp [σ,coordinatePerm_sign])
  · exact funext (relabel_frame π)
  · exact funext (permuted_pull hA π hz)

theorem integral_permuted {A : ThreeForm PolarChart} (hA : SymmetricOnSquare A) (U : Regions) (π : Perm (Fin 4)) :
    (∫ z in chamber U.piece π, density A z) = ∫ z in chamber U.piece 1, density A z := by
  have he := (relabelVertices π).measurePreserving.setIntegral_preimage_emb
    (relabelVertices π).toHomeomorph.measurableEmbedding (density A) (chamber U.piece π)
  rw [preimage_chamber] at he
  exact he.symm.trans (setIntegral_congr_fun (measurableSet_chamber U.measurable 1)
    (fun _ hz ↦ density_permuted hA π hz.1))

theorem integral_allPieces_symmetric {A : ThreeForm PolarChart} (hA : SymmetricOnSquare A) (U : Regions)
    (hi : IntegrableOn (density A) (allPieces U.piece)) :
    (∫ z in allPieces U.piece, density A z) = 24 * ∫ z in chamber U.piece 1, density A z := by
  have hd : Pairwise (onFun Disjoint U.piece) := fun {i j} ↦ U.disjoint i j
  rw [allPieces_eq_union hd] at hi ⊢
  rw [integral_iUnion_fintype (measurableSet_chamber U.measurable) (chamber_pairwise hd)
    (fun π ↦ hi.mono_set (subset_iUnion _ π))]
  simp only [integral_permuted hA U,Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  norm_num [Nat.factorial]


end
end Submission.Obl.Surgery__localizedTetrahedronTori.SwitchSupport
