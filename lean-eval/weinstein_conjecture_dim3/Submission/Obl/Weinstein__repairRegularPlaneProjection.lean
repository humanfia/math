import ChallengeDeps
import Submission.Obl.Weinstein__repairRegularPlaneProjection.Assembly
import Submission.Obl.Weinstein__repairRegularPlaneProjection.Region

open Set Function
open scoped Manifold ContDiff
open Submission.Obl.Weinstein__repairRegularPlaneProjection

theorem Submission.Weinstein.repairRegularPlaneProjection : ∀ (X : Type*) [TopologicalSpace X] [ChartedSpace (Fin 2 → ℝ) X] [IsManifold (modelWithCornersSelf ℝ (Fin 2 → ℝ)) ((⊤ : ENat) : WithTop ENat) X] [T2Space X] [CompactSpace X], ∀ (B : (x : X) → TangentSpace (modelWithCornersSelf ℝ (Fin 2 → ℝ)) x →ₗ[ℝ] (Fin 4 → ℝ)), (∀ x : X, Function.Injective (B x)) → ContMDiff (modelWithCornersSelf ℝ (Fin 2 → ℝ)).tangent (modelWithCornersSelf ℝ (Fin 4 → ℝ)) ((⊤ : ENat) : WithTop ENat) (fun p : TangentBundle (modelWithCornersSelf ℝ (Fin 2 → ℝ)) X => B p.1 p.2) → ∀ v : Fin 4 → ℝ, v ≠ 0 → (∀ p : TangentBundle (modelWithCornersSelf ℝ (Fin 2 → ℝ)) X, (fun p : TangentBundle (modelWithCornersSelf ℝ (Fin 2 → ℝ)) X => B p.1 p.2) p = v → Function.Surjective (mfderiv (modelWithCornersSelf ℝ (Fin 2 → ℝ)).tangent (modelWithCornersSelf ℝ (Fin 4 → ℝ)) (fun p : TangentBundle (modelWithCornersSelf ℝ (Fin 2 → ℝ)) X => B p.1 p.2) p)) → ({x : X | ∃ u : TangentSpace (modelWithCornersSelf ℝ (Fin 2 → ℝ)) x, B x u = v}).Finite → ∀ U : Set X, IsOpen U → ({x : X | ∃ u : TangentSpace (modelWithCornersSelf ℝ (Fin 2 → ℝ)) x, B x u = v}) ⊆ U → (∀ x ∈ U, Even (Set.ncard (connectedComponentIn U x ∩ ({x : X | ∃ u : TangentSpace (modelWithCornersSelf ℝ (Fin 2 → ℝ)) x, B x u = v})))) → ∀ L : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ), (∀ w, L w = 0 ↔ w ∈ Submodule.span ℝ ({v} : Set (Fin 4 → ℝ))) → ∃ a : (x : X) → TangentSpace (modelWithCornersSelf ℝ (Fin 2 → ℝ)) x →ₗ[ℝ] (Fin 3 → ℝ), Continuous (fun p : TangentBundle (modelWithCornersSelf ℝ (Fin 2 → ℝ)) X => a p.1 p.2) ∧ (∀ x : X, Function.Injective (a x)) ∧ ∀ x ∉ U, a x = L.toLinearMap.comp (B x) := by
  intro X _ _ _ _ _ B hB hs v hv hr hf U hU hDU he L hL
  let A : Field X 3 := fun x => L.toLinearMap.comp (B x)
  have hd : defects A = {x : X | ∃ u, B x u = v} := projection_defects hv L hL B hB
  have hAt : ContMDiff J.tangent 𝓘(ℝ, Space) ∞ (evalField A) :=
    L.contDiff.contMDiff.comp hs
  have hfin : (defects A).Finite := hd.symm ▸ hf
  have hin : defects A ⊆ U := hd.symm ▸ hDU
  apply assemble_component_repairs A hAt.continuous hfin hin
  intro x hx
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace Plane X
  apply repair_component A hAt (projection_nonzero hv L hL B hB) (projection_regular hv L hL B hB hs hr)
    hU.connectedComponentIn isPreconnected_connectedComponentIn
    ⟨x, mem_connectedComponentIn (hin hx)⟩ (hfin.subset inter_subset_right)
  rw [hd]
  exact he x (hin hx)
