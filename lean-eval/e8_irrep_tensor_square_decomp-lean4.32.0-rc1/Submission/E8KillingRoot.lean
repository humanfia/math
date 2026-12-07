import Submission.AdjointHighestWeight
import Submission.GeckAdjoint

namespace Submission.E8Killing

open RootPairing RootPairing.GeckConstruction
open Submission.E8Complex Submission.E8HighestWeight Submission.GeckAdjoint

noncomputable section

abbrev H := e8Basis.cartan

noncomputable def rootSystemEquiv :
    E8Complex.e8Pairing.Equiv (LieAlgebra.IsKilling.rootSystem H) :=
  RootPairing.GeckConstruction.equivRootSystem E8Complex.simpleBase

noncomputable def rootIndexEquiv : E8RootSystem.Index ≃ H.root :=
  rootSystemEquiv.toHom.indexEquiv

noncomputable def rootWeight (a : E8RootSystem.Index) :
    LieModule.Weight ℂ H GeckLie :=
  (rootIndexEquiv a : H.root)

set_option maxHeartbeats 0 in
theorem rootSystemEquiv_root (a : E8RootSystem.Index) :
    rootSystemEquiv.toHom.weightMap (E8Complex.e8Pairing.root a) =
      (LieAlgebra.IsKilling.rootSystem H).root (rootIndexEquiv a) := by
  exact RootPairing.Hom.root_weightMap_apply _ _ a rootSystemEquiv.toHom

set_option maxHeartbeats 0 in
theorem rootIndexEquiv_simple (i : E8Complex.simpleBase.support) :
    rootIndexEquiv (i : E8RootSystem.Index) =
      ((e8Basis.baseSupportEquiv i).1 : H.root) := by
  let Q := LieAlgebra.IsKilling.rootSystem H
  have hmap : rootSystemEquiv.toHom.weightMap
      (E8Complex.e8Pairing.root (i : E8RootSystem.Index)) =
      Q.root ((e8Basis.baseSupportEquiv i).1) := by
    change (E8Complex.simpleBase.toWeightBasis.equiv e8Basis.base.toWeightBasis
      e8Basis.baseSupportEquiv)
        (E8Complex.e8Pairing.root (i : E8RootSystem.Index)) = _
    rw [← E8Complex.simpleBase.toWeightBasis_apply
      (P := E8Complex.e8Pairing) i]
    rw [Module.Basis.equiv_apply]
    rw [e8Basis.base.toWeightBasis_apply]
  apply Q.root.injective
  calc
    Q.root (rootIndexEquiv (i : E8RootSystem.Index)) =
        rootSystemEquiv.toHom.weightMap
          (E8Complex.e8Pairing.root (i : E8RootSystem.Index)) :=
      (RootPairing.Hom.root_weightMap_apply _ _ _ rootSystemEquiv.toHom).symm
    _ = Q.root ((e8Basis.baseSupportEquiv i).1) := hmap

theorem coroot_rootWeight_simple (i : E8Complex.simpleBase.support) :
    LieAlgebra.IsKilling.coroot (rootWeight (i : E8RootSystem.Index)) =
      e8Basis.h' i := by
  rw [rootWeight, rootIndexEquiv_simple]
  exact e8Basis.coroot_eq_h' i

set_option maxHeartbeats 0 in
theorem coweightMap_h'_simple (i : E8Complex.simpleBase.support) :
    rootSystemEquiv.toHom.coweightMap (e8Basis.h' i) =
      E8Complex.e8Pairing.coroot (i : E8RootSystem.Index) := by
  let Q := LieAlgebra.IsKilling.rootSystem H
  have h := RootPairing.Hom.coroot_coweightMap_apply
    E8Complex.e8Pairing Q (rootIndexEquiv (i : E8RootSystem.Index))
      rootSystemEquiv.toHom
  rw [show Q.coroot (rootIndexEquiv (i : E8RootSystem.Index)) =
      LieAlgebra.IsKilling.coroot (rootWeight (i : E8RootSystem.Index)) by rfl,
    coroot_rootWeight_simple] at h
  simpa [rootIndexEquiv] using h

set_option maxHeartbeats 0 in
theorem rootWeight_h'_simple (a : E8RootSystem.Index)
    (i : E8Complex.simpleBase.support) :
    rootWeight a (e8Basis.h' i) = E8Complex.e8Pairing.pairing a i := by
  let Q := LieAlgebra.IsKilling.rootSystem H
  have ht := RootPairing.Hom.weight_coweight_transpose_apply
    E8Complex.e8Pairing Q (e8Basis.h' i) rootSystemEquiv.toHom
  have ha := LinearMap.congr_fun ht (E8Complex.e8Pairing.root a)
  rw [coweightMap_h'_simple] at ha
  change Q.toLinearMap
      (rootSystemEquiv.toHom.weightMap (E8Complex.e8Pairing.root a))
        (e8Basis.h' i) =
    E8Complex.e8Pairing.toLinearMap (E8Complex.e8Pairing.root a)
      (E8Complex.e8Pairing.coroot i) at ha
  rw [rootSystemEquiv_root] at ha
  change rootWeight a (e8Basis.h' i) = E8Complex.e8Pairing.pairing a i at ha
  exact ha

theorem pairing_simple_simple (i j : Fin 8) :
    E8Complex.e8Pairing.pairing
        (E8RootSystem.simple j) (E8RootSystem.simple i) =
      (CartanMatrix.E₈ i j : ℂ) := by
  calc
    E8Complex.e8Pairing.pairing
        (E8RootSystem.simple j) (E8RootSystem.simple i) =
        (E8Complex.simpleBase.cartanMatrix
          (E8Complex.simpleEquiv j) (E8Complex.simpleEquiv i) : ℂ) := by
      simpa using (RootPairing.Base.algebraMap_cartanMatrixIn_apply ℤ
        E8Complex.simpleBase (E8Complex.simpleEquiv j)
          (E8Complex.simpleEquiv i)).symm
    _ = (CartanMatrix.E₈ i j : ℂ) := by
      exact_mod_cast E8Complex.simpleBase_cartan i j

end

end Submission.E8Killing
