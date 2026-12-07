import Submission.E8Killing

namespace Submission.E8FreudenthalScratch

open LieAlgebra LieModule RootPairing
open Submission.E8Complex Submission.E8HighestWeight Submission.E8Killing
open Submission.GeckAdjoint

noncomputable section

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan

local notation "B" => killingForm ℂ L

noncomputable def rootCoroot (a : E8RootSystem.Index) : H :=
  LieAlgebra.IsKilling.coroot (K := ℂ) (L := L) (H := H) (rootWeight a)

theorem e8Coroot_eq_sum_simple (a : E8RootSystem.Index) :
    E8Complex.e8Pairing.coroot a =
      ∑ i : Fin 8, (E8RootSystem.simpleCoeff a i : ℂ) •
        E8Complex.e8Pairing.coroot (E8RootSystem.simple i) := by
  ext k
  change (1 / 4 : ℂ) * (E8RootSystem.latticeRoot a k : ℂ) =
    ∑ i : Fin 8, (E8RootSystem.simpleCoeff a i : ℂ) *
      ((1 / 4 : ℂ) *
        (E8RootSystem.latticeRoot (E8RootSystem.simple i) k : ℂ))
  rw [E8RootSystem.simpleCoeff_reconstruct]
  push_cast
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (Finset.sum_mul Finset.univ
      (fun i : Fin 8 =>
        (E8RootSystem.simpleCoeff a i : ℂ) *
          (E8RootSystem.latticeRoot (E8RootSystem.simple i) k : ℂ))
      (1 / 4 : ℂ))

set_option maxHeartbeats 0 in
theorem rootCoroot_eq_sum_simple (a : E8RootSystem.Index) :
    rootCoroot a =
      ∑ i : Fin 8, (E8RootSystem.simpleCoeff a i : ℂ) •
        E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i) := by
  let P := E8Complex.e8Pairing
  let Q := LieAlgebra.IsKilling.rootSystem H
  let f := rootSystemEquiv.toHom
  apply (RootPairing.Equiv.coweightEquiv P Q rootSystemEquiv).injective
  change f.coweightMap (rootCoroot a) =
    f.coweightMap
      (∑ i : Fin 8, (E8RootSystem.simpleCoeff a i : ℂ) •
        E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i))
  rw [map_sum]
  have hcoroot := RootPairing.Hom.coroot_coweightMap_apply
    P Q (rootIndexEquiv a) f
  change f.coweightMap (Q.coroot (rootIndexEquiv a)) = _
  rw [hcoroot]
  have hindex : f.indexEquiv.symm (rootIndexEquiv a) = a := by
    change rootIndexEquiv.symm (rootIndexEquiv a) = a
    exact rootIndexEquiv.symm_apply_apply a
  rw [hindex, e8Coroot_eq_sum_simple]
  apply Finset.sum_congr rfl
  intro i _
  rw [f.coweightMap.map_smul, coweightMap_h'_simple,
    E8Complex.simpleEquiv_apply]

end

end Submission.E8FreudenthalScratch
