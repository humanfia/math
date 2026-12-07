import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.FiberBasis
import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.FreeDescent
import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.Torsor
namespace Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
open TensorProduct Module
/-- A finite-dimensional commutative Hopf algebra over a field is free over
a Hopf subalgebra. Its kernel pair gives a free scalar extension, whose rank
is the dimension of the algebra of the kernel. -/
theorem finite_hopf_free_over_subalgebra (k B A : Type*) [Field k] [CommRing B] [CommRing A]
    [HopfAlgebra k B] [HopfAlgebra k A] [Module.Finite k B] [Module.Finite k A]
    (φ : B →ₐc[k] A) (hi : Function.Injective φ) :
    letI := φ.toAlgHom.toRingHom.toAlgebra
    Module.Free B A := by
  let := φ.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k B A := IsScalarTower.of_algebraMap_eq' φ.toAlgHom.comp_algebraMap.symm
  have := Module.Finite.of_restrictScalars_finite k B A
  have : IsArtinianRing B := isArtinian_of_tower k inferInstance
  have : Nontrivial A := (Bialgebra.counitAlgHom k A).toRingHom.domain_nontrivial
  let I := (RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom).map φ.toAlgHom.toRingHom
  obtain ⟨e⟩ := kernel_pair_algebra φ (fun _ ↦ rfl)
  let b := ((finBasis k (A ⧸ I)).baseChange A).map e.symm.toLinearEquiv
  exact free_of_residue_bases_of_baseChange hi b fun P ↦
    fiber_basis_of_integral_injection hi b P.asIdeal
end Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
