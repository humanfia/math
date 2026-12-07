import Submission.OrdinaryLatticeReduction
import Mathlib.LinearAlgebra.Charpoly.BaseChange

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

open Polynomial

universe u v

noncomputable def stableLatticeIntegralCharpoly
    {R K V : Type u} {G : Type v} [CommRing R] [Nontrivial R]
    [Field K] [Algebra R K] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (g : G) : R[X] := by
  letI : Module.Finite R L.carrier := Module.Finite.iff_fg.mpr L.fg
  letI : Module.Free R L.carrier := L.free
  exact LinearMap.charpoly (stableLatticeRepresentation ρ L g).toLinearMap

noncomputable def stableLatticeFieldCharpoly
    {R K k V : Type u} {G : Type v} [CommRing R] [Nontrivial R]
    [Field K] [Field k] [Algebra R K] [Algebra R k] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (g : G) : k[X] := by
  letI : Module.Finite R L.carrier := Module.Finite.iff_fg.mpr L.fg
  letI : Module.Free R L.carrier := L.free
  let basis := Module.Free.chooseBasis R L.carrier
  letI : Finite (Module.Free.ChooseBasisIndex R L.carrier) :=
    Module.Finite.finite_basis basis
  letI : Module.Finite k (TensorProduct R k L.carrier) :=
    Module.Finite.of_basis (basis.baseChange k)
  exact LinearMap.charpoly
    (stableLatticeReductionEndRepresentation (k := k) ρ L g)

theorem stableLatticeFieldCharpoly_eq_map
    {R K k V : Type u} {G : Type v} [CommRing R] [Nontrivial R]
    [Field K] [Field k] [Algebra R K] [Algebra R k] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (g : G) :
    stableLatticeFieldCharpoly (k := k) ρ L g =
      (stableLatticeIntegralCharpoly ρ L g).map (algebraMap R k) := by
  letI : Module.Finite R L.carrier := Module.Finite.iff_fg.mpr L.fg
  letI : Module.Free R L.carrier := L.free
  let basis := Module.Free.chooseBasis R L.carrier
  letI : Finite (Module.Free.ChooseBasisIndex R L.carrier) :=
    Module.Finite.finite_basis basis
  letI : Module.Finite k (TensorProduct R k L.carrier) :=
    Module.Finite.of_basis (basis.baseChange k)
  change LinearMap.charpoly
      ((stableLatticeRepresentation ρ L g).toLinearMap.baseChange k) =
    (LinearMap.charpoly
      (stableLatticeRepresentation ρ L g).toLinearMap).map (algebraMap R k)
  exact LinearMap.charpoly_baseChange _ _

theorem ordinaryReducedRepresentation_charpoly
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) (g : G) :
    LinearMap.charpoly (FDRep.ρ (ordinaryReducedRepresentation χ) g) =
      (stableLatticeIntegralCharpoly (ordinaryDescendedRepresentation χ)
        (ordinaryStableLattice χ) g).map
          (algebraMap (OrdinaryCoefficientRing χ) BrauerField) := by
  rw [ordinaryReducedRepresentation_rho]
  exact stableLatticeFieldCharpoly_eq_map _ _ _

end

end Submission
