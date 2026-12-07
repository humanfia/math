import Submission.BrauerWittBlockIdempotent

namespace Submission

noncomputable section

universe u v

noncomputable def linearEquivRepresentation
    {R V : Type u} {G : Type v} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V]
    (ρ : G →* (V ≃ₗ[R] V)) : Representation R G V :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ

noncomputable def representationGroupAlgebraAction
    {R : Type u} {G : Type v} [CommRing R] [Group G]
    (V : FDRep R G) :
    MonoidAlgebra R G →ₐ[R] Module.End R V :=
  Representation.asAlgebraHom (FDRep.ρ V)

noncomputable def representationGroupAlgebraActionOf
    {R V : Type u} {G : Type v} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) :
    MonoidAlgebra R G →ₐ[R] Module.End R V :=
  Representation.asAlgebraHom ρ

noncomputable def stableLatticeGroupAlgebraAction
    {R K V : Type u} {G : Type v} [CommRing R] [Field K]
    [Algebra R K] [Group G] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ) :
    MonoidAlgebra R G →ₐ[R] Module.End R L.carrier :=
  Representation.asAlgebraHom
    (linearEquivRepresentation (stableLatticeRepresentation ρ L))

@[simp]
theorem stableLatticeGroupAlgebraAction_of_apply
    {R K V : Type u} {G : Type v} [CommRing R] [Field K]
    [Algebra R K] [Group G] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (g : G) (x : L.carrier) :
    stableLatticeGroupAlgebraAction ρ L (MonoidAlgebra.of R G g) x =
      stableLatticeRepresentation ρ L g x := by
  unfold stableLatticeGroupAlgebraAction
  rw [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single]
  simp only [one_smul]
  rfl

private theorem monoidAlgebra_mapRingHom_smul
    {R k G : Type*} [CommRing R] [Field k] [Algebra R k] [Monoid G]
    (r : R) (a : MonoidAlgebra R G) :
    MonoidAlgebra.mapRingHom G (algebraMap R k) (r • a) =
      algebraMap R k r •
        MonoidAlgebra.mapRingHom G (algebraMap R k) a := by
  ext g
  simp [Algebra.smul_def]

theorem stableLatticeReduction_groupAlgebraAction_tmul
    {R K k V : Type u} {G : Type v} [CommRing R] [Nontrivial R]
    [Field K] [Field k] [Algebra R K] [Algebra R k] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (a : MonoidAlgebra R G) (b : k) (x : L.carrier) :
    representationGroupAlgebraActionOf
        (stableLatticeReductionEndRepresentation (k := k) ρ L)
        (MonoidAlgebra.mapRingHom G (algebraMap R k) a)
        (b ⊗ₜ[R] x) =
      b ⊗ₜ[R] stableLatticeGroupAlgebraAction ρ L a x := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single,
        map_one, representationGroupAlgebraActionOf,
        Representation.asAlgebraHom_single, one_smul]
      change stableLatticeReductionEndRepresentation (k := k) ρ L g
          (b ⊗ₜ[R] x) =
        b ⊗ₜ[R] stableLatticeGroupAlgebraAction ρ L
          (MonoidAlgebra.single g 1) x
      have hstable : stableLatticeGroupAlgebraAction ρ L
          (MonoidAlgebra.single g 1) x =
          stableLatticeRepresentation ρ L g x := by
        simpa only [MonoidAlgebra.of_apply] using
          stableLatticeGroupAlgebraAction_of_apply ρ L g x
      rw [hstable]
      exact stableLatticeReductionEndRepresentation_tmul ρ L g b x
  | add left right hleft hright =>
      rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        hleft, hright, TensorProduct.tmul_add]
  | smul r element helement =>
      rw [monoidAlgebra_mapRingHom_smul]
      rw [map_smul, LinearMap.smul_apply, helement]
      rw [map_smul, LinearMap.smul_apply]
      rw [TensorProduct.tmul_smul]
      change (algebraMap R k r * b) ⊗ₜ[R]
          stableLatticeGroupAlgebraAction ρ L element x =
        (r • b) ⊗ₜ[R]
          stableLatticeGroupAlgebraAction ρ L element x
      rw [Algebra.smul_def]

theorem stableLatticeReduction_groupAlgebraAction_eq_one
    {R K k V : Type u} {G : Type v} [CommRing R] [Nontrivial R]
    [Field K] [Field k] [Algebra R K] [Algebra R k] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (a : MonoidAlgebra R G)
    (haction : stableLatticeGroupAlgebraAction ρ L a = 1) :
    representationGroupAlgebraActionOf
        (stableLatticeReductionEndRepresentation (k := k) ρ L)
        (MonoidAlgebra.mapRingHom G (algebraMap R k) a) = 1 := by
  apply LinearMap.ext
  intro tensor
  change representationGroupAlgebraActionOf
      (stableLatticeReductionEndRepresentation (k := k) ρ L)
      (MonoidAlgebra.mapRingHom G (algebraMap R k) a) tensor = tensor
  induction tensor using TensorProduct.induction_on with
  | zero => simp
  | tmul b x =>
      rw [stableLatticeReduction_groupAlgebraAction_tmul]
      have hpoint := LinearMap.congr_fun haction x
      simpa using congrArg (fun y : L.carrier => b ⊗ₜ[R] y) hpoint
  | add left right hleft hright =>
      rw [map_add, hleft, hright]

theorem stableLatticeReductionFDRep_groupAlgebraAction_eq_one
    {R K k V : Type u} {G : Type v} [CommRing R] [Nontrivial R]
    [Field K] [Field k] [Algebra R K] [Algebra R k] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (a : MonoidAlgebra R G)
    (haction : stableLatticeGroupAlgebraAction ρ L a = 1) :
    representationGroupAlgebraAction
        (stableLatticeReductionFDRep (k := k) ρ L)
        (MonoidAlgebra.mapRingHom G (algebraMap R k) a) = 1 :=
  stableLatticeReduction_groupAlgebraAction_eq_one ρ L a haction

theorem representationGroupAlgebraAction_brauerIrrep
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    representationGroupAlgebraAction φ.rep =
      modularGroupAlgebraAction φ :=
  rfl

theorem representationGroupAlgebraAction_eq_modularRepresentationAction
    {G : Type*} [Group G] (V : FDRep BrauerField G) :
    representationGroupAlgebraAction V = modularRepresentationAction V :=
  rfl

end

end Submission
