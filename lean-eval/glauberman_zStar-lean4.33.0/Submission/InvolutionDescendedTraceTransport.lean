import Submission.InvolutionOrdinaryProjectorExpansion

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] concreteTraceLiftFractionAlgebra
  concreteTraceLiftFractionModule concreteTraceLiftStableComplementAddCommGroup

theorem stableLatticeScalarExtensionEquiv_conj_groupAlgebraAction
    {R K V G : Type} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (a : MonoidAlgebra R G) :
    (stableLatticeScalarExtensionEquiv ρ L).conj
        ((stableLatticeGroupAlgebraAction ρ L a).baseChange K) =
      representationGroupAlgebraActionOf (linearEquivRepresentation ρ)
        (MonoidAlgebra.mapRingHom G (algebraMap R K) a) := by
  rw [← stableLatticeReduction_groupAlgebraAction_eq_baseChange]
  apply LinearMap.ext
  intro x
  induction a using MonoidAlgebra.induction_on with
  | of g =>
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single,
        map_one, representationGroupAlgebraActionOf,
        Representation.asAlgebraHom_single, one_smul]
      change stableLatticeScalarExtensionEquiv ρ L
          (stableLatticeReductionEndRepresentation (k := K) ρ L g
            ((stableLatticeScalarExtensionEquiv ρ L).symm x)) = ρ g x
      calc
        stableLatticeScalarExtensionEquiv ρ L
            (stableLatticeReductionEndRepresentation (k := K) ρ L g
              ((stableLatticeScalarExtensionEquiv ρ L).symm x)) =
          stableLatticeScalarExtensionEquiv ρ L
            (stableLatticeReductionRepresentation (k := K) ρ L g
              ((stableLatticeScalarExtensionEquiv ρ L).symm x)) := rfl
        _ = ρ g (stableLatticeScalarExtensionEquiv ρ L
              ((stableLatticeScalarExtensionEquiv ρ L).symm x)) :=
          stableLatticeScalarExtensionEquiv_intertwines ρ L g _
        _ = ρ g x := by simp
  | add left right hleft hright =>
      simp only [map_add, LinearMap.add_apply, hleft, hright]
  | smul r element helement =>
      have hmap : MonoidAlgebra.mapRingHom G (algebraMap R K)
          (r • element) = algebraMap R K r •
            MonoidAlgebra.mapRingHom G (algebraMap R K) element := by
        ext g
        simp [Algebra.smul_def]
      rw [hmap, map_smul, map_smul, map_smul,
        LinearMap.smul_apply, LinearMap.smul_apply]
      exact congrArg (fun y ↦ algebraMap R K r • y) helement

set_option maxHeartbeats 2000000 in
theorem ordinaryCentralizerDescended_complement_product_trace_eq_zero
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g)) :
    LinearMap.trace (OrdinaryRepresentationField χ) (OrdinaryDescendedSpace χ)
        (representationGroupAlgebraActionOf
          (linearEquivRepresentation
            ((ordinaryDescendedRepresentation χ).comp
              (Subgroup.centralizer ({t} : Set G)).subtype))
          (MonoidAlgebra.mapRingHom
            (Subgroup.centralizer ({t} : Set G))
            (algebraMap (OrdinaryCoefficientRing χ)
              (OrdinaryRepresentationField χ))
            (MonoidAlgebra.single
                (ordinaryInvolutionCentralizerElement t * g) 1 *
              (1 - ordinaryInvolutionCoefficientBlockFilter χ t hQ)))) = 0 := by
  let ρ := (ordinaryDescendedRepresentation χ).comp
    (Subgroup.centralizer ({t} : Set G)).subtype
  let L := ordinaryCentralizerStableLattice χ t
  let c := ordinaryInvolutionCentralizerElement t
  let a : MonoidAlgebra (OrdinaryCoefficientRing χ)
      (Subgroup.centralizer ({t} : Set G)) :=
    MonoidAlgebra.single (c * g) 1 *
      (1 - ordinaryInvolutionCoefficientBlockFilter χ t hQ)
  let A := ordinaryCentralizerStableGroupAlgebraAction χ t
    (MonoidAlgebra.single (c * g) 1)
  let P := ordinaryCentralizerStableBlockComplementAction χ t hQ
  have hstable : stableLatticeGroupAlgebraAction ρ L a = A * P := by
    exact map_mul (stableLatticeGroupAlgebraAction ρ L)
      (MonoidAlgebra.single (c * g) 1)
      (1 - ordinaryInvolutionCoefficientBlockFilter χ t hQ)
  have hbase :
      (stableLatticeGroupAlgebraAction ρ L a).baseChange
          (OrdinaryRepresentationField χ) =
        A.baseChange (OrdinaryRepresentationField χ) *
          P.baseChange (OrdinaryRepresentationField χ) := by
    calc
      (stableLatticeGroupAlgebraAction ρ L a).baseChange
          (OrdinaryRepresentationField χ) =
        (A * P).baseChange (OrdinaryRepresentationField χ) := congrArg
          (fun B : Module.End (OrdinaryCoefficientRing χ) L.carrier ↦
            B.baseChange (OrdinaryRepresentationField χ)) hstable
      _ = A.baseChange (OrdinaryRepresentationField χ) *
          P.baseChange (OrdinaryRepresentationField χ) :=
        LinearMap.baseChange_comp P A
  have hprojected :=
    ordinaryCentralizerStableBlockComplement_ambient_projected_trace_eq_zero
      χ t ht2 hQ g hg
  have hstableTrace :
      LinearMap.trace (OrdinaryRepresentationField χ)
          (TensorProduct (OrdinaryCoefficientRing χ)
            (OrdinaryRepresentationField χ) L.carrier)
          ((stableLatticeGroupAlgebraAction ρ L a).baseChange
            (OrdinaryRepresentationField χ)) = 0 := by
    calc
      LinearMap.trace (OrdinaryRepresentationField χ)
          (TensorProduct (OrdinaryCoefficientRing χ)
            (OrdinaryRepresentationField χ) L.carrier)
          ((stableLatticeGroupAlgebraAction ρ L a).baseChange
            (OrdinaryRepresentationField χ)) =
        LinearMap.trace (OrdinaryRepresentationField χ)
          (TensorProduct (OrdinaryCoefficientRing χ)
            (OrdinaryRepresentationField χ) L.carrier)
          (A.baseChange (OrdinaryRepresentationField χ) *
            P.baseChange (OrdinaryRepresentationField χ)) := congrArg
              (LinearMap.trace (OrdinaryRepresentationField χ)
                (TensorProduct (OrdinaryCoefficientRing χ)
                  (OrdinaryRepresentationField χ) L.carrier)) hbase
      _ = 0 := hprojected
  let E := stableLatticeScalarExtensionEquiv ρ L
  let descendedAction := representationGroupAlgebraActionOf
    (linearEquivRepresentation ρ)
    (MonoidAlgebra.mapRingHom
      (Subgroup.centralizer ({t} : Set G))
      (algebraMap (OrdinaryCoefficientRing χ)
        (OrdinaryRepresentationField χ)) a)
  have hconj : E.conj
      ((stableLatticeGroupAlgebraAction ρ L a).baseChange
        (OrdinaryRepresentationField χ)) = descendedAction :=
    stableLatticeScalarExtensionEquiv_conj_groupAlgebraAction ρ L a
  calc
    LinearMap.trace (OrdinaryRepresentationField χ) (OrdinaryDescendedSpace χ)
        descendedAction =
      LinearMap.trace (OrdinaryRepresentationField χ) (OrdinaryDescendedSpace χ)
        (E.conj ((stableLatticeGroupAlgebraAction ρ L a).baseChange
          (OrdinaryRepresentationField χ))) := congrArg
            (LinearMap.trace (OrdinaryRepresentationField χ)
              (OrdinaryDescendedSpace χ)) hconj.symm
    _ = LinearMap.trace (OrdinaryRepresentationField χ)
        (TensorProduct (OrdinaryCoefficientRing χ)
          (OrdinaryRepresentationField χ) L.carrier)
        ((stableLatticeGroupAlgebraAction ρ L a).baseChange
          (OrdinaryRepresentationField χ)) :=
      LinearMap.trace_conj' _ E
    _ = 0 := hstableTrace

end

end Submission
