import Submission.LocalBrauerTwoAdicFilter

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite
local instance localBrauerStableFilterDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

universe u v

theorem stableLatticeGroupAlgebraAction_eq_zero_iff_ambient
    {R K V : Type u} {G : Type v} [CommRing R] [Field K]
    [Algebra R K] [Group G] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (a : MonoidAlgebra R G) :
    stableLatticeGroupAlgebraAction ρ L a = 0 ↔
      representationGroupAlgebraActionOf (linearEquivRepresentation ρ)
          (MonoidAlgebra.mapRingHom G (algebraMap R K) a) = 0 := by
  constructor
  · intro hstable
    apply LinearMap.ext
    intro vector
    have hmem : vector ∈ Submodule.span K (L.carrier : Set V) := by
      rw [L.span_eq_top]
      exact Submodule.mem_top
    refine Submodule.span_induction (p := fun x _ ↦
      representationGroupAlgebraActionOf (linearEquivRepresentation ρ)
          (MonoidAlgebra.mapRingHom G (algebraMap R K) a) x = 0)
      ?_ ?_ ?_ ?_ hmem
    · intro x hx
      let latticeElement : L.carrier := ⟨x, hx⟩
      have hlattice := LinearMap.congr_fun hstable latticeElement
      have hcoe := stableLatticeGroupAlgebraAction_coe ρ L a latticeElement
      simpa [latticeElement] using hcoe.symm.trans
        (congrArg Subtype.val hlattice)
    · simp
    · intro x y _ _ hx hy
      simp only [map_add, hx, hy, add_zero]
    · intro scalar x _ hx
      simp only [map_smul, hx, smul_zero]
  · intro hambient
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [stableLatticeGroupAlgebraAction_coe]
    exact LinearMap.congr_fun hambient (x : V)

theorem stableLatticeGroupAlgebraAction_eq_one_iff_ambient
    {R K V : Type u} {G : Type v} [CommRing R] [Field K]
    [Algebra R K] [Group G] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (a : MonoidAlgebra R G) :
    stableLatticeGroupAlgebraAction ρ L a = 1 ↔
      representationGroupAlgebraActionOf (linearEquivRepresentation ρ)
          (MonoidAlgebra.mapRingHom G (algebraMap R K) a) = 1 := by
  have hzero := stableLatticeGroupAlgebraAction_eq_zero_iff_ambient
    ρ L (a - 1)
  simpa only [map_sub, map_one, sub_eq_zero] using hzero

theorem representationAction_eq_zero_iff_of_toMatrix_map
    {R S V W ι : Type u} {G : Type v}
    [CommRing R] [CommRing S] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]
    [Fintype ι]
    (f : R →+* S) (hf : Function.Injective f)
    (ρ : Representation R G V) (σ : Representation S G W)
    (basisV : Module.Basis ι R V) (basisW : Module.Basis ι S W)
    (hmatrix : ∀ g,
      (LinearMap.toMatrix basisV basisV (ρ g)).map f =
        LinearMap.toMatrix basisW basisW (σ g))
    (a : MonoidAlgebra R G) :
    representationGroupAlgebraActionOf ρ a = 0 ↔
      representationGroupAlgebraActionOf σ
        (MonoidAlgebra.mapRingHom G f a) = 0 := by
  have htransport := representationGroupAlgebraActionOf_toMatrix_map
    f ρ σ basisV basisW hmatrix a
  constructor
  · intro hzero
    apply (LinearMap.toMatrix basisW basisW).injective
    rw [← htransport, hzero]
    simp
  · intro hzero
    apply (LinearMap.toMatrix basisV basisV).injective
    apply Matrix.map_injective hf
    calc
      ((LinearMap.toMatrix basisV basisV)
          (representationGroupAlgebraActionOf ρ a)).map f =
        (LinearMap.toMatrix basisW basisW)
          (representationGroupAlgebraActionOf σ
            (MonoidAlgebra.mapRingHom G f a)) := htransport
      _ = (LinearMap.toMatrix basisW basisW) 0 := by rw [hzero]
      _ = ((LinearMap.toMatrix basisV basisV) 0).map f := by simp

theorem representationAction_eq_one_iff_of_toMatrix_map
    {R S V W ι : Type u} {G : Type v}
    [CommRing R] [CommRing S] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]
    [Fintype ι]
    (f : R →+* S) (hf : Function.Injective f)
    (ρ : Representation R G V) (σ : Representation S G W)
    (basisV : Module.Basis ι R V) (basisW : Module.Basis ι S W)
    (hmatrix : ∀ g,
      (LinearMap.toMatrix basisV basisV (ρ g)).map f =
        LinearMap.toMatrix basisW basisW (σ g))
    (a : MonoidAlgebra R G) :
    representationGroupAlgebraActionOf ρ a = 1 ↔
      representationGroupAlgebraActionOf σ
        (MonoidAlgebra.mapRingHom G f a) = 1 := by
  have hzero := representationAction_eq_zero_iff_of_toMatrix_map
    f hf ρ σ basisV basisW hmatrix (a - 1)
  simpa only [map_sub, map_one, sub_eq_zero] using hzero

noncomputable def localOrdinaryCoefficientRingBlockFilter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (ψ : OrdinaryIrrep (Subgroup.centralizer (Q : Set G))) :
    MonoidAlgebra (OrdinaryCoefficientRing ψ)
      (Subgroup.centralizer (Q : Set G)) :=
  MonoidAlgebra.mapRingHom (Subgroup.centralizer (Q : Set G))
    (algebraMap BrauerWittRing (OrdinaryCoefficientRing ψ))
    (localBrauerWittBlockFilter Q hQ B)

private theorem localOrdinaryRepresentationFieldBlockFilter_map
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (ψ : OrdinaryIrrep (Subgroup.centralizer (Q : Set G))) :
    MonoidAlgebra.mapRingHom (Subgroup.centralizer (Q : Set G))
        (algebraMap (OrdinaryRepresentationField ψ) OrdinaryTwoAdicField)
        (MonoidAlgebra.mapRingHom (Subgroup.centralizer (Q : Set G))
          (algebraMap (OrdinaryCoefficientRing ψ)
            (OrdinaryRepresentationField ψ))
          (localOrdinaryCoefficientRingBlockFilter Q hQ B ψ)) =
      localBrauerTwoAdicBlockFilter Q hQ B := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  simp only [localBrauerTwoAdicBlockFilter,
    localOrdinaryCoefficientRingBlockFilter,
    MonoidAlgebra.coeff_mapRingHom]
  rw [← brauerRamifiedRing_algebraMap_witt
    (OrdinaryRepresentationField ψ)]
  calc
    algebraMap (OrdinaryRepresentationField ψ) OrdinaryTwoAdicField
        (algebraMap BrauerWittRing (OrdinaryRepresentationField ψ)
          ((localBrauerWittBlockFilter Q hQ B).coeff g)) =
      algebraMap (OrdinaryRepresentationField ψ) OrdinaryTwoAdicField
        (algebraMap BrauerWittFractionField (OrdinaryRepresentationField ψ)
          (algebraMap BrauerWittRing BrauerWittFractionField
            ((localBrauerWittBlockFilter Q hQ B).coeff g))) := by
              congr 1
    _ = algebraMap BrauerWittFractionField OrdinaryTwoAdicField
        (algebraMap BrauerWittRing BrauerWittFractionField
          ((localBrauerWittBlockFilter Q hQ B).coeff g)) := by
            exact (IsScalarTower.algebraMap_apply BrauerWittFractionField
              (OrdinaryRepresentationField ψ) OrdinaryTwoAdicField _).symm
    _ = algebraMap BrauerWittRing OrdinaryTwoAdicField
        ((localBrauerWittBlockFilter Q hQ B).coeff g) := by
          exact (IsScalarTower.algebraMap_apply BrauerWittRing
            BrauerWittFractionField OrdinaryTwoAdicField _).symm

theorem localBrauerTwoAdicBlockFilter_action_eq_zero_iff_stable
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (ψ : OrdinaryIrrep (Subgroup.centralizer (Q : Set G))) :
    ordinaryTwoAdicGroupAlgebraAction ψ
        (localBrauerTwoAdicBlockFilter Q hQ B) = 0 ↔
      stableLatticeGroupAlgebraAction
        (ordinaryDescendedRepresentation ψ) (ordinaryStableLattice ψ)
        (localOrdinaryCoefficientRingBlockFilter Q hQ B ψ) = 0 := by
  let E := OrdinaryRepresentationField ψ
  let A := OrdinaryTwoAdicField
  let aR := localOrdinaryCoefficientRingBlockFilter Q hQ B ψ
  let aE : MonoidAlgebra E (Subgroup.centralizer (Q : Set G)) :=
    MonoidAlgebra.mapRingHom (Subgroup.centralizer (Q : Set G))
      (algebraMap (OrdinaryCoefficientRing ψ) E) aR
  let aA : MonoidAlgebra A (Subgroup.centralizer (Q : Set G)) :=
    MonoidAlgebra.mapRingHom (Subgroup.centralizer (Q : Set G))
      (algebraMap E A) aE
  have haA : aA = localBrauerTwoAdicBlockFilter Q hQ B :=
    localOrdinaryRepresentationFieldBlockFilter_map Q hQ B ψ
  have hstableE := stableLatticeGroupAlgebraAction_eq_zero_iff_ambient
    (ordinaryDescendedRepresentation ψ) (ordinaryStableLattice ψ) aR
  have hEA := representationAction_eq_zero_iff_of_toMatrix_map
    (algebraMap E A) (algebraMap E A).injective
    (linearEquivRepresentation (ordinaryDescendedRepresentation ψ))
    (linearEquivRepresentation (ordinaryWittRepresentation ψ))
    (Pi.basisFun E (OrdinaryWittIndex ψ))
    (Pi.basisFun A (OrdinaryWittIndex ψ))
    (fun g ↦ by
      change (LinearMap.toMatrix
          (Pi.basisFun E (OrdinaryWittIndex ψ))
          (Pi.basisFun E (OrdinaryWittIndex ψ))
          (ordinaryDescendedRepresentation ψ g).toLinearMap).map
            (algebraMap E A) =
        LinearMap.toMatrix (Pi.basisFun A (OrdinaryWittIndex ψ))
          (Pi.basisFun A (OrdinaryWittIndex ψ))
          (ordinaryWittRepresentation ψ g).toLinearMap
      exact descendedRepresentation_toMatrix_map
        (ordinaryWittRepresentation ψ)
        (Pi.basisFun A (OrdinaryWittIndex ψ)) g)
    aE
  have hAC := representationAction_eq_zero_iff_of_toMatrix_map
    brauerWittAlgebraicClosureEquivComplex.toRingHom
    brauerWittAlgebraicClosureEquivComplex.injective
    (linearEquivRepresentation (ordinaryWittRepresentation ψ))
    (FDRep.ρ ψ.rep)
    (Pi.basisFun A (OrdinaryWittIndex ψ))
    (ordinaryComplexBasis ψ)
    (fun g ↦ by
      change (LinearMap.toMatrix
          (Pi.basisFun A (OrdinaryWittIndex ψ))
          (Pi.basisFun A (OrdinaryWittIndex ψ))
          (ordinaryWittRepresentation ψ g).toLinearMap).map
            brauerWittAlgebraicClosureEquivComplex.toRingHom =
        LinearMap.toMatrix (ordinaryComplexBasis ψ)
          (ordinaryComplexBasis ψ) (FDRep.ρ ψ.rep g)
      exact ordinaryWittRepresentation_matrix_compatible ψ g)
    aA
  change representationGroupAlgebraAction ψ.rep
      (ordinaryTwoAdicGroupAlgebraComplexification
        (Subgroup.centralizer (Q : Set G))
        (localBrauerTwoAdicBlockFilter Q hQ B)) = 0 ↔ _
  rw [← haA]
  exact hAC.symm.trans (hEA.symm.trans hstableE.symm)

theorem localBrauerTwoAdicBlockFilter_action_eq_one_iff_stable
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (ψ : OrdinaryIrrep (Subgroup.centralizer (Q : Set G))) :
    ordinaryTwoAdicGroupAlgebraAction ψ
        (localBrauerTwoAdicBlockFilter Q hQ B) = 1 ↔
      stableLatticeGroupAlgebraAction
        (ordinaryDescendedRepresentation ψ) (ordinaryStableLattice ψ)
        (localOrdinaryCoefficientRingBlockFilter Q hQ B ψ) = 1 := by
  let E := OrdinaryRepresentationField ψ
  let A := OrdinaryTwoAdicField
  let aR := localOrdinaryCoefficientRingBlockFilter Q hQ B ψ
  let aE : MonoidAlgebra E (Subgroup.centralizer (Q : Set G)) :=
    MonoidAlgebra.mapRingHom (Subgroup.centralizer (Q : Set G))
      (algebraMap (OrdinaryCoefficientRing ψ) E) aR
  let aA : MonoidAlgebra A (Subgroup.centralizer (Q : Set G)) :=
    MonoidAlgebra.mapRingHom (Subgroup.centralizer (Q : Set G))
      (algebraMap E A) aE
  have haA : aA = localBrauerTwoAdicBlockFilter Q hQ B :=
    localOrdinaryRepresentationFieldBlockFilter_map Q hQ B ψ
  have hstableE := stableLatticeGroupAlgebraAction_eq_one_iff_ambient
    (ordinaryDescendedRepresentation ψ) (ordinaryStableLattice ψ) aR
  have hEA := representationAction_eq_one_iff_of_toMatrix_map
    (algebraMap E A) (algebraMap E A).injective
    (linearEquivRepresentation (ordinaryDescendedRepresentation ψ))
    (linearEquivRepresentation (ordinaryWittRepresentation ψ))
    (Pi.basisFun E (OrdinaryWittIndex ψ))
    (Pi.basisFun A (OrdinaryWittIndex ψ))
    (fun g ↦ by
      change (LinearMap.toMatrix
          (Pi.basisFun E (OrdinaryWittIndex ψ))
          (Pi.basisFun E (OrdinaryWittIndex ψ))
          (ordinaryDescendedRepresentation ψ g).toLinearMap).map
            (algebraMap E A) =
        LinearMap.toMatrix (Pi.basisFun A (OrdinaryWittIndex ψ))
          (Pi.basisFun A (OrdinaryWittIndex ψ))
          (ordinaryWittRepresentation ψ g).toLinearMap
      exact descendedRepresentation_toMatrix_map
        (ordinaryWittRepresentation ψ)
        (Pi.basisFun A (OrdinaryWittIndex ψ)) g)
    aE
  have hAC := representationAction_eq_one_iff_of_toMatrix_map
    brauerWittAlgebraicClosureEquivComplex.toRingHom
    brauerWittAlgebraicClosureEquivComplex.injective
    (linearEquivRepresentation (ordinaryWittRepresentation ψ))
    (FDRep.ρ ψ.rep)
    (Pi.basisFun A (OrdinaryWittIndex ψ))
    (ordinaryComplexBasis ψ)
    (fun g ↦ by
      change (LinearMap.toMatrix
          (Pi.basisFun A (OrdinaryWittIndex ψ))
          (Pi.basisFun A (OrdinaryWittIndex ψ))
          (ordinaryWittRepresentation ψ g).toLinearMap).map
            brauerWittAlgebraicClosureEquivComplex.toRingHom =
        LinearMap.toMatrix (ordinaryComplexBasis ψ)
          (ordinaryComplexBasis ψ) (FDRep.ρ ψ.rep g)
      exact ordinaryWittRepresentation_matrix_compatible ψ g)
    aA
  change representationGroupAlgebraAction ψ.rep
      (ordinaryTwoAdicGroupAlgebraComplexification
        (Subgroup.centralizer (Q : Set G))
        (localBrauerTwoAdicBlockFilter Q hQ B)) = 1 ↔ _
  rw [← haA]
  exact hAC.symm.trans (hEA.symm.trans hstableE.symm)

end

end Submission
