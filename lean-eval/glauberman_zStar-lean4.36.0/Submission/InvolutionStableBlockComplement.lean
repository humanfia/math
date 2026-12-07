import Submission.InvolutionBrauerBlockComplement
import Submission.LocalBrauerWittFilter

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

universe u v

attribute [local instance] Fintype.ofFinite

noncomputable def StableLattice.restrict
    {R K V : Type u} {G : Type v}
    [CommRing R] [Field K] [Group G] [Algebra R K]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (H : Subgroup G) :
    StableLattice R K H V (ρ.comp H.subtype) where
  carrier := L.carrier
  fg := L.fg
  free := L.free
  stable g x := L.stable g x
  span_eq_top := L.span_eq_top

theorem stableLatticeReductionEndRepresentation_restrict
    {R K k V : Type u} {G : Type v}
    [CommRing R] [Field K] [Field k] [Group G]
    [Algebra R K] [Algebra R k]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (H : Subgroup G) :
    stableLatticeReductionEndRepresentation (k := k)
        (ρ.comp H.subtype) (L.restrict ρ H) =
      (stableLatticeReductionEndRepresentation (k := k) ρ L).comp
        H.subtype := by
  rfl

noncomputable def involutionBrauerWittBlockFilter
    {G : Type} [Group G] [Finite G]
    (t : G) (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (B : BrauerBlock G) :
    MonoidAlgebra BrauerWittRing
      (Subgroup.centralizer ({t} : Set G)) :=
  MonoidAlgebra.domCongr BrauerWittRing BrauerWittRing
    (MulEquiv.subgroupCongr
      (centralizer_zpowers_eq_centralizer_singleton t))
    (localBrauerWittBlockFilter (Subgroup.zpowers t) hQ B)

noncomputable def ordinaryInvolutionCoefficientBlockFilter
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    MonoidAlgebra (OrdinaryCoefficientRing χ)
      (Subgroup.centralizer ({t} : Set G)) :=
  MonoidAlgebra.mapRingHom (Subgroup.centralizer ({t} : Set G))
    (algebraMap BrauerWittRing (OrdinaryCoefficientRing χ))
    (involutionBrauerWittBlockFilter t hQ
      (Quotient.mk' (Sum.inl χ : BlockVertex G)))

theorem ordinaryInvolutionCoefficientBlockFilter_reduction
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    MonoidAlgebra.mapRingHom (Subgroup.centralizer ({t} : Set G))
        (algebraMap (OrdinaryCoefficientRing χ) BrauerField)
        (ordinaryInvolutionCoefficientBlockFilter χ t hQ) =
      involutionBrauerBlockFilter t hQ
        (Quotient.mk' (Sum.inl χ : BlockVertex G)) := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro c
  simp only [ordinaryInvolutionCoefficientBlockFilter,
    involutionBrauerWittBlockFilter, involutionBrauerBlockFilter,
    MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_domCongr]
  rw [brauerRamifiedReduction_algebraMap_witt]
  have hreduction := congrArg
    (fun x : MonoidAlgebra BrauerField
        (Subgroup.centralizer (Subgroup.zpowers t : Set G)) ↦
      x.coeff ((MulEquiv.subgroupCongr
        (centralizer_zpowers_eq_centralizer_singleton t)).symm c))
    (localBrauerWittBlockFilter_reduction
      (Subgroup.zpowers t) hQ
      (Quotient.mk' (Sum.inl χ : BlockVertex G)))
  simpa [brauerWittGroupAlgebraReduction] using hreduction

noncomputable abbrev ordinaryCentralizerStableLattice
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) :
    StableLattice (OrdinaryCoefficientRing χ)
      (OrdinaryRepresentationField χ)
      (Subgroup.centralizer ({t} : Set G))
      (OrdinaryDescendedSpace χ)
      ((ordinaryDescendedRepresentation χ).comp
        (Subgroup.centralizer ({t} : Set G)).subtype) :=
  (ordinaryStableLattice χ).restrict
    (ordinaryDescendedRepresentation χ)
    (Subgroup.centralizer ({t} : Set G))

noncomputable def ordinaryCentralizerStableBlockComplementAction
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Module.End (OrdinaryCoefficientRing χ)
      (ordinaryCentralizerStableLattice χ t).carrier :=
  stableLatticeGroupAlgebraAction
    ((ordinaryDescendedRepresentation χ).comp
      (Subgroup.centralizer ({t} : Set G)).subtype)
    (ordinaryCentralizerStableLattice χ t)
    (1 - ordinaryInvolutionCoefficientBlockFilter χ t hQ)

theorem ordinaryCentralizerReductionRepresentation_eq
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) :
    stableLatticeReductionEndRepresentation (k := BrauerField)
        ((ordinaryDescendedRepresentation χ).comp
          (Subgroup.centralizer ({t} : Set G)).subtype)
        (ordinaryCentralizerStableLattice χ t) =
      (FDRep.ρ (ordinaryReducedRepresentation χ)).comp
        (Subgroup.centralizer ({t} : Set G)).subtype := by
  rw [ordinaryReducedRepresentation_rho]
  exact stableLatticeReductionEndRepresentation_restrict
    (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
    (Subgroup.centralizer ({t} : Set G))

noncomputable def ordinaryCentralizerReductionCarrierEquiv
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) :
    TensorProduct (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryCentralizerStableLattice χ t).carrier ≃ₗ[BrauerField]
      ordinaryReducedRepresentation χ := by
  change TensorProduct (OrdinaryCoefficientRing χ) BrauerField
      (ordinaryStableLattice χ).carrier ≃ₗ[BrauerField]
    TensorProduct (OrdinaryCoefficientRing χ) BrauerField
      (ordinaryStableLattice χ).carrier
  exact LinearEquiv.refl BrauerField _

noncomputable def ordinaryCentralizerReducedBlockComplementAction
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Module.End BrauerField
      (TensorProduct (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryCentralizerStableLattice χ t).carrier) :=
  representationGroupAlgebraActionOf
    (stableLatticeReductionEndRepresentation (k := BrauerField)
      ((ordinaryDescendedRepresentation χ).comp
        (Subgroup.centralizer ({t} : Set G)).subtype)
      (ordinaryCentralizerStableLattice χ t))
    (1 - involutionBrauerBlockFilter t hQ
      (Quotient.mk' (Sum.inl χ : BlockVertex G)))

set_option synthInstance.maxHeartbeats 400000 in
theorem ordinaryCentralizerStableBlockComplementAction_reduction
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    representationGroupAlgebraActionOf
        (stableLatticeReductionEndRepresentation (k := BrauerField)
          ((ordinaryDescendedRepresentation χ).comp
            (Subgroup.centralizer ({t} : Set G)).subtype)
          (ordinaryCentralizerStableLattice χ t))
        (MonoidAlgebra.mapRingHom
          (Subgroup.centralizer ({t} : Set G))
          (algebraMap (OrdinaryCoefficientRing χ) BrauerField)
          (1 - ordinaryInvolutionCoefficientBlockFilter χ t hQ)) =
      ordinaryCentralizerReducedBlockComplementAction χ t hQ := by
  apply congrArg (representationGroupAlgebraActionOf
    (stableLatticeReductionEndRepresentation (k := BrauerField)
      ((ordinaryDescendedRepresentation χ).comp
        (Subgroup.centralizer ({t} : Set G)).subtype)
      (ordinaryCentralizerStableLattice χ t)))
  rw [map_sub, map_one,
    ordinaryInvolutionCoefficientBlockFilter_reduction]

theorem ordinaryCentralizerReducedBlockComplementAction_conj
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    (ordinaryCentralizerReductionCarrierEquiv χ t).conj
        (ordinaryCentralizerReducedBlockComplementAction χ t hQ) =
      (LinearMap.id : Module.End BrauerField
          (ordinaryReducedRepresentation χ)) -
        ordinaryReducedInvolutionBlockAction χ t := by
  let a := 1 - involutionBrauerBlockFilter t hQ
    (Quotient.mk' (Sum.inl χ : BlockVertex G))
  let ρlocal := stableLatticeReductionEndRepresentation (k := BrauerField)
    ((ordinaryDescendedRepresentation χ).comp
      (Subgroup.centralizer ({t} : Set G)).subtype)
    (ordinaryCentralizerStableLattice χ t)
  let ρglobal := (FDRep.ρ (ordinaryReducedRepresentation χ)).comp
    (Subgroup.centralizer ({t} : Set G)).subtype
  have haction : representationGroupAlgebraActionOf ρlocal a =
      representationGroupAlgebraActionOf ρglobal a := by
    exact congrArg (fun ρ ↦ representationGroupAlgebraActionOf ρ a)
      (ordinaryCentralizerReductionRepresentation_eq χ t)
  have hconj : (ordinaryCentralizerReductionCarrierEquiv χ t).conj
      (representationGroupAlgebraActionOf ρlocal a) =
      representationGroupAlgebraActionOf ρlocal a := by
    change (LinearEquiv.refl BrauerField
      (TensorProduct (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryCentralizerStableLattice χ t).carrier)).conj
      (representationGroupAlgebraActionOf ρlocal a) =
      representationGroupAlgebraActionOf ρlocal a
    apply LinearMap.ext
    intro v
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.refl_apply,
      LinearEquiv.refl_symm]
  have hglobal : representationGroupAlgebraActionOf ρglobal a =
      (LinearMap.id : Module.End BrauerField
          (ordinaryReducedRepresentation χ)) -
        ordinaryReducedInvolutionBlockAction χ t := by
    dsimp only [a, ρglobal]
    rw [map_sub, map_one,
      ordinaryReducedInvolutionBlockAction_eq_brauerFilter χ t hQ]
    change LinearMap.id - _ = LinearMap.id - _
    rfl
  exact hconj.trans (haction.trans hglobal)

theorem ordinaryCentralizerStableBlockComplementAction_reduction_tmul
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (b : BrauerField)
    (x : (ordinaryCentralizerStableLattice χ t).carrier) :
    ordinaryCentralizerReducedBlockComplementAction χ t hQ
        (b ⊗ₜ[OrdinaryCoefficientRing χ] x) =
      b ⊗ₜ[OrdinaryCoefficientRing χ]
        ordinaryCentralizerStableBlockComplementAction χ t hQ x := by
  have hoperator := LinearMap.congr_fun
    (ordinaryCentralizerStableBlockComplementAction_reduction χ t hQ)
    (b ⊗ₜ[OrdinaryCoefficientRing χ] x)
  have haction := stableLatticeReduction_groupAlgebraAction_tmul
    (k := BrauerField)
    ((ordinaryDescendedRepresentation χ).comp
      (Subgroup.centralizer ({t} : Set G)).subtype)
    (ordinaryCentralizerStableLattice χ t)
    (1 - ordinaryInvolutionCoefficientBlockFilter χ t hQ) b x
  exact hoperator.symm.trans haction

end

end Submission
