import Submission.InvolutionStableBlockComplement
import Mathlib.LinearAlgebra.FreeModule.PID

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

private theorem one_sub_commutes_of_commutes
    {R : Type*} [Ring R] (e z : R) (h : e * z = z * e) :
    (1 - e) * z = z * (1 - e) := by
  calc
    (1 - e) * z = z - e * z := by noncomm_ring
    _ = z - z * e := by rw [h]
    _ = z * (1 - e) := by noncomm_ring

private theorem map_commutes_of_commutes
    {A B : Type*} [Monoid A] [Monoid B]
    (f : A →* B) (a z : A) (h : a * z = z * a) :
    f a * f z = f z * f a := by
  rw [← map_mul, ← map_mul, h]

theorem involutionBrauerWittBlockFilter_isIdempotent
    {G : Type} [Group G] [Finite G]
    (t : G) (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (B : BrauerBlock G) :
    IsIdempotentElem (involutionBrauerWittBlockFilter t hQ B) := by
  exact (localBrauerWittBlockFilter_isIdempotent
    (Subgroup.zpowers t) hQ B).map
      (MonoidAlgebra.domCongr BrauerWittRing BrauerWittRing
        (MulEquiv.subgroupCongr
          (centralizer_zpowers_eq_centralizer_singleton t))).toRingHom

theorem involutionBrauerWittBlockFilter_central
    {G : Type} [Group G] [Finite G]
    (t : G) (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (B : BrauerBlock G) :
    ∀ z : MonoidAlgebra BrauerWittRing
        (Subgroup.centralizer ({t} : Set G)),
      involutionBrauerWittBlockFilter t hQ B * z =
        z * involutionBrauerWittBlockFilter t hQ B := by
  intro z
  let e := MonoidAlgebra.domCongr BrauerWittRing BrauerWittRing
    (MulEquiv.subgroupCongr
      (centralizer_zpowers_eq_centralizer_singleton t))
  have hcomm := localBrauerWittBlockFilter_central
    (Subgroup.zpowers t) hQ B (e.symm z)
  have hmapped := congrArg e hcomm
  simp only [map_mul] at hmapped
  rw [e.apply_symm_apply] at hmapped
  change e (localBrauerWittBlockFilter (Subgroup.zpowers t) hQ B) * z =
    z * e (localBrauerWittBlockFilter (Subgroup.zpowers t) hQ B)
  exact hmapped

theorem ordinaryInvolutionCoefficientBlockFilter_isIdempotent
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    IsIdempotentElem (ordinaryInvolutionCoefficientBlockFilter χ t hQ) := by
  exact (involutionBrauerWittBlockFilter_isIdempotent t hQ
    (Quotient.mk' (Sum.inl χ : BlockVertex G))).map
      (MonoidAlgebra.mapRingHom (Subgroup.centralizer ({t} : Set G))
        (algebraMap BrauerWittRing (OrdinaryCoefficientRing χ)))

theorem ordinaryInvolutionCoefficientBlockFilter_central
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    ∀ z : MonoidAlgebra (OrdinaryCoefficientRing χ)
        (Subgroup.centralizer ({t} : Set G)),
      ordinaryInvolutionCoefficientBlockFilter χ t hQ * z =
        z * ordinaryInvolutionCoefficientBlockFilter χ t hQ :=
  monoidAlgebra_mapRingHom_central _ _
    (involutionBrauerWittBlockFilter_central t hQ
      (Quotient.mk' (Sum.inl χ : BlockVertex G)))

theorem ordinaryCentralizerStableBlockComplementAction_isIdempotent
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    IsIdempotentElem
      (ordinaryCentralizerStableBlockComplementAction χ t hQ) := by
  exact (ordinaryInvolutionCoefficientBlockFilter_isIdempotent χ t hQ).one_sub.map
    (stableLatticeGroupAlgebraAction
      ((ordinaryDescendedRepresentation χ).comp
        (Subgroup.centralizer ({t} : Set G)).subtype)
      (ordinaryCentralizerStableLattice χ t))

theorem ordinaryCentralizerStableBlockComplementAction_commutes
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) :
    ordinaryCentralizerStableBlockComplementAction χ t hQ *
        stableLatticeGroupAlgebraAction
          ((ordinaryDescendedRepresentation χ).comp
            (Subgroup.centralizer ({t} : Set G)).subtype)
          (ordinaryCentralizerStableLattice χ t)
          (MonoidAlgebra.single g 1) =
      stableLatticeGroupAlgebraAction
          ((ordinaryDescendedRepresentation χ).comp
            (Subgroup.centralizer ({t} : Set G)).subtype)
          (ordinaryCentralizerStableLattice χ t)
          (MonoidAlgebra.single g 1) *
        ordinaryCentralizerStableBlockComplementAction χ t hQ := by
  let ρC := (ordinaryDescendedRepresentation χ).comp
    (Subgroup.centralizer ({t} : Set G)).subtype
  let LC := ordinaryCentralizerStableLattice χ t
  let a := 1 - ordinaryInvolutionCoefficientBlockFilter χ t hQ
  have hacentral : a * MonoidAlgebra.single g 1 =
      MonoidAlgebra.single g 1 * a := by
    dsimp only [a]
    have hcentral := ordinaryInvolutionCoefficientBlockFilter_central χ t hQ
      (MonoidAlgebra.single g 1)
    exact one_sub_commutes_of_commutes
      (R := MonoidAlgebra (OrdinaryCoefficientRing χ)
        (Subgroup.centralizer ({t} : Set G)))
      (ordinaryInvolutionCoefficientBlockFilter χ t hQ)
      (MonoidAlgebra.single g 1) hcentral
  exact map_commutes_of_commutes
    (stableLatticeGroupAlgebraAction ρC LC).toMonoidHom
    a (MonoidAlgebra.single g 1) hacentral

noncomputable def ordinaryCentralizerStableBlockComplement
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Submodule (OrdinaryCoefficientRing χ)
      (ordinaryCentralizerStableLattice χ t).carrier :=
  LinearMap.range (ordinaryCentralizerStableBlockComplementAction χ t hQ)

noncomputable instance ordinaryCentralizerStableBlockComplement_finite
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Module.Finite (OrdinaryCoefficientRing χ)
      (ordinaryCentralizerStableBlockComplement χ t hQ) := by
  letI : Module.Finite (OrdinaryCoefficientRing χ)
      (ordinaryCentralizerStableLattice χ t).carrier :=
    Module.Finite.iff_fg.mpr (ordinaryCentralizerStableLattice χ t).fg
  exact Module.Finite.range
    (ordinaryCentralizerStableBlockComplementAction χ t hQ)

private noncomputable def ordinaryCentralizerStableBlockComplement_basisData
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Σ n : ℕ, Module.Basis (Fin n) (OrdinaryCoefficientRing χ)
      (ordinaryCentralizerStableBlockComplement χ t hQ) := by
  letI : AddCommGroup (ordinaryCentralizerStableLattice χ t).carrier :=
    @Submodule.addCommGroup
      (OrdinaryCoefficientRing χ) (OrdinaryDescendedSpace χ)
      inferInstance inferInstance inferInstance
      (ordinaryCentralizerStableLattice χ t).carrier
  letI : Module.Free (OrdinaryCoefficientRing χ)
      (ordinaryCentralizerStableLattice χ t).carrier :=
    (ordinaryCentralizerStableLattice χ t).free
  letI : Module.Finite (OrdinaryCoefficientRing χ)
      (ordinaryCentralizerStableLattice χ t).carrier :=
    Module.Finite.iff_fg.mpr (ordinaryCentralizerStableLattice χ t).fg
  let basis := Module.Free.chooseBasis (OrdinaryCoefficientRing χ)
    (ordinaryCentralizerStableLattice χ t).carrier
  letI : Finite (Module.Free.ChooseBasisIndex
      (OrdinaryCoefficientRing χ)
      (ordinaryCentralizerStableLattice χ t).carrier) :=
    Module.Finite.finite_basis basis
  exact Submodule.basisOfPid basis
    (ordinaryCentralizerStableBlockComplement χ t hQ)

noncomputable instance ordinaryCentralizerStableBlockComplement_free
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Module.Free (OrdinaryCoefficientRing χ)
      (ordinaryCentralizerStableBlockComplement χ t hQ) :=
  Module.Free.of_basis
    (ordinaryCentralizerStableBlockComplement_basisData χ t hQ).2

theorem ordinaryCentralizerStableBlockComplement_stable
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G))
    (x : ordinaryCentralizerStableBlockComplement χ t hQ) :
    stableLatticeGroupAlgebraAction
        ((ordinaryDescendedRepresentation χ).comp
          (Subgroup.centralizer ({t} : Set G)).subtype)
        (ordinaryCentralizerStableLattice χ t)
        (MonoidAlgebra.single g 1) x ∈
      ordinaryCentralizerStableBlockComplement χ t hQ := by
  let P := ordinaryCentralizerStableBlockComplementAction χ t hQ
  let A := stableLatticeGroupAlgebraAction
    ((ordinaryDescendedRepresentation χ).comp
      (Subgroup.centralizer ({t} : Set G)).subtype)
    (ordinaryCentralizerStableLattice χ t)
    (MonoidAlgebra.single g 1)
  have hx : ∃ y, P y = (x :
      (ordinaryCentralizerStableLattice χ t).carrier) := by
    exact x.property
  obtain ⟨y, hy⟩ := hx
  change ∃ z, P z = A x
  refine ⟨A y, ?_⟩
  have hcomm := LinearMap.congr_fun
    (ordinaryCentralizerStableBlockComplementAction_commutes χ t hQ g) y
  simpa only [Module.End.mul_apply] using
    hcomm.trans (congrArg A hy)

end

end Submission
