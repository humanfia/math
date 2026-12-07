import Submission.InvolutionStableComplementRange

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

set_option synthInstance.maxHeartbeats 200000

noncomputable def ordinaryCentralizerStableGroupAlgebraAction
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) :
    MonoidAlgebra (OrdinaryCoefficientRing χ)
        (Subgroup.centralizer ({t} : Set G)) →ₐ[OrdinaryCoefficientRing χ]
      Module.End (OrdinaryCoefficientRing χ)
        (ordinaryCentralizerStableLattice χ t).carrier :=
  stableLatticeGroupAlgebraAction
    ((ordinaryDescendedRepresentation χ).comp
      (Subgroup.centralizer ({t} : Set G)).subtype)
    (ordinaryCentralizerStableLattice χ t)

@[simp]
theorem ordinaryCentralizerStableGroupAlgebraAction_single
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (g : Subgroup.centralizer ({t} : Set G))
    (x : (ordinaryCentralizerStableLattice χ t).carrier) :
    ordinaryCentralizerStableGroupAlgebraAction χ t
        (MonoidAlgebra.single g 1) x =
      stableLatticeRepresentation
        ((ordinaryDescendedRepresentation χ).comp
          (Subgroup.centralizer ({t} : Set G)).subtype)
        (ordinaryCentralizerStableLattice χ t) g x := by
  unfold ordinaryCentralizerStableGroupAlgebraAction
  simpa only [MonoidAlgebra.of_apply] using
    stableLatticeGroupAlgebraAction_of_apply
      ((ordinaryDescendedRepresentation χ).comp
        (Subgroup.centralizer ({t} : Set G)).subtype)
      (ordinaryCentralizerStableLattice χ t) g x

theorem ordinaryCentralizerStableGroupAlgebraAction_stable
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G))
    (x : ordinaryCentralizerStableBlockComplement χ t hQ) :
    ordinaryCentralizerStableGroupAlgebraAction χ t
        (MonoidAlgebra.single g 1) x.1 ∈
      ordinaryCentralizerStableBlockComplement χ t hQ := by
  unfold ordinaryCentralizerStableGroupAlgebraAction
  exact ordinaryCentralizerStableBlockComplement_stable χ t hQ g x

@[simp]
theorem ordinaryCentralizerStableGroupAlgebraAction_one
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) :
    ordinaryCentralizerStableGroupAlgebraAction χ t
        (MonoidAlgebra.single 1 1) = 1 := by
  simpa only [MonoidAlgebra.one_def] using
    map_one (ordinaryCentralizerStableGroupAlgebraAction χ t)

theorem ordinaryCentralizerStableGroupAlgebraAction_mul
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (g h : Subgroup.centralizer ({t} : Set G)) :
    ordinaryCentralizerStableGroupAlgebraAction χ t
        (MonoidAlgebra.single (g * h) 1) =
      ordinaryCentralizerStableGroupAlgebraAction χ t
          (MonoidAlgebra.single g 1) *
        ordinaryCentralizerStableGroupAlgebraAction χ t
          (MonoidAlgebra.single h 1) := by
  calc
    ordinaryCentralizerStableGroupAlgebraAction χ t
        (MonoidAlgebra.single (g * h) 1) =
        ordinaryCentralizerStableGroupAlgebraAction χ t
          (MonoidAlgebra.single g 1 * MonoidAlgebra.single h 1) := by
      congr 1
      simp only [MonoidAlgebra.single_mul_single, one_mul]
    _ = ordinaryCentralizerStableGroupAlgebraAction χ t
          (MonoidAlgebra.single g 1) *
        ordinaryCentralizerStableGroupAlgebraAction χ t
          (MonoidAlgebra.single h 1) :=
      map_mul (ordinaryCentralizerStableGroupAlgebraAction χ t) _ _

theorem ordinaryCentralizerStableGroupAlgebraAction_inv_mul
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (g : Subgroup.centralizer ({t} : Set G)) :
    ordinaryCentralizerStableGroupAlgebraAction χ t
          (MonoidAlgebra.single g⁻¹ 1) *
        ordinaryCentralizerStableGroupAlgebraAction χ t
          (MonoidAlgebra.single g 1) = 1 := by
  rw [← ordinaryCentralizerStableGroupAlgebraAction_mul]
  simp

theorem ordinaryCentralizerStableGroupAlgebraAction_mul_inv
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (g : Subgroup.centralizer ({t} : Set G)) :
    ordinaryCentralizerStableGroupAlgebraAction χ t
          (MonoidAlgebra.single g 1) *
        ordinaryCentralizerStableGroupAlgebraAction χ t
          (MonoidAlgebra.single g⁻¹ 1) = 1 := by
  rw [← ordinaryCentralizerStableGroupAlgebraAction_mul]
  simp

set_option maxHeartbeats 1600000 in
theorem ordinaryCentralizerStableBlockComplement_representation_stable
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G))
    (x : ordinaryCentralizerStableBlockComplement χ t hQ) :
    stableLatticeRepresentation
        ((ordinaryDescendedRepresentation χ).comp
          (Subgroup.centralizer ({t} : Set G)).subtype)
        (ordinaryCentralizerStableLattice χ t) g x.1 ∈
      ordinaryCentralizerStableBlockComplement χ t hQ := by
  exact @Set.mem_of_eq_of_mem
    (ordinaryCentralizerStableLattice χ t).carrier
    (stableLatticeRepresentation
      ((ordinaryDescendedRepresentation χ).comp
        (Subgroup.centralizer ({t} : Set G)).subtype)
      (ordinaryCentralizerStableLattice χ t) g x.1)
    (ordinaryCentralizerStableGroupAlgebraAction χ t
      (MonoidAlgebra.single g 1) x.1)
    (ordinaryCentralizerStableBlockComplement χ t hQ :
      Set (ordinaryCentralizerStableLattice χ t).carrier)
    (ordinaryCentralizerStableGroupAlgebraAction_single χ t g x.1).symm
    (ordinaryCentralizerStableGroupAlgebraAction_stable χ t hQ g x)

set_option maxHeartbeats 800000 in
noncomputable def ordinaryCentralizerStableBlockComplementLinearEquiv
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) :
    ordinaryCentralizerStableBlockComplement χ t hQ ≃ₗ[OrdinaryCoefficientRing χ]
      ordinaryCentralizerStableBlockComplement χ t hQ where
  toFun x := ⟨ordinaryCentralizerStableGroupAlgebraAction χ t
    (MonoidAlgebra.single g 1) x,
    ordinaryCentralizerStableGroupAlgebraAction_stable χ t hQ g x⟩
  invFun x := ⟨ordinaryCentralizerStableGroupAlgebraAction χ t
    (MonoidAlgebra.single g⁻¹ 1) x,
    ordinaryCentralizerStableGroupAlgebraAction_stable χ t hQ g⁻¹ x⟩
  left_inv x := by
    apply Subtype.ext
    change ordinaryCentralizerStableGroupAlgebraAction χ t
        (MonoidAlgebra.single g⁻¹ 1)
        (ordinaryCentralizerStableGroupAlgebraAction χ t
          (MonoidAlgebra.single g 1) x) = x
    simpa only [Module.End.mul_apply, Module.End.one_apply] using
      LinearMap.congr_fun
        (ordinaryCentralizerStableGroupAlgebraAction_inv_mul χ t g) x
  right_inv x := by
    apply Subtype.ext
    change ordinaryCentralizerStableGroupAlgebraAction χ t
        (MonoidAlgebra.single g 1)
        (ordinaryCentralizerStableGroupAlgebraAction χ t
          (MonoidAlgebra.single g⁻¹ 1) x) = x
    simpa only [Module.End.mul_apply, Module.End.one_apply] using
      LinearMap.congr_fun
        (ordinaryCentralizerStableGroupAlgebraAction_mul_inv χ t g) x
  map_add' x y := by
    apply Subtype.ext
    exact map_add _ _ _
  map_smul' r x := by
    apply Subtype.ext
    exact map_smul _ _ _

set_option maxHeartbeats 800000 in
noncomputable def ordinaryCentralizerStableBlockComplementRepresentation
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Subgroup.centralizer ({t} : Set G) →*
      (ordinaryCentralizerStableBlockComplement χ t hQ ≃ₗ[OrdinaryCoefficientRing χ]
      ordinaryCentralizerStableBlockComplement χ t hQ) where
  toFun := ordinaryCentralizerStableBlockComplementLinearEquiv χ t hQ
  map_one' := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change ordinaryCentralizerStableGroupAlgebraAction χ t
        (MonoidAlgebra.single 1 1) x = x
    simpa only [Module.End.one_apply] using LinearMap.congr_fun
      (ordinaryCentralizerStableGroupAlgebraAction_one χ t) x
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change ordinaryCentralizerStableGroupAlgebraAction χ t
        (MonoidAlgebra.single (g * h) 1) x =
      ordinaryCentralizerStableGroupAlgebraAction χ t
        (MonoidAlgebra.single g 1)
        (ordinaryCentralizerStableGroupAlgebraAction χ t
          (MonoidAlgebra.single h 1) x)
    simpa only [Module.End.mul_apply] using LinearMap.congr_fun
      (ordinaryCentralizerStableGroupAlgebraAction_mul χ t g h) x

noncomputable def linearEquivBaseChangeMonoidHom
    {R A M : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] :
    (M ≃ₗ[R] M) →* (TensorProduct R A M ≃ₗ[A] TensorProduct R A M) where
  toFun e := e.baseChange R A
  map_one' := LinearEquiv.baseChange_one R A M
  map_mul' := LinearEquiv.baseChange_mul R A M

section

variable {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G)

local instance : Algebra (OrdinaryCoefficientRing χ)
    (OrdinaryRepresentationField χ) :=
  brauerRamifiedRing_algebra (OrdinaryRepresentationField χ)

local instance : Module (OrdinaryCoefficientRing χ)
    (OrdinaryRepresentationField χ) :=
  @Algebra.toModule _ _ _ _
    (brauerRamifiedRing_algebra (OrdinaryRepresentationField χ))

noncomputable def ordinaryCentralizerBlockComplementFractionRepresentation
    (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Subgroup.centralizer ({t} : Set G) →*
      (TensorProduct (OrdinaryCoefficientRing χ)
        (OrdinaryRepresentationField χ)
        (ordinaryCentralizerStableBlockComplement χ t hQ) ≃ₗ[OrdinaryRepresentationField χ]
      TensorProduct (OrdinaryCoefficientRing χ)
        (OrdinaryRepresentationField χ)
        (ordinaryCentralizerStableBlockComplement χ t hQ)) :=
  (linearEquivBaseChangeMonoidHom
    (R := OrdinaryCoefficientRing χ)
    (A := OrdinaryRepresentationField χ)
    (M := ordinaryCentralizerStableBlockComplement χ t hQ)).comp
      (ordinaryCentralizerStableBlockComplementRepresentation χ t hQ)

end

section

variable {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G)

local instance : Algebra (OrdinaryCoefficientRing χ) BrauerField :=
  brauerRamifiedRing_brauerField_algebra (OrdinaryRepresentationField χ)

local instance : Module (OrdinaryCoefficientRing χ) BrauerField :=
  @Algebra.toModule _ _ _ _
    (brauerRamifiedRing_brauerField_algebra (OrdinaryRepresentationField χ))

noncomputable def ordinaryCentralizerBlockComplementResidueRepresentation
    (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Subgroup.centralizer ({t} : Set G) →*
      (TensorProduct (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryCentralizerStableBlockComplement χ t hQ) ≃ₗ[BrauerField]
      TensorProduct (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryCentralizerStableBlockComplement χ t hQ)) :=
  (linearEquivBaseChangeMonoidHom
    (R := OrdinaryCoefficientRing χ)
    (A := BrauerField)
    (M := ordinaryCentralizerStableBlockComplement χ t hQ)).comp
      (ordinaryCentralizerStableBlockComplementRepresentation χ t hQ)

end


end

end Submission
