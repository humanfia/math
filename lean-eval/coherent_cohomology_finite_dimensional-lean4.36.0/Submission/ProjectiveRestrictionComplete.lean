import Submission.ProjectiveCohomologyCompatibility

open CategoryTheory AlgebraicGeometry TopologicalSpace TensorProduct
open CategoryTheory.Limits Opposite

namespace Submission.ProjectiveSpace

noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (N : ℕ)

private theorem congrArgMprEval
    {C H : Type} (E X : C → Type)
    (eval : (c : C) → E c → X c → H)
    (pure : (c : C) → X c) {c₀ c₁ : C} (h : c₀ = c₁) (e : E c₁) :
    eval c₀ ((congrArg E h).mpr e) (pure c₀) = eval c₁ e (pure c₁) := by
  cases h
  rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem twistCechForgetRestrictHomology
    (A : Type) [CommRing A] (f : R →+* A) (d : ℤ) (degree : ℕ)
    (u : (((ModuleCat.restrictScalars f).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (twistCechComplex A N d)).homology degree) :
    ConcreteCategory.hom
        (((twistCechComplex A N d).sc degree).mapHomologyIso
          (forget₂ (ModuleCat A) AddCommGrpCat)).inv
      (ConcreteCategory.hom
        (((twistCechComplex A N d).sc degree).mapHomologyIso
          (ModuleCat.restrictScalars f)).hom u) =
    ConcreteCategory.hom
      (projectiveMapHomologyIsoSecond (ModuleCat.restrictScalars f)
        (forget₂ (ModuleCat R) AddCommGrpCat)
        ((twistCechComplex A N d).sc degree)).inv u := by
  let S := (twistCechComplex A N d).sc degree
  let G := ModuleCat.restrictScalars f
  let F := forget₂ (ModuleCat R) AddCommGrpCat
  have hcomp := congrArg Iso.inv (projectiveMapHomologyIso_comp G F S)
  have hcomp' :
      (S.mapHomologyIso (forget₂ (ModuleCat A) AddCommGrpCat)).inv =
      (projectiveMapHomologyIsoSecond G F S ≪≫
        F.mapIso (S.mapHomologyIso G)).inv := by
    exact hcomp
  rw [hcomp']
  dsimp only [Iso.trans_inv, Functor.mapIso, ConcreteCategory.comp_apply]
  change ConcreteCategory.hom
      (F.map (S.mapHomologyIso G).hom ≫
        (F.map (S.mapHomologyIso G).inv ≫
          (projectiveMapHomologyIsoSecond G F S).inv)) u = _
  simp
  rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem twistCechForgetCoefficientHomology
    (A : Type) [CommRing A] (f : R →+* A) (d : ℤ) (degree : ℕ)
    (y : (twistCechComplex R N d).homology degree) :
    ConcreteCategory.hom
      (projectiveMapHomologyIsoSecond (ModuleCat.restrictScalars f)
        (forget₂ (ModuleCat R) AddCommGrpCat)
        ((twistCechComplex A N d).sc degree)).inv
      (HomologicalComplex.homologyMap
        (twistCechCoefficientModuleComplexHom R N A f d) degree y) =
    HomologicalComplex.homologyMap
      (twistCechCoefficientComplexHom R N A f d) degree
      (ConcreteCategory.hom
        (((twistCechComplex R N d).sc degree).mapHomologyIso
          (forget₂ (ModuleCat R) AddCommGrpCat)).inv y) := by
  let F := forget₂ (ModuleCat R) AddCommGrpCat
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat R)
    (ComplexShape.up ℕ) degree).map
      (twistCechCoefficientModuleComplexHom R N A f d)
  have hnat := ShortComplex.mapHomologyIso_inv_naturality φ F
  have hy := ConcreteCategory.congr_hom hnat y
  change ConcreteCategory.hom
      (projectiveMapHomologyIsoSecond (ModuleCat.restrictScalars f) F
        ((twistCechComplex A N d).sc degree)).inv
      (HomologicalComplex.homologyMap
        (twistCechCoefficientModuleComplexHom R N A f d) degree y) =
    HomologicalComplex.homologyMap
      (((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex
        (ComplexShape.up ℕ)).map
          (twistCechCoefficientModuleComplexHom R N A f d)) degree
      (ConcreteCategory.hom
        (((twistCechComplex R N d).sc degree).mapHomologyIso F).inv y) at hy
  rw [twistCechCoefficientModuleComplexHom_forget] at hy
  exact hy

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem twistCohomologyLinearEquiv_coefficient
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ)
    (y : (twistCechComplex R N d).homology degree) :
    let A := Localization.Away r
    let f : R →+* A := algebraMap R A
    letI : IsNoetherianRing A :=
      IsLocalization.isNoetherianRing (Submonoid.powers r) A (by infer_instance)
    letI := twistCohomologyModule R N d degree
    letI := twistCohomologyModule A N d degree
    twistCohomologyLinearEquiv A N d degree
      (ConcreteCategory.hom
        (((twistCechComplex A N d).sc degree).mapHomologyIso
          (ModuleCat.restrictScalars f)).hom
        (HomologicalComplex.homologyMap
          (twistCechCoefficientModuleComplexHom R N A f d) degree y)) =
    localizationTwistGlobalCohomologyAddHom R N r d degree
      (twistCohomologyLinearEquiv R N d degree y) := by
  let A := Localization.Away r
  let f : R →+* A := algebraMap R A
  letI : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing (Submonoid.powers r) A (by infer_instance)
  letI := twistCohomologyModule R N d degree
  letI := twistCohomologyModule A N d degree
  change twistCohomologyAddEquiv A N d degree
      (ConcreteCategory.hom
        (((twistCechComplex A N d).sc degree).mapHomologyIso
          (ModuleCat.restrictScalars f)).hom
        (HomologicalComplex.homologyMap
          (twistCechCoefficientModuleComplexHom R N A f d) degree y)) =
    localizationTwistGlobalCohomologyAddHom R N r d degree
      (twistCohomologyAddEquiv R N d degree y)
  let z := (standardCechAddEquivSheafH R N (twist R N d) degree).symm
    (twistCohomologyAddEquiv R N d degree y)
  have hgeo := geometricStandardCechRestriction_to_globalCohomology
    R N r d degree z
  rw [AddEquiv.apply_symm_apply] at hgeo
  rw [← hgeo]
  apply (standardCechAddEquivSheafH A N (twist A N d) degree).symm.injective
  dsimp [A]
  simp only [twistCohomologyAddEquiv, AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply]
  dsimp [z]
  simp only [twistCohomologyAddEquiv, AddEquiv.trans_apply]
  rw [AddEquiv.symm_apply_apply]
  change ConcreteCategory.hom
      (HomologicalComplex.homologyMapIso
        (standardTwistCechComplexIso (Localization.Away r) N d) degree).inv
      (ConcreteCategory.hom
        (((twistCechComplex (Localization.Away r) N d).sc degree).mapHomologyIso
          (forget₂ (ModuleCat (Localization.Away r)) AddCommGrpCat)).inv
        (ConcreteCategory.hom
          (((twistCechComplex (Localization.Away r) N d).sc degree).mapHomologyIso
            (ModuleCat.restrictScalars f)).hom
          (HomologicalComplex.homologyMap
            (twistCechCoefficientModuleComplexHom R N
              (Localization.Away r) f d) degree y))) =
    HomologicalComplex.homologyMap
      (geometricStandardCechRestriction R N (Localization.Away r) d) degree
      (ConcreteCategory.hom
        (HomologicalComplex.homologyMapIso
          (standardTwistCechComplexIso R N d) degree).inv
        (ConcreteCategory.hom
          (((twistCechComplex R N d).sc degree).mapHomologyIso
            (forget₂ (ModuleCat R) AddCommGrpCat)).inv y))
  rw [twistCechForgetRestrictHomology]
  rw [twistCechForgetCoefficientHomology]
  apply ((HomologicalComplex.homologyMapIso
    (standardTwistCechComplexIso (Localization.Away r) N d)
    degree).addCommGroupIsoToAddEquiv).injective
  change ConcreteCategory.hom
      (HomologicalComplex.homologyMap
        (standardTwistCechComplexIso (Localization.Away r) N d).hom degree) _ =
    ConcreteCategory.hom
      (HomologicalComplex.homologyMap
        (standardTwistCechComplexIso (Localization.Away r) N d).hom degree) _
  have hc := congrArg (fun g => HomologicalComplex.homologyMap g degree)
    (geometricStandardCechRestriction_coefficient
      R N (Localization.Away r) d)
  rw [HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp] at hc
  have happ := ConcreteCategory.congr_hom hc
    (ConcreteCategory.hom
      (HomologicalComplex.homologyMapIso
        (standardTwistCechComplexIso R N d) degree).inv
      (ConcreteCategory.hom
        (((twistCechComplex R N d).sc degree).mapHomologyIso
          (forget₂ (ModuleCat R) AddCommGrpCat)).inv y))
  have hsource := (HomologicalComplex.homologyMapIso
    (standardTwistCechComplexIso R N d) degree).inv_hom_id_apply
      (ConcreteCategory.hom
        (((twistCechComplex R N d).sc degree).mapHomologyIso
          (forget₂ (ModuleCat R) AddCommGrpCat)).inv y)
  change HomologicalComplex.homologyMap
      (standardTwistCechComplexIso R N d).hom degree
      (ConcreteCategory.hom
        (HomologicalComplex.homologyMapIso
          (standardTwistCechComplexIso R N d) degree).inv
        (ConcreteCategory.hom
          (((twistCechComplex R N d).sc degree).mapHomologyIso
            (forget₂ (ModuleCat R) AddCommGrpCat)).inv y)) = _ at hsource
  simp only [ConcreteCategory.comp_apply] at happ
  rw [hsource] at happ
  calc
    _ = HomologicalComplex.homologyMap
        (twistCechCoefficientComplexHom R N (Localization.Away r) f d)
        degree
        (ConcreteCategory.hom
          (((twistCechComplex R N d).sc degree).mapHomologyIso
            (forget₂ (ModuleCat R) AddCommGrpCat)).inv y) := by
      exact (HomologicalComplex.homologyMapIso
        (standardTwistCechComplexIso (Localization.Away r) N d)
        degree).inv_hom_id_apply _
    _ = _ := by
      exact happ.symm

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem localizationSheafRestrictionCohomologyAddEquiv_eq
    (r : R) (d : ℤ) (degree : ℕ)
    (y : ((localizationSheafRestrictionFunctor R N r).obj
      (twist R N d).sheaf).H degree) :
    localizationSheafRestrictionCohomologyAddEquiv R N r d degree y =
      localizationRestrictionCohomologyAddEquiv R N r
        (twist R N d).sheaf degree y := by
  simp only [localizationSheafRestrictionCohomologyAddEquiv,
    localizationRestrictedCohomologyAddEquiv,
    localizationRestrictionCohomologyAddEquiv, AddEquiv.trans_apply]
  have hy : (Submission.AffineAcyclicity.sheafHCongr
        (localizationRestrictedTwistSheafIso R N r d) degree)
      ((Submission.AffineAcyclicity.sheafHCongr
        (localizationRestrictedTwistSheafIso R N r d).symm degree) y) = y :=
    (Submission.AffineAcyclicity.sheafHCongr
      (localizationRestrictedTwistSheafIso R N r d) degree).apply_symm_apply y
  rw [hy]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem localizationTwistGlobalCohomologyAddHom_eq_restriction
    (r : R) (d : ℤ) (degree : ℕ) :
    localizationTwistGlobalCohomologyAddHom R N r d degree =
      localizationTwistDerivedRestrictionAddHom R N r d degree := by
  apply localizationTwistGlobalCohomologyAddHom_eq_restriction_of_via
  intro x
  rw [localizationTwistRestrictionViaGlobalSectionsAddHom_eq_ext]
  rw [localizationSheafRestrictionCohomologyAddEquiv_eq]
  exact localizationGlobalSectionsExtAddHom_eq_restriction
    R N r (twist R N d).sheaf degree x

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option linter.auxLemma false in
theorem twistCohomologyLocalization_one_tmul_eq_baseChange
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ)
    (x : (twist R N d).sheaf.H degree) :
    letI := twistCohomologyModule R N d degree
    let A := Localization.Away r
    let f : R →+* A := algebraMap R A
    letI : IsNoetherianRing A :=
      IsLocalization.isNoetherianRing (Submonoid.powers r) A (by infer_instance)
    letI := twistCohomologyModule A N d degree
    let hf : f.Flat := by
      rw [RingHom.flat_algebraMap_iff]
      exact IsLocalization.flat A (Submonoid.powers r)
    twistCohomologyLocalization R N (Submonoid.powers r) A d degree
        ((1 : A) ⊗ₜ[R] x) =
      twistCohomologyBaseChangeLinearEquiv R N A f hf d degree
        (@TensorProduct.tmul R _ A _ _ _ f.toAlgebra.toModule
          (twistCohomologyModule R N d degree) 1 x) := by
  let A := Localization.Away r
  let f : R →+* A := algebraMap R A
  letI : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing (Submonoid.powers r) A (by infer_instance)
  letI := twistCohomologyModule R N d degree
  letI := twistCohomologyModule A N d degree
  have hf : f.Flat := by
    rw [RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat A (Submonoid.powers r)
  let HasComm (moduleRA : Module R A) : Prop :=
    @SMulCommClass R A A moduleRA.toSMul Semiring.toModule.toSMul
  let Context := Subtype HasComm
  let canonicalContext : Context := ⟨inferInstance, by infer_instance⟩
  let baseContext : Context := ⟨f.toAlgebra.toModule, by
    dsimp only [HasComm]
    letI := f.toAlgebra
    exact @Algebra.to_smulCommClass R A _ _ f.toAlgebra⟩
  have hmodule : canonicalContext.1 = baseContext.1 := by
    apply Module.ext
    funext c a
    change c • a = f c * a
    rw [Algebra.smul_def]
  have hcontext : canonicalContext = baseContext :=
    Subtype.ext hmodule
  let tensorType (context : Context) : Type :=
    @TensorProduct R _ A ((twist R N d).sheaf.H degree) _ _ context.1
      (twistCohomologyModule R N d degree)
  let tensorAdd (context : Context) : AddCommMonoid (tensorType context) :=
    @TensorProduct.addCommMonoid R _ A _ _ _ context.1
      (twistCohomologyModule R N d degree)
  let tensorModule (context : Context) : Module A (tensorType context) := by
    dsimp [tensorType]
    let comm : @SMulCommClass R A A context.1.toSMul
        Semiring.toModule.toSMul := by
      simpa only [HasComm] using context.2
    exact @TensorProduct.leftModule R A _ _ A _ _ _
      Semiring.toModule context.1
        (twistCohomologyModule R N d degree) comm
  let equivType (context : Context) :=
    @LinearEquiv A A _ _ (RingHom.id A) (RingHom.id A)
      RingHomInvPair.ids RingHomInvPair.ids
      (tensorType context) ((twist A N d).sheaf.H degree)
      (tensorAdd context) _ (tensorModule context)
      (twistCohomologyModule A N d degree)
  let pure (context : Context) : tensorType context := by
    dsimp [tensorType]
    exact @TensorProduct.tmul R _ A _ _ _ context.1
      (twistCohomologyModule R N d degree) 1 x
  have hp :
      twistCohomologyLocalizationTypeEq R N (Submonoid.powers r) A d degree =
        congrArg (fun context => equivType context) hcontext :=
    Subsingleton.elim _ _
  have hdef :
      twistCohomologyLocalization R N (Submonoid.powers r) A d degree =
        (twistCohomologyLocalizationTypeEq R N
          (Submonoid.powers r) A d degree).mpr
          (twistCohomologyBaseChangeLinearEquiv R N A f hf d degree) := by
    rfl
  have happ := congrArg (fun e => e (pure canonicalContext)) hdef
  have hcast :
      ((twistCohomologyLocalizationTypeEq R N
          (Submonoid.powers r) A d degree).mpr
        (twistCohomologyBaseChangeLinearEquiv R N A f hf d degree))
          (pure canonicalContext) =
        twistCohomologyBaseChangeLinearEquiv R N A f hf d degree
          (pure baseContext) := by
    rw [hp]
    exact congrArgMprEval equivType tensorType
      (fun context (e : equivType context) (z : tensorType context) => e z)
      pure hcontext
      (twistCohomologyBaseChangeLinearEquiv R N A f hf d degree)
  exact happ.trans hcast

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem twistCohomologyLocalization_one_tmul
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ)
    (x : (twist R N d).sheaf.H degree) :
    letI := twistCohomologyModule R N d degree
    twistCohomologyLocalization R N (Submonoid.powers r)
        (Localization.Away r) d degree
        ((1 : Localization.Away r) ⊗ₜ[R] x) =
      localizationTwistGlobalCohomologyAddHom R N r d degree x := by
  let A := Localization.Away r
  let f := algebraMap R A
  letI : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing (Submonoid.powers r) A (by infer_instance)
  letI := twistCohomologyModule R N d degree
  letI := twistCohomologyModule A N d degree
  have hf : f.Flat := by
    rw [RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat A (Submonoid.powers r)
  rw [twistCohomologyLocalization_one_tmul_eq_baseChange]
  rw [twistCohomologyBaseChangeLinearEquiv_one_tmul]
  rw [twistCohomologyLinearEquiv_coefficient]
  rw [LinearEquiv.apply_symm_apply]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem twistCohomologyLocalizationPrincipalAddEquiv_one_tmul
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ)
    (x : (twist R N d).sheaf.H degree) :
    letI := twistCohomologyModule R N d degree
    twistCohomologyLocalizationPrincipalAddEquiv R N r d degree
        ((1 : Localization.Away r) ⊗ₜ[R] x) =
      Submission.CohomologyRestriction.restrictionFromGlobalAddHom
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
        (twist R N d).sheaf degree x := by
  let A := Localization.Away r
  letI : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing (Submonoid.powers r) A (by infer_instance)
  letI := twistCohomologyModule R N d degree
  letI := twistCohomologyModule A N d degree
  change localizationTwistOverCohomologyAddEquiv R N r d degree
      (twistCohomologyLocalization R N (Submonoid.powers r) A d degree
        ((1 : A) ⊗ₜ[R] x)) = _
  rw [twistCohomologyLocalization_one_tmul]
  rw [localizationTwistGlobalCohomologyAddHom_eq_restriction]
  simp [localizationTwistDerivedRestrictionAddHom]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem twistCohomologyLocalizationTensorRestrictionAddHom_eq
    [IsNoetherianRing R] (r s : R) (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    (twistCohomologyLocalizationTensorRestrictionLinearMap
      R N r s d degree).toAddMonoidHom =
      twistCohomologyLocalizationPrincipalRestrictionAddHom
        R N r (r * s) (basePrincipalOpen_mul_le_left R r s) d degree := by
  letI := twistCohomologyModule R N d degree
  apply twistCohomologyLocalizationTensorRestrictionAddHom_eq_of_one_tmul
  intro x
  rw [twistCohomologyLocalizationTensorRestrictionLinearMap_tmul]
  rw [map_one]
  apply (twistCohomologyLocalizationPrincipalAddEquiv
    R N (r * s) d degree).injective
  rw [twistCohomologyLocalizationPrincipalRestrictionAddHom_commutes]
  rw [twistCohomologyLocalizationPrincipalAddEquiv_one_tmul]
  rw [twistCohomologyLocalizationPrincipalAddEquiv_one_tmul]
  exact (Submission.CohomologyRestriction.restrictionFromGlobalAddHom_trans
    ((Opens.map (toSpec R N).base).map
      (homOfLE (basePrincipalOpen_mul_le_left R r s))).le
    (twist R N d).sheaf degree x).symm

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem twistCohomologyLocalizationTensorRestriction_commutes
    [IsNoetherianRing R] (r s : R) (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    ∀ x : Localization.Away r ⊗[R] (twist R N d).sheaf.H degree,
      twistCohomologyLocalizationPrincipalAddEquiv R N (r * s) d degree
          (twistCohomologyLocalizationTensorRestrictionLinearMap
            R N r s d degree x) =
        Submission.CohomologyRestriction.restrictionAddHom
          ((Opens.map (toSpec R N).base).map
            (homOfLE (basePrincipalOpen_mul_le_left R r s)))
          (twist R N d).sheaf degree
          (twistCohomologyLocalizationPrincipalAddEquiv
            R N r d degree x) := by
  letI := twistCohomologyModule R N d degree
  intro x
  change twistCohomologyLocalizationPrincipalAddEquiv R N (r * s) d degree
      ((twistCohomologyLocalizationTensorRestrictionLinearMap
        R N r s d degree).toAddMonoidHom x) = _
  rw [twistCohomologyLocalizationTensorRestrictionAddHom_eq]
  exact twistCohomologyLocalizationPrincipalRestrictionAddHom_commutes
    R N r (r * s) (basePrincipalOpen_mul_le_left R r s) d degree x

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem twistCohomologyLocalizationTensorRestriction_hPrime
    [IsNoetherianRing R] (r s : R) (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    ∀ x : Localization.Away r ⊗[R] (twist R N d).sheaf.H degree,
      twistCohomologyLocalizationPrincipalPresheafAddEquiv
          R N (r * s) d degree
          (twistCohomologyLocalizationTensorRestrictionLinearMap
            R N r s d degree x) =
        ((twist R N d).sheaf.cohomologyPresheaf degree).map
          (((Opens.map (toSpec R N).base).map
            (homOfLE (basePrincipalOpen_mul_le_left R r s))).op)
          (twistCohomologyLocalizationPrincipalPresheafAddEquiv
            R N r d degree x) := by
  letI := twistCohomologyModule R N d degree
  intro x
  change twistCohomologyLocalizationPrincipalPresheafAddEquiv
      R N (r * s) d degree
      ((twistCohomologyLocalizationTensorRestrictionLinearMap
        R N r s d degree).toAddMonoidHom x) = _
  rw [twistCohomologyLocalizationTensorRestrictionAddHom_eq]
  exact twistCohomologyLocalizationPrincipalPresheafAddEquiv_restrict
    R N r (r * s) (basePrincipalOpen_mul_le_left R r s) d degree x

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem twistCohomologyLocalizationTensorRestriction_cohomologyPresheaf
    [IsNoetherianRing R] (r s : R) (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    ∀ x : Localization.Away r ⊗[R] (twist R N d).sheaf.H degree,
      let e := Submission.HigherDirectImage.cohomologyPresheafIso
        (toSpec R N) (twist R N d) degree
      e.hom.app (op (basePrincipalOpen R (r * s)))
          (((PresheafOfModules.toPresheaf
              (Spec (CommRingCat.of R)).ringCatSheaf.obj).obj
            (Submission.HigherDirectImage.cohomologyPresheaf
              (toSpec R N) (twist R N d) degree)).map
              (homOfLE (basePrincipalOpen_mul_le_left R r s)).op
                (e.inv.app (op (basePrincipalOpen R r))
                  (twistCohomologyLocalizationPrincipalPresheafAddEquiv
                    R N r d degree x))) =
        twistCohomologyLocalizationPrincipalPresheafAddEquiv
          R N (r * s) d degree
          (twistCohomologyLocalizationTensorRestrictionLinearMap
            R N r s d degree x) := by
  letI := twistCohomologyModule R N d degree
  intro x
  change _ = twistCohomologyLocalizationPrincipalPresheafAddEquiv
      R N (r * s) d degree
      ((twistCohomologyLocalizationTensorRestrictionLinearMap
        R N r s d degree).toAddMonoidHom x)
  rw [twistCohomologyLocalizationTensorRestrictionAddHom_eq]
  exact twistCohomologyLocalizationPrincipal_cohomologyPresheaf_restrict
    R N r (r * s) (basePrincipalOpen_mul_le_left R r s) d degree x

end

end Submission.ProjectiveSpace
