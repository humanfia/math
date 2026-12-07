import Submission.ProjectiveLocalization

open CategoryTheory AlgebraicGeometry TopologicalSpace TensorProduct
open CategoryTheory.Limits Opposite

namespace Submission.ProjectiveSpace

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section
attribute [local instance] Classical.propDecidable
variable (R : Type) [CommRing R] (N : ℕ)

set_option maxHeartbeats 2000000 in
theorem cohomologyLocalizationUnit_isBaseChange [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (r : R) (degree : ℕ) :
    letI := cohomologyModule R N M degree
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyBaseModule R N M r degree
    letI : IsScalarTower R (Localization.Away r)
      (M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    IsBaseChange (Localization.Away r)
      (cohomologyLocalizationUnitLinearMap' R N M r degree) := by
  letI := cohomologyModule R N M degree
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  letI : IsScalarTower R (Localization.Away r)
      (M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  change Function.Bijective
    (cohomologyBaseChangeLinearMap' R N M r degree)
  exact cohomologyLocalization R N M r degree

set_option maxHeartbeats 2000000 in
theorem cohomologyLocalizationUnit_isLocalizedModule [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (r : R) (degree : ℕ) :
    letI := cohomologyModule R N M degree
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyBaseModule R N M r degree
    IsLocalizedModule (Submonoid.powers r)
      (cohomologyLocalizationUnitLinearMap' R N M r degree) := by
  letI := cohomologyModule R N M degree
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  letI : IsScalarTower R (Localization.Away r)
      (M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  rw [isLocalizedModule_iff_isBaseChange
    (S := Submonoid.powers r) (A := Localization.Away r)]
  exact cohomologyLocalizationUnit_isBaseChange R N M r degree

noncomputable abbrev cohomologyTildeModule
    (M : (scheme R N).Modules) (degree : ℕ) :
    ModuleCat R := by
  letI := cohomologyModule R N M degree
  exact ModuleCat.of R (M.sheaf.H degree)

noncomputable abbrev cohomologyTildeSheaf
    (M : (scheme R N).Modules) (degree : ℕ) :
    (Spec (CommRingCat.of R)).Modules :=
  @tilde (CommRingCat.of R) (cohomologyTildeModule R N M degree)

set_option maxHeartbeats 2000000 in
noncomputable def cohomologyTildePrimeBasicLinearEquiv [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (r : R) (degree : ℕ) :
    letI := cohomologyModule R N M degree
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyBaseModule R N M r degree
    M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) ≃ₗ[R]
      ((modulesSpecToSheaf.obj
        ((tilde.functor (CommRingCat.of R)).obj
          (cohomologyTildeModule R N M degree))).presheaf.obj
            (.op (PrimeSpectrum.basicOpen r)) : Type) := by
  letI := cohomologyModule R N M degree
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  let V : ModuleCat R := cohomologyTildeModule R N M degree
  let f := cohomologyLocalizationUnitLinearMap' R N M r degree
  let g := (@tilde.toOpen (CommRingCat.of R) V
    (PrimeSpectrum.basicOpen r)).hom
  exact @IsLocalizedModule.linearEquiv R _ (Submonoid.powers r)
    _ _ _ _ _ _ _ _ _ f g
    (cohomologyLocalizationUnit_isLocalizedModule R N M r degree)
    (@tilde.instAwayCarrierCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecModuleCatPresheafModulesSheafModulesSpecToSheafOpBasicOpenHomToOpen
      (CommRingCat.of R) V r)

lemma basePrincipalOpens_isBasis :
    Opens.IsBasis (Set.range (basePrincipalOpen R)) := by
  have hfun : basePrincipalOpen R =
      (PrimeSpectrum.basicOpen : R →
        (Spec (CommRingCat.of R)).Opens) := by
    funext r
    exact @basicOpen_eq_of_affine (CommRingCat.of R) r
  rw [hfun]
  exact PrimeSpectrum.isBasis_basic_opens

set_option maxHeartbeats 2000000 in
noncomputable def cohomologyTildeBasicLinearEquiv [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (r : R) (degree : ℕ) :
    letI := cohomologyModule R N M degree
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyBaseModule R N M r degree
    M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) ≃ₗ[R]
      ((modulesSpecToSheaf.obj
        ((tilde.functor (CommRingCat.of R)).obj
          (cohomologyTildeModule R N M degree))).presheaf.obj
            (.op (basePrincipalOpen R r)) : Type) := by
  letI := cohomologyModule R N M degree
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  let T := (modulesSpecToSheaf.obj
    ((tilde.functor (CommRingCat.of R)).obj
      (cohomologyTildeModule R N M degree))).presheaf
  let h : basePrincipalOpen R r = PrimeSpectrum.basicOpen r :=
    @basicOpen_eq_of_affine (CommRingCat.of R) r
  exact (cohomologyTildePrimeBasicLinearEquiv R N M r degree).trans
    ((T.mapIso (eqToIso h).op).toLinearEquiv)

set_option maxHeartbeats 2000000 in
theorem cohomologyTildeBasicLinearEquiv_apply_unit [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (r : R) (degree : ℕ) (x : M.sheaf.H degree) :
    letI := cohomologyModule R N M degree
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyBaseModule R N M r degree
    cohomologyTildeBasicLinearEquiv R N M r degree
        (cohomologyLocalizationUnitLinearMap' R N M r degree x) =
      (@tilde.toOpen (CommRingCat.of R)
        (cohomologyTildeModule R N M degree)
        (basePrincipalOpen R r)).hom x := by
  letI := cohomologyModule R N M degree
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  let V : ModuleCat R := cohomologyTildeModule R N M degree
  let T := (modulesSpecToSheaf.obj
    ((tilde.functor (CommRingCat.of R)).obj V)).presheaf
  let h : basePrincipalOpen R r = PrimeSpectrum.basicOpen r :=
    @basicOpen_eq_of_affine (CommRingCat.of R) r
  change (T.map (eqToIso h).op.hom).hom
      (cohomologyTildePrimeBasicLinearEquiv R N M r degree
        (cohomologyLocalizationUnitLinearMap' R N M r degree x)) = _
  rw [cohomologyTildePrimeBasicLinearEquiv]
  rw [IsLocalizedModule.linearEquiv_apply]
  exact ConcreteCategory.congr_hom
    (@tilde.toOpen_res (CommRingCat.of R) V
      (PrimeSpectrum.basicOpen r) (basePrincipalOpen R r)
      (eqToIso h).hom) x

noncomputable def baseOpenSectionsRingHom
    (U : (Spec (CommRingCat.of R)).Opens) :
    R →+* Γ(Spec (CommRingCat.of R), U) :=
  ((Spec (CommRingCat.of R)).presheaf.map
    (homOfLE le_top).op).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

lemma baseOpenSectionsRingHom_basicOpen (r a : R) :
    baseOpenSectionsRingHom R (basePrincipalOpen R r) a =
      basePrincipalOpenSectionsRingHom R r
        (algebraMap R (Localization.Away r) a) := by
  rw [basePrincipalOpenSectionsRingHom_algebraMap]
  rfl

lemma baseOpenSectionsRingHom_restrict
    {U V : (Spec (CommRingCat.of R)).Opens} (h : V ≤ U) (a : R) :
    (Spec (CommRingCat.of R)).presheaf.map (homOfLE h).op
        (baseOpenSectionsRingHom R U a) =
      baseOpenSectionsRingHom R V a := by
  change (Spec (CommRingCat.of R)).presheaf.map (homOfLE h).op
      ((Spec (CommRingCat.of R)).presheaf.map
        (homOfLE le_top).op
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)) = _
  rw [← (Spec (CommRingCat.of R)).presheaf.map_comp_apply]
  rfl

set_option maxHeartbeats 2000000 in
noncomputable def cohomologyPrincipalRestrictionLinearMap
    (M : (scheme R N).Modules) {r s : R}
    (h : basePrincipalOpen R s ≤ basePrincipalOpen R r) (degree : ℕ) :
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyBaseModule R N M r degree
    letI := principalHPrimeCohomologyModule R N M s degree
    letI := principalHPrimeCohomologyBaseModule R N M s degree
    M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) →ₗ[R]
      M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R s) := by
  letI := Submission.HigherDirectImage.cohomologyPresheafModule
    (toSpec R N) M degree (basePrincipalOpen R r)
  letI := Submission.HigherDirectImage.cohomologyPresheafModule
    (toSpec R N) M degree (basePrincipalOpen R s)
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  letI := principalHPrimeCohomologyModule R N M s degree
  letI := principalHPrimeCohomologyBaseModule R N M s degree
  refine
    { toAddHom := ((M.sheaf.cohomologyPresheaf degree).map
        (((Opens.map (toSpec R N).base).map (homOfLE h)).op)).hom
      map_smul' := ?_ }
  intro a x
  have hs := Submission.HigherDirectImage.cohomologyPresheaf_map_smul
    (toSpec R N) M degree h
      (baseOpenSectionsRingHom R (basePrincipalOpen R r) a) x
  rw [baseOpenSectionsRingHom_restrict] at hs
  have hsource : a • x =
      baseOpenSectionsRingHom R (basePrincipalOpen R r) a • x := by
    change basePrincipalOpenSectionsRingHom R r
      (algebraMap R (Localization.Away r) a) • x = _
    rw [← baseOpenSectionsRingHom_basicOpen]
  let y : M.sheaf.H' degree
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R s) :=
    (M.sheaf.cohomologyPresheaf degree).map
      (((Opens.map (toSpec R N).base).map (homOfLE h)).op) x
  have htarget : a • y =
      baseOpenSectionsRingHom R (basePrincipalOpen R s) a • y := by
    change basePrincipalOpenSectionsRingHom R s
      (algebraMap R (Localization.Away s) a) • y =
        baseOpenSectionsRingHom R (basePrincipalOpen R s) a • y
    rw [← baseOpenSectionsRingHom_basicOpen]
  rw [hsource]
  simp only [RingHom.id_apply]
  change _ = a • y
  rw [htarget]
  exact hs

set_option maxHeartbeats 2000000 in
theorem cohomologyPrincipalRestrictionLinearMap_comp_unit
    (M : (scheme R N).Modules) {r s : R}
    (h : basePrincipalOpen R s ≤ basePrincipalOpen R r) (degree : ℕ)
    (x : M.sheaf.H degree) :
    letI := cohomologyModule R N M degree
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyBaseModule R N M r degree
    letI := principalHPrimeCohomologyModule R N M s degree
    letI := principalHPrimeCohomologyBaseModule R N M s degree
    cohomologyPrincipalRestrictionLinearMap R N M h degree
        (cohomologyLocalizationUnitLinearMap' R N M r degree x) =
      cohomologyLocalizationUnitLinearMap' R N M s degree x := by
  letI := cohomologyModule R N M degree
  letI := topHPrimeCohomologyModule R N M degree
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  letI := principalHPrimeCohomologyModule R N M s degree
  letI := principalHPrimeCohomologyBaseModule R N M s degree
  dsimp [cohomologyPrincipalRestrictionLinearMap,
    cohomologyLocalizationUnitLinearMap', basePrincipalRestrictionLinearMap]
  let P := M.sheaf.cohomologyPresheaf degree
  let ksr := (((Opens.map (toSpec R N).base).map (homOfLE h)).op)
  let krt := (((Opens.map (toSpec R N).base).map
    (homOfLE (show basePrincipalOpen R r ≤
      (⊤ : (Spec (CommRingCat.of R)).Opens) from le_top))).op)
  let kst := (((Opens.map (toSpec R N).base).map
    (homOfLE (show basePrincipalOpen R s ≤
      (⊤ : (Spec (CommRingCat.of R)).Opens) from le_top))).op)
  change P.map ksr (P.map krt
      (globalToTopHPrimeLinearEquiv' R N M degree x)) =
    P.map kst (globalToTopHPrimeLinearEquiv' R N M degree x)
  have hmaps : P.map krt ≫ P.map ksr = P.map kst := by
    dsimp only [ksr, krt, kst]
    rw [← P.map_comp]
    congr 1
  exact ConcreteCategory.congr_hom hmaps
    (globalToTopHPrimeLinearEquiv' R N M degree x)

set_option maxHeartbeats 2000000 in
theorem cohomologyTildeBasicLinearEquiv_naturality [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    {r s : R} (h : basePrincipalOpen R s ≤ basePrincipalOpen R r)
    (degree : ℕ) :
    letI := cohomologyModule R N M degree
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyBaseModule R N M r degree
    letI := principalHPrimeCohomologyModule R N M s degree
    letI := principalHPrimeCohomologyBaseModule R N M s degree
    ((modulesSpecToSheaf.obj
        ((tilde.functor (CommRingCat.of R)).obj
          (cohomologyTildeModule R N M degree))).presheaf.map
            (homOfLE h).op).hom.comp
        (cohomologyTildeBasicLinearEquiv R N M r degree).toLinearMap =
      (cohomologyTildeBasicLinearEquiv R N M s degree).toLinearMap.comp
        (cohomologyPrincipalRestrictionLinearMap R N M h degree) := by
  letI := cohomologyModule R N M degree
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  letI := principalHPrimeCohomologyModule R N M s degree
  letI := principalHPrimeCohomologyBaseModule R N M s degree
  let f := cohomologyLocalizationUnitLinearMap' R N M r degree
  letI : IsLocalizedModule (Submonoid.powers r) f :=
    cohomologyLocalizationUnit_isLocalizedModule R N M r degree
  apply IsLocalizedModule.ext (Submonoid.powers r) f
  · rintro ⟨a, ha⟩
    obtain ⟨n, rfl⟩ := ha
    let V := cohomologyTildeModule R N M degree
    let W : (Spec (CommRingCat.of R)).Modules :=
      @tilde (CommRingCat.of R) V
    letI : Module R Γ(W, basePrincipalOpen R s) := by
      change Module R (((modulesSpecToSheaf.obj
        (@tilde (CommRingCat.of R) V)).presheaf.obj
          (.op (basePrincipalOpen R s)) : ModuleCat R) : Type)
      infer_instance
    change IsUnit (algebraMap R
      (Module.End R Γ(W,
        basePrincipalOpen R s)) (r ^ n))
    have hr : basePrincipalOpen R r = PrimeSpectrum.basicOpen r :=
      @basicOpen_eq_of_affine (CommRingCat.of R) r
    rw [map_pow]
    exact (Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen
      (M := W) r (h.trans_eq hr)).pow n
  · ext x
    simp only [LinearMap.comp_apply]
    dsimp only [f]
    let V := cohomologyTildeModule R N M degree
    let T := (modulesSpecToSheaf.obj
      (@tilde (CommRingCat.of R) V)).presheaf
    change (T.map (homOfLE h).op).hom
        (cohomologyTildeBasicLinearEquiv R N M r degree
          (cohomologyLocalizationUnitLinearMap' R N M r degree x)) =
      cohomologyTildeBasicLinearEquiv R N M s degree
        (cohomologyPrincipalRestrictionLinearMap R N M h degree
          (cohomologyLocalizationUnitLinearMap' R N M r degree x))
    calc
      (T.map (homOfLE h).op).hom
          (cohomologyTildeBasicLinearEquiv R N M r degree
            (cohomologyLocalizationUnitLinearMap' R N M r degree x)) =
        (T.map (homOfLE h).op).hom
          ((@tilde.toOpen (CommRingCat.of R) V
            (basePrincipalOpen R r)).hom x) := congrArg _
              (cohomologyTildeBasicLinearEquiv_apply_unit R N M r degree x)
      _ = (@tilde.toOpen (CommRingCat.of R) V
            (basePrincipalOpen R s)).hom x :=
        ConcreteCategory.congr_hom
          (@tilde.toOpen_res (CommRingCat.of R) V
            (basePrincipalOpen R r) (basePrincipalOpen R s)
            (homOfLE h)) x
      _ = cohomologyTildeBasicLinearEquiv R N M s degree
          (cohomologyLocalizationUnitLinearMap' R N M s degree x) :=
        (cohomologyTildeBasicLinearEquiv_apply_unit R N M s degree x).symm
      _ = cohomologyTildeBasicLinearEquiv R N M s degree
          (cohomologyPrincipalRestrictionLinearMap R N M h degree
            (cohomologyLocalizationUnitLinearMap' R N M r degree x)) :=
        congrArg (cohomologyTildeBasicLinearEquiv R N M s degree)
          (cohomologyPrincipalRestrictionLinearMap_comp_unit
            R N M h degree x).symm

set_option maxHeartbeats 200000 in
noncomputable def cohomologyPresheafOverBase
    (M : (scheme R N).Modules) (degree : ℕ) :
    (Spec (CommRingCat.of R)).Opensᵒᵖ ⥤ ModuleCat R :=
  PresheafOfModules.forgetToPresheafModuleCatObj
      (.op (⊤ : (Spec (CommRingCat.of R)).Opens))
      (isTerminalTop.op)
      (Submission.HigherDirectImage.cohomologyPresheaf
        (toSpec R N) M degree) ⋙
    ModuleCat.restrictScalars
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

set_option maxHeartbeats 200000 in
noncomputable def cohomologyTildeBasicHom [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (r : R) (degree : ℕ) :
    (cohomologyPresheafOverBase R N M degree).obj
        (.op (basePrincipalOpen R r)) ⟶
      (modulesSpecToSheaf.obj
        ((tilde.functor (CommRingCat.of R)).obj
          (cohomologyTildeModule R N M degree))).presheaf.obj
            (.op (basePrincipalOpen R r)) := by
  letI := cohomologyModule R N M degree
  letI := Submission.HigherDirectImage.cohomologyPresheafModule
    (toSpec R N) M degree (basePrincipalOpen R r)
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  let P := (cohomologyPresheafOverBase R N M degree).obj
    (.op (basePrincipalOpen R r))
  let T := (modulesSpecToSheaf.obj
    ((tilde.functor (CommRingCat.of R)).obj
      (cohomologyTildeModule R N M degree))).presheaf.obj
        (.op (basePrincipalOpen R r))
  letI : Module R (P : Type) := P.isModule
  letI : Module R (T : Type) := T.isModule
  let e := cohomologyTildeBasicLinearEquiv R N M r degree
  exact ModuleCat.ofHom (X := P) (Y := T)
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun a x => by
        let source := M.sheaf.H' degree
          (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
        let x' : source := x
        have he := e.map_smul a x'
        change e (baseOpenSectionsRingHom R (basePrincipalOpen R r) a • x') =
          a • e x'
        change e (basePrincipalOpenSectionsRingHom R r
          (algebraMap R (Localization.Away r) a) • x') = a • e x' at he
        have ha : baseOpenSectionsRingHom R (basePrincipalOpen R r) a =
            basePrincipalOpenSectionsRingHom R r
              (algebraMap R (Localization.Away r) a) := by
          exact baseOpenSectionsRingHom_basicOpen R r a
        rw [ha]
        exact he }

set_option maxHeartbeats 100000 in
theorem cohomologyTildeBasicHom_naturality [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    {r s : R} (h : basePrincipalOpen R s ≤ basePrincipalOpen R r)
    (degree : ℕ) :
    cohomologyTildeBasicHom R N M r degree ≫
        (modulesSpecToSheaf.obj
          ((tilde.functor (CommRingCat.of R)).obj
            (cohomologyTildeModule R N M degree))).presheaf.map
              (homOfLE h).op =
      (cohomologyPresheafOverBase R N M degree).map
          (homOfLE h).op ≫
        cohomologyTildeBasicHom R N M s degree := by
  letI := cohomologyModule R N M degree
  let P := (cohomologyPresheafOverBase R N M degree).obj
    (.op (basePrincipalOpen R r))
  let T := (modulesSpecToSheaf.obj
    ((tilde.functor (CommRingCat.of R)).obj
      (cohomologyTildeModule R N M degree))).presheaf.obj
        (.op (basePrincipalOpen R s))
  letI : Module R (P : Type) := P.isModule
  letI : Module R (T : Type) := T.isModule
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx :
      ((modulesSpecToSheaf.obj
          ((tilde.functor (CommRingCat.of R)).obj
            (cohomologyTildeModule R N M degree))).presheaf.map
            (homOfLE h).op).hom
          (cohomologyTildeBasicLinearEquiv R N M r degree x) =
        cohomologyTildeBasicLinearEquiv R N M s degree
          ((M.sheaf.cohomologyPresheaf degree).map
            (((Opens.map (toSpec R N).base).map
              (homOfLE h)).op) x) := by
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyBaseModule R N M r degree
    letI := principalHPrimeCohomologyModule R N M s degree
    letI := principalHPrimeCohomologyBaseModule R N M s degree
    exact LinearMap.congr_fun
      (cohomologyTildeBasicLinearEquiv_naturality R N M h degree) x
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  change ((modulesSpecToSheaf.obj
      ((tilde.functor (CommRingCat.of R)).obj
        (cohomologyTildeModule R N M degree))).presheaf.map
          (homOfLE h).op).hom
      (cohomologyTildeBasicLinearEquiv R N M r degree x) =
    cohomologyTildeBasicLinearEquiv R N M s degree
      ((M.sheaf.cohomologyPresheaf degree).map
        (((Opens.map (toSpec R N).base).map (homOfLE h)).op) x)
  exact hx

set_option maxHeartbeats 1000000 in
noncomputable def cohomologyTildeBasisNatTrans [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (degree : ℕ) :
    (inducedFunctor (basePrincipalOpen R)).op ⋙
        cohomologyPresheafOverBase R N M degree ⟶
      (inducedFunctor (basePrincipalOpen R)).op ⋙
        (modulesSpecToSheaf.obj
          ((tilde.functor (CommRingCat.of R)).obj
            (cohomologyTildeModule R N M degree))).presheaf where
  app i := cohomologyTildeBasicHom R N M (show R from i.unop) degree
  naturality {_ _} k :=
    (cohomologyTildeBasicHom_naturality R N M k.unop.hom.le degree).symm

set_option maxHeartbeats 100000 in
noncomputable def cohomologyTildePresheafHomOverBase [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (degree : ℕ) :
    cohomologyPresheafOverBase R N M degree ⟶
      (modulesSpecToSheaf.obj
        ((tilde.functor (CommRingCat.of R)).obj
          (cohomologyTildeModule R N M degree))).presheaf :=
  TopCat.Sheaf.restrictHomEquivHom
    (cohomologyPresheafOverBase R N M degree)
    (modulesSpecToSheaf.obj
      ((tilde.functor (CommRingCat.of R)).obj
        (cohomologyTildeModule R N M degree)))
    (basePrincipalOpens_isBasis R)
      (cohomologyTildeBasisNatTrans R N M degree)

theorem cohomologyTildePresheafHomOverBase_app_basic
    [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (r : R) (degree : ℕ) :
    (cohomologyTildePresheafHomOverBase R N M degree).app
        (.op (basePrincipalOpen R r)) =
      cohomologyTildeBasicHom R N M r degree :=
  TopCat.Sheaf.extend_hom_app
    (cohomologyPresheafOverBase R N M degree)
    (modulesSpecToSheaf.obj
      ((tilde.functor (CommRingCat.of R)).obj
        (cohomologyTildeModule R N M degree)))
    (basePrincipalOpens_isBasis R)
    (cohomologyTildeBasisNatTrans R N M degree) r

set_option maxHeartbeats 200000 in
noncomputable def cohomologyTildeAddApp [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (degree : ℕ) (U : (Spec (CommRingCat.of R)).Opensᵒᵖ) :
    ((PresheafOfModules.toPresheaf
      (Spec (CommRingCat.of R)).ringCatSheaf.obj).obj
        (Submission.HigherDirectImage.cohomologyPresheaf
          (toSpec R N) M degree)).obj U ⟶
      (cohomologyTildeSheaf R N M degree).val.presheaf.obj U := by
  change AddCommGrpCat.of (M.sheaf.H' degree
      (toSpec R N ⁻¹ᵁ U.unop)) ⟶
    AddCommGrpCat.of ((((@modulesSpecToSheaf (CommRingCat.of R)).obj
      (cohomologyTildeSheaf R N M degree)).presheaf.obj U :
        ModuleCat R) : Type)
  let P := (cohomologyPresheafOverBase R N M degree).obj U
  letI : Module R (P : Type) := P.isModule
  exact AddCommGrpCat.ofHom
    { toFun := fun x =>
        (cohomologyTildePresheafHomOverBase R N M degree).app U x
      map_zero' := map_zero _
      map_add' := map_add _ }

set_option maxHeartbeats 200000 in
theorem cohomologyTildeAddApp_naturality [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (degree : ℕ) {U V : (Spec (CommRingCat.of R)).Opensᵒᵖ}
    (i : U ⟶ V) :
    cohomologyTildeAddApp R N M degree U ≫
        (cohomologyTildeSheaf R N M degree).val.presheaf.map i =
      ((PresheafOfModules.toPresheaf
        (Spec (CommRingCat.of R)).ringCatSheaf.obj).obj
          (Submission.HigherDirectImage.cohomologyPresheaf
            (toSpec R N) M degree)).map i ≫
        cohomologyTildeAddApp R N M degree V := by
  ext x
  exact CategoryTheory.congr_fun
    ((cohomologyTildePresheafHomOverBase R N M degree).naturality i) x |>.symm

set_option maxHeartbeats 100000 in
noncomputable def cohomologyTildeAddNatTrans [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (degree : ℕ) :
    (PresheafOfModules.toPresheaf
      (Spec (CommRingCat.of R)).ringCatSheaf.obj).obj
        (Submission.HigherDirectImage.cohomologyPresheaf
          (toSpec R N) M degree) ⟶
      (cohomologyTildeSheaf R N M degree).val.presheaf where
  app U := cohomologyTildeAddApp R N M degree U
  naturality {_ _} i :=
    (cohomologyTildeAddApp_naturality R N M degree i).symm

set_option maxHeartbeats 1000000 in
noncomputable def cohomologyTildePresheafHom [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (degree : ℕ) :
    Submission.HigherDirectImage.cohomologyPresheaf
        (toSpec R N) M degree ⟶
      (PresheafOfModules.restrictScalars
        (𝟙 (Spec (CommRingCat.of R)).ringCatSheaf.obj)).obj
          ((SheafOfModules.forget
            (Spec (CommRingCat.of R)).ringCatSheaf).obj
              (cohomologyTildeSheaf R N M degree)) := by
  let β := cohomologyTildePresheafHomOverBase R N M degree
  let φ := cohomologyTildeAddNatTrans R N M degree
  refine PresheafOfModules.homMk φ ?_
  intro U t m
  apply TopCat.Presheaf.IsSheaf.section_ext
    ((@modulesSpecToSheaf (CommRingCat.of R)).obj
      ((tilde.functor (CommRingCat.of R)).obj
        (cohomologyTildeModule R N M degree))).2
  intro x hxU
  obtain ⟨a, ⟨_, ⟨r, rfl⟩, rfl⟩, hxr, hrU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      hxU U.unop.2
  refine ⟨_, hrU, hxr, ?_⟩
  refine Eq.trans ?_ ((@tilde (CommRingCat.of R)
    (cohomologyTildeModule R N M degree)).val.map_smul
      (homOfLE hrU).op t (φ.app U m)).symm
  change (@tilde (CommRingCat.of R)
      (cohomologyTildeModule R N M degree)).val.map
        (homOfLE hrU).op (φ.app U (t • m)) = _
  have hn (z : M.sheaf.H' degree (toSpec R N ⁻¹ᵁ U.unop)) :
      φ.app (.op (PrimeSpectrum.basicOpen r))
          ((M.sheaf.cohomologyPresheaf degree).map
            (((Opens.map (toSpec R N).base).map
              (homOfLE hrU)).op) z) =
        (@tilde (CommRingCat.of R)
          (cohomologyTildeModule R N M degree)).val.map
            (homOfLE hrU).op (φ.app U z) :=
    ConcreteCategory.congr_hom (φ.naturality (homOfLE hrU).op) z
  rw [← hn, ← hn]
  letI : Module Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r)
      (M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ PrimeSpectrum.basicOpen r)) :=
    Submission.HigherDirectImage.cohomologyPresheafModule
      (toSpec R N) M degree (PrimeSpectrum.basicOpen r)
  have hs := Submission.HigherDirectImage.cohomologyPresheaf_map_smul
    (toSpec R N) M degree hrU t m
  refine (congrArg (fun z => φ.app
    (.op (PrimeSpectrum.basicOpen r)) z) hs).trans ?_
  let tD : Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) :=
    (Spec (CommRingCat.of R)).ringCatSheaf.obj.map
    (homOfLE hrU).op t
  let D := PrimeSpectrum.basicOpen r
  let source := M.sheaf.H' degree (toSpec R N ⁻¹ᵁ D)
  let target := (((@modulesSpecToSheaf (CommRingCat.of R)).obj
    ((tilde.functor (CommRingCat.of R)).obj
      (cohomologyTildeModule R N M degree))).presheaf.obj (.op D) :
        ModuleCat R)
  letI : Algebra R Γ(Spec (CommRingCat.of R), D) :=
    StructureSheaf.openAlgebra R (.op D)
  letI : IsLocalization.Away r Γ(Spec (CommRingCat.of R), D) :=
    StructureSheaf.IsLocalization.to_basicOpen R r
  letI : Module Γ(Spec (CommRingCat.of R), D) source := by
    change Module Γ(Spec (CommRingCat.of R), D)
      (M.sheaf.H' degree (toSpec R N ⁻¹ᵁ D))
    exact Submission.HigherDirectImage.cohomologyPresheafModule
      (toSpec R N) M degree D
  letI : Module R source := Module.compHom
    (R := Γ(Spec (CommRingCat.of R), D)) (S := R) source
      (algebraMap R Γ(Spec (CommRingCat.of R), D))
  letI : IsScalarTower R Γ(Spec (CommRingCat.of R), D) source :=
    .of_algebraMap_smul fun _ _ => rfl
  letI : Module Γ(Spec (CommRingCat.of R), D) (target : Type) := by
    change Module Γ(Spec (CommRingCat.of R), D)
      ((@tilde (CommRingCat.of R)
        (cohomologyTildeModule R N M degree)).val.obj (.op D))
    infer_instance
  letI : Module R (target : Type) := Module.compHom
    (R := Γ(Spec (CommRingCat.of R), D)) (S := R) target
      (algebraMap R Γ(Spec (CommRingCat.of R), D))
  letI : IsScalarTower R Γ(Spec (CommRingCat.of R), D) (target : Type) :=
    .of_algebraMap_smul fun _ _ => rfl
  let mD : source :=
    (M.sheaf.cohomologyPresheaf degree).map
      (((Opens.map (toSpec R N).base).map (homOfLE hrU)).op) m
  let yD : target := (β.app (.op D)).hom mD
  change (β.app (.op D)).hom
      (tD • mD) = tD • yD
  exact (IsLocalization.linearMap_compatibleSMul (Submonoid.powers r)
    Γ(Spec (CommRingCat.of R), D) source target).map_smul
      (β.app (.op D)).hom tD mD

set_option maxHeartbeats 200000 in
theorem cohomologyTildePresheafHom_app_basic_bijective
    [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (r : R) (degree : ℕ) :
    Function.Bijective
      (((PresheafOfModules.toPresheaf
        (Spec (CommRingCat.of R)).ringCatSheaf.obj).map
          (cohomologyTildePresheafHom R N M degree)).app
            (.op (basePrincipalOpen R r))) := by
  let α := (((PresheafOfModules.toPresheaf
    (Spec (CommRingCat.of R)).ringCatSheaf.obj).map
      (cohomologyTildePresheafHom R N M degree)).app
        (.op (basePrincipalOpen R r))).hom
  let e := cohomologyTildeBasicLinearEquiv R N M r degree
  have hα : (α : _ → _) = e := by
    funext x
    change (cohomologyTildePresheafHomOverBase R N M degree).app
      (.op (basePrincipalOpen R r)) x = e x
    rw [cohomologyTildePresheafHomOverBase_app_basic]
    rfl
  rw [hα]
  exact e.bijective

set_option maxHeartbeats 200000 in
theorem cohomologyTildePresheafHom_isLocallyInjective
    [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (degree : ℕ) :
    PresheafOfModules.IsLocallyInjective
      (Opens.grothendieckTopology (Spec (CommRingCat.of R)))
      (cohomologyTildePresheafHom R N M degree) := by
  let α := (PresheafOfModules.toPresheaf
    (Spec (CommRingCat.of R)).ringCatSheaf.obj).map
      (cohomologyTildePresheafHom R N M degree)
  let G := (PresheafOfModules.toPresheaf
    (Spec (CommRingCat.of R)).ringCatSheaf.obj).obj
      ((PresheafOfModules.restrictScalars
        (𝟙 (Spec (CommRingCat.of R)).ringCatSheaf.obj)).obj
          ((SheafOfModules.forget
            (Spec (CommRingCat.of R)).ringCatSheaf).obj
              (cohomologyTildeSheaf R N M degree)))
  change Presheaf.IsLocallyInjective
    (Opens.grothendieckTopology (Spec (CommRingCat.of R))) α
  constructor
  intro U s t hst
  rw [Opens.mem_grothendieckTopology]
  intro x hxU
  obtain ⟨V, ⟨r, rfl⟩, hxV, hVU⟩ :=
    Opens.isBasis_iff_nbhd.mp (basePrincipalOpens_isBasis R) hxU
  refine ⟨basePrincipalOpen R r, homOfLE hVU, ?_, hxV⟩
  change _ = _
  apply (cohomologyTildePresheafHom_app_basic_bijective
    R N M r degree).injective
  have hcomp := congrArg
    (fun z => G.map (homOfLE hVU).op z) hst
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply] at hcomp
  simpa only [← ConcreteCategory.comp_apply, α, α.naturality] using hcomp

set_option maxHeartbeats 200000 in
theorem cohomologyTildePresheafHom_isLocallySurjective
    [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (degree : ℕ) :
    PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology (Spec (CommRingCat.of R)))
      (cohomologyTildePresheafHom R N M degree) := by
  let α := (PresheafOfModules.toPresheaf
    (Spec (CommRingCat.of R)).ringCatSheaf.obj).map
      (cohomologyTildePresheafHom R N M degree)
  exact (TopCat.Presheaf.isLocallySurjective_iff α).2 (by
    intro U t x hxU
    obtain ⟨V, ⟨r, rfl⟩, hxV, hVU⟩ :=
      Opens.isBasis_iff_nbhd.mp (basePrincipalOpens_isBasis R) hxU
    obtain ⟨s, hs⟩ :=
      (cohomologyTildePresheafHom_app_basic_bijective
        R N M r degree).surjective
        ((cohomologyTildeSheaf R N M degree).val.presheaf.map
          (homOfLE hVU).op t)
    exact ⟨basePrincipalOpen R r, hVU, ⟨s, hs⟩, hxV⟩)

set_option maxHeartbeats 200000 in
noncomputable def cohomologyTildeComparison [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (degree : ℕ) :
    Submission.HigherDirectImage.obj (toSpec R N) M degree ⟶
      cohomologyTildeSheaf R N M degree :=
  (PresheafOfModules.sheafificationHomEquiv
    (𝟙 (Spec (CommRingCat.of R)).ringCatSheaf.obj)).symm
      (cohomologyTildePresheafHom R N M degree)

set_option maxHeartbeats 500000 in
theorem cohomologyTildeComparison_isIso [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (degree : ℕ) :
    IsIso (cohomologyTildeComparison R N M degree) := by
  change @IsIso
    (SheafOfModules (Spec (CommRingCat.of R)).ringCatSheaf) _ _ _
      (cohomologyTildeComparison R N M degree)
  let g := cohomologyTildePresheafHom R N M degree
  let α := (PresheafOfModules.toPresheaf
    (Spec (CommRingCat.of R)).ringCatSheaf.obj).map g
  letI : PresheafOfModules.IsLocallyInjective
      (Opens.grothendieckTopology (Spec (CommRingCat.of R))) g :=
    cohomologyTildePresheafHom_isLocallyInjective R N M degree
  letI : PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology (Spec (CommRingCat.of R))) g :=
    cohomologyTildePresheafHom_isLocallySurjective R N M degree
  have hW : (Opens.grothendieckTopology
      (Spec (CommRingCat.of R))).W α :=
    (Opens.grothendieckTopology
      (Spec (CommRingCat.of R))).W_of_isLocallyBijective α
  letI hαIso : IsIso ((presheafToSheaf
      (Opens.grothendieckTopology (Spec (CommRingCat.of R)))
        AddCommGrpCat).map α) :=
    ((Opens.grothendieckTopology
      (Spec (CommRingCat.of R))).W_iff α).mp hW
  letI hmapIso : IsIso ((presheafToSheaf
      (Opens.grothendieckTopology (Spec (CommRingCat.of R)))
        AddCommGrpCat).map
          ((PresheafOfModules.toPresheaf
            (Spec (CommRingCat.of R)).ringCatSheaf.obj).map g)) := by
    simpa only [α] using hαIso
  letI hcounitIso : IsIso ((sheafificationAdjunction
      (Opens.grothendieckTopology (Spec (CommRingCat.of R)))
        AddCommGrpCat).counit.app
          ((SheafOfModules.toSheaf
            (Spec (CommRingCat.of R)).ringCatSheaf).obj
              (cohomologyTildeSheaf R N M degree))) :=
    isIso_sheafificationAdjunction_counit _
  letI : (SheafOfModules.toSheaf
      (Spec (CommRingCat.of R)).ringCatSheaf).ReflectsIsomorphisms := by
    have : (SheafOfModules.toSheaf
        (Spec (CommRingCat.of R)).ringCatSheaf ⋙
          sheafToPresheaf
            (Opens.grothendieckTopology (Spec (CommRingCat.of R)))
              AddCommGrpCat).ReflectsIsomorphisms :=
      inferInstanceAs ((SheafOfModules.forget
        (Spec (CommRingCat.of R)).ringCatSheaf ⋙
          PresheafOfModules.toPresheaf
            (Spec (CommRingCat.of R)).ringCatSheaf.obj).ReflectsIsomorphisms)
    exact reflectsIsomorphisms_of_comp
      (SheafOfModules.toSheaf
        (Spec (CommRingCat.of R)).ringCatSheaf)
      (sheafToPresheaf
        (Opens.grothendieckTopology (Spec (CommRingCat.of R)))
          AddCommGrpCat)
  apply (isIso_iff_of_reflects_iso
    (C := SheafOfModules
      (Spec (CommRingCat.of R)).ringCatSheaf)
    (cohomologyTildeComparison R N M degree)
      (SheafOfModules.toSheaf
        (Spec (CommRingCat.of R)).ringCatSheaf)).mp
  change IsIso ((SheafOfModules.toSheaf
    (Spec (CommRingCat.of R)).ringCatSheaf).map
      ((PresheafOfModules.sheafificationHomEquiv
        (𝟙 (Spec (CommRingCat.of R)).ringCatSheaf.obj)).symm g))
  rw [PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm]
  rw [Adjunction.homEquiv_counit]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hmapIso hcounitIso

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem cohomologyTildeSheaf_isFinitePresentation
    [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (degree : ℕ) :
    (cohomologyTildeSheaf R N M degree).IsFinitePresentation := by
  letI := cohomologyModule R N M degree
  letI : Module.Finite R (M.sheaf.H degree) :=
    finite_cohomology R N M degree
  letI : Module.FinitePresentation R (M.sheaf.H degree) :=
    Module.finitePresentation_of_finite R (M.sheaf.H degree)
  obtain ⟨s, hs, hker⟩ :=
    (inferInstance : Module.FinitePresentation R (M.sheaf.H degree)).out
  obtain ⟨t, htfinite, ht⟩ := Submodule.fg_def.mp hker
  let P := presentationTilde
    (R := CommRingCat.of R) (cohomologyTildeModule R N M degree)
      (s : Set (M.sheaf.H degree)) hs t ht
  letI : P.IsFinite := by
    constructor
    · constructor
      change Finite s
      infer_instance
    · constructor
      change Finite t
      exact htfinite
  let q := P.quasicoherentData
  refine ⟨q, ?_⟩
  constructor
  intro i
  refine { isFiniteType_generators := ?_, isFiniteType_relations := ?_ }
  · constructor
    change Finite P.generators.I
    infer_instance
  · constructor
    change Finite P.relations.I
    infer_instance

end
end Submission.ProjectiveSpace

namespace Submission.HigherDirectImage

noncomputable section

variable (R : Type) [CommRing R] (N : ℕ)

set_option maxHeartbeats 500000 in
theorem projectiveSpace_isFinitePresentation [IsNoetherianRing R]
    (M : (Submission.ProjectiveSpace.scheme R N).Modules)
    [M.IsFinitePresentation] (degree : ℕ) :
    (obj (Submission.ProjectiveSpace.toSpec R N) M degree).IsFinitePresentation := by
  let c : SheafOfModules.Hom
      (obj (Submission.ProjectiveSpace.toSpec R N) M degree)
      (Submission.ProjectiveSpace.cohomologyTildeSheaf R N M degree) :=
    Submission.ProjectiveSpace.cohomologyTildeComparison R N M degree
  letI : @IsIso
      (SheafOfModules
        (Spec (CommRingCat.of R)).ringCatSheaf) _ _ _ c :=
    Submission.ProjectiveSpace.cohomologyTildeComparison_isIso
      R N M degree
  exact (SheafOfModules.isFinitePresentation
    (Spec (CommRingCat.of R)).ringCatSheaf).prop_of_iso
      (asIso c).symm
      (Submission.ProjectiveSpace.cohomologyTildeSheaf_isFinitePresentation
        R N M degree)

end

end Submission.HigherDirectImage
