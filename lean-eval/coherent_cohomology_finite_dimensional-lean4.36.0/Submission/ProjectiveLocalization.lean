import Submission.ProjectiveFiniteness

open CategoryTheory AlgebraicGeometry TopologicalSpace TensorProduct
open CategoryTheory.Limits Opposite

namespace Submission.ProjectiveSpace

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

attribute [local instance] Classical.propDecidable

variable (R : Type) [CommRing R] (N : ℕ)

noncomputable def localizationRestrictIso
    (M : (scheme R N).Modules) (r : R) :
    M.restrict (localizationProjMap R N r) ≅
      (M.restrict
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r).ι).restrict
          (localizationProjIsoPrincipalOpen R N r).hom :=
  ((Scheme.Modules.restrictFunctorCongr
      (localizationProjIsoPrincipalOpen_hom_ι R N r).symm).app M) ≪≫
    ((Scheme.Modules.restrictFunctorComp
      (localizationProjIsoPrincipalOpen R N r).hom
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r).ι).app M)

noncomputable def localizationRestrictedSheafIso
    (M : (scheme R N).Modules) (r : R) :
    (M.restrict (localizationProjMap R N r)).sheaf ≅
      (localizationSheafRestrictionFunctor R N r).obj M.sheaf := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let e := localizationProjIsoPrincipalOpen R N r
  let MU := M.restrict U.ι
  let eModule : (M.restrict (localizationProjMap R N r)).sheaf ≅
      (MU.restrict e.hom).sheaf :=
    (SheafOfModules.toSheaf
      (scheme (Localization.Away r) N).ringCatSheaf).mapIso
        (localizationRestrictIso R N M r)
  let eRestrict : (MU.restrict e.hom).sheaf ≅
      (Submission.AffineAcyclicity.topSheafEquiv
        (Scheme.forgetToTop.mapIso e.symm)).functor.obj MU.sheaf :=
    Submission.AffineAcyclicity.restrictIsoTopSheafEquiv e.symm MU
  let eOver : U.sheafEquivOver.functor.obj (M.sheaf.over U) ≅ MU.sheaf :=
    Submission.AffineAcyclicity.overSheafEquivRestrict U M
  exact eModule ≪≫ eRestrict ≪≫
    (Submission.AffineAcyclicity.topSheafEquiv
      (Scheme.forgetToTop.mapIso e.symm)).functor.mapIso eOver.symm

noncomputable def principalHPrimeCohomologyAddEquiv
    (M : (scheme R N).Modules) (r : R) (degree : ℕ) :
    M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) ≃+
      (M.restrict (localizationProjMap R N r)).sheaf.H degree :=
  (Submission.SheafCohomology.hPrimeAddEquivOver
    (Opens.grothendieckTopology (scheme R N)) M.sheaf degree
    (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).trans <|
      (localizationRestrictionCohomologyAddEquiv R N r M.sheaf degree).symm |>.trans <|
        (Submission.AffineAcyclicity.sheafHCongr
          (localizationRestrictedSheafIso R N M r) degree).symm

theorem principalHPrimeCohomology_subsingleton
    [IsNoetherianRing R] (M : (scheme R N).Modules) [M.IsQuasicoherent]
    (r : R) (degree : ℕ) (hdegree : N < degree) :
    Subsingleton (M.sheaf.H' degree
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) := by
  let A := Localization.Away r
  letI : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing (Submonoid.powers r) A (by infer_instance)
  let Mr := M.restrict (localizationProjMap R N r)
  letI : Mr.IsQuasicoherent := by
    dsimp [Mr]
    infer_instance
  have hz := vanishing_above_dimension A N Mr degree hdegree
  rw [AddCommGrpCat.isZero_iff_subsingleton] at hz
  let e := principalHPrimeCohomologyAddEquiv R N M r degree
  exact ⟨fun x y => e.injective (hz.elim _ _)⟩

noncomputable def globalToTopHPrimeAddEquiv
    (M : (scheme R N).Modules) (degree : ℕ) :
    M.sheaf.H degree ≃+
      M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) :=
  let hTop : toSpec R N ⁻¹ᵁ
      (⊤ : (Spec (CommRingCat.of R)).Opens) = (⊤ : (scheme R N).Opens) := by
    simp
  let P := Sheaf.cohomologyPresheafFunctor
    (Opens.grothendieckTopology (scheme R N)) degree
  (Submission.SheafCohomology.hPrimeTopAddEquivH
      M.sheaf degree isTerminalTop).symm |>.trans
    (((P.obj M.sheaf).mapIso
      (eqToIso hTop).op).addCommGroupIsoToAddEquiv)

set_option maxHeartbeats 5000000 in
lemma globalToTopHPrimeAddEquiv_naturality
    {M P : (scheme R N).Modules} (g : M ⟶ P)
    (degree : ℕ) (x : M.sheaf.H degree) :
    globalToTopHPrimeAddEquiv R N P degree
        (Sheaf.H.map ((SheafOfModules.toSheaf
          (scheme R N).ringCatSheaf).map g) degree x) =
      (((Sheaf.cohomologyPresheafFunctor
        (Opens.grothendieckTopology (scheme R N)) degree).map
          ((SheafOfModules.toSheaf
            (scheme R N).ringCatSheaf).map g)).app
        (.op (toSpec R N ⁻¹ᵁ
          (⊤ : (Spec (CommRingCat.of R)).Opens))))
        (globalToTopHPrimeAddEquiv R N M degree x) := by
  let hTop : toSpec R N ⁻¹ᵁ
      (⊤ : (Spec (CommRingCat.of R)).Opens) = (⊤ : (scheme R N).Opens) := by
    simp
  let C := Sheaf.cohomologyPresheafFunctor
    (Opens.grothendieckTopology (scheme R N)) degree
  let g₀ := (SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map g
  let EM := Submission.SheafCohomology.hPrimeTopAddEquivH
    M.sheaf degree isTerminalTop
  let EP := Submission.SheafCohomology.hPrimeTopAddEquivH
    P.sheaf degree isTerminalTop
  let RM := ((C.obj M.sheaf).mapIso
    (eqToIso hTop).op).addCommGroupIsoToAddEquiv
  let RP := ((C.obj P.sheaf).mapIso
    (eqToIso hTop).op).addCommGroupIsoToAddEquiv
  change RP (EP.symm (Sheaf.H.map g₀ degree x)) =
    ((C.map g₀).app (.op _)) (RM (EM.symm x))
  have ht := Submission.SheafCohomology.hPrimeTopAddEquivH_naturality
    g₀ degree isTerminalTop (EM.symm x)
  have ht' : EP.symm (Sheaf.H.map g₀ degree x) =
      ((C.map g₀).app (.op ⊤)) (EM.symm x) := by
    change EP (((C.map g₀).app (.op ⊤)) (EM.symm x)) =
      Sheaf.H.map g₀ degree (EM (EM.symm x)) at ht
    rw [EM.apply_symm_apply] at ht
    apply EP.injective
    rw [EP.apply_symm_apply]
    exact ht.symm
  rw [ht']
  have hn := (C.map g₀).naturality (eqToIso hTop).op.hom
  exact (ConcreteCategory.congr_hom hn (EM.symm x)).symm

set_option maxHeartbeats 5000000 in
noncomputable def globalToTopHPrimeLinearEquiv'
    (M : (scheme R N).Modules) (degree : ℕ) :
    letI := cohomologyModule R N M degree
    letI := topHPrimeCohomologyModule R N M degree
    M.sheaf.H degree ≃ₗ[R]
      M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) := by
  letI := cohomologyModule R N M degree
  letI := topLocalCohomologyModule R N M degree
  letI := topHPrimeCohomologyModule R N M degree
  let eOver := Submission.SheafCohomology.hPrimeAddEquivOver
    (Opens.grothendieckTopology (scheme R N)) M.sheaf degree
    (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens))
  exact (globalToTopHPrimeAddEquiv R N M degree).toLinearEquiv fun r x => by
    apply (eOver.linearEquiv R).injective
    change eOver (globalToTopHPrimeAddEquiv R N M degree (r • x)) =
      eOver (r • globalToTopHPrimeAddEquiv R N M degree x)
    have hm : eOver (r • globalToTopHPrimeAddEquiv R N M degree x) =
        r • eOver (globalToTopHPrimeAddEquiv R N M degree x) :=
      (eOver.linearEquiv R).map_smul r
        (globalToTopHPrimeAddEquiv R N M degree x)
    rw [hm]
    change topCohomologyAddEquiv R N M degree (r • x) =
      r • topCohomologyAddEquiv R N M degree x
    exact topCohomologyAddEquiv_smul R N M degree r x

set_option maxHeartbeats 5000000 in
noncomputable def cohomologyLocalizationUnitLinearMap'
    (M : (scheme R N).Modules) (r : R) (degree : ℕ) :
    letI := cohomologyModule R N M degree
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyBaseModule R N M r degree
    M.sheaf.H degree →ₗ[R]
      M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) := by
  letI := cohomologyModule R N M degree
  letI := topHPrimeCohomologyModule R N M degree
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  exact (basePrincipalRestrictionLinearMap R N M r degree).comp
    (globalToTopHPrimeLinearEquiv' R N M degree).toLinearMap

set_option maxHeartbeats 5000000 in
noncomputable def cohomologyBaseChangeLinearMap'
    (M : (scheme R N).Modules) (r : R) (degree : ℕ) :
    letI := cohomologyModule R N M degree
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyBaseModule R N M r degree
    Localization.Away r ⊗[R] M.sheaf.H degree →ₗ[Localization.Away r]
      M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) := by
  letI := cohomologyModule R N M degree
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  letI : IsScalarTower R (Localization.Away r)
      (M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact LinearMap.liftBaseChange (Localization.Away r)
    (cohomologyLocalizationUnitLinearMap' R N M r degree)

lemma cohomologyLocalizationUnitLinearMap_naturality
    {M P : (scheme R N).Modules} (g : M ⟶ P) (r : R) (degree : ℕ)
    (x : M.sheaf.H degree) :
    letI := cohomologyModule R N M degree
    letI := cohomologyModule R N P degree
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyBaseModule R N M r degree
    letI := principalHPrimeCohomologyModule R N P r degree
    letI := principalHPrimeCohomologyBaseModule R N P r degree
    cohomologyLocalizationUnitLinearMap' R N P r degree
        (cohomologyMapLinear R N g degree x) =
      (((Sheaf.cohomologyPresheafFunctor
        (Opens.grothendieckTopology (scheme R N)) degree).map
          ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map g)).app
            (.op (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)))
        (cohomologyLocalizationUnitLinearMap' R N M r degree x) := by
  dsimp [cohomologyLocalizationUnitLinearMap',
    basePrincipalRestrictionLinearMap, globalToTopHPrimeLinearEquiv']
  let C := Sheaf.cohomologyPresheafFunctor
    (Opens.grothendieckTopology (scheme R N)) degree
  let g₀ := (SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map g
  let k := (Opens.map (toSpec R N).base).map
    (homOfLE (show basePrincipalOpen R r ≤
      (⊤ : (Spec (CommRingCat.of R)).Opens) from le_top))
  change (P.sheaf.cohomologyPresheaf degree).map k.op
      (globalToTopHPrimeAddEquiv R N P degree (Sheaf.H.map g₀ degree x)) =
    ((C.map g₀).app (.op _)) ((M.sheaf.cohomologyPresheaf degree).map k.op
      (globalToTopHPrimeAddEquiv R N M degree x))
  rw [globalToTopHPrimeAddEquiv_naturality]
  have hn := (C.map g₀).naturality k.op
  exact ConcreteCategory.congr_hom hn.symm
    (globalToTopHPrimeAddEquiv R N M degree x)

noncomputable def hPrimeMapAddHom {M P : (scheme R N).Modules}
    (g : M ⟶ P) (degree : ℕ) (U : (scheme R N).Opens) :
    M.sheaf.H' degree U →+ P.sheaf.H' degree U :=
  (((Sheaf.cohomologyPresheafFunctor
    (Opens.grothendieckTopology (scheme R N)) degree).map
      ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map g)).app (.op U)).hom

noncomputable def hPrimeMapLinear {M P : (scheme R N).Modules}
    (g : M ⟶ P) (r : R) (degree : ℕ) :
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyModule R N P r degree
    M.sheaf.H' degree (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) →ₗ[
      Localization.Away r]
      P.sheaf.H' degree (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) := by
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyModule R N P r degree
  refine
    { toAddHom := hPrimeMapAddHom R N g degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
      map_smul' := ?_ }
  intro a x
  exact Submission.HigherDirectImage.cohomologyPresheafMap_smul_coeff
    (toSpec R N) g degree (basePrincipalOpen R r)
      (basePrincipalOpenSectionsRingHom R r a) x

lemma cohomologyBaseChangeLinearMap_naturality
    {M P : (scheme R N).Modules} (g : M ⟶ P) (r : R) (degree : ℕ) :
    letI := cohomologyModule R N M degree
    letI := cohomologyModule R N P degree
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyBaseModule R N M r degree
    letI := principalHPrimeCohomologyModule R N P r degree
    letI := principalHPrimeCohomologyBaseModule R N P r degree
    ∀ z : Localization.Away r ⊗[R] M.sheaf.H degree,
    cohomologyBaseChangeLinearMap' R N P r degree
        ((cohomologyMapLinear R N g degree).baseChange (Localization.Away r) z) =
      hPrimeMapLinear R N g r degree
        (cohomologyBaseChangeLinearMap' R N M r degree z) := by
  letI := cohomologyModule R N M degree
  letI := cohomologyModule R N P degree
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  letI := principalHPrimeCohomologyModule R N P r degree
  letI := principalHPrimeCohomologyBaseModule R N P r degree
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
      simp only [LinearMap.baseChange_tmul, cohomologyBaseChangeLinearMap',
        LinearMap.liftBaseChange_tmul, LinearMap.map_smul]
      rw [cohomologyLocalizationUnitLinearMap_naturality]
      rfl
  | add x y hx hy => simp only [map_add, hx, hy]

noncomputable def kernelConnectingHPrimeAddHom
    {M P : (scheme R N).Modules} (f : M ⟶ P) [Epi f]
    (degree : ℕ) (U : (scheme R N).Opens) :
    P.sheaf.H' degree U →+ (kernel f).sheaf.H' (degree + 1) U := by
  let S := kernelSheafShortComplex R N f
  let hS := kernelSheafShortExact R N f
  let X := (presheafToSheaf (Opens.grothendieckTopology (scheme R N))
    AddCommGrpCat).obj (yoneda.obj U ⋙ AddCommGrpCat.free)
  change Abelian.Ext X S.X₃ degree →+ Abelian.Ext X S.X₁ (degree + 1)
  exact hS.extClass.postcomp X (rfl : degree + 1 = degree + 1)

lemma hPrime_exact_left {M P : (scheme R N).Modules}
    (f : M ⟶ P) [Epi f] (degree : ℕ) (U : (scheme R N).Opens) :
    Function.Exact
      (hPrimeMapAddHom R N (kernel.ι f) degree U)
      (hPrimeMapAddHom R N f degree U) := by
  let S := kernelSheafShortComplex R N f
  let hS := kernelSheafShortExact R N f
  let X := (presheafToSheaf (Opens.grothendieckTopology (scheme R N))
    AddCommGrpCat).obj (yoneda.obj U ⋙ AddCommGrpCat.free)
  have h := Abelian.Ext.covariant_sequence_exact₂' X hS degree
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  change Function.Exact
    ((Abelian.Ext.mk₀ S.f).postcomp X (add_zero degree))
    ((Abelian.Ext.mk₀ S.g).postcomp X (add_zero degree)) at h
  exact h

lemma hPrime_exact_middle {M P : (scheme R N).Modules}
    (f : M ⟶ P) [Epi f] (degree : ℕ) (U : (scheme R N).Opens) :
    Function.Exact
      (hPrimeMapAddHom R N f degree U)
      (kernelConnectingHPrimeAddHom R N f degree U) := by
  let S := kernelSheafShortComplex R N f
  let hS := kernelSheafShortExact R N f
  let X := (presheafToSheaf (Opens.grothendieckTopology (scheme R N))
    AddCommGrpCat).obj (yoneda.obj U ⋙ AddCommGrpCat.free)
  have h := Abelian.Ext.covariant_sequence_exact₃'
    X hS degree (degree + 1) rfl
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  change Function.Exact
    ((Abelian.Ext.mk₀ S.g).postcomp X (add_zero degree))
    (hS.extClass.postcomp X (rfl : degree + 1 = degree + 1)) at h
  change Function.Exact
    ((Abelian.Ext.mk₀ S.g).postcomp X (add_zero degree))
    (hS.extClass.postcomp X (rfl : degree + 1 = degree + 1))
  exact h

lemma hPrime_exact_right {M P : (scheme R N).Modules}
    (f : M ⟶ P) [Epi f] (degree : ℕ) (U : (scheme R N).Opens) :
    Function.Exact
      (kernelConnectingHPrimeAddHom R N f degree U)
      (hPrimeMapAddHom R N (kernel.ι f) (degree + 1) U) := by
  let S := kernelSheafShortComplex R N f
  let hS := kernelSheafShortExact R N f
  let X := (presheafToSheaf (Opens.grothendieckTopology (scheme R N))
    AddCommGrpCat).obj (yoneda.obj U ⋙ AddCommGrpCat.free)
  have h := Abelian.Ext.covariant_sequence_exact₁'
    X hS degree (degree + 1) rfl
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  change Function.Exact
    (hS.extClass.postcomp X (rfl : degree + 1 = degree + 1))
    ((Abelian.Ext.mk₀ S.f).postcomp X (add_zero (degree + 1))) at h
  change Function.Exact
    (hS.extClass.postcomp X (rfl : degree + 1 = degree + 1))
    ((Abelian.Ext.mk₀ S.f).postcomp X (add_zero (degree + 1)))
  exact h

lemma kernel_cohomology_exact_left {M P : (scheme R N).Modules}
    (f : M ⟶ P) [Epi f] (degree : ℕ) :
    letI := cohomologyModule R N (kernel f) degree
    letI := cohomologyModule R N M degree
    letI := cohomologyModule R N P degree
    Function.Exact
      (cohomologyMapLinear R N (kernel.ι f) degree)
      (cohomologyMapLinear R N f degree) := by
  letI := cohomologyModule R N (kernel f) degree
  letI := cohomologyModule R N M degree
  letI := cohomologyModule R N P degree
  let S := kernelSheafShortComplex R N f
  let hS := kernelSheafShortExact R N f
  let X := (constantSheaf (Opens.grothendieckTopology (scheme R N))
    AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ))
  have h := Abelian.Ext.covariant_sequence_exact₂' X hS degree
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  change Function.Exact
    ((Abelian.Ext.mk₀ S.f).postcomp X (add_zero degree))
    ((Abelian.Ext.mk₀ S.g).postcomp X (add_zero degree)) at h
  exact h

lemma kernel_cohomology_exact_right {M P : (scheme R N).Modules}
    (f : M ⟶ P) [Epi f] (degree : ℕ) :
    letI := cohomologyModule R N P degree
    letI := cohomologyModule R N (kernel f) (degree + 1)
    letI := cohomologyModule R N M (degree + 1)
    Function.Exact
      (kernelConnectingLinearMap R N f degree)
      (cohomologyMapLinear R N (kernel.ι f) (degree + 1)) := by
  letI := cohomologyModule R N P degree
  letI := cohomologyModule R N (kernel f) (degree + 1)
  letI := cohomologyModule R N M (degree + 1)
  let S := kernelSheafShortComplex R N f
  let hS := kernelSheafShortExact R N f
  let X := (constantSheaf (Opens.grothendieckTopology (scheme R N))
    AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ))
  have h := Abelian.Ext.covariant_sequence_exact₁'
    X hS degree (degree + 1) rfl
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  change Function.Exact
    (hS.extClass.postcomp X (rfl : degree + 1 = degree + 1))
    ((Abelian.Ext.mk₀ S.f).postcomp X (add_zero (degree + 1))) at h
  exact h

set_option maxHeartbeats 500000 in
lemma cohomologyLocalizationUnitLinearMap_connecting
    {M P : (scheme R N).Modules} (f : M ⟶ P) [Epi f]
    (r : R) (degree : ℕ) (x : P.sheaf.H degree) :
    letI := cohomologyModule R N P degree
    letI := cohomologyModule R N (kernel f) (degree + 1)
    letI := principalHPrimeCohomologyModule R N P r degree
    letI := principalHPrimeCohomologyBaseModule R N P r degree
    letI := principalHPrimeCohomologyModule R N (kernel f) r (degree + 1)
    letI := principalHPrimeCohomologyBaseModule R N (kernel f) r (degree + 1)
    cohomologyLocalizationUnitLinearMap' R N (kernel f) r (degree + 1)
        (kernelConnectingLinearMap R N f degree x) =
      kernelConnectingHPrimeAddHom R N f degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
        (cohomologyLocalizationUnitLinearMap' R N P r degree x) := by
  letI := cohomologyModule R N P degree
  letI := cohomologyModule R N (kernel f) (degree + 1)
  letI := principalHPrimeCohomologyModule R N P r degree
  letI := principalHPrimeCohomologyBaseModule R N P r degree
  letI := principalHPrimeCohomologyModule R N (kernel f) r (degree + 1)
  letI := principalHPrimeCohomologyBaseModule R N (kernel f) r (degree + 1)
  dsimp [cohomologyLocalizationUnitLinearMap', basePrincipalRestrictionLinearMap,
    globalToTopHPrimeLinearEquiv', globalToTopHPrimeAddEquiv]
  rw [show (Submission.SheafCohomology.hPrimeTopAddEquivH
      P.sheaf degree isTerminalTop).symm x =
      (Abelian.Ext.mk₀ (Submission.SheafCohomology.terminalFreeSheafIso
        (Opens.grothendieckTopology (scheme R N)) isTerminalTop).hom).comp
          x (zero_add degree) from rfl]
  rw [show (Submission.SheafCohomology.hPrimeTopAddEquivH
      (kernel f).sheaf (degree + 1) isTerminalTop).symm
        (kernelConnectingLinearMap R N f degree x) =
      (Abelian.Ext.mk₀ (Submission.SheafCohomology.terminalFreeSheafIso
        (Opens.grothendieckTopology (scheme R N)) isTerminalTop).hom).comp
          (kernelConnectingLinearMap R N f degree x)
          (zero_add (degree + 1)) from rfl]
  rw [Submission.CohomologyRestriction.cohomologyPresheaf_map_eq,
    Submission.CohomologyRestriction.cohomologyPresheaf_map_eq]
  have hmapKernel :=
    ((Sheaf.cohomologyPresheafFunctor
      (Opens.grothendieckTopology (scheme R N)) (degree + 1)).obj
        (kernel f).sheaf).map_id
          (op (⊤ : (scheme R N).Opens))
  have hmapP :=
    ((Sheaf.cohomologyPresheafFunctor
      (Opens.grothendieckTopology (scheme R N)) degree).obj P.sheaf).map_id
        (op (⊤ : (scheme R N).Opens))
  rw [hmapKernel, hmapP]
  dsimp [kernelConnectingLinearMap, kernelConnectingHPrimeAddHom]
  rw [← Abelian.Ext.comp_assoc_of_second_deg_zero]
  rw [← Abelian.Ext.comp_assoc_of_second_deg_zero]
  dsimp only [Abelian.Ext.postcomp, Abelian.Ext.bilinearComp]
  let α₁ := Abelian.Ext.mk₀ (Submission.CohomologyRestriction.sourceHom
    ((Opens.map (toSpec R N).base).map
      (homOfLE (show basePrincipalOpen R r ≤
        (⊤ : (Spec (CommRingCat.of R)).Opens) from le_top))))
  let α₂ := Abelian.Ext.mk₀
    (Submission.SheafCohomology.terminalFreeSheafIso
      (Opens.grothendieckTopology (scheme R N)) isTerminalTop).hom
  set_option backward.isDefEq.respectTransparency.types true in
  set_option backward.isDefEq.respectTransparency true in
  set_option backward.defeqAttrib.useBackward false in
    exact (Abelian.Ext.comp_assoc
      (a₁ := 0) (a₂ := degree) (a₃ := 1)
      (a₁₂ := degree) (a₂₃ := degree + 1) (a := degree + 1)
      (α₁.comp α₂ (by simp))
      x (kernelSheafShortExact R N f).extClass
      (by simp) (by simp) (by simp)).symm

noncomputable def twistCohomologyModuleBridge [IsNoetherianRing R]
    (d : ℤ) (degree : ℕ) :
    letI : IsLocallyNoetherian (scheme R N) := inferInstance
    @LinearEquiv R R _ _ (RingHom.id R) _ _ _
      ((twist R N d).sheaf.H degree) ((twist R N d).sheaf.H degree) _ _
      (cohomologyModule R N (twist R N d) degree)
      (twistCohomologyModule R N d degree) := by
  letI : IsLocallyNoetherian (scheme R N) := inferInstance
  let F : @LinearMap R R _ _ (RingHom.id R)
      ((twist R N d).sheaf.H degree) ((twist R N d).sheaf.H degree) _ _
      (cohomologyModule R N (twist R N d) degree)
      (twistCohomologyModule R N d degree) :=
    @LinearMap.mk R R _ _ (RingHom.id R)
      ((twist R N d).sheaf.H degree) ((twist R N d).sheaf.H degree) _ _
      (cohomologyModule R N (twist R N d) degree)
      (twistCohomologyModule R N d degree)
      (AddMonoidHom.id ((twist R N d).sheaf.H degree)) fun r x => by
        letI hcohomology := cohomologyModule R N (twist R N d) degree
        have h₂ := cohomology_smul_eq_map R N (twist R N d) degree r x
        letI htwist := twistCohomologyModule R N d degree
        have h₁ := twistCohomology_smul_eq_globalMap R N d degree r x
        exact h₂.trans h₁.symm
  exact @LinearEquiv.mk R R _ _ (RingHom.id R) (RingHom.id R) _ _
    ((twist R N d).sheaf.H degree) ((twist R N d).sheaf.H degree) _ _
    (cohomologyModule R N (twist R N d) degree)
    (twistCohomologyModule R N d degree) F id (fun _ => rfl) (fun _ => rfl)

@[simp]
lemma twistCohomologyModuleBridge_apply [IsNoetherianRing R]
    (d : ℤ) (degree : ℕ) (x : (twist R N d).sheaf.H degree) :
    twistCohomologyModuleBridge R N d degree x = x := rfl

noncomputable def twistCohomologyBaseChangeLinearEquiv'
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ) :
    letI := cohomologyModule R N (twist R N d) degree
    letI := principalHPrimeCohomologyModule R N (twist R N d) r degree
    Localization.Away r ⊗[R] (twist R N d).sheaf.H degree ≃ₗ[
      Localization.Away r]
      (twist R N d).sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) := by
  letI := cohomologyModule R N (twist R N d) degree
  letI := principalHPrimeCohomologyModule R N (twist R N d) r degree
  exact (@LinearEquiv.baseChange R (Localization.Away r)
      ((twist R N d).sheaf.H degree) ((twist R N d).sheaf.H degree)
      _ _ _ _ _ (cohomologyModule R N (twist R N d) degree)
      (twistCohomologyModule R N d degree)
      (twistCohomologyModuleBridge R N d degree)).trans
    (twistCohomologyLocalizationPrincipalPresheafLinearEquiv R N r d degree)

set_option maxHeartbeats 5000000 in
lemma cohomologyTwistBaseChangeLinearEquiv_one_tmul
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ)
    (x : (twist R N d).sheaf.H degree) :
    letI := cohomologyModule R N (twist R N d) degree
    letI := principalHPrimeCohomologyModule R N (twist R N d) r degree
    twistCohomologyBaseChangeLinearEquiv' R N r d degree
        ((1 : Localization.Away r) ⊗ₜ[R] x) =
      cohomologyLocalizationUnitLinearMap' R N (twist R N d) r degree x := by
  letI := cohomologyModule R N (twist R N d) degree
  letI := principalHPrimeCohomologyModule R N (twist R N d) r degree
  dsimp only [twistCohomologyBaseChangeLinearEquiv']
  rw [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
  rw [twistCohomologyModuleBridge_apply]
  dsimp only [twistCohomologyLocalizationPrincipalPresheafLinearEquiv]
  let eOver := Submission.SheafCohomology.hPrimeAddEquivOver
    (Opens.grothendieckTopology (scheme R N)) (twist R N d).sheaf degree
    (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
  apply eOver.injective
  change eOver (twistCohomologyLocalizationPrincipalPresheafAddEquiv
    R N r d degree _) = _
  simp only [twistCohomologyLocalizationPrincipalPresheafAddEquiv,
    AddEquiv.trans_apply]
  rw [twistCohomologyLocalizationPrincipalAddEquiv_one_tmul]
  rw [Submission.CohomologyRestriction.restrictionFromGlobalAddHom_eq]
  dsimp [cohomologyLocalizationUnitLinearMap', basePrincipalRestrictionLinearMap,
    globalToTopHPrimeLinearEquiv', globalToTopHPrimeAddEquiv]
  rw [eOver.apply_symm_apply]
  change eOver _ = eOver _
  rw [eOver.injective.eq_iff]
  simp

theorem twistCohomologyUnit_isBaseChange [IsNoetherianRing R]
    (r : R) (d : ℤ) (degree : ℕ) :
    letI := cohomologyModule R N (twist R N d) degree
    letI := principalHPrimeCohomologyModule R N (twist R N d) r degree
    letI := principalHPrimeCohomologyBaseModule R N (twist R N d) r degree
    letI : IsScalarTower R (Localization.Away r)
      ((twist R N d).sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    IsBaseChange (Localization.Away r)
      (cohomologyLocalizationUnitLinearMap' R N (twist R N d) r degree) := by
  letI := cohomologyModule R N (twist R N d) degree
  letI := principalHPrimeCohomologyModule R N (twist R N d) r degree
  letI := principalHPrimeCohomologyBaseModule R N (twist R N d) r degree
  letI : IsScalarTower R (Localization.Away r)
      ((twist R N d).sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  apply IsBaseChange.of_equiv
    (twistCohomologyBaseChangeLinearEquiv' R N r d degree)
  intro x
  exact cohomologyTwistBaseChangeLinearEquiv_one_tmul R N r d degree x

set_option maxHeartbeats 2000000 in
noncomputable def hPrimeFunctorModule
    (r : R) (degree : ℕ) :
    (scheme R N).Modules ⥤ ModuleCat (Localization.Away r) where
  obj M := by
    letI := principalHPrimeCohomologyModule R N M r degree
    exact ModuleCat.of (Localization.Away r)
      (M.sheaf.H' degree (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))
  map {M P} g := by
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyModule R N P r degree
    exact ModuleCat.ofHom (hPrimeMapLinear R N g r degree)
  map_id M := by
    letI := principalHPrimeCohomologyModule R N M r degree
    apply ModuleCat.hom_ext
    ext x
    let F := SheafOfModules.toSheaf (scheme R N).ringCatSheaf
    let C := Sheaf.cohomologyPresheafFunctor
      (Opens.grothendieckTopology (scheme R N)) degree
    change ConcreteCategory.hom ((C.map (F.map (𝟙 M))).app
      (.op (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))) x = x
    have hF := F.map_id M
    have hC : C.map (F.map (𝟙 M)) = 𝟙 (C.obj (F.obj M)) :=
      (congrArg C.map hF).trans (C.map_id (F.obj M))
    have happ := congrArg (fun η =>
      η.app (.op (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))) hC
    simpa using ConcreteCategory.congr_hom happ x
  map_comp {M P Q} g h := by
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyModule R N P r degree
    letI := principalHPrimeCohomologyModule R N Q r degree
    apply ModuleCat.hom_ext
    ext x
    let F := SheafOfModules.toSheaf (scheme R N).ringCatSheaf
    let C := Sheaf.cohomologyPresheafFunctor
      (Opens.grothendieckTopology (scheme R N)) degree
    change ConcreteCategory.hom ((C.map (F.map (g ≫ h))).app
        (.op (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))) x =
      ConcreteCategory.hom ((C.map (F.map h)).app
        (.op (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)))
          (ConcreteCategory.hom ((C.map (F.map g)).app
            (.op (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))) x)
    have hF := F.map_comp g h
    have hC : C.map (F.map (g ≫ h)) = C.map (F.map g) ≫ C.map (F.map h) :=
      (congrArg C.map hF).trans (C.map_comp (F.map g) (F.map h))
    have happ := congrArg (fun η =>
      η.app (.op (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))) hC
    have hx := ConcreteCategory.congr_hom happ x
    change _ = ConcreteCategory.hom ((C.map (F.map h)).app
      (.op (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)))
        (ConcreteCategory.hom ((C.map (F.map g)).app
          (.op (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))) x) at hx
    exact hx

set_option maxHeartbeats 2000000 in
instance hPrimeFunctorModule_additive (r : R) (degree : ℕ) :
    (hPrimeFunctorModule R N r degree).Additive where
  map_add := by
    intro M P f g
    letI := principalHPrimeCohomologyModule R N M r degree
    letI := principalHPrimeCohomologyModule R N P r degree
    apply ModuleCat.hom_ext
    ext x
    let F := SheafOfModules.toSheaf (scheme R N).ringCatSheaf
    let X := (presheafToSheaf (Opens.grothendieckTopology (scheme R N))
      AddCommGrpCat).obj (yoneda.obj
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) ⋙ AddCommGrpCat.free)
    change x.comp (Abelian.Ext.mk₀ (F.map (f + g))) (add_zero degree) =
      x.comp (Abelian.Ext.mk₀ (F.map f)) (add_zero degree) +
        x.comp (Abelian.Ext.mk₀ (F.map g)) (add_zero degree)
    have hF : F.map (f + g) = F.map f + F.map g := F.map_add
    rw [hF, Abelian.Ext.mk₀_add]
    simp

variable {ι : Type} [Finite ι]

noncomputable def twistSumHPrimeLinearEquiv
    (r : R) (d : ι → ℤ) (degree : ℕ) :
    letI := principalHPrimeCohomologyModule R N (twistSum R N d) r degree
    letI (i : ι) := principalHPrimeCohomologyModule R N (twist R N (d i)) r degree
    (twistSum R N d).sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) ≃ₗ[Localization.Away r]
      ((i : ι) → (twist R N (d i)).sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) := by
  letI := principalHPrimeCohomologyModule R N (twistSum R N d) r degree
  letI (i : ι) := principalHPrimeCohomologyModule R N (twist R N (d i)) r degree
  let F := hPrimeFunctorModule R N r degree
  let T := fun i : ι => twist R N (d i)
  let e : F.obj (∐ T) ≅ ModuleCat.of (Localization.Away r)
      ((i : ι) → F.obj (T i)) :=
    PreservesCoproduct.iso F T ≪≫
      (biproduct.isoCoproduct (fun i => F.obj (T i))).symm ≪≫
      ModuleCat.biproductIsoPi (fun i => F.obj (T i))
  exact e.toLinearEquiv

set_option maxHeartbeats 2000000 in
lemma twistSumCohomologyLinearEquiv_apply
    (d : ι → ℤ) (degree : ℕ) (x : (twistSum R N d).sheaf.H degree)
    (i : ι) :
    letI := cohomologyModule R N (twistSum R N d) degree
    letI (j : ι) := cohomologyModule R N (twist R N (d j)) degree
    twistSumCohomologyLinearEquiv R N d degree x i =
      cohomologyMapLinear R N
        (Limits.Sigma.π (fun j : ι => twist R N (d j)) i) degree x := by
  letI := cohomologyModule R N (twistSum R N d) degree
  letI (j : ι) := cohomologyModule R N (twist R N (d j)) degree
  let F := cohomologyFunctorModule R N degree
  let T := fun j : ι => twist R N (d j)
  let e : F.obj (∐ T) ≅ ModuleCat.of R ((j : ι) → F.obj (T j)) :=
    PreservesCoproduct.iso F T ≪≫
      (biproduct.isoCoproduct (fun j => F.obj (T j))).symm ≪≫
      ModuleCat.biproductIsoPi (fun j => F.obj (T j))
  have he : e.hom ≫ ModuleCat.ofHom (LinearMap.proj i) =
      F.map (Limits.Sigma.π T i) := by
    let e₁ := PreservesCoproduct.iso F T
    let e₂ := (biproduct.isoCoproduct (fun j => F.obj (T j))).symm
    let e₃ := ModuleCat.biproductIsoPi (fun j => F.obj (T j))
    have he₃ : e₃.hom ≫ ModuleCat.ofHom (LinearMap.proj i) =
        biproduct.π (fun j => F.obj (T j)) i := by
      apply (cancel_epi e₃.inv).1
      simp [e₃]
    have he₂ : e₂.hom ≫ biproduct.π (fun j => F.obj (T j)) i =
        Limits.Sigma.π (fun j => F.obj (T j)) i := by
      change (biproduct.isoCoproduct (fun j => F.obj (T j))).inv ≫
        biproduct.π (fun j => F.obj (T j)) i = _
      rw [biproduct.isoCoproduct_inv]
      apply Limits.Sigma.hom_ext
      intro j
      rw [Limits.Sigma.ι_comp_desc_assoc]
      rw [biproduct.ι_π, Limits.Sigma.ι_π]
    have he₁ : e₁.hom ≫ Limits.Sigma.π (fun j => F.obj (T j)) i =
        F.map (Limits.Sigma.π T i) := by
      change (PreservesCoproduct.iso F T).hom ≫
        Limits.Sigma.π (fun j => F.obj (T j)) i = _
      apply (cancel_epi (PreservesCoproduct.iso F T).inv).1
      rw [Iso.inv_hom_id_assoc]
      rw [PreservesCoproduct.inv_hom]
      change Limits.Sigma.π (fun j => F.obj (T j)) i =
        Limits.Sigma.desc (fun j => F.map (Limits.Sigma.ι T j)) ≫
          F.map (Limits.Sigma.π T i)
      symm
      apply Limits.Sigma.hom_ext
      intro j
      rw [Limits.Sigma.ι_comp_desc_assoc]
      rw [← F.map_comp]
      rw [Limits.Sigma.ι_π, Limits.Sigma.ι_π]
      split_ifs with h
      · subst i
        simp
      · simp
    change e₁.hom ≫ e₂.hom ≫ e₃.hom ≫
      ModuleCat.ofHom (LinearMap.proj i) = _
    rw [he₃, he₂, he₁]
  exact ConcreteCategory.congr_hom he x

set_option maxHeartbeats 2000000 in
lemma twistSumHPrimeLinearEquiv_apply
    (r : R) (d : ι → ℤ) (degree : ℕ)
    (x : (twistSum R N d).sheaf.H' degree
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) (i : ι) :
    letI := principalHPrimeCohomologyModule R N (twistSum R N d) r degree
    letI (j : ι) := principalHPrimeCohomologyModule R N (twist R N (d j)) r degree
    twistSumHPrimeLinearEquiv R N r d degree x i =
      hPrimeMapLinear R N
        (Limits.Sigma.π (fun j : ι => twist R N (d j)) i) r degree x := by
  letI := principalHPrimeCohomologyModule R N (twistSum R N d) r degree
  letI (j : ι) := principalHPrimeCohomologyModule R N (twist R N (d j)) r degree
  let F := hPrimeFunctorModule R N r degree
  let T := fun j : ι => twist R N (d j)
  let e : F.obj (∐ T) ≅ ModuleCat.of (Localization.Away r)
      ((j : ι) → F.obj (T j)) :=
    PreservesCoproduct.iso F T ≪≫
      (biproduct.isoCoproduct (fun j => F.obj (T j))).symm ≪≫
      ModuleCat.biproductIsoPi (fun j => F.obj (T j))
  have he : e.hom ≫ ModuleCat.ofHom (LinearMap.proj i) =
      F.map (Limits.Sigma.π T i) := by
    let e₁ := PreservesCoproduct.iso F T
    let e₂ := (biproduct.isoCoproduct (fun j => F.obj (T j))).symm
    let e₃ := ModuleCat.biproductIsoPi (fun j => F.obj (T j))
    have he₃ : e₃.hom ≫ ModuleCat.ofHom (LinearMap.proj i) =
        biproduct.π (fun j => F.obj (T j)) i := by
      apply (cancel_epi e₃.inv).1
      simp [e₃]
    have he₂ : e₂.hom ≫ biproduct.π (fun j => F.obj (T j)) i =
        Limits.Sigma.π (fun j => F.obj (T j)) i := by
      change (biproduct.isoCoproduct (fun j => F.obj (T j))).inv ≫
        biproduct.π (fun j => F.obj (T j)) i = _
      rw [biproduct.isoCoproduct_inv]
      apply Limits.Sigma.hom_ext
      intro j
      rw [Limits.Sigma.ι_comp_desc_assoc]
      rw [biproduct.ι_π, Limits.Sigma.ι_π]
    have he₁ : e₁.hom ≫ Limits.Sigma.π (fun j => F.obj (T j)) i =
        F.map (Limits.Sigma.π T i) := by
      change (PreservesCoproduct.iso F T).hom ≫
        Limits.Sigma.π (fun j => F.obj (T j)) i = _
      apply (cancel_epi (PreservesCoproduct.iso F T).inv).1
      rw [Iso.inv_hom_id_assoc]
      rw [PreservesCoproduct.inv_hom]
      change Limits.Sigma.π (fun j => F.obj (T j)) i =
        Limits.Sigma.desc (fun j => F.map (Limits.Sigma.ι T j)) ≫
          F.map (Limits.Sigma.π T i)
      symm
      apply Limits.Sigma.hom_ext
      intro j
      rw [Limits.Sigma.ι_comp_desc_assoc]
      rw [← F.map_comp]
      rw [Limits.Sigma.ι_π, Limits.Sigma.ι_π]
      split_ifs with h
      · subst i
        simp
      · simp
    change e₁.hom ≫ e₂.hom ≫ e₃.hom ≫
      ModuleCat.ofHom (LinearMap.proj i) = _
    rw [he₃, he₂, he₁]
  exact ConcreteCategory.congr_hom he x

noncomputable def twistSumPiUnitLinearMap [IsNoetherianRing R]
    (r : R) (d : ι → ℤ) (degree : ℕ) :
    letI (i : ι) := cohomologyModule R N (twist R N (d i)) degree
    letI (i : ι) := principalHPrimeCohomologyModule R N (twist R N (d i)) r degree
    letI (i : ι) := principalHPrimeCohomologyBaseModule R N (twist R N (d i)) r degree
    ((i : ι) → (twist R N (d i)).sheaf.H degree) →ₗ[R]
      ((i : ι) → (twist R N (d i)).sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) := by
  letI (i : ι) := cohomologyModule R N (twist R N (d i)) degree
  letI (i : ι) := principalHPrimeCohomologyModule R N (twist R N (d i)) r degree
  letI (i : ι) := principalHPrimeCohomologyBaseModule R N (twist R N (d i)) r degree
  exact LinearMap.pi fun i =>
    (cohomologyLocalizationUnitLinearMap' R N (twist R N (d i)) r degree).comp
      (LinearMap.proj i)

theorem twistSumPiUnit_isBaseChange [IsNoetherianRing R]
    (r : R) (d : ι → ℤ) (degree : ℕ) :
    letI (i : ι) := cohomologyModule R N (twist R N (d i)) degree
    letI (i : ι) := principalHPrimeCohomologyModule R N (twist R N (d i)) r degree
    letI (i : ι) := principalHPrimeCohomologyBaseModule R N (twist R N (d i)) r degree
    letI (i : ι) : IsScalarTower R (Localization.Away r)
        ((twist R N (d i)).sheaf.H' degree
          (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    IsBaseChange (Localization.Away r)
      (twistSumPiUnitLinearMap R N r d degree) := by
  letI (i : ι) := cohomologyModule R N (twist R N (d i)) degree
  letI (i : ι) := principalHPrimeCohomologyModule R N (twist R N (d i)) r degree
  letI (i : ι) := principalHPrimeCohomologyBaseModule R N (twist R N (d i)) r degree
  letI (i : ι) : IsScalarTower R (Localization.Away r)
      ((twist R N (d i)).sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact IsBaseChange.pi
    (fun i => cohomologyLocalizationUnitLinearMap' R N (twist R N (d i)) r degree)
    (fun i => twistCohomologyUnit_isBaseChange R N r (d i) degree)

set_option maxHeartbeats 2000000 in
lemma twistSumUnit_commutes [IsNoetherianRing R]
    (r : R) (d : ι → ℤ) (degree : ℕ) :
    letI := cohomologyModule R N (twistSum R N d) degree
    letI (i : ι) := cohomologyModule R N (twist R N (d i)) degree
    letI := principalHPrimeCohomologyModule R N (twistSum R N d) r degree
    letI := principalHPrimeCohomologyBaseModule R N (twistSum R N d) r degree
    letI (i : ι) := principalHPrimeCohomologyModule R N (twist R N (d i)) r degree
    letI (i : ι) := principalHPrimeCohomologyBaseModule R N (twist R N (d i)) r degree
    letI : IsScalarTower R (Localization.Away r)
        ((twistSum R N d).sheaf.H' degree
          (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    letI (i : ι) : IsScalarTower R (Localization.Away r)
        ((twist R N (d i)).sheaf.H' degree
          (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    (twistSumPiUnitLinearMap R N r d degree).comp
        (twistSumCohomologyLinearEquiv R N d degree).toLinearMap =
      ((twistSumHPrimeLinearEquiv R N r d degree).restrictScalars R).toLinearMap.comp
        (cohomologyLocalizationUnitLinearMap' R N (twistSum R N d) r degree) := by
  letI := cohomologyModule R N (twistSum R N d) degree
  letI (i : ι) := cohomologyModule R N (twist R N (d i)) degree
  letI := principalHPrimeCohomologyModule R N (twistSum R N d) r degree
  letI := principalHPrimeCohomologyBaseModule R N (twistSum R N d) r degree
  letI (i : ι) := principalHPrimeCohomologyModule R N (twist R N (d i)) r degree
  letI (i : ι) := principalHPrimeCohomologyBaseModule R N (twist R N (d i)) r degree
  letI : IsScalarTower R (Localization.Away r)
      ((twistSum R N d).sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI (i : ι) : IsScalarTower R (Localization.Away r)
      ((twist R N (d i)).sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  apply LinearMap.ext
  intro x
  funext i
  change cohomologyLocalizationUnitLinearMap' R N (twist R N (d i)) r degree
      (twistSumCohomologyLinearEquiv R N d degree x i) =
    twistSumHPrimeLinearEquiv R N r d degree
      (cohomologyLocalizationUnitLinearMap' R N (twistSum R N d) r degree x) i
  rw [twistSumCohomologyLinearEquiv_apply]
  rw [twistSumHPrimeLinearEquiv_apply]
  exact cohomologyLocalizationUnitLinearMap_naturality R N
    (Limits.Sigma.π (fun j : ι => twist R N (d j)) i) r degree x

theorem twistSumCohomologyUnit_isBaseChange [IsNoetherianRing R]
    (r : R) (d : ι → ℤ) (degree : ℕ) :
    letI := cohomologyModule R N (twistSum R N d) degree
    letI := principalHPrimeCohomologyModule R N (twistSum R N d) r degree
    letI := principalHPrimeCohomologyBaseModule R N (twistSum R N d) r degree
    letI : IsScalarTower R (Localization.Away r)
        ((twistSum R N d).sheaf.H' degree
          (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    IsBaseChange (Localization.Away r)
      (cohomologyLocalizationUnitLinearMap' R N (twistSum R N d) r degree) := by
  letI := cohomologyModule R N (twistSum R N d) degree
  letI (i : ι) := cohomologyModule R N (twist R N (d i)) degree
  letI := principalHPrimeCohomologyModule R N (twistSum R N d) r degree
  letI := principalHPrimeCohomologyBaseModule R N (twistSum R N d) r degree
  letI (i : ι) := principalHPrimeCohomologyModule R N (twist R N (d i)) r degree
  letI (i : ι) := principalHPrimeCohomologyBaseModule R N (twist R N (d i)) r degree
  letI : IsScalarTower R (Localization.Away r)
      ((twistSum R N d).sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI (i : ι) : IsScalarTower R (Localization.Away r)
      ((twist R N (d i)).sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (IsBaseChange.iff_of_equiv_comm
    (twistSumCohomologyLinearEquiv R N d degree)
    (twistSumHPrimeLinearEquiv R N r d degree)
    (twistSumUnit_commutes R N r d degree)).mpr
      (twistSumPiUnit_isBaseChange R N r d degree)

lemma toSpec_appLE_basePrincipal_algebraMap (r a : R) :
    let D := basePrincipalOpen R r
    let U := toSpec R N ⁻¹ᵁ D
    (toSpec R N).appLE D U le_rfl
        (basePrincipalOpenSectionsRingHom R r
          (algebraMap R (Localization.Away r) a)) =
      (scheme R N).presheaf.map
        (homOfLE (show U ≤ (⊤ : (scheme R N).Opens) from le_top)).op
        (twistGlobalBaseSection R N a) := by
  dsimp only
  rw [basePrincipalOpenSectionsRingHom_algebraMap]
  let D := basePrincipalOpen R r
  let U := toSpec R N ⁻¹ᵁ D
  let hD : D ≤ (⊤ : (Spec (CommRingCat.of R)).Opens) := le_top
  have hmap := Scheme.Hom.map_appLE (toSpec R N)
    (show U ≤ toSpec R N ⁻¹ᵁ D from le_rfl)
    (homOfLE hD).op
  have ha := ConcreteCategory.congr_hom hmap
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)
  rw [CategoryTheory.comp_apply] at ha
  rw [ha]
  have hsource := Scheme.Hom.appLE_map (toSpec R N)
    (show (⊤ : (scheme R N).Opens) ≤
      toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens) by simp)
    (homOfLE (show U ≤ (⊤ : (scheme R N).Opens) from le_top)).op
  have ha' := ConcreteCategory.congr_hom hsource
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)
  rw [CategoryTheory.comp_apply] at ha'
  rw [← ha']
  apply congrArg (fun s => (scheme R N).presheaf.map
    (homOfLE (show U ≤ (⊤ : (scheme R N).Opens) from le_top)).op s)
  change (toSpec R N).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) = _
  exact toSpec_appTop R N a

lemma localScalarRingHom_basePrincipal
    (M : (scheme R N).Modules) (r a : R) :
    (Submission.HigherDirectImage.localScalarRingHom
        (toSpec R N) M (basePrincipalOpen R r)
        (basePrincipalOpenSectionsRingHom R r
          (algebraMap R (Localization.Away r) a))).asHom =
      ((Opens.grothendieckTopology (scheme R N)).overPullback
        AddCommGrpCat (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).map
        (Submission.sheafCohomologyGlobalScalarHom M
          (twistGlobalBaseSection R N a)) := by
  change (Submission.HigherDirectImage.localScalarRingHom
      (toSpec R N) M (basePrincipalOpen R r)
      (basePrincipalOpenSectionsRingHom R r
        (algebraMap R (Localization.Away r) a))).asHom =
    ((Opens.grothendieckTopology (scheme R N)).overPullback
      AddCommGrpCat (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).map
      ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
        (moduleGlobalScalarHom M (twistGlobalBaseSection R N a)))
  have hf := toSpec_appLE_basePrincipal_algebraMap R N r a
  apply Sheaf.hom_ext
  ext W x
  change ((M.smul
      ((scheme R N).presheaf.map W.unop.hom.op
        ((toSpec R N).appLE (basePrincipalOpen R r)
          (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) le_rfl
          (basePrincipalOpenSectionsRingHom R r
            (algebraMap R (Localization.Away r) a))))).asHom).hom x =
    ((M.smul
      ((scheme R N).presheaf.map
        (W.unop.hom ≫
          homOfLE (show toSpec R N ⁻¹ᵁ basePrincipalOpen R r ≤
            (⊤ : (scheme R N).Opens) from le_top)).op
        (twistGlobalBaseSection R N a))).asHom).hom x
  rw [hf]
  rw [op_comp, (scheme R N).presheaf.map_comp_apply]

set_option maxHeartbeats 2000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma hPrime_baseScalar_eq_map
    (M : (scheme R N).Modules) (r a : R) (degree : ℕ)
    (x : M.sheaf.H' degree
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :
    letI := principalHPrimeCohomologyModule R N M r degree
    (algebraMap R (Localization.Away r) a) • x =
      hPrimeMapAddHom R N
        (moduleGlobalScalarHom M (twistGlobalBaseSection R N a)) degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) x := by
  letI := Submission.HigherDirectImage.cohomologyPresheafModule
    (toSpec R N) M degree (basePrincipalOpen R r)
  letI := principalHPrimeCohomologyModule R N M r degree
  let eOver := Submission.SheafCohomology.hPrimeAddEquivOver
    (Opens.grothendieckTopology (scheme R N)) M.sheaf degree
    (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
  apply eOver.injective
  change eOver
      ((basePrincipalOpenSectionsRingHom R r
        (algebraMap R (Localization.Away r) a)) • x) =
    eOver (hPrimeMapAddHom R N
      (moduleGlobalScalarHom M (twistGlobalBaseSection R N a)) degree
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) x)
  rw [Submission.HigherDirectImage.hPrimeAddEquivOver_smul_eq_map]
  dsimp only [hPrimeMapAddHom]
  rw [Submission.SheafCohomology.hPrimeAddEquivOver_naturality]
  rw [localScalarRingHom_basePrincipal]
  rw [moduleGlobalScalarHom_toSheaf]

set_option maxHeartbeats 2000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def kernelConnectingHPrimeBaseLinear
    {M P : (scheme R N).Modules} (f : M ⟶ P) [Epi f]
    (r : R) (degree : ℕ) :
    letI := principalHPrimeCohomologyModule R N P r degree
    letI := principalHPrimeCohomologyBaseModule R N P r degree
    letI := principalHPrimeCohomologyModule R N (kernel f) r (degree + 1)
    letI := principalHPrimeCohomologyBaseModule R N (kernel f) r (degree + 1)
    P.sheaf.H' degree (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) →ₗ[R]
      (kernel f).sheaf.H' (degree + 1)
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) := by
  letI := principalHPrimeCohomologyModule R N P r degree
  letI := principalHPrimeCohomologyBaseModule R N P r degree
  letI := principalHPrimeCohomologyModule R N (kernel f) r (degree + 1)
  letI := principalHPrimeCohomologyBaseModule R N (kernel f) r (degree + 1)
  refine
    { toAddHom := kernelConnectingHPrimeAddHom R N f degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
      map_smul' := ?_ }
  intro a x
  change kernelConnectingHPrimeAddHom R N f degree
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
        ((algebraMap R (Localization.Away r) a) • x) =
    (algebraMap R (Localization.Away r) a) •
      kernelConnectingHPrimeAddHom R N f degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) x
  rw [hPrime_baseScalar_eq_map, hPrime_baseScalar_eq_map]
  let S := kernelSheafShortComplex R N f
  let hS := kernelSheafShortExact R N f
  let X := (presheafToSheaf (Opens.grothendieckTopology (scheme R N))
    AddCommGrpCat).obj
      (yoneda.obj (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) ⋙
        AddCommGrpCat.free)
  let φ : S ⟶ S := ShortComplex.homMk
    (Submission.sheafCohomologyGlobalScalarHom (kernel f)
      (twistGlobalBaseSection R N a))
    (Submission.sheafCohomologyGlobalScalarHom M
      (twistGlobalBaseSection R N a))
    (Submission.sheafCohomologyGlobalScalarHom P
      (twistGlobalBaseSection R N a))
    (globalScalarHom_naturality R N (kernel.ι f) a)
    (globalScalarHom_naturality R N f a)
  dsimp only [hPrimeMapAddHom]
  rw [moduleGlobalScalarHom_toSheaf, moduleGlobalScalarHom_toSheaf]
  change (x.comp (Abelian.Ext.mk₀ φ.τ₃) (add_zero degree)).comp
      hS.extClass (rfl : degree + 1 = degree + 1) =
    (x.comp hS.extClass (rfl : degree + 1 = degree + 1)).comp
      (Abelian.Ext.mk₀ φ.τ₁) (add_zero (degree + 1))
  rw [Abelian.Ext.comp_assoc_of_second_deg_zero,
    Abelian.Ext.comp_assoc_of_third_deg_zero,
    ← hS.extClass_naturality hS φ]

noncomputable def kernelConnectingHPrimeLinear
    {M P : (scheme R N).Modules} (f : M ⟶ P) [Epi f]
    (r : R) (degree : ℕ) :
    letI := principalHPrimeCohomologyModule R N P r degree
    letI := principalHPrimeCohomologyModule R N (kernel f) r (degree + 1)
    P.sheaf.H' degree (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) →ₗ[
      Localization.Away r]
      (kernel f).sheaf.H' (degree + 1)
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) := by
  letI := principalHPrimeCohomologyModule R N P r degree
  letI := principalHPrimeCohomologyBaseModule R N P r degree
  letI := principalHPrimeCohomologyModule R N (kernel f) r (degree + 1)
  letI := principalHPrimeCohomologyBaseModule R N (kernel f) r (degree + 1)
  letI : IsScalarTower R (Localization.Away r)
      (P.sheaf.H' degree (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower R (Localization.Away r)
      ((kernel f).sheaf.H' (degree + 1)
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (kernelConnectingHPrimeBaseLinear R N f r degree
    ).extendScalarsOfIsLocalization (Submonoid.powers r) (Localization.Away r)

lemma cohomologyBaseChangeLinearMap_connecting
    {M P : (scheme R N).Modules} (f : M ⟶ P) [Epi f]
    (r : R) (degree : ℕ) :
    letI := cohomologyModule R N P degree
    letI := cohomologyModule R N (kernel f) (degree + 1)
    letI := principalHPrimeCohomologyModule R N P r degree
    letI := principalHPrimeCohomologyBaseModule R N P r degree
    letI := principalHPrimeCohomologyModule R N (kernel f) r (degree + 1)
    letI := principalHPrimeCohomologyBaseModule R N (kernel f) r (degree + 1)
    ∀ z : Localization.Away r ⊗[R] P.sheaf.H degree,
      cohomologyBaseChangeLinearMap' R N (kernel f) r (degree + 1)
          ((kernelConnectingLinearMap R N f degree).baseChange
            (Localization.Away r) z) =
        kernelConnectingHPrimeLinear R N f r degree
          (cohomologyBaseChangeLinearMap' R N P r degree z) := by
  letI := cohomologyModule R N P degree
  letI := cohomologyModule R N (kernel f) (degree + 1)
  letI := principalHPrimeCohomologyModule R N P r degree
  letI := principalHPrimeCohomologyBaseModule R N P r degree
  letI := principalHPrimeCohomologyModule R N (kernel f) r (degree + 1)
  letI := principalHPrimeCohomologyBaseModule R N (kernel f) r (degree + 1)
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
      simp only [LinearMap.baseChange_tmul, cohomologyBaseChangeLinearMap',
        LinearMap.liftBaseChange_tmul, LinearMap.map_smul]
      rw [cohomologyLocalizationUnitLinearMap_connecting]
      rfl
  | add x y hx hy => simp only [map_add, hx, hy]

set_option maxHeartbeats 2000000 in
lemma cohomologyBaseChange_surjective_of_neighbors
    {M P : (scheme R N).Modules} (f : M ⟶ P) [Epi f]
    (r : R) (degree : ℕ)
    (hM : Function.Surjective
      (cohomologyBaseChangeLinearMap' R N M r degree))
    (hKsucc : Function.Surjective
      (cohomologyBaseChangeLinearMap' R N (kernel f) r (degree + 1)))
    (hMsucc : Function.Injective
      (cohomologyBaseChangeLinearMap' R N M r (degree + 1))) :
    Function.Surjective
      (cohomologyBaseChangeLinearMap' R N P r degree) := by
  letI := cohomologyModule R N M degree
  letI := cohomologyModule R N P degree
  letI := cohomologyModule R N (kernel f) (degree + 1)
  letI := cohomologyModule R N M (degree + 1)
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  letI := principalHPrimeCohomologyModule R N P r degree
  letI := principalHPrimeCohomologyBaseModule R N P r degree
  letI := principalHPrimeCohomologyModule R N (kernel f) r (degree + 1)
  letI := principalHPrimeCohomologyBaseModule R N (kernel f) r (degree + 1)
  letI := principalHPrimeCohomologyModule R N M r (degree + 1)
  letI := principalHPrimeCohomologyBaseModule R N M r (degree + 1)
  let S := Localization.Away r
  let f₁ := (cohomologyMapLinear R N f degree).baseChange S
  let f₂ := (kernelConnectingLinearMap R N f degree).baseChange S
  let f₃ := (cohomologyMapLinear R N (kernel.ι f) (degree + 1)).baseChange S
  let g₁ := hPrimeMapLinear R N f r degree
  let g₂ := kernelConnectingHPrimeLinear R N f r degree
  let g₃ := hPrimeMapLinear R N (kernel.ι f) r (degree + 1)
  let i₁ := cohomologyBaseChangeLinearMap' R N M r degree
  let i₂ := cohomologyBaseChangeLinearMap' R N P r degree
  let i₃ := cohomologyBaseChangeLinearMap' R N (kernel f) r (degree + 1)
  let i₄ := cohomologyBaseChangeLinearMap' R N M r (degree + 1)
  have hc₁ : g₁.comp i₁ = i₂.comp f₁ := by
    ext z
    exact (cohomologyBaseChangeLinearMap_naturality R N f r degree z).symm
  have hc₂ : g₂.comp i₂ = i₃.comp f₂ := by
    ext z
    exact (cohomologyBaseChangeLinearMap_connecting R N f r degree z).symm
  have hc₃ : g₃.comp i₃ = i₄.comp f₃ := by
    ext z
    exact (cohomologyBaseChangeLinearMap_naturality R N
      (kernel.ι f) r (degree + 1) z).symm
  have hf₂ : Function.Exact f₂ f₃ := by
    letI := IsLocalization.flat S (Submonoid.powers r)
    dsimp only [f₂, f₃]
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_exact S
      (kernel_cohomology_exact_right R N f degree)
  have hg₁ : Function.Exact g₁ g₂ := by
    change Function.Exact
      (hPrimeMapAddHom R N f degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))
      (kernelConnectingHPrimeAddHom R N f degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))
    exact hPrime_exact_middle R N f degree
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
  have hg₂ : Function.Exact g₂ g₃ := by
    change Function.Exact
      (kernelConnectingHPrimeAddHom R N f degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))
      (hPrimeMapAddHom R N (kernel.ι f) (degree + 1)
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))
    exact hPrime_exact_right R N f degree
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
  exact LinearMap.surjective_of_surjective_of_surjective_of_injective
    f₁ f₂ f₃ g₁ g₂ g₃ i₁ i₂ i₃ i₄ hc₁ hc₂ hc₃
      hf₂ hg₁ hg₂ hM hKsucc hMsucc

set_option maxHeartbeats 2000000 in
lemma cohomologyBaseChange_injective_of_neighbors
    {M P : (scheme R N).Modules} (f : M ⟶ P) [Epi f]
    (r : R) (degree : ℕ)
    (hK : Function.Surjective
      (cohomologyBaseChangeLinearMap' R N (kernel f) r degree))
    (hM : Function.Injective
      (cohomologyBaseChangeLinearMap' R N M r degree))
    (hKsucc : Function.Injective
      (cohomologyBaseChangeLinearMap' R N (kernel f) r (degree + 1))) :
    Function.Injective
      (cohomologyBaseChangeLinearMap' R N P r degree) := by
  letI := cohomologyModule R N (kernel f) degree
  letI := cohomologyModule R N M degree
  letI := cohomologyModule R N P degree
  letI := cohomologyModule R N (kernel f) (degree + 1)
  letI := principalHPrimeCohomologyModule R N (kernel f) r degree
  letI := principalHPrimeCohomologyBaseModule R N (kernel f) r degree
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  letI := principalHPrimeCohomologyModule R N P r degree
  letI := principalHPrimeCohomologyBaseModule R N P r degree
  letI := principalHPrimeCohomologyModule R N (kernel f) r (degree + 1)
  letI := principalHPrimeCohomologyBaseModule R N (kernel f) r (degree + 1)
  let S := Localization.Away r
  let f₁ := (cohomologyMapLinear R N (kernel.ι f) degree).baseChange S
  let f₂ := (cohomologyMapLinear R N f degree).baseChange S
  let f₃ := (kernelConnectingLinearMap R N f degree).baseChange S
  let g₁ := hPrimeMapLinear R N (kernel.ι f) r degree
  let g₂ := hPrimeMapLinear R N f r degree
  let g₃ := kernelConnectingHPrimeLinear R N f r degree
  let i₁ := cohomologyBaseChangeLinearMap' R N (kernel f) r degree
  let i₂ := cohomologyBaseChangeLinearMap' R N M r degree
  let i₃ := cohomologyBaseChangeLinearMap' R N P r degree
  let i₄ := cohomologyBaseChangeLinearMap' R N (kernel f) r (degree + 1)
  have hc₁ : g₁.comp i₁ = i₂.comp f₁ := by
    ext z
    exact (cohomologyBaseChangeLinearMap_naturality R N
      (kernel.ι f) r degree z).symm
  have hc₂ : g₂.comp i₂ = i₃.comp f₂ := by
    ext z
    exact (cohomologyBaseChangeLinearMap_naturality R N f r degree z).symm
  have hc₃ : g₃.comp i₃ = i₄.comp f₃ := by
    ext z
    exact (cohomologyBaseChangeLinearMap_connecting R N f r degree z).symm
  have hf₁ : Function.Exact f₁ f₂ := by
    letI := IsLocalization.flat S (Submonoid.powers r)
    dsimp only [f₁, f₂]
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_exact S
      (kernel_cohomology_exact_left R N f degree)
  have hf₂ : Function.Exact f₂ f₃ := by
    letI := IsLocalization.flat S (Submonoid.powers r)
    dsimp only [f₂, f₃]
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_exact S
      (kernel_cohomology_exact R N f degree)
  have hg₁ : Function.Exact g₁ g₂ := by
    change Function.Exact
      (hPrimeMapAddHom R N (kernel.ι f) degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))
      (hPrimeMapAddHom R N f degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))
    exact hPrime_exact_left R N f degree
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
  exact LinearMap.injective_of_surjective_of_injective_of_injective
    f₁ f₂ f₃ g₁ g₂ g₃ i₁ i₂ i₃ i₄ hc₁ hc₂ hc₃
      hf₁ hf₂ hg₁ hK hM hKsucc

lemma cohomologyBaseChange_bijective_of_vanishing [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsQuasicoherent]
    (r : R) (degree : ℕ) (hdegree : N < degree) :
    Function.Bijective
      (cohomologyBaseChangeLinearMap' R N M r degree) := by
  letI := cohomologyModule R N M degree
  letI := principalHPrimeCohomologyModule R N M r degree
  letI := principalHPrimeCohomologyBaseModule R N M r degree
  have hglobal := vanishing_above_dimension R N M degree hdegree
  rw [AddCommGrpCat.isZero_iff_subsingleton] at hglobal
  letI : Subsingleton (M.sheaf.H degree) := hglobal
  letI : Subsingleton
      (M.sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
    principalHPrimeCohomology_subsingleton R N M r degree hdegree
  constructor
  · intro x y _
    exact Subsingleton.elim x y
  · intro y
    exact ⟨0, Subsingleton.elim _ y⟩

lemma twistSumCohomologyBaseChange_bijective [IsNoetherianRing R]
    {ι : Type} [Finite ι] (d : ι → ℤ) (r : R) (degree : ℕ) :
    letI := cohomologyModule R N (twistSum R N d) degree
    letI := principalHPrimeCohomologyModule R N (twistSum R N d) r degree
    letI := principalHPrimeCohomologyBaseModule R N (twistSum R N d) r degree
    Function.Bijective
      (cohomologyBaseChangeLinearMap' R N (twistSum R N d) r degree) := by
  letI := cohomologyModule R N (twistSum R N d) degree
  letI := principalHPrimeCohomologyModule R N (twistSum R N d) r degree
  letI := principalHPrimeCohomologyBaseModule R N (twistSum R N d) r degree
  letI : IsScalarTower R (Localization.Away r)
      ((twistSum R N d).sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (IsBaseChange.equiv
    (twistSumCohomologyUnit_isBaseChange R N r d degree)).bijective

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem cohomologyLocalization [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (r : R) (degree : ℕ) :
    Function.Bijective
      (cohomologyBaseChangeLinearMap' R N M r degree) := by
  let motive : ℕ → Prop := fun n =>
    ∀ (P : (scheme R N).Modules), P.IsFinitePresentation →
      Function.Bijective
        (cohomologyBaseChangeLinearMap' R N P r n)
  have hbase : motive (N + 1) := by
    intro P hP
    letI : P.IsFinitePresentation := hP
    exact cohomologyBaseChange_bijective_of_vanishing R N P r (N + 1) (by omega)
  have hstep : ∀ k, k < N + 1 → motive (k + 1) → motive k := by
    intro k hk ih
    have hsurjective : ∀ (P : (scheme R N).Modules), P.IsFinitePresentation →
        Function.Surjective
          (cohomologyBaseChangeLinearMap' R N P r k) := by
      intro P hP
      letI : P.IsFinitePresentation := hP
      obtain ⟨m, d, f, hf⟩ := exists_epi_sum_twists R N P
      letI : Epi f := hf
      have hK : (kernel f).IsFinitePresentation :=
        coherent_kernel_sum_twists R N d P f
      letI : (kernel f).IsFinitePresentation := hK
      exact cohomologyBaseChange_surjective_of_neighbors R N f r k
        (twistSumCohomologyBaseChange_bijective R N d r k).surjective
        (ih (kernel f) hK).surjective
        (twistSumCohomologyBaseChange_bijective R N d r (k + 1)).injective
    intro P hP
    letI : P.IsFinitePresentation := hP
    have hsurj := hsurjective P hP
    obtain ⟨m, d, f, hf⟩ := exists_epi_sum_twists R N P
    letI : Epi f := hf
    have hK : (kernel f).IsFinitePresentation :=
      coherent_kernel_sum_twists R N d P f
    letI : (kernel f).IsFinitePresentation := hK
    have hinj := cohomologyBaseChange_injective_of_neighbors R N f r k
      (hsurjective (kernel f) hK)
      (twistSumCohomologyBaseChange_bijective R N d r k).injective
      (ih (kernel f) hK).injective
    exact ⟨hinj, hsurj⟩
  by_cases hdegree : degree ≤ N + 1
  · have h : motive degree := Nat.decreasingInduction'
      (m := degree) (n := N + 1)
      (fun k hk _ ih => hstep k hk ih) hdegree hbase
    exact h M inferInstance
  · exact cohomologyBaseChange_bijective_of_vanishing R N M r degree (by omega)

end

end Submission.ProjectiveSpace
