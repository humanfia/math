import ChallengeDeps
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Finite

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace Submission

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}}

theorem isLocallyNoetherian_of_isProper
    (f : X ⟶ Y) [IsProper f] [IsLocallyNoetherian Y] :
    IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian f

theorem isLocallyNoetherian_of_isProper_toSpec_rat
    (f : X ⟶ Spec (CommRingCat.of ℚ)) [IsProper f] :
    IsLocallyNoetherian X :=
  isLocallyNoetherian_of_isProper f

theorem isNoetherian_of_isProper
    (f : X ⟶ Y) [IsProper f] [IsNoetherian Y] :
    IsNoetherian X := by
  letI : IsLocallyNoetherian X := isLocallyNoetherian_of_isProper f
  letI : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  exact AlgebraicGeometry.IsNoetherian.mk (X := X)

theorem isNoetherian_of_isProper_toSpec_rat
    (f : X ⟶ Spec (CommRingCat.of ℚ)) [IsProper f] :
    IsNoetherian X :=
  isNoetherian_of_isProper f

namespace Coherence

noncomputable section

variable {R : CommRingCat.{0}}

noncomputable def finitePresentationTilde (N : ModuleCat R)
    [Module.FinitePresentation R N] :
    (tilde N).Presentation :=
  let h := Module.FinitePresentation.out (R := R) (M := N)
  let s := h.choose
  let hs := h.choose_spec.1
  let hker := h.choose_spec.2
  let t := hker.choose
  let ht := hker.choose_spec
  presentationTilde N (s : Set N) hs (t : Set (s →₀ R)) ht

instance (N : ModuleCat R) [Module.FinitePresentation R N] :
    (finitePresentationTilde N).IsFinite := by
  constructor <;> constructor
  · dsimp [finitePresentationTilde, presentationTilde,
      SheafOfModules.presentationOfIsCokernelFree,
      SheafOfModules.generatorsOfIsCokernelFree]
    infer_instance
  · dsimp [finitePresentationTilde, presentationTilde,
      SheafOfModules.presentationOfIsCokernelFree,
      SheafOfModules.relationsOfIsCokernelFree]
    infer_instance

theorem moduleFinitePresentationKernel
    {R : Type*} [CommRing R] [IsNoetherianRing R]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Module.FinitePresentation R M]
    (f : M →ₗ[R] N) : Module.FinitePresentation R (LinearMap.ker f) := by
  letI : Module.Finite R (LinearMap.ker f) :=
    Module.Finite.of_injective (LinearMap.ker f).subtype
      (Submodule.injective_subtype _)
  exact Module.finitePresentation_of_finite R _

theorem moduleFinitePresentationCokernel
    {R : Type*} [CommRing R] [IsNoetherianRing R]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Module.FinitePresentation R N]
    (f : M →ₗ[R] N) :
    Module.FinitePresentation R (N ⧸ LinearMap.range f) := by
  letI : Module.Finite R (N ⧸ LinearMap.range f) :=
    Module.Finite.of_surjective (LinearMap.range f).mkQ
      (Submodule.mkQ_surjective _)
  exact Module.finitePresentation_of_finite R _

theorem evaluationPreservesKernel
    {X : Scheme.{0}} {M N : X.Modules} (f : M ⟶ N) (U : X.Opens) :
    PreservesLimit (parallelPair f 0)
      (SheafOfModules.evaluation X.ringCatSheaf (.op U)) := by
  let hFinite : PreservesFiniteLimits
      (SheafOfModules.evaluation X.ringCatSheaf (.op U)) := inferInstance
  let hShape : PreservesLimitsOfShape WalkingParallelPair
      (SheafOfModules.evaluation X.ringCatSheaf (.op U)) :=
    @PreservesFiniteLimits.preservesFiniteLimits _ _ _ _ _ hFinite
      WalkingParallelPair _ _
  exact hShape.preservesLimit

noncomputable def homAppLinear
    {R : CommRingCat.{0}} {M N : (Spec R).Modules} (f : M ⟶ N)
    (U : (Spec R).Opens) : Γ(M, U) →ₗ[R] Γ(N, U) :=
  { toAddHom := (f.app U).hom
    map_smul' := fun r x => by
      change f.val.app (.op U) ((algebraMap R Γ(Spec R, U)) r • x) =
        (algebraMap R Γ(Spec R, U)) r • f.val.app (.op U) x
      exact (f.val.app (.op U)).hom.map_smul _ _ }

noncomputable def sectionRestrictionLinear
    {R : CommRingCat.{0}} (M : (Spec R).Modules) (U : (Spec R).Opens) :
    Γ(M, ⊤) →ₗ[R] Γ(M, U) :=
  { toAddHom := (M.presheaf.map U.leTop.op).hom
    map_smul' := M.map_smul_Spec U.leTop.op }

noncomputable def restrictEvaluationLinearIso
    {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] (U : X.Opens) :
    Scheme.Modules.restrictFunctor j ⋙
        SheafOfModules.evaluation X.ringCatSheaf (.op U) ≅
      SheafOfModules.evaluation Y.ringCatSheaf (.op (j ''ᵁ U)) ⋙
        ModuleCat.restrictScalars (j.appIso U).inv.hom :=
  NatIso.ofComponents
    (fun M => ModuleCat.isoMk (M.restrictAppIso j U)
      (fun r => (M.smul_restrictAppIso_hom j U r).symm))
    (by
      intro M N f
      ext x
      rfl)

theorem restrictPreservesKernel
    {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]
    {M N : Y.Modules} (f : M ⟶ N) :
    PreservesLimit (parallelPair f 0) (Scheme.Modules.restrictFunctor j) :=
  ⟨fun {c} hc => ⟨by
    apply isLimitOfReflects (SheafOfModules.forget X.ringCatSheaf)
    apply PresheafOfModules.evaluationJointlyReflectsLimits
    intro U
    let hFinite : PreservesFiniteLimits
        (SheafOfModules.evaluation Y.ringCatSheaf (.op (j ''ᵁ U.unop))) :=
      inferInstance
    let hShape : PreservesLimitsOfShape WalkingParallelPair
        (SheafOfModules.evaluation Y.ringCatSheaf (.op (j ''ᵁ U.unop))) :=
      @PreservesFiniteLimits.preservesFiniteLimits _ _ _ _ _ hFinite
        WalkingParallelPair _ _
    letI : PreservesLimit (parallelPair f 0)
        (SheafOfModules.evaluation Y.ringCatSheaf (.op (j ''ᵁ U.unop))) :=
      hShape.preservesLimit
    haveI : PreservesLimit (parallelPair f 0)
        (SheafOfModules.evaluation Y.ringCatSheaf (.op (j ''ᵁ U.unop)) ⋙
          ModuleCat.restrictScalars (j.appIso U.unop).inv.hom) := by
      infer_instance
    letI : PreservesLimit (parallelPair f 0)
        (Scheme.Modules.restrictFunctor j ⋙
          SheafOfModules.evaluation X.ringCatSheaf U) :=
      preservesLimit_of_natIso _ (restrictEvaluationLinearIso j U.unop).symm
    change IsLimit (((Scheme.Modules.restrictFunctor j ⋙
      SheafOfModules.evaluation X.ringCatSheaf U).mapCone c))
    exact isLimitOfPreserves _ hc⟩⟩

set_option maxHeartbeats 2000000 in
set_option linter.unnecessarySimpa false in
noncomputable def sectionKernelLinearEquiv
    {R : CommRingCat.{0}} {M N : (Spec R).Modules} (f : M ⟶ N)
    (U : (Spec R).Opens) :
    Γ(kernel f, U) ≃ₗ[R] LinearMap.ker (homAppLinear f U) := by
  letI := evaluationPreservesKernel f U
  letI : (SheafOfModules.evaluation (Spec R).ringCatSheaf (.op U)).Additive := by
    first
      | infer_instance
      | exact Functor.instAdditiveComp _ _
      | exact { map_add := fun {_ _} _ _ => rfl }
  let e := PreservesKernel.iso
    (SheafOfModules.evaluation (Spec R).ringCatSheaf (.op U)) f ≪≫
      ModuleCat.kernelIsoKer ((SheafOfModules.evaluation
        (Spec R).ringCatSheaf (.op U)).map f)
  exact
    { toFun := fun x =>
        ⟨(e.hom.hom x).1, by simpa [homAppLinear] using (e.hom.hom x).2⟩
      invFun := fun x => e.inv.hom
        ⟨x.1, by simpa [homAppLinear] using x.2⟩
      left_inv := fun x => by
        simpa using congrArg (fun k => k.hom x) e.hom_inv_id
      right_inv := fun x => by
        apply Subtype.ext
        simpa using congrArg (fun k => k.hom
          (⟨x.1, x.2⟩ :
            LinearMap.ker ((f.val.app (.op U)).hom))) e.inv_hom_id
      map_add' := fun x y => by
        apply Subtype.ext
        change (e.hom.hom (x + y)).1 =
          (e.hom.hom x).1 + (e.hom.hom y).1
        exact congrArg Subtype.val (e.hom.hom.map_add x y)
      map_smul' := fun r x => by
        apply Subtype.ext
        change (show Γ(M, U) from (e.hom.hom (r • x)).1) =
          r • (show Γ(M, U) from (e.hom.hom x).1)
        rw [Scheme.Modules.smul_Spec_def (M := kernel f),
          Scheme.Modules.smul_Spec_def (M := M)]
        exact congrArg Subtype.val (e.hom.hom.map_smul _ x) }

set_option maxHeartbeats 1000000 in
theorem sectionKernelLinearEquiv_val
    {R : CommRingCat.{0}} {M N : (Spec R).Modules} (f : M ⟶ N)
    (U : (Spec R).Opens) (x : Γ(kernel f, U)) :
    (sectionKernelLinearEquiv f U x).1 = (kernel.ι f).app U x := by
  letI := evaluationPreservesKernel f U
  letI : (SheafOfModules.evaluation (Spec R).ringCatSheaf (.op U)).Additive := by
    first
      | infer_instance
      | exact Functor.instAdditiveComp _ _
      | exact { map_add := fun {_ _} _ _ => rfl }
  let E := SheafOfModules.evaluation (Spec R).ringCatSheaf (.op U)
  change (((PreservesKernel.iso E f ≪≫
    ModuleCat.kernelIsoKer (E.map f)).hom.hom x).1) = _
  change ((PreservesKernel.iso E f ≪≫
    ModuleCat.kernelIsoKer (E.map f)).hom ≫
      ModuleCat.ofHom (E.map f).hom.ker.subtype).hom x = _
  have h : (PreservesKernel.iso E f ≪≫
      ModuleCat.kernelIsoKer (E.map f)).hom ≫
        ModuleCat.ofHom (E.map f).hom.ker.subtype =
      E.map (kernel.ι f) := by
    rw [Iso.trans_hom, Category.assoc,
      ModuleCat.kernelIsoKer_hom_ker_subtype,
      PreservesKernel.iso_hom, kernelComparison_comp_ι]
    rfl
  exact congrArg (fun k => k.hom x) h

theorem localizedHomApp_eq
    {R : CommRingCat.{0}} {M N : (Spec R).Modules} (f : M ⟶ N)
    (r : R)
    [IsLocalizedModule (.powers r)
      (sectionRestrictionLinear M (PrimeSpectrum.basicOpen r))]
    [IsLocalizedModule (.powers r)
      (sectionRestrictionLinear N (PrimeSpectrum.basicOpen r))] :
    IsLocalizedModule.map (.powers r)
      (sectionRestrictionLinear M (PrimeSpectrum.basicOpen r))
      (sectionRestrictionLinear N (PrimeSpectrum.basicOpen r))
      (homAppLinear f ⊤) =
        homAppLinear f (PrimeSpectrum.basicOpen r) := by
  let hM := sectionRestrictionLinear M (PrimeSpectrum.basicOpen r)
  let hN := sectionRestrictionLinear N (PrimeSpectrum.basicOpen r)
  letI : IsLocalizedModule (.powers r) hM := inferInstance
  letI : IsLocalizedModule (.powers r) hN := inferInstance
  apply IsLocalizedModule.ext (.powers r) hM
  · rintro ⟨s, hs⟩
    obtain ⟨n, rfl⟩ := hs
    change IsUnit
      (algebraMap R (Module.End R Γ(N, PrimeSpectrum.basicOpen r)) (r ^ n))
    simpa using (N.isUnit_algebraMap_end_of_le_basicOpen r le_rfl).pow n
  · ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      IsLocalizedModule.map_apply]
    exact congr($(f.mapPresheaf.naturality
      (PrimeSpectrum.basicOpen r).leTop.op).hom x).symm

set_option maxHeartbeats 2000000 in
theorem kernel_isQuasicoherent_affine
    {R : CommRingCat.{0}} {M N : (Spec R).Modules} (f : M ⟶ N)
    [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (kernel f).IsQuasicoherent := by
  rw [isQuasicoherent_iff_isIso_fromTildeΓ,
    isIso_fromTildeΓ_iff_isLocalizing]
  intro r
  let hM := sectionRestrictionLinear M (PrimeSpectrum.basicOpen r)
  let hN := sectionRestrictionLinear N (PrimeSpectrum.basicOpen r)
  let hK := sectionRestrictionLinear (kernel f) (PrimeSpectrum.basicOpen r)
  let g := homAppLinear f ⊤
  have hlocM := (isIso_fromTildeΓ_iff_isLocalizing M).mp
    (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M)
  have hlocN := (isIso_fromTildeΓ_iff_isLocalizing N).mp
    (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N)
  letI : IsLocalizedModule (.powers r) hM := by
    change IsLocalizedModule (.powers r)
      ((modulesSpecToSheaf.obj M).obj.map
        (PrimeSpectrum.basicOpen r).leTop.op).hom
    exact hlocM r
  letI : IsLocalizedModule (.powers r) hN := by
    change IsLocalizedModule (.powers r)
      ((modulesSpecToSheaf.obj N).obj.map
        (PrimeSpectrum.basicOpen r).leTop.op).hom
    exact hlocN r
  let eTop := sectionKernelLinearEquiv f ⊤
  let eBasic := sectionKernelLinearEquiv f (PrimeSpectrum.basicOpen r)
  let kMap := LinearMap.toKerIsLocalized (.powers r) hM hN g
  let eKer : LinearMap.ker
      (IsLocalizedModule.map (.powers r) hM hN g) ≃ₗ[R]
      LinearMap.ker (homAppLinear f (PrimeSpectrum.basicOpen r)) :=
    LinearEquiv.ofEq _ _ (by
      simpa only [g, hM, hN] using
        congrArg LinearMap.ker (localizedHomApp_eq f r))
  let kMap' := eKer.toLinearMap ∘ₗ kMap
  haveI : IsLocalizedModule (.powers r) kMap :=
    LinearMap.toKerLocalized_isLocalizedModule
      Γ(Spec R, PrimeSpectrum.basicOpen r) (.powers r) hM hN g
  haveI : IsLocalizedModule (.powers r) kMap' := by
    dsimp only [kMap']
    infer_instance
  have hcompat : eBasic.toLinearMap ∘ₗ hK = kMap' ∘ₗ eTop.toLinearMap := by
    ext x
    change (eBasic (hK x)).1 = hM (eTop x).1
    rw [sectionKernelLinearEquiv_val, sectionKernelLinearEquiv_val]
    exact congr($((kernel.ι f).mapPresheaf.naturality
      (PrimeSpectrum.basicOpen r).leTop.op).hom x)
  change IsLocalizedModule (.powers r) hK
  apply (IsLocalizedModule.comp_iff_of_bijective_left
    (S := .powers r) (f := hK) eBasic.toLinearMap eBasic.bijective).mp
  rw [hcompat]
  exact (IsLocalizedModule.comp_iff_of_bijective_right
    (S := .powers r) eTop.toLinearMap eTop.bijective).mpr inferInstance

theorem cokernel_isQuasicoherent_affine
    {R : CommRingCat.{0}} {M N : (Spec R).Modules} (f : M ⟶ N)
    [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (cokernel f).IsQuasicoherent := by
  haveI : IsIso M.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  haveI : IsIso N.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  let eM := asIso M.fromTildeΓ
  let eN := asIso N.fromTildeΓ
  let A := (moduleSpecΓFunctor (R := R)).obj M
  let B := (moduleSpecΓFunctor (R := R)).obj N
  let g : A ⟶ B := (tilde.functor R).preimage (eM.hom ≫ f ≫ eN.inv)
  have hg : (tilde.functor R).map g ≫ eN.hom = eM.hom ≫ f := by
    dsimp [g]
    rw [(tilde.functor R).map_preimage]
    simp
    rfl
  let e : (tilde.functor R).obj (cokernel g) ≅ cokernel f :=
    PreservesCokernel.iso (tilde.functor R) g ≪≫
      cokernel.mapIso ((tilde.functor R).map g) f eM eN hg
  letI : ((tilde.functor R).obj (cokernel g)).IsQuasicoherent := inferInstance
  obtain ⟨q⟩ := SheafOfModules.IsQuasicoherent.nonempty_quasicoherentData
    (M := (tilde.functor R).obj (cokernel g))
  exact (q.ofIsIso e.hom).isQuasicoherent

theorem finiteModuleOfFiniteGeneratingSections
    (M : (Spec R).Modules) [M.IsQuasicoherent]
    (G : M.GeneratingSections) [G.IsFiniteType] :
    Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M) := by
  let Q := SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf
  let P : ModuleCat R := ModuleCat.of R (G.I →₀ R)
  let A : Q.FullSubcategory :=
    ⟨SheafOfModules.free G.I,
      (Q.prop_of_iso (tildeFinsupp G.I) (by infer_instance))⟩
  let B : Q.FullSubcategory := ⟨M, inferInstance⟩
  let p : A ⟶ B := ⟨G.π⟩
  haveI : Epi p := by
    apply (ObjectProperty.ι Q).epi_of_epi_map
    change Epi G.π
    infer_instance
  let E := tildeEquiv (R := R)
  haveI : Epi (E.inverse.map p) := inferInstance
  have hp : Function.Surjective (E.inverse.map p) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  let eA : E.functor.obj P ≅ A := ObjectProperty.isoMk _ (tildeFinsupp G.I)
  let eP : P ≅ E.inverse.obj A :=
    E.unitIso.app P ≪≫ E.inverse.mapIso eA
  haveI : Module.Finite R P := inferInstance
  haveI : Module.Finite R (E.inverse.obj A) :=
    Module.Finite.equiv eP.toLinearEquiv
  exact Module.Finite.of_surjective (E.inverse.map p).hom hp

noncomputable def finitePresentationOfFiniteSections
    [IsNoetherianRing R] (M : (Spec R).Modules) [M.IsQuasicoherent]
    [Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M)] :
    M.Presentation :=
  letI : Module.FinitePresentation R
      ((moduleSpecΓFunctor (R := R)).obj M) :=
    Module.finitePresentation_of_finite R _
  letI : IsIso M.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  (finitePresentationTilde ((moduleSpecΓFunctor (R := R)).obj M)).ofIsIso
    (asIso M.fromTildeΓ).hom

instance [IsNoetherianRing R] (M : (Spec R).Modules) [M.IsQuasicoherent]
    [Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M)] :
    (finitePresentationOfFiniteSections M).IsFinite := by
  letI : Module.FinitePresentation R
      ((moduleSpecΓFunctor (R := R)).obj M) :=
    Module.finitePresentation_of_finite R _
  let P := finitePresentationTilde ((moduleSpecΓFunctor (R := R)).obj M)
  haveI : P.IsFinite := inferInstance
  refine
    { isFiniteType_generators := ?_
      isFiniteType_relations := ?_ }
  · constructor
    change Finite P.generators.I
    infer_instance
  · constructor
    change Finite P.relations.I
    infer_instance

set_option maxHeartbeats 2000000 in
noncomputable def finitePresentationDataKernelOfFiniteGeneratingSections
    [IsNoetherianRing R] (M N : (Spec R).Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent]
    (G : M.GeneratingSections) [G.IsFiniteType] (f : M ⟶ N) :
    { P : (kernel f).Presentation // P.IsFinite } := by
  letI : (kernel f).IsQuasicoherent := kernel_isQuasicoherent_affine f
  letI : Module.Finite R Γ(M, ⊤) := by
    change Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M)
    exact finiteModuleOfFiniteGeneratingSections M G
  let g := homAppLinear f ⊤
  letI : Module.Finite R (LinearMap.ker g) :=
    Module.Finite.of_injective (LinearMap.ker g).subtype
      (Submodule.injective_subtype _)
  let e := sectionKernelLinearEquiv f ⊤
  letI : Module.Finite R ((moduleSpecΓFunctor (R := R)).obj (kernel f)) :=
    Module.Finite.equiv e.symm
  let P := finitePresentationOfFiniteSections (kernel f)
  exact ⟨P, inferInstance⟩

noncomputable def finitePresentationDataCokernelOfFiniteGeneratingSections
    [IsNoetherianRing R] (M N : (Spec R).Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent]
    (G : N.GeneratingSections) [G.IsFiniteType] (f : M ⟶ N) :
    { P : (cokernel f).Presentation // P.IsFinite } := by
  haveI : IsIso M.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  haveI : IsIso N.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  let eM := asIso M.fromTildeΓ
  let eN := asIso N.fromTildeΓ
  let A := (moduleSpecΓFunctor (R := R)).obj M
  let B := (moduleSpecΓFunctor (R := R)).obj N
  let g : A ⟶ B := (tilde.functor R).preimage (eM.hom ≫ f ≫ eN.inv)
  have hg : (tilde.functor R).map g ≫ eN.hom = eM.hom ≫ f := by
    dsimp [g]
    rw [(tilde.functor R).map_preimage]
    simp
    rfl
  let e : (tilde.functor R).obj (cokernel g) ≅ cokernel f :=
    PreservesCokernel.iso (tilde.functor R) g ≪≫
      cokernel.mapIso ((tilde.functor R).map g) f eM eN hg
  letI : Module.Finite R B := finiteModuleOfFiniteGeneratingSections N G
  let q := ModuleCat.cokernelIsoRangeQuotient g
  letI : Module.Finite R (B ⧸ LinearMap.range g.hom) :=
    Module.Finite.of_surjective (LinearMap.range g.hom).mkQ
      (Submodule.mkQ_surjective _)
  let C : ModuleCat R := cokernel g
  letI : Module.Finite R C := Module.Finite.equiv q.symm.toLinearEquiv
  letI : Module.FinitePresentation R C :=
    Module.finitePresentation_of_finite R _
  let P₀ := finitePresentationTilde C
  haveI : P₀.IsFinite := inferInstance
  let P := P₀.ofIsIso e.hom
  refine ⟨P, ?_⟩
  refine
    { isFiniteType_generators := ?_
      isFiniteType_relations := ?_ }
  · constructor
    change Finite P₀.generators.I
    infer_instance
  · constructor
    change Finite P₀.relations.I
    infer_instance

noncomputable def finitePresentationOfFiniteGeneratingSections
    [IsNoetherianRing R] (M : (Spec R).Modules) [M.IsQuasicoherent]
    (G : M.GeneratingSections) [G.IsFiniteType] : M.Presentation :=
  letI : Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M) :=
    finiteModuleOfFiniteGeneratingSections M G
  letI : Module.FinitePresentation R ((moduleSpecΓFunctor (R := R)).obj M) :=
    Module.finitePresentation_of_finite R _
  letI : IsIso M.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  (finitePresentationTilde ((moduleSpecΓFunctor (R := R)).obj M)).ofIsIso
    (asIso M.fromTildeΓ).hom

instance [IsNoetherianRing R] (M : (Spec R).Modules) [M.IsQuasicoherent]
    (G : M.GeneratingSections) [G.IsFiniteType] :
    (finitePresentationOfFiniteGeneratingSections M G).IsFinite := by
  letI : Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M) :=
    finiteModuleOfFiniteGeneratingSections M G
  letI : Module.FinitePresentation R ((moduleSpecΓFunctor (R := R)).obj M) :=
    Module.finitePresentation_of_finite R _
  let P := finitePresentationTilde ((moduleSpecΓFunctor (R := R)).obj M)
  haveI : P.IsFinite := inferInstance
  refine
    { isFiniteType_generators := ?_
      isFiniteType_relations := ?_ }
  · constructor
    change Finite P.generators.I
    infer_instance
  · constructor
    change Finite P.relations.I
    infer_instance

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 500000 in
noncomputable def finitePresentationDataOnAffineOpen
    {X : Scheme.{0}} (M : X.Modules) [M.IsQuasicoherent]
    (U : X.affineOpens) (G : (M.over U.1).GeneratingSections) [G.IsFiniteType]
    [IsNoetherianRing Γ(X, U.1)] :
    { P : (M.over U.1).Presentation // P.IsFinite } := by
  let E := Scheme.Modules.overEquiv U.1
  let MU := M.restrict U.1.ι
  let eMU : E.functor.obj (M.over U.1) ≅ MU :=
    (Scheme.Modules.overFunctorEquiv U.1).app M
  let GU₀ := G.map E.functor (Iso.refl _)
  let GU := SheafOfModules.GeneratingSections.equivOfIso eMU GU₀
  let e := U.2.isoSpec
  let F := Scheme.Modules.restrictFunctor.{0} e.inv
  let N := F.obj MU
  let hF : PreservesColimitsOfSize.{0, 0} F := inferInstance
  let GN := @SheafOfModules.GeneratingSections.map
    (C := (U.1 : Scheme.{0}).Opens)
    (J := Opens.grothendieckTopology (U.1 : Scheme.{0}))
    (R := (U.1 : Scheme.{0}).ringCatSheaf)
    (C' := (Spec Γ(X, U.1)).Opens)
    (J' := Opens.grothendieckTopology (Spec Γ(X, U.1)))
    (S := (Spec Γ(X, U.1)).ringCatSheaf) (M := _)
    _ _ _ _ _ _ GU F hF (Scheme.Modules.restrictUnitIso e.inv).symm
  haveI : N.IsQuasicoherent := inferInstance
  letI : GN.IsFiniteType :=
    { finite := by
        change Finite G.I
        infer_instance }
  let PN := finitePresentationOfFiniteGeneratingSections N GN
  haveI : PN.IsFinite := inferInstance
  let H := Scheme.Modules.restrictFunctor.{0} e.hom
  let hH : PreservesColimitsOfSize.{0, 0} H := inferInstance
  let PU₀ := @SheafOfModules.Presentation.map
    (C := (Spec Γ(X, U.1)).Opens)
    (J := Opens.grothendieckTopology (Spec Γ(X, U.1)))
    (R := (Spec Γ(X, U.1)).ringCatSheaf)
    (C' := (U.1 : Scheme.{0}).Opens)
    (J' := Opens.grothendieckTopology (U.1 : Scheme.{0}))
    (S := (U.1 : Scheme.{0}).ringCatSheaf) (M := _)
    _ _ _ _ _ _ PN H hH (Scheme.Modules.restrictUnitIso e.hom).symm
  let eBack : H.obj N ≅ MU :=
    (Scheme.Modules.restrictFunctorComp e.hom e.inv).symm.app MU ≪≫
      (Scheme.Modules.restrictFunctorCongr e.hom_inv_id).app MU ≪≫
      (Scheme.Modules.restrictFunctorId.app MU)
  let PU := PU₀.ofIsIso eBack.hom
  let PA := PU.ofIsIso eMU.inv
  let Pback := PA.map E.inverse
    (U.1.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm
  let Pfinal := Pback.ofIsIso (E.unitIso.app (M.over U.1)).inv
  refine ⟨Pfinal, ?_⟩
  refine
    { isFiniteType_generators := ?_
      isFiniteType_relations := ?_ }
  · constructor
    change Finite PN.generators.I
    infer_instance
  · constructor
    change Finite PN.relations.I
    infer_instance

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 750000 in
noncomputable def finitePresentationDataKernelOnAffineOpen
    {X : Scheme.{0}} [IsLocallyNoetherian X]
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) (U : X.affineOpens)
    (GM : (M.over U.1).GeneratingSections) [GM.IsFiniteType] :
    { P : ((kernel f).over U.1).Presentation // P.IsFinite } := by
  let E := Scheme.Modules.overEquiv U.1
  let MU := M.restrict U.1.ι
  let NU := N.restrict U.1.ι
  let fU := (Scheme.Modules.restrictFunctor U.1.ι).map f
  let eMU : E.functor.obj (M.over U.1) ≅ MU :=
    (Scheme.Modules.overFunctorEquiv U.1).app M
  let GMU := SheafOfModules.GeneratingSections.equivOfIso eMU
    (GM.map E.functor (Iso.refl _))
  let e := U.2.isoSpec
  let F := Scheme.Modules.restrictFunctor.{0} e.inv
  let M' := F.obj MU
  let N' := F.obj NU
  let f' := F.map fU
  let hF : PreservesColimitsOfSize.{0, 0} F := inferInstance
  let GM' := @SheafOfModules.GeneratingSections.map
    (C := (U.1 : Scheme.{0}).Opens)
    (J := Opens.grothendieckTopology (U.1 : Scheme.{0}))
    (R := (U.1 : Scheme.{0}).ringCatSheaf)
    (C' := (Spec Γ(X, U.1)).Opens)
    (J' := Opens.grothendieckTopology (Spec Γ(X, U.1)))
    (S := (Spec Γ(X, U.1)).ringCatSheaf) (M := _)
    _ _ _ _ _ _ GMU F hF (Scheme.Modules.restrictUnitIso e.inv).symm
  haveI : M'.IsQuasicoherent := inferInstance
  haveI : N'.IsQuasicoherent := inferInstance
  letI : GM'.IsFiniteType :=
    { finite := by
        change Finite GM.I
        infer_instance }
  letI : IsNoetherianRing Γ(X, U.1) :=
    IsLocallyNoetherian.component_noetherian U
  let D := finitePresentationDataKernelOfFiniteGeneratingSections M' N' GM' f'
  let P := D.1
  letI : P.IsFinite := D.2
  letI : PreservesLimit (parallelPair fU 0) F := restrictPreservesKernel e.inv fU
  let eF : F.obj (kernel fU) ≅ kernel f' := PreservesKernel.iso F fU
  let H := Scheme.Modules.restrictFunctor.{0} e.hom
  let hH : PreservesColimitsOfSize.{0, 0} H := inferInstance
  let PH := @SheafOfModules.Presentation.map
    (C := (Spec Γ(X, U.1)).Opens)
    (J := Opens.grothendieckTopology (Spec Γ(X, U.1)))
    (R := (Spec Γ(X, U.1)).ringCatSheaf)
    (C' := (U.1 : Scheme.{0}).Opens)
    (J' := Opens.grothendieckTopology (U.1 : Scheme.{0}))
    (S := (U.1 : Scheme.{0}).ringCatSheaf) (M := _)
    _ _ _ _ _ _ P H hH (Scheme.Modules.restrictUnitIso e.hom).symm
  let eBack (K : (U.1 : Scheme.{0}).Modules) : H.obj (F.obj K) ≅ K :=
    (Scheme.Modules.restrictFunctorComp e.hom e.inv).symm.app K ≪≫
      (Scheme.Modules.restrictFunctorCongr e.hom_inv_id).app K ≪≫
      (Scheme.Modules.restrictFunctorId.app K)
  let eKernelU : H.obj (kernel f') ≅ kernel fU :=
    H.mapIso eF.symm ≪≫ eBack (kernel fU)
  let PU := PH.ofIsIso eKernelU.hom
  let RU := Scheme.Modules.restrictFunctor U.1.ι
  letI : PreservesLimit (parallelPair f 0) RU := restrictPreservesKernel U.1.ι f
  let eRestrict : RU.obj (kernel f) ≅ kernel fU := PreservesKernel.iso RU f
  let PR := PU.ofIsIso eRestrict.inv
  let eKU : E.functor.obj ((kernel f).over U.1) ≅ RU.obj (kernel f) :=
    (Scheme.Modules.overFunctorEquiv U.1).app (kernel f)
  let PA := PR.ofIsIso eKU.inv
  let Pback := PA.map E.inverse
    (U.1.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm
  let Pfinal := Pback.ofIsIso (E.unitIso.app ((kernel f).over U.1)).inv
  refine ⟨Pfinal, ?_⟩
  refine
    { isFiniteType_generators := ?_
      isFiniteType_relations := ?_ }
  · constructor
    change Finite P.generators.I
    infer_instance
  · constructor
    change Finite P.relations.I
    infer_instance

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 750000 in
noncomputable def finitePresentationDataCokernelOnAffineOpen
    {X : Scheme.{0}} [IsLocallyNoetherian X]
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) (U : X.affineOpens)
    (GN : (N.over U.1).GeneratingSections) [GN.IsFiniteType] :
    { P : ((cokernel f).over U.1).Presentation // P.IsFinite } := by
  let E := Scheme.Modules.overEquiv U.1
  let MU := M.restrict U.1.ι
  let NU := N.restrict U.1.ι
  let fU := (Scheme.Modules.restrictFunctor U.1.ι).map f
  let eNU : E.functor.obj (N.over U.1) ≅ NU :=
    (Scheme.Modules.overFunctorEquiv U.1).app N
  let GNU := SheafOfModules.GeneratingSections.equivOfIso eNU
    (GN.map E.functor (Iso.refl _))
  let e := U.2.isoSpec
  let F := Scheme.Modules.restrictFunctor.{0} e.inv
  let M' := F.obj MU
  let N' := F.obj NU
  let f' := F.map fU
  let hF : PreservesColimitsOfSize.{0, 0} F := inferInstance
  let GN' := @SheafOfModules.GeneratingSections.map
    (C := (U.1 : Scheme.{0}).Opens)
    (J := Opens.grothendieckTopology (U.1 : Scheme.{0}))
    (R := (U.1 : Scheme.{0}).ringCatSheaf)
    (C' := (Spec Γ(X, U.1)).Opens)
      (J' := Opens.grothendieckTopology (Spec Γ(X, U.1)))
    (S := (Spec Γ(X, U.1)).ringCatSheaf) (M := _)
    _ _ _ _ _ _ GNU F hF (Scheme.Modules.restrictUnitIso e.inv).symm
  haveI : M'.IsQuasicoherent := inferInstance
  haveI : N'.IsQuasicoherent := inferInstance
  letI : GN'.IsFiniteType :=
    { finite := by
        change Finite GN.I
        infer_instance }
  letI : IsNoetherianRing Γ(X, U.1) :=
    IsLocallyNoetherian.component_noetherian U
  let D := finitePresentationDataCokernelOfFiniteGeneratingSections M' N' GN' f'
  let P := D.1
  letI : P.IsFinite := D.2
  let eF : F.obj (cokernel fU) ≅ cokernel f' := PreservesCokernel.iso F fU
  let H := Scheme.Modules.restrictFunctor.{0} e.hom
  let hH : PreservesColimitsOfSize.{0, 0} H := inferInstance
  let PH := @SheafOfModules.Presentation.map
    (C := (Spec Γ(X, U.1)).Opens)
    (J := Opens.grothendieckTopology (Spec Γ(X, U.1)))
    (R := (Spec Γ(X, U.1)).ringCatSheaf)
    (C' := (U.1 : Scheme.{0}).Opens)
    (J' := Opens.grothendieckTopology (U.1 : Scheme.{0}))
    (S := (U.1 : Scheme.{0}).ringCatSheaf) (M := _)
    _ _ _ _ _ _ P H hH (Scheme.Modules.restrictUnitIso e.hom).symm
  let eBack (K : (U.1 : Scheme.{0}).Modules) : H.obj (F.obj K) ≅ K :=
    (Scheme.Modules.restrictFunctorComp e.hom e.inv).symm.app K ≪≫
      (Scheme.Modules.restrictFunctorCongr e.hom_inv_id).app K ≪≫
      (Scheme.Modules.restrictFunctorId.app K)
  let eCokernelU : H.obj (cokernel f') ≅ cokernel fU :=
    H.mapIso eF.symm ≪≫ eBack (cokernel fU)
  let PU := PH.ofIsIso eCokernelU.hom
  let RU := Scheme.Modules.restrictFunctor U.1.ι
  let eRestrict : RU.obj (cokernel f) ≅ cokernel fU :=
    PreservesCokernel.iso RU f
  let PR := PU.ofIsIso eRestrict.inv
  let eCU : E.functor.obj ((cokernel f).over U.1) ≅ RU.obj (cokernel f) :=
    (Scheme.Modules.overFunctorEquiv U.1).app (cokernel f)
  let PA := PR.ofIsIso eCU.inv
  let Pback := PA.map E.inverse
    (U.1.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm
  let Pfinal := Pback.ofIsIso (E.unitIso.app ((cokernel f).over U.1)).inv
  refine ⟨Pfinal, ?_⟩
  refine
    { isFiniteType_generators := ?_
      isFiniteType_relations := ?_ }
  · constructor
    change Finite P.generators.I
    infer_instance
  · constructor
    change Finite P.relations.I
    infer_instance

noncomputable def finiteGeneratingSectionsOverLE
    {X : Scheme.{0}} (M : X.Modules) {U V : X.Opens} (h : U ≤ V)
    (G : (M.over V).GeneratingSections) :
    (M.over U).GeneratingSections := by
  let f : U ⟶ V := homOfLE h
  let F := SheafOfModules.overMap X.ringCatSheaf f
  let hF : PreservesColimitsOfSize.{0, 0} F := inferInstance
  let G₀ := @SheafOfModules.GeneratingSections.map
    _ _ _ _ _ _ _ _ _ _ _ _ _ G F hF
    (SheafOfModules.overMapUnitIso (R := X.ringCatSheaf) f).symm
  exact SheafOfModules.GeneratingSections.equivOfIso
    ((SheafOfModules.overFunctorMap X.ringCatSheaf f).app M) G₀

instance finiteGeneratingSectionsOverLE_isFiniteType
    {X : Scheme.{0}} (M : X.Modules) {U V : X.Opens} (h : U ≤ V)
    (G : (M.over V).GeneratingSections) [G.IsFiniteType] :
    (finiteGeneratingSectionsOverLE M h G).IsFiniteType := by
  constructor
  change Finite G.I
  infer_instance

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem isFinitePresentation_kernel
    {X : Scheme.{0}} [IsLocallyNoetherian X]
    {M N : X.Modules} [M.IsFinitePresentation] [N.IsFinitePresentation]
    (f : M ⟶ N) : (kernel f).IsFinitePresentation := by
  obtain ⟨p, hp⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  letI : p.IsFiniteType := hp
  choose κ hsub heq using fun i ↦
    Opens.isBasis_iff_cover.mp X.isBasis_affineOpens (p.X i)
  let I := Σ i, κ i
  let V : I → X.Opens := fun j ↦ j.2
  have hV : IsOpenCover V := by
    rw [IsOpenCover, iSup_sigma]
    have hp' := p.coversTop
    rw [Opens.coversTop_iff, IsOpenCover] at hp'
    rw [← hp']
    refine iSup_congr fun i ↦ ?_
    rw [heq i, sSup_eq_iSup']
  let D (j : I) :
      { P : ((kernel f).over (V j)).Presentation // P.IsFinite } := by
    have hM : V j ≤ p.X j.1 := by
      rw [heq j.1]
      exact le_sSup j.2.2
    letI : (p.generators j.1).IsFiniteType := hp.isFiniteType j.1
    let GM := finiteGeneratingSectionsOverLE M hM (p.generators j.1)
    letI : GM.IsFiniteType :=
      finiteGeneratingSectionsOverLE_isFiniteType M hM (p.generators j.1)
    let U : X.affineOpens := ⟨V j, hsub j.1 j.2.2⟩
    exact finitePresentationDataKernelOnAffineOpen f U GM
  let r : (kernel f).QuasicoherentData :=
    { I := I
      X := V
      coversTop := by
        rw [Opens.coversTop_iff]
        exact hV
      presentation := fun j ↦ (D j).1 }
  refine ⟨r, ?_⟩
  exact { isFinite_presentation := fun j ↦ (D j).2 }

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem isFinitePresentation_kernel_of_source
    {X : Scheme.{0}} [IsLocallyNoetherian X]
    {M N : X.Modules} [M.IsFinitePresentation] [N.IsQuasicoherent]
    (f : M ⟶ N) : (kernel f).IsFinitePresentation := by
  obtain ⟨p, hp⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  letI : p.IsFiniteType := hp
  choose κ hsub heq using fun i ↦
    Opens.isBasis_iff_cover.mp X.isBasis_affineOpens (p.X i)
  let I := Σ i, κ i
  let V : I → X.Opens := fun j ↦ j.2
  have hV : IsOpenCover V := by
    rw [IsOpenCover, iSup_sigma]
    have hp' := p.coversTop
    rw [Opens.coversTop_iff, IsOpenCover] at hp'
    rw [← hp']
    refine iSup_congr fun i ↦ ?_
    rw [heq i, sSup_eq_iSup']
  let D (j : I) :
      { P : ((kernel f).over (V j)).Presentation // P.IsFinite } := by
    have hM : V j ≤ p.X j.1 := by
      rw [heq j.1]
      exact le_sSup j.2.2
    letI : (p.generators j.1).IsFiniteType := hp.isFiniteType j.1
    let GM := finiteGeneratingSectionsOverLE M hM (p.generators j.1)
    letI : GM.IsFiniteType :=
      finiteGeneratingSectionsOverLE_isFiniteType M hM (p.generators j.1)
    let U : X.affineOpens := ⟨V j, hsub j.1 j.2.2⟩
    exact finitePresentationDataKernelOnAffineOpen f U GM
  let r : (kernel f).QuasicoherentData :=
    { I := I
      X := V
      coversTop := by
        rw [Opens.coversTop_iff]
        exact hV
      presentation := fun j ↦ (D j).1 }
  refine ⟨r, ?_⟩
  exact { isFinite_presentation := fun j ↦ (D j).2 }

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 750000 in
theorem isFinitePresentation_cokernel
    {X : Scheme.{0}} [IsLocallyNoetherian X]
    {M N : X.Modules} [M.IsFinitePresentation] [N.IsFinitePresentation]
    (f : M ⟶ N) : (cokernel f).IsFinitePresentation := by
  obtain ⟨q, hq⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData N
  letI : q.IsFiniteType := hq
  choose κ hsub heq using fun i ↦
    Opens.isBasis_iff_cover.mp X.isBasis_affineOpens (q.X i)
  let I := Σ i, κ i
  let V : I → X.Opens := fun j ↦ j.2
  have hV : IsOpenCover V := by
    rw [IsOpenCover, iSup_sigma]
    have hq' := q.coversTop
    rw [Opens.coversTop_iff, IsOpenCover] at hq'
    rw [← hq']
    refine iSup_congr fun i ↦ ?_
    rw [heq i, sSup_eq_iSup']
  let D (j : I) :
      { P : ((cokernel f).over (V j)).Presentation // P.IsFinite } := by
    have hN : V j ≤ q.X j.1 := by
      rw [heq j.1]
      exact le_sSup j.2.2
    letI : (q.generators j.1).IsFiniteType := hq.isFiniteType j.1
    let GN := finiteGeneratingSectionsOverLE N hN (q.generators j.1)
    letI : GN.IsFiniteType :=
      finiteGeneratingSectionsOverLE_isFiniteType N hN (q.generators j.1)
    let U : X.affineOpens := ⟨V j, hsub j.1 j.2.2⟩
    exact finitePresentationDataCokernelOnAffineOpen f U GN
  let r : (cokernel f).QuasicoherentData :=
    { I := I
      X := V
      coversTop := by
        rw [Opens.coversTop_iff]
        exact hV
      presentation := fun j ↦ (D j).1 }
  refine ⟨r, ?_⟩
  exact { isFinite_presentation := fun j ↦ (D j).2 }

end

end Coherence

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem isFinitePresentation_of_isFiniteType_of_isQuasicoherent
    {X : Scheme.{0}} [IsLocallyNoetherian X] (M : X.Modules)
    [M.IsFiniteType] [M.IsQuasicoherent] : M.IsFinitePresentation := by
  obtain ⟨p, hp⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  letI : p.IsFiniteType := hp
  choose κ hsub heq using fun i ↦
    Opens.isBasis_iff_cover.mp X.isBasis_affineOpens (p.X i)
  let I := Σ i, κ i
  let V : I → X.Opens := fun j ↦ j.2
  have hV : IsOpenCover V := by
    rw [IsOpenCover, iSup_sigma]
    have hp' := p.coversTop
    rw [Opens.coversTop_iff, IsOpenCover] at hp'
    rw [← hp']
    refine iSup_congr fun i ↦ ?_
    rw [heq i, sSup_eq_iSup']
  let D (j : I) :
      { P : (M.over (V j)).Presentation // P.IsFinite } := by
    let f : V j ⟶ p.X j.1 := homOfLE (by
      dsimp [V]
      rw [heq j.1]
      exact le_sSup j.2.2)
    let F := SheafOfModules.overMap X.ringCatSheaf f
    let hF : PreservesColimitsOfSize.{0, 0} F := inferInstance
    let G₀ := @SheafOfModules.GeneratingSections.map
      _ _ _ _ _ _ _ _ _ _ _ _ _ (p.generators j.1) F hF
      (SheafOfModules.overMapUnitIso (R := X.ringCatSheaf) f).symm
    let G := SheafOfModules.GeneratingSections.equivOfIso
      ((SheafOfModules.overFunctorMap X.ringCatSheaf f).app M) G₀
    let U : X.affineOpens := ⟨V j, hsub j.1 j.2.2⟩
    letI : (p.generators j.1).IsFiniteType := hp.isFiniteType j.1
    letI : G.IsFiniteType :=
      { finite := by
          change Finite (p.generators j.1).I
          infer_instance }
    letI : IsNoetherianRing Γ(X, U.1) :=
      IsLocallyNoetherian.component_noetherian U
    exact Coherence.finitePresentationDataOnAffineOpen M U G
  let q : M.QuasicoherentData :=
    { I := I
      X := V
      coversTop := by
        rw [Opens.coversTop_iff]
        exact hV
      presentation := fun j ↦ (D j).1 }
  refine ⟨q, ?_⟩
  exact { isFinite_presentation := fun j ↦ (D j).2 }

end Submission
