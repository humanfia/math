import Submission.ProjectiveEnvelopeSerre

open CategoryTheory AlgebraicGeometry TopologicalSpace TensorProduct
open CategoryTheory.Limits Opposite

namespace Submission.ProjectiveSpace

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (R : Type) [CommRing R] (N : ℕ)

lemma isLocalizedModule_sectionRestriction_iff
    (A : CommRingCat) (M : (Spec A).Modules) (r : A) :
    IsLocalizedModule (Submonoid.powers r)
        ((modulesSpecToSheaf.obj M).obj.map
          (PrimeSpectrum.basicOpen r).leTop.op).hom ↔
      IsLocalizedModule (Submonoid.powers r)
        (Coherence.sectionRestrictionLinear M
          (PrimeSpectrum.basicOpen r)) :=
  Iff.rfl

set_option backward.isDefEq.respectTransparency.types true in
set_option backward.isDefEq.respectTransparency true in
set_option backward.defeqAttrib.useBackward false in
set_option maxHeartbeats 2000000 in
lemma restrictionAddHom_zero_sections
    {U V : (scheme R N).Opens} (k : V ⟶ U)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (x : (F.over U).H 0) :
    Sheaf.H.equiv₀ (F.over V) (Over.mkIdTerminal (X := V))
        (Submission.CohomologyRestriction.restrictionAddHom k F 0 x) =
      F.obj.map k.op
        (Sheaf.H.equiv₀ (F.over U) (Over.mkIdTerminal (X := U)) x) := by
  change
    Submission.Probe.constantAddEquivEval
        ((Opens.grothendieckTopology (scheme R N)).over V) (F.over V)
        (Over.mkIdTerminal (X := V))
        (Abelian.Ext.addEquiv₀
          (Submission.CohomologyRestriction.restrictionAddHom k F 0 x)) =
      F.obj.map k.op
        (Submission.Probe.constantAddEquivEval
          ((Opens.grothendieckTopology (scheme R N)).over U) (F.over U)
          (Over.mkIdTerminal (X := U)) (Abelian.Ext.addEquiv₀ x))
  dsimp [Submission.CohomologyRestriction.restrictionAddHom,
    Submission.ExtRestriction.map, Submission.ExtRestriction.mapZero]
  rw [AddEquiv.apply_symm_apply]
  exact Submission.CohomologyRestriction.restrictionHomAddHom_eval k F
    (Abelian.Ext.addEquiv₀ x)

lemma hPrimeAddEquivOver_zero_sections
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (U : (scheme R N).Opens) (x : F.H' 0 U) :
    Sheaf.H.equiv₀ (F.over U) (Over.mkIdTerminal (X := U))
        (Submission.SheafCohomology.hPrimeAddEquivOver
          (Opens.grothendieckTopology (scheme R N)) F 0 U x) =
      Submission.Probe.constantAddEquivEval
        ((Opens.grothendieckTopology (scheme R N)).over U) (F.over U)
        (Over.mkIdTerminal (X := U))
        (Submission.Probe.hPrimeHomAddEquivOver
          (Opens.grothendieckTopology (scheme R N)) F U
          (Abelian.Ext.addEquiv₀ x)) := by
  change Submission.Probe.constantAddEquivEval
      ((Opens.grothendieckTopology (scheme R N)).over U) (F.over U)
      (Over.mkIdTerminal (X := U))
      (Abelian.Ext.addEquiv₀
        ((Abelian.Ext.addEquiv₀.trans
          ((Submission.Probe.hPrimeHomAddEquivOver
            (Opens.grothendieckTopology (scheme R N)) F U).trans
              Abelian.Ext.addEquiv₀.symm)) x)) =
    Submission.Probe.constantAddEquivEval
      ((Opens.grothendieckTopology (scheme R N)).over U) (F.over U)
      (Over.mkIdTerminal (X := U))
      (Submission.Probe.hPrimeHomAddEquivOver
        (Opens.grothendieckTopology (scheme R N)) F U
        (Abelian.Ext.addEquiv₀ x))
  congr 1
  exact AddEquiv.apply_symm_apply Abelian.Ext.addEquiv₀ _

set_option maxHeartbeats 2000000 in
lemma topOverAddEquiv_zero_sections
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (x : F.H 0) :
    Sheaf.H.equiv₀ (F.over ⊤)
        (Over.mkIdTerminal (X := (⊤ : (scheme R N).Opens)))
        (Submission.CohomologyRestriction.topOverAddEquiv F 0 x) =
      Sheaf.H.equiv₀ F isTerminalTop x := by
  let J := Opens.grothendieckTopology (scheme R N)
  let e := Submission.SheafCohomology.terminalFreeSheafIso J isTerminalTop
  let y := (Submission.SheafCohomology.hPrimeTopAddEquivH
    F 0 isTerminalTop).symm x
  let p := Abelian.Ext.addEquiv₀ x
  have hy : Abelian.Ext.addEquiv₀ y = e.hom ≫ p := by
    change Abelian.Ext.addEquiv₀
        ((Abelian.Ext.mk₀ e.hom).comp x (zero_add 0)) =
      e.hom ≫ Abelian.Ext.addEquiv₀ x
    exact Submission.ExtRestriction.addEquivZero_precomp e.hom x
  change Sheaf.H.equiv₀ (F.over ⊤)
      (Over.mkIdTerminal (X := (⊤ : (scheme R N).Opens)))
        (Submission.SheafCohomology.hPrimeAddEquivOver J F 0 ⊤ y) =
    Sheaf.H.equiv₀ F isTerminalTop x
  calc
    _ = Submission.Probe.constantAddEquivEval (J.over ⊤) (F.over ⊤)
        (Over.mkIdTerminal (X := (⊤ : (scheme R N).Opens)))
        (Submission.Probe.hPrimeHomAddEquivOver J F ⊤
          (Abelian.Ext.addEquiv₀ y)) :=
      hPrimeAddEquivOver_zero_sections R N F ⊤ y
    _ = Submission.Probe.constantAddEquivEval (J.over ⊤) (F.over ⊤)
        (Over.mkIdTerminal (X := (⊤ : (scheme R N).Opens)))
        (Submission.Probe.hPrimeHomAddEquivOver J F ⊤
          (e.hom ≫ p)) := congrArg
            (fun z => Submission.Probe.constantAddEquivEval
              (J.over ⊤) (F.over ⊤)
              (Over.mkIdTerminal (X := (⊤ : (scheme R N).Opens)))
              (Submission.Probe.hPrimeHomAddEquivOver J F ⊤ z)) hy
    _ = Submission.Cech.homEquivSections F p :=
      terminalTopOverHom_eval R N F p
    _ = Sheaf.H.equiv₀ F isTerminalTop x := by rfl

set_option maxHeartbeats 2000000 in
noncomputable def hZeroSectionsLinearEquiv
    (P : (scheme R N).Modules) :
    letI : Module Γ(scheme R N, ⊤) (P.sheaf.obj.obj (.op ⊤)) :=
      (P.val.obj (.op ⊤)).isModule
    letI : Module R (P.sheaf.obj.obj (.op ⊤)) :=
      Module.compHom (P.sheaf.obj.obj (.op ⊤))
        (twistGlobalBaseRingHom R N)
    letI : Module R Γ(P, ⊤) :=
      Module.compHom Γ(P, ⊤) (twistGlobalBaseRingHom R N)
    letI := cohomologyModule R N P 0
    P.sheaf.H 0 ≃ₗ[R] Γ(P, ⊤) := by
  letI : Module Γ(scheme R N, ⊤) (P.sheaf.obj.obj (.op ⊤)) :=
    (P.val.obj (.op ⊤)).isModule
  letI : Module R (P.sheaf.obj.obj (.op ⊤)) :=
    Module.compHom (P.sheaf.obj.obj (.op ⊤))
      (twistGlobalBaseRingHom R N)
  letI : Module R Γ(P, ⊤) :=
    Module.compHom Γ(P, ⊤) (twistGlobalBaseRingHom R N)
  letI := cohomologyModule R N P 0
  let e := Sheaf.H.equiv₀ P.sheaf isTerminalTop
  exact e.toLinearEquiv fun r x => by
    rw [cohomology_smul_eq_map]
    rw [← Sheaf.H.equiv₀_naturality]
    dsimp only [Submission.sheafCohomologyGlobalScalarHom,
      Submission.sheafCohomologyGlobalScalarRingHom]
    change
      ((P.smul (twistGlobalBaseSection R N r)).asHom).hom (e x) =
        ((P.smul ((twistGlobalBaseRingHom R N) r)).asHom).hom (e x)
    rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
noncomputable def principalHPrimeZeroSectionsLinearEquiv
    (P : (scheme R N).Modules) (r : R) :
    let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
    let ρ : Localization.Away r →+* Γ(scheme R N, U) :=
      (Submission.HigherDirectImage.localSectionsRingHom
        (toSpec R N) (basePrincipalOpen R r)).comp
          (basePrincipalOpenSectionsRingHom R r)
    letI : Module Γ(scheme R N, U) (P.sheaf.obj.obj (.op U)) :=
      (P.val.obj (.op U)).isModule
    letI : Module (Localization.Away r) (P.sheaf.obj.obj (.op U)) :=
      Module.compHom (P.sheaf.obj.obj (.op U)) ρ
    letI : Module (Localization.Away r) Γ(P, U) :=
      Module.compHom Γ(P, U) ρ
    letI := principalHPrimeCohomologyModule R N P r 0
    P.sheaf.H' 0 U ≃ₗ[Localization.Away r] Γ(P, U) := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let ρ : Localization.Away r →+* Γ(scheme R N, U) :=
    (Submission.HigherDirectImage.localSectionsRingHom
      (toSpec R N) (basePrincipalOpen R r)).comp
        (basePrincipalOpenSectionsRingHom R r)
  letI : Module Γ(scheme R N, U) (P.sheaf.obj.obj (.op U)) :=
    (P.val.obj (.op U)).isModule
  letI : Module (Localization.Away r) (P.sheaf.obj.obj (.op U)) :=
    Module.compHom (P.sheaf.obj.obj (.op U)) ρ
  letI : Module (Localization.Away r) Γ(P, U) :=
    Module.compHom Γ(P, U) ρ
  letI := Submission.HigherDirectImage.cohomologyPresheafModule
    (toSpec R N) P 0 (basePrincipalOpen R r)
  letI := principalHPrimeCohomologyModule R N P r 0
  let eOver :=
    Submission.SheafCohomology.hPrimeAddEquivOver
      (Opens.grothendieckTopology (scheme R N)) P.sheaf 0 U
  let T := Submission.AffineAcyclicity.openImmersionTerminal U
  let hT := Submission.AffineAcyclicity.openImmersionTerminalIsTerminal U
  let V := (P.sheaf.over U).obj.obj (.op T)
  letI : Module Γ(scheme R N, U) V :=
    (P.val.obj (.op U)).isModule
  letI : Module (Localization.Away r) V :=
    Module.compHom V ρ
  let eZero := Sheaf.H.equiv₀ (P.sheaf.over U) hT
  let e := eOver.trans eZero
  exact e.toLinearEquiv fun s x => by
    change e (basePrincipalOpenSectionsRingHom R r s • x) =
      ((P.smul (ρ s)).asHom).hom (e x)
    change
      eZero (eOver (basePrincipalOpenSectionsRingHom R r s • x)) =
        ((P.smul (ρ s)).asHom).hom (eZero (eOver x))
    rw [Submission.HigherDirectImage.hPrimeAddEquivOver_smul_eq_map]
    rw [← Sheaf.H.equiv₀_naturality]
    rfl

set_option backward.isDefEq.respectTransparency.types true in
set_option backward.isDefEq.respectTransparency true in
set_option backward.defeqAttrib.useBackward false in
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem principalHPrimeZeroSectionsLinearEquiv_unit
    (P : (scheme R N).Modules) [P.IsFinitePresentation]
    (r : R) (x : P.sheaf.H 0) :
    let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
    let ρ : Localization.Away r →+* Γ(scheme R N, U) :=
      (Submission.HigherDirectImage.localSectionsRingHom
        (toSpec R N) (basePrincipalOpen R r)).comp
          (basePrincipalOpenSectionsRingHom R r)
    letI : Module Γ(scheme R N, U) (P.sheaf.obj.obj (.op U)) :=
      (P.val.obj (.op U)).isModule
    letI : Module (Localization.Away r) (P.sheaf.obj.obj (.op U)) :=
      Module.compHom (P.sheaf.obj.obj (.op U)) ρ
    letI : Module (Localization.Away r) Γ(P, U) :=
      Module.compHom Γ(P, U) ρ
    letI := principalHPrimeCohomologyModule R N P r 0
    letI : Module Γ(scheme R N, ⊤) (P.sheaf.obj.obj (.op ⊤)) :=
      (P.val.obj (.op ⊤)).isModule
    letI : Module R (P.sheaf.obj.obj (.op ⊤)) :=
      Module.compHom (P.sheaf.obj.obj (.op ⊤))
        (twistGlobalBaseRingHom R N)
    letI : Module R Γ(P, ⊤) :=
      Module.compHom Γ(P, ⊤) (twistGlobalBaseRingHom R N)
    letI := cohomologyModule R N P 0
    principalHPrimeZeroSectionsLinearEquiv R N P r
        (cohomologyLocalizationUnitLinearMap' R N P r 0 x) =
      P.presheaf.map (homOfLE le_top).op
        (hZeroSectionsLinearEquiv R N P x) := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let ρ : Localization.Away r →+* Γ(scheme R N, U) :=
    (Submission.HigherDirectImage.localSectionsRingHom
      (toSpec R N) (basePrincipalOpen R r)).comp
        (basePrincipalOpenSectionsRingHom R r)
  letI : Module Γ(scheme R N, U) (P.sheaf.obj.obj (.op U)) :=
    (P.val.obj (.op U)).isModule
  letI : Module (Localization.Away r) (P.sheaf.obj.obj (.op U)) :=
    Module.compHom (P.sheaf.obj.obj (.op U)) ρ
  letI : Module (Localization.Away r) Γ(P, U) :=
    Module.compHom Γ(P, U) ρ
  letI := Submission.HigherDirectImage.cohomologyPresheafModule
    (toSpec R N) P 0 (basePrincipalOpen R r)
  letI := principalHPrimeCohomologyModule R N P r 0
  letI : Module Γ(scheme R N, ⊤) (P.sheaf.obj.obj (.op ⊤)) :=
    (P.val.obj (.op ⊤)).isModule
  letI : Module R (P.sheaf.obj.obj (.op ⊤)) :=
    Module.compHom (P.sheaf.obj.obj (.op ⊤))
      (twistGlobalBaseRingHom R N)
  letI : Module R Γ(P, ⊤) :=
    Module.compHom Γ(P, ⊤) (twistGlobalBaseRingHom R N)
  letI := cohomologyModule R N P 0
  let eOver :=
    Submission.SheafCohomology.hPrimeAddEquivOver
      (Opens.grothendieckTopology (scheme R N)) P.sheaf 0 U
  let T := Submission.AffineAcyclicity.openImmersionTerminal U
  let hT := Submission.AffineAcyclicity.openImmersionTerminalIsTerminal U
  let eZero := Sheaf.H.equiv₀ (P.sheaf.over U) hT
  let eTop := Sheaf.H.equiv₀ P.sheaf isTerminalTop
  change eZero (eOver
      (cohomologyLocalizationUnitLinearMap' R N P r 0 x)) =
    P.presheaf.map (homOfLE le_top).op (eTop x)
  dsimp [cohomologyLocalizationUnitLinearMap',
    basePrincipalRestrictionLinearMap, globalToTopHPrimeLinearEquiv',
    globalToTopHPrimeAddEquiv]
  simp only [Functor.mapIso_refl]
  change eZero (eOver
      ((P.sheaf.cohomologyPresheaf 0).map
        (homOfLE (show U ≤ (⊤ : (scheme R N).Opens) from le_top)).op
          ((Submission.SheafCohomology.hPrimeTopAddEquivH
            P.sheaf 0 isTerminalTop).symm x))) =
    P.presheaf.map (homOfLE le_top).op (eTop x)
  rw [← Submission.CohomologyRestriction.restrictionFromGlobalAddHom_eq]
  simp only [Submission.CohomologyRestriction.restrictionFromGlobalAddHom,
    Submission.CohomologyRestriction.topOverAddEquiv,
    AddMonoidHom.coe_comp, Function.comp_apply]
  change Sheaf.H.equiv₀ (P.sheaf.over U)
      (Over.mkIdTerminal (X := U))
        (Submission.CohomologyRestriction.restrictionAddHom
          (homOfLE (show U ≤ (⊤ : (scheme R N).Opens) from le_top))
          P.sheaf 0
          ((Submission.CohomologyRestriction.topOverAddEquiv
            P.sheaf 0) x)) =
    P.presheaf.map (homOfLE le_top).op (eTop x)
  rw [restrictionAddHom_zero_sections]
  congr 1
  exact topOverAddEquiv_zero_sections R N P.sheaf x

set_option maxHeartbeats 3000000 in
noncomputable def hPrimeZeroSectionsLinearEquivBase
    (P : (scheme R N).Modules)
    (V : (Spec (CommRingCat.of R)).Opens) :
    let U := toSpec R N ⁻¹ᵁ V
    letI := Submission.HigherDirectImage.cohomologyPresheafModule
      (toSpec R N) P 0 V
    P.sheaf.H' 0 U ≃ₗ[Γ(Spec (CommRingCat.of R), V)]
      Γ((Scheme.Modules.pushforward (toSpec R N)).obj P, V) := by
  let U := toSpec R N ⁻¹ᵁ V
  letI := Submission.HigherDirectImage.cohomologyPresheafModule
    (toSpec R N) P 0 V
  let eOver :=
    Submission.SheafCohomology.hPrimeAddEquivOver
      (Opens.grothendieckTopology (scheme R N)) P.sheaf 0 U
  let T := Over.mk (𝟙 U)
  let hT := Over.mkIdTerminal (X := U)
  let W := (P.sheaf.over U).obj.obj (.op T)
  letI : Module Γ(scheme R N, U) W :=
    (P.val.obj (.op U)).isModule
  letI : Module Γ(Spec (CommRingCat.of R), V) W :=
    Module.compHom W
      (Submission.HigherDirectImage.localSectionsRingHom (toSpec R N) V)
  let eZero := Sheaf.H.equiv₀ (P.sheaf.over U) hT
  let e := eOver.trans eZero
  exact e.toLinearEquiv fun s x => by
    change eZero (eOver (s • x)) =
      ((P.smul (Submission.HigherDirectImage.localSectionsRingHom
        (toSpec R N) V s)).asHom).hom (eZero (eOver x))
    rw [Submission.HigherDirectImage.hPrimeAddEquivOver_smul_eq_map]
    rw [← Sheaf.H.equiv₀_naturality]
    rfl

set_option maxHeartbeats 3000000 in
noncomputable def degreeZeroPresheafIso
    (P : (scheme R N).Modules) :
    Submission.HigherDirectImage.cohomologyPresheaf
        (toSpec R N) P 0 ≅
      (SheafOfModules.forget
        (Spec (CommRingCat.of R)).ringCatSheaf).obj
          ((Scheme.Modules.pushforward (toSpec R N)).obj P) :=
  PresheafOfModules.isoMk
    (fun V => (hPrimeZeroSectionsLinearEquivBase R N P V.unop).toModuleIso)
    (by
      intro V W k
      ext x
      let U := toSpec R N ⁻¹ᵁ V.unop
      let Z := toSpec R N ⁻¹ᵁ W.unop
      let j : Z ⟶ U := (Opens.map (toSpec R N).base).map k.unop
      let eU := hPrimeZeroSectionsLinearEquivBase R N P V.unop
      let eZ := hPrimeZeroSectionsLinearEquivBase R N P W.unop
      let cU := Submission.SheafCohomology.hPrimeAddEquivOver
        (Opens.grothendieckTopology (scheme R N)) P.sheaf 0 U
      let cZ := Submission.SheafCohomology.hPrimeAddEquivOver
        (Opens.grothendieckTopology (scheme R N)) P.sheaf 0 Z
      let zU := Sheaf.H.equiv₀ (P.sheaf.over U) (Over.mkIdTerminal (X := U))
      let zZ := Sheaf.H.equiv₀ (P.sheaf.over Z) (Over.mkIdTerminal (X := Z))
      change zZ (cZ ((P.sheaf.cohomologyPresheaf 0).map j.op x)) =
        P.presheaf.map j.op (zU (cU x))
      rw [Submission.CohomologyRestriction.hPrimeAddEquivOver_restrict]
      exact restrictionAddHom_zero_sections R N j P.sheaf
        (cU x))

set_option synthInstance.maxHeartbeats 500000 in
noncomputable def moduleSheafificationCounitIso
    (Q : (Spec (CommRingCat.of R)).Modules) :
    (PresheafOfModules.sheafification
      (𝟙 (Spec (CommRingCat.of R)).ringCatSheaf.obj)).obj
        ((SheafOfModules.forget
          (Spec (CommRingCat.of R)).ringCatSheaf).obj Q) ≅ Q := by
  let adj := PresheafOfModules.sheafificationAdjunction
    (𝟙 (Spec (CommRingCat.of R)).ringCatSheaf.obj)
  letI : IsIso adj.counit := inferInstance
  let c := adj.counit.app Q
  let h : IsIso c := NatIso.isIso_app_of_isIso adj.counit Q
  exact @asIso _ _ _ _ c h

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 500000 in
noncomputable def degreeZeroPushforwardIso
    (P : (scheme R N).Modules) :
    Submission.HigherDirectImage.obj (toSpec R N) P 0 ≅
      (Scheme.Modules.pushforward (toSpec R N)).obj P :=
  (PresheafOfModules.sheafification
      (𝟙 (Spec (CommRingCat.of R)).ringCatSheaf.obj)).mapIso
        (degreeZeroPresheafIso R N P) ≪≫
    moduleSheafificationCounitIso R
      ((Scheme.Modules.pushforward (toSpec R N)).obj P)

set_option maxHeartbeats 2000000 in
theorem pushforward_isFinitePresentation [IsNoetherianRing R]
    (P : (scheme R N).Modules) [P.IsFinitePresentation] :
    ((Scheme.Modules.pushforward (toSpec R N)).obj P).IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation
    (Spec (CommRingCat.of R)).ringCatSheaf).prop_of_iso
      (degreeZeroPushforwardIso R N P)
      (Submission.HigherDirectImage.projectiveSpace_isFinitePresentation
        R N P 0)

end

end Submission.ProjectiveSpace
