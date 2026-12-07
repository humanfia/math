import Submission.AffineGenerators
import Submission.TwistMapDescent

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CategoryTheory.Limits

namespace Submission.ProjectiveSpace

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (N : ℕ)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
private noncomputable instance isFinitePresentation_restrictFunctor
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules) [M.IsFinitePresentation] :
    ((Scheme.Modules.restrictFunctor f).obj M).IsFinitePresentation := by
  obtain ⟨q, hq⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData M
  letI : q.IsFinitePresentation := hq
  let α : X.presheaf ⟶ f.opensFunctor.op ⋙ Y.presheaf :=
    { app U := (f.appIso U.unop).inv }
  have hα : IsIso α := NatIso.isIso_of_isIso_app _
  let φ : X.ringCatSheaf ⟶
      (f.opensFunctor.sheafPushforwardContinuous _ _ _).obj Y.ringCatSheaf :=
    ⟨Functor.whiskerRight α (forget₂ CommRingCat RingCat)⟩
  haveI : IsIso φ := by
    rw [← isIso_iff_of_reflects_iso _ (ObjectProperty.ι _)]
    dsimp [φ]
    infer_instance
  let q' := q.pushforward f.opensFunctor φ
    (Scheme.Modules.restrictUnitIso f) (by
      intro X' Y' g
      let G' := Over.post (X := X') f.opensFunctor ⋙ Over.map g
      haveI : G'.IsContinuous
          ((Opens.grothendieckTopology X).over X')
          ((Opens.grothendieckTopology Y).over Y') :=
        Functor.isContinuous_comp _ _ _ ((Opens.grothendieckTopology Y).over _) _
      haveI : G'.IsCocontinuous
          ((Opens.grothendieckTopology X).over X')
          ((Opens.grothendieckTopology Y).over Y') :=
        isCocontinuous_comp _ _ _ ((Opens.grothendieckTopology Y).over _)
      let a : X.ringCatSheaf.over X' ⟶
          (G'.sheafPushforwardContinuous RingCat.{0}
            ((Opens.grothendieckTopology X).over X')
            ((Opens.grothendieckTopology Y).over Y')).obj
              (Y.ringCatSheaf.over Y') :=
        ((Over.forget X').sheafPushforwardContinuous RingCat.{0}
          ((Opens.grothendieckTopology X).over X')
          (Opens.grothendieckTopology X)).map φ
      haveI : (SheafOfModules.pushforward.{0} a).IsLeftAdjoint :=
        SheafOfModules.isLeftAdjoint_pushforward_of_isIso a
      infer_instance)
  refine ⟨q', ?_⟩
  constructor
  intro i
  dsimp [q', SheafOfModules.QuasicoherentData.pushforward]
  refine
    { isFiniteType_generators := by
        constructor
        change Finite (q.presentation i.snd.fst).generators.I
        infer_instance
      isFiniteType_relations := by
        constructor
        change Finite (q.presentation i.snd.fst).relations.I
        infer_instance }

set_option maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def standardChartRestrictIso
    (M : (scheme R N).Modules) (j : Fin (N + 1)) :
    ((Scheme.Modules.restrictFunctor (standardOpenIsoSpec R N j).hom).obj
      (M.restrict (standardChartMap R N j))) ≅
      M.restrict (standardOpen R N j).ι :=
  (Scheme.Modules.restrictFunctorComp
      (standardOpenIsoSpec R N j).hom (standardChartMap R N j)).symm.app M ≪≫
    (Scheme.Modules.restrictFunctorCongr (by
      dsimp [standardOpenIsoSpec, standardChartMap, Proj.awayι]
      simp)).app M

noncomputable def standardChartOverIso
    (M : (scheme R N).Modules) (j : Fin (N + 1)) :
    (Scheme.Modules.overEquiv (standardOpen R N j)).inverse.obj
      (M.restrict (standardOpen R N j).ι) ≅
      M.over (standardOpen R N j) :=
  let U := standardOpen R N j
  let E := Scheme.Modules.overEquiv U
  E.inverse.mapIso ((Scheme.Modules.overFunctorEquiv U).app M).symm ≪≫
    (E.unitIso.app (M.over U)).symm

set_option maxHeartbeats 2000000 in
noncomputable def standardChartGeneratingSections
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (j : Fin (N + 1)) : (M.over (standardOpen R N j)).GeneratingSections := by
  let M' := M.restrict (standardChartMap R N j)
  let hG := Submission.exists_finiteGeneratingSections_of_isFiniteType
    (.of (standardChartRing R N j)) M'
  let G := hG.choose
  letI : G.IsFiniteType := hG.choose_spec
  let F := Scheme.Modules.restrictFunctor (standardOpenIsoSpec R N j).hom
  let hF : PreservesColimitsOfSize.{0, 0} F := inferInstance
  let η := (Scheme.Modules.restrictUnitIso (standardOpenIsoSpec R N j).hom).symm
  let G' := @SheafOfModules.GeneratingSections.map
    (C := (Spec (.of (standardChartRing R N j))).Opens)
    (J := Opens.grothendieckTopology (Spec (.of (standardChartRing R N j))))
    (R := (Spec (.of (standardChartRing R N j))).ringCatSheaf)
    (C' := (standardOpen R N j).toScheme.Opens)
    (J' := Opens.grothendieckTopology (standardOpen R N j).toScheme)
    (S := (standardOpen R N j).toScheme.ringCatSheaf) (M := _)
    _ _ _ _ _ _ G F hF η
  let G'' := G'.equivOfIso (standardChartRestrictIso R N M j)
  let U := standardOpen R N j
  let E := Scheme.Modules.overEquiv U
  letI : PreservesColimitsOfSize.{0, 0} E.inverse := inferInstance
  let G''' := G''.map E.inverse
    (U.sheafOfModulesEquivOverInverseUnit (scheme R N).ringCatSheaf).symm
  exact G'''.equivOfIso (standardChartOverIso R N M j)

set_option maxHeartbeats 2000000 in
noncomputable instance standardChartGeneratingSections_isFiniteType
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (j : Fin (N + 1)) :
    (standardChartGeneratingSections R N M j).IsFiniteType := by
  constructor
  let M' := M.restrict (standardChartMap R N j)
  let hG := Submission.exists_finiteGeneratingSections_of_isFiniteType
    (.of (standardChartRing R N j)) M'
  let G := hG.choose
  letI : G.IsFiniteType := hG.choose_spec
  change Finite G.I
  infer_instance

noncomputable abbrev standardChartGeneratorIndex
    (M : (scheme R N).Modules) [M.IsFinitePresentation] :=
  Σ i : Fin (N + 1), (standardChartGeneratingSections R N M i).I

noncomputable instance standardChartGeneratorIndex_fintype
    (M : (scheme R N).Modules) [M.IsFinitePresentation] :
    Fintype (standardChartGeneratorIndex R N M) :=
  Fintype.ofFinite _

noncomputable def standardChartGeneratorExtension
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (a : standardChartGeneratorIndex R N M) :
    StandardTwistExtension R N M a.1
      (sectionFromOver R N M
        ((standardChartGeneratingSections R N M a.1).s a.2)) :=
  Classical.choice (exists_standardTwistExtension R N M a.1
    (sectionFromOver R N M
      ((standardChartGeneratingSections R N M a.1).s a.2)))

noncomputable def standardChartGeneratorDegree
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (a : standardChartGeneratorIndex R N M) : ℤ :=
  -((standardChartGeneratorExtension R N M a).degree : ℤ)

noncomputable def standardChartGeneratorTwistMap
    (M : (scheme R N).Modules) [M.IsFinitePresentation] :
    twistSum R N (standardChartGeneratorDegree R N M) ⟶ M :=
  Limits.Sigma.desc (fun a : standardChartGeneratorIndex R N M =>
    (standardChartGeneratorExtension R N M a).toTwistMap)

noncomputable def standardChartGeneratorLocalLift
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (i : Fin (N + 1)) :
    SheafOfModules.free (standardChartGeneratingSections R N M i).I ⟶
      (twistSum R N (standardChartGeneratorDegree R N M)).over
        (standardOpen R N i) :=
  let P := standardChartGeneratorIndex R N M
  let d := standardChartGeneratorDegree R N M
  let S := (twistSum R N d).over (standardOpen R N i)
  S.freeHomEquiv.symm (fun a =>
    let b : P := ⟨i, a⟩
    let E := standardChartGeneratorExtension R N M b
    S.unitHomEquiv
      (SheafOfModules.ιFree PUnit.unit ≫
        (twistLocalFreeIso R N (-(E.degree : ℤ)) i).hom ≫
        (SheafOfModules.overFunctor (scheme R N).ringCatSheaf
          (standardOpen R N i)).map
            (Limits.Sigma.ι (fun c : P => twist R N (d c)) b)))

set_option maxHeartbeats 2000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem standardChartGeneratorLocalLift_comp
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (i : Fin (N + 1)) :
    standardChartGeneratorLocalLift R N M i ≫
        (SheafOfModules.overFunctor (scheme R N).ringCatSheaf
          (standardOpen R N i)).map (standardChartGeneratorTwistMap R N M) =
      (standardChartGeneratingSections R N M i).π := by
  let G := standardChartGeneratingSections R N M i
  apply (M.over (standardOpen R N i)).freeHomEquiv.injective
  funext a
  rw [SheafOfModules.freeHomEquiv_comp_apply]
  dsimp [standardChartGeneratorLocalLift]
  rw [Equiv.apply_symm_apply]
  rw [← SheafOfModules.unitHomEquiv_comp_apply]
  let b : standardChartGeneratorIndex R N M := ⟨i, a⟩
  let E := standardChartGeneratorExtension R N M b
  rw [show (M.over (standardOpen R N i)).freeHomEquiv G.π a = G.s a by
    dsimp [G, SheafOfModules.GeneratingSections.π]
    rw [Equiv.apply_symm_apply]]
  have hι : Limits.Sigma.ι
        (fun c : standardChartGeneratorIndex R N M =>
          twist R N (standardChartGeneratorDegree R N M c)) b ≫
        standardChartGeneratorTwistMap R N M = E.toTwistMap := by
    dsimp [standardChartGeneratorTwistMap]
    rw [Limits.Sigma.ι_comp_desc]
  simp only [Category.assoc]
  rw [← Functor.map_comp]
  dsimp [b, E] at hι
  rw [hι]
  change (M.over (standardOpen R N i)).freeHomEquiv
      ((twistLocalFreeIso R N (-(E.degree : ℤ)) i).hom ≫
        (SheafOfModules.overFunctor (scheme R N).ringCatSheaf
          (standardOpen R N i)).map E.toTwistMap) PUnit.unit = G.s a
  rw [E.toTwistMap_generator, sectionOver_sectionFromOver]

theorem standardChartGeneratorTwistMap_over_epi
    (M : (scheme R N).Modules) [M.IsFinitePresentation]
    (i : Fin (N + 1)) :
    Epi ((SheafOfModules.overFunctor (scheme R N).ringCatSheaf
      (standardOpen R N i)).map (standardChartGeneratorTwistMap R N M)) := by
  let q := standardChartGeneratorLocalLift R N M i
  let p := (SheafOfModules.overFunctor (scheme R N).ringCatSheaf
    (standardOpen R N i)).map (standardChartGeneratorTwistMap R N M)
  have hqp : q ≫ p = (standardChartGeneratingSections R N M i).π :=
    standardChartGeneratorLocalLift_comp R N M i
  haveI : Epi (q ≫ p) := by
    rw [hqp]
    infer_instance
  exact epi_of_epi q p

theorem standardChartGeneratorTwistMap_epi
    (M : (scheme R N).Modules) [M.IsFinitePresentation] :
    Epi (standardChartGeneratorTwistMap R N M) := by
  apply Submission.SheafHomDescent.epi_of_over_epi
    (standardOpen R N) (iSup_standardOpen R N)
  intro i
  exact standardChartGeneratorTwistMap_over_epi R N M i

set_option maxHeartbeats 2000000 in
theorem exists_epi_sum_twists [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsFinitePresentation] :
    ∃ (k : ℕ) (d : Fin k → ℤ)
      (f : twistSum R N d ⟶ M), Epi f := by
  let P := standardChartGeneratorIndex R N M
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let dP : P → ℤ := standardChartGeneratorDegree R N M
  let d : Fin (Fintype.card P) → ℤ := fun a => dP (e.symm a)
  let r : twistSum R N d ⟶ twistSum R N dP :=
    (Limits.Sigma.reindex e.symm (fun a : P => twist R N (dP a))).hom
  let f : twistSum R N d ⟶ M := r ≫ standardChartGeneratorTwistMap R N M
  haveI : Epi (standardChartGeneratorTwistMap R N M) :=
    standardChartGeneratorTwistMap_epi R N M
  haveI : Epi r := by dsimp [r]; infer_instance
  refine ⟨Fintype.card P, d, f, ?_⟩
  dsimp [f]
  infer_instance

end

end Submission.ProjectiveSpace
