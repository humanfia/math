import Submission.ChowEnvelopeCohomology
import Submission.GlobalSupport
import Submission.ProjectiveSerreLocal
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits

namespace Submission.ProperDevissage

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable {X : Scheme.{0}}

private noncomputable def moduleStalkIso
    {Y : Scheme.{0}} {M N : Y.Modules} (e : M ≅ N) (x : Y) :
    M.presheaf.stalk x ≅ N.presheaf.stalk x :=
  (Scheme.Modules.toPresheaf Y ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat x).mapIso e

private theorem nontrivial_iff_of_iso
    {A B : AddCommGrpCat} (e : A ≅ B) :
    Nontrivial A ↔ Nontrivial B := by
  constructor
  · intro h
    letI := h
    exact e.addCommGroupIsoToAddEquiv.injective.nontrivial
  · intro h
    letI := h
    exact e.symm.addCommGroupIsoToAddEquiv.injective.nontrivial

/-- The reduced closed subscheme carried by an irreducible closed subset is
integral. -/
theorem vanishingIdeal_subscheme_isIntegral
    (Z : Closeds X) (hZ : IsIrreducible (Z : Set X)) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal (X := X) Z).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := X) Z
  haveI hred : IsReduced I.subscheme := by
    letI (U : X.affineOpens) :
        IsReduced (I.subschemeCover.openCover.X U) := by
      let J := Scheme.IdealSheafData.vanishingIdeal (X := X) Z
      have hrad : (J.ideal U).IsRadical :=
        PrimeSpectrum.isRadical_vanishingIdeal _
      haveI : _root_.IsReduced (Γ(X, U) ⧸ J.ideal U) :=
        (Ideal.isRadical_iff_quotient_reduced (J.ideal U)).mp hrad
      change IsReduced (Spec (CommRingCat.of (Γ(X, U) ⧸ J.ideal U)))
      infer_instance
    exact IsReduced.of_openCover (X := I.subscheme)
      I.subschemeCover.openCover
  haveI hirr : IrreducibleSpace I.subscheme := by
    let e : I.subscheme ≃ₜ I.support :=
      I.subschemeIso.hom.homeomorph.trans I.gluedHomeo
    exact e.irreducibleSpace_iff.mpr (Subtype.irreducibleSpace hZ)
  exact isIntegral_of_irreducibleSpace_of_isReduced I.subscheme

set_option maxHeartbeats 8000000 in
/-- The nonzero-stalk locus of a coherent module sheaf is closed. -/
theorem isClosed_stalkSupport
    (M : X.Modules) [M.IsFinitePresentation] :
    IsClosed (Submission.ProperSupport.stalkSupport M) := by
  let cover : X.affineOpens → X.Opens := fun U => U.1
  have hcover : IsOpenCover cover := by
    rw [IsOpenCover]
    exact iSup_affineOpens_eq_top X
  rw [hcover.isClosed_iff_coe_preimage]
  intro (U : X.affineOpens)
  let MU := (Scheme.Modules.restrictFunctor U.1.ι).obj M
  let e := U.2.isoSpec
  let N := (Scheme.Modules.restrictFunctor e.inv).obj MU
  let A : ModuleCat Γ(X, U.1) :=
    (moduleSpecΓFunctor (R := Γ(X, U.1))).obj N
  haveI : MU.IsFinitePresentation :=
    Submission.ProjectiveMorphisms.restrict_isFinitePresentation U.1.ι M
  haveI : N.IsFinitePresentation :=
    Submission.ProjectiveMorphisms.restrict_isFinitePresentation e.inv MU
  haveI : N.IsQuasicoherent := inferInstance
  obtain ⟨G, hG⟩ :=
    Submission.exists_finiteGeneratingSections_of_isFiniteType
      Γ(X, U.1) N
  letI : G.IsFiniteType := hG
  haveI : Module.Finite Γ(X, U.1) A :=
    Submission.Coherence.finiteModuleOfFiniteGeneratingSections N G
  have hsupp : IsClosed (Module.support Γ(X, U.1) A) := by
    rw [Module.support_eq_zeroLocus]
    exact PrimeSpectrum.isClosed_zeroLocus
      (↑(Module.annihilator Γ(X, U.1) A) : Set Γ(X, U.1))
  have heq :
      ((fun x : (U.1 : Scheme) => U.1.ι x) ⁻¹'
        Submission.ProperSupport.stalkSupport M :
        Set (U.1 : Scheme)) =
        e.hom ⁻¹' Module.support Γ(X, U.1) A := by
    ext x
    let p : Spec Γ(X, U.1) := e.hom x
    have heinvp : e.inv p = x := by
      apply e.hom.injective
      simp [p]
    let eΓ : (tilde A).presheaf.stalk p ≅ N.presheaf.stalk p :=
      moduleStalkIso (asIso N.fromTildeΓ) p
    let ep : N.presheaf.stalk p ≅ MU.presheaf.stalk x :=
      (Scheme.Modules.restrictStalkNatIso e.inv p).app MU ≪≫
        MU.presheaf.stalkCongr (Inseparable.of_eq heinvp)
    let ex : MU.presheaf.stalk x ≅ M.presheaf.stalk (U.1.ι x) :=
      (Scheme.Modules.restrictStalkNatIso U.1.ι x).app M
    change Nontrivial (M.presheaf.stalk (U.1.ι x)) ↔
      p ∈ Module.support Γ(X, U.1) A
    exact
      (nontrivial_iff_of_iso (eΓ ≪≫ ep ≪≫ ex)).symm.trans
        (Submission.ProperSupport.mem_support_iff_tilde_stalk_nontrivial
          A p).symm
  change IsClosed
    ((fun x : (U.1 : Scheme) => U.1.ι x) ⁻¹'
      Submission.ProperSupport.stalkSupport M)
  rw [heq]
  exact hsupp.preimage e.hom.continuous

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 500000 in
/-- Direct image along a morphism between affine schemes preserves
quasicoherence. -/
theorem affine_pushforward_isQuasicoherent
    {S T : Scheme.{0}} [IsAffine S] [IsAffine T]
    (f : S ⟶ T) (M : S.Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward f).obj M).IsQuasicoherent := by
  let A : CommRingCat.{0} := Γ(T, ⊤)
  let B : CommRingCat.{0} := Γ(S, ⊤)
  let eS : S ≅ Spec B := S.isoSpec
  let eT : T ≅ Spec A := T.isoSpec
  let M' := (Scheme.Modules.restrictFunctor eS.inv).obj M
  let g : Spec B ⟶ Spec A := eS.inv ≫ f ≫ eT.hom
  let φ : A ⟶ B := Spec.preimage g
  have hg : Spec.map φ = g := Spec.map_preimage g
  let P := (Scheme.Modules.pushforward (Spec.map φ)).obj M'
  let N := (Scheme.Modules.pushforward f).obj M
  let N' := (Scheme.Modules.restrictFunctor eT.inv).obj N
  let e : P ≅ N' :=
    (Scheme.Modules.pushforwardCongr hg).app M' ≪≫
      Submission.ProjectiveMorphisms.affinePushforwardComparison
        f eS eT M
  haveI : M'.IsQuasicoherent := inferInstance
  haveI : IsIso M'.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M'
  haveI : IsIso P.fromTildeΓ :=
    isIso_fromTildeΓ_pushforward (φ := φ) M'
  haveI : P.IsQuasicoherent :=
    (isQuasicoherent_iff_isIso_fromTildeΓ P).2
      inferInstance
  haveI : N'.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf).prop_of_iso
      e inferInstance
  let Nback := (Scheme.Modules.restrictFunctor eT.hom).obj N'
  haveI : Nback.IsQuasicoherent := inferInstance
  let eBack : Nback ≅ N :=
    (Scheme.Modules.restrictFunctorComp eT.hom eT.inv).symm.app N ≪≫
      (Scheme.Modules.restrictFunctorCongr eT.hom_inv_id).app N ≪≫
      (Scheme.Modules.restrictFunctorId.app N)
  exact
    (SheafOfModules.isQuasicoherent T.ringCatSheaf).prop_of_iso
      eBack inferInstance

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 500000 in
private noncomputable def presentationOnAffine
    {Y : Scheme.{0}} [IsAffine Y]
    (M : Y.Modules) [M.IsQuasicoherent] :
    M.Presentation := by
  let A : CommRingCat.{0} := Γ(Y, ⊤)
  let e : Y ≅ Spec A := Y.isoSpec
  let M' := (Scheme.Modules.restrictFunctor e.inv).obj M
  let Q : ModuleCat A := (moduleSpecΓFunctor (R := A)).obj M'
  haveI : M'.IsQuasicoherent := inferInstance
  haveI : IsIso M'.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M'
  let s : Set Q := Set.univ
  let t : Submodule A (s →₀ A) :=
    LinearMap.ker (Finsupp.linearCombination A ((↑) : s → Q))
  let P₀ := presentationTilde Q s (by simp [s])
    (t : Set (s →₀ A)) (Submodule.span_eq t)
  let P₁ := P₀.ofIsIso (asIso M'.fromTildeΓ).hom
  let F := Scheme.Modules.restrictFunctor e.hom
  let hF : PreservesColimitsOfSize.{0, 0} F := inferInstance
  let P₂ := @SheafOfModules.Presentation.map
    (C := (Spec A).Opens)
    (J := Opens.grothendieckTopology (Spec A))
    (R := (Spec A).ringCatSheaf)
    (C' := Y.Opens)
    (J' := Opens.grothendieckTopology Y)
    (S := Y.ringCatSheaf) (M := _)
    _ _ _ _ _ _ P₁ F hF (Scheme.Modules.restrictUnitIso e.hom).symm
  let eBack : F.obj M' ≅ M :=
    (Scheme.Modules.restrictFunctorComp e.hom e.inv).symm.app M ≪≫
      (Scheme.Modules.restrictFunctorCongr e.hom_inv_id).app M ≪≫
      (Scheme.Modules.restrictFunctorId.app M)
  exact P₂.ofIsIso eBack.hom

private noncomputable def presentationOverOfRestrict
    {Y : Scheme.{0}} (M : Y.Modules) (U : Y.affineOpens)
    [((Scheme.Modules.restrictFunctor U.1.ι).obj M).IsQuasicoherent] :
    (M.over U.1).Presentation := by
  let MU := (Scheme.Modules.restrictFunctor U.1.ι).obj M
  letI : IsAffine (U.1 : Scheme) := U.2
  let P₀ := presentationOnAffine MU
  let E := Scheme.Modules.overEquiv U.1
  let eMU : E.functor.obj (M.over U.1) ≅ MU :=
    (Scheme.Modules.overFunctorEquiv U.1).app M
  let P₁ := P₀.ofIsIso eMU.inv
  let P₂ := P₁.map E.inverse
    (U.1.sheafOfModulesEquivOverInverseUnit Y.ringCatSheaf).symm
  exact P₂.ofIsIso (E.unitIso.app (M.over U.1)).inv

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 500000 in
private noncomputable def presentationCoprod
    {C : Type} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{0}}
    [HasSheafify J AddCommGrpCat.{0}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
    {M N : SheafOfModules R}
    (P : M.Presentation) (Q : N.Presentation) :
    (M ⨿ N).Presentation := by
  let fP :=
    (SheafOfModules.freeHomEquiv _).symm P.relations.s ≫
      kernel.ι P.generators.π
  let fQ :=
    (SheafOfModules.freeHomEquiv _).symm Q.relations.s ≫
      kernel.ι Q.generators.π
  let gP := P.generators.π
  let gQ := Q.generators.π
  let f₀ := coprod.map fP fQ
  let g₀ := coprod.map gP gQ
  have hfP : fP ≫ gP = 0 := by
    simp [fP, gP]
  have hfQ : fQ ≫ gQ = 0 := by
    simp [fQ, gQ]
  have hfg₀ : f₀ ≫ g₀ = 0 := by
    apply coprod.hom_ext
    · simp [f₀, g₀, hfP]
    · simp [f₀, g₀, hfQ]
  let c₀ := CokernelCofork.ofπ g₀ hfg₀
  haveI : Epi g₀ := by
    dsimp [g₀, gP, gQ]
    infer_instance
  let h₀ : IsColimit c₀ := CokernelCofork.IsColimit.ofπ' g₀ hfg₀
    (fun {Z} k hk => by
      let kP := coprod.inl ≫ k
      let kQ := coprod.inr ≫ k
      have hkP : fP ≫ kP = 0 := by
        calc
          fP ≫ kP = coprod.inl ≫ f₀ ≫ k := by
            simp [kP, f₀]
          _ = 0 := by rw [hk, comp_zero]
      have hkQ : fQ ≫ kQ = 0 := by
        calc
          fQ ≫ kQ = coprod.inr ≫ f₀ ≫ k := by
            simp [kQ, f₀]
          _ = 0 := by rw [hk, comp_zero]
      let dP := CokernelCofork.IsColimit.desc' P.isColimit kP hkP
      let dQ := CokernelCofork.IsColimit.desc' Q.isColimit kQ hkQ
      refine ⟨coprod.desc dP.1 dQ.1, ?_⟩
      apply coprod.hom_ext
      · calc
          coprod.inl ≫ g₀ ≫ coprod.desc dP.1 dQ.1 =
              gP ≫ dP.1 := by
                change (coprod.inl ≫ coprod.map gP gQ) ≫
                  coprod.desc dP.1 dQ.1 = gP ≫ dP.1
                have h := congrArg
                  (fun z => z ≫ coprod.desc dP.1 dQ.1)
                  (coprod.inl_map gP gQ)
                calc
                  _ = (gP ≫ coprod.inl) ≫
                      coprod.desc dP.1 dQ.1 := h
                  _ = gP ≫ (coprod.inl ≫
                      coprod.desc dP.1 dQ.1) := Category.assoc _ _ _
                  _ = _ := by rw [coprod.inl_desc]
          _ = kP := dP.2
          _ = coprod.inl ≫ k := rfl
      · calc
          coprod.inr ≫ g₀ ≫ coprod.desc dP.1 dQ.1 =
              gQ ≫ dQ.1 := by
                change (coprod.inr ≫ coprod.map gP gQ) ≫
                  coprod.desc dP.1 dQ.1 = gQ ≫ dQ.1
                have h := congrArg
                  (fun z => z ≫ coprod.desc dP.1 dQ.1)
                  (coprod.inr_map gP gQ)
                calc
                  _ = (gQ ≫ coprod.inr) ≫
                      coprod.desc dP.1 dQ.1 := h
                  _ = gQ ≫ (coprod.inr ≫
                      coprod.desc dP.1 dQ.1) := Category.assoc _ _ _
                  _ = _ := by rw [coprod.inr_desc]
          _ = kQ := dQ.2
          _ = coprod.inr ≫ k := rfl)
  let eR := SheafOfModules.freeSumIso (R := R)
    P.relations.I Q.relations.I
  let eG := SheafOfModules.freeSumIso (R := R)
    P.generators.I Q.generators.I
  let f := eR.inv ≫ f₀ ≫ eG.hom
  let g := eG.inv ≫ g₀
  have hfg : f ≫ g = 0 := by
    simp [f, g, hfg₀]
  let c := CokernelCofork.ofπ g hfg
  have hc : IsColimit c := IsCokernel.ofIso f₀ h₀ c eR eG
    (Iso.refl _) (by simp [f])
    (by
      dsimp only [c, c₀, g]
      calc
        eG.hom ≫ eG.inv ≫ g₀ = g₀ := eG.hom_inv_id_assoc g₀
        _ = g₀ ≫ (Iso.refl _).hom := (Category.comp_id g₀).symm)
  exact SheafOfModules.presentationOfIsCokernelFree f g hfg hc

private instance presentationCoprod_isFinite
    {C : Type} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{0}}
    [HasSheafify J AddCommGrpCat.{0}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
    {M N : SheafOfModules R}
    (P : M.Presentation) (Q : N.Presentation)
    [P.IsFinite] [Q.IsFinite] :
    (presentationCoprod P Q).IsFinite := by
  constructor <;> constructor
  · dsimp only [presentationCoprod,
      SheafOfModules.presentationOfIsCokernelFree,
      SheafOfModules.generatorsOfIsCokernelFree]
    change Finite (P.generators.I ⊕ Q.generators.I)
    infer_instance
  · dsimp only [presentationCoprod,
      SheafOfModules.presentationOfIsCokernelFree,
      SheafOfModules.relationsOfIsCokernelFree]
    change Finite (P.relations.I ⊕ Q.relations.I)
    infer_instance

private noncomputable def presentationRestrict
    {Y : Scheme.{0}} {M : Y.Modules} {U V : Y.Opens}
    (P : (M.over U).Presentation) (hVU : V ≤ U) :
    (M.over V).Presentation := by
  let f : V ⟶ U := homOfLE hVU
  let F := SheafOfModules.overMap Y.ringCatSheaf f
  let hF : PreservesColimitsOfSize.{0, 0} F := inferInstance
  let P' := @SheafOfModules.Presentation.map
    (C := Over U)
    (J := Opens.grothendieckTopology Y |>.over U)
    (R := Y.ringCatSheaf.over U)
    (C' := Over V)
    (J' := Opens.grothendieckTopology Y |>.over V)
    (S := Y.ringCatSheaf.over V) (M := M.over U)
    _ _ _ _ _ _ P F hF
    (SheafOfModules.overMapUnitIso (R := Y.ringCatSheaf) f).symm
  exact P'.ofIsIso
    ((SheafOfModules.overFunctorMap Y.ringCatSheaf f).app M).hom

private instance presentationRestrict_isFinite
    {Y : Scheme.{0}} {M : Y.Modules} {U V : Y.Opens}
    (P : (M.over U).Presentation) (hVU : V ≤ U) [P.IsFinite] :
    (presentationRestrict P hVU).IsFinite := by
  constructor <;> constructor
  · change Finite P.generators.I
    infer_instance
  · change Finite P.relations.I
    infer_instance

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 750000 in
/-- Binary coproducts of finitely presented module sheaves are finitely
presented. -/
theorem isFinitePresentation_coprod
    (M N : X.Modules) [M.IsFinitePresentation] [N.IsFinitePresentation] :
    (M ⨿ N).IsFinitePresentation := by
  obtain ⟨p, hp⟩ :=
    SheafOfModules.IsFinitePresentation.exists_quasicoherentData M
  obtain ⟨q, hq⟩ :=
    SheafOfModules.IsFinitePresentation.exists_quasicoherentData N
  letI : p.IsFinitePresentation := hp
  letI : q.IsFinitePresentation := hq
  let I := p.I × q.I
  let W : I → X.Opens := fun ij => p.X ij.1 ⊓ q.X ij.2
  have hW : IsOpenCover W := by
    have hp' : IsOpenCover p.X := by
      rw [← Opens.coversTop_iff]
      exact p.coversTop
    have hq' : IsOpenCover q.X := by
      rw [← Opens.coversTop_iff]
      exact q.coversTop
    rw [IsOpenCover] at hp' hq' ⊢
    dsimp only [W, I]
    rw [iSup_prod]
    simp_rw [← inf_iSup_eq]
    simp [hq', hp']
  let D (ij : I) :
      { P : ((M ⨿ N).over (W ij)).Presentation // P.IsFinite } := by
    let PM := presentationRestrict (V := W ij) (p.presentation ij.1)
      (by
        dsimp only [W]
        exact inf_le_left)
    let PN := presentationRestrict (V := W ij) (q.presentation ij.2)
      (by
        dsimp only [W]
        exact inf_le_right)
    letI : PM.IsFinite := inferInstance
    letI : PN.IsFinite := inferInstance
    let Psum : (M.over (W ij) ⨿ N.over (W ij)).Presentation :=
      presentationCoprod (R := X.ringCatSheaf.over (W ij)) PM PN
    letI : Psum.IsFinite := inferInstance
    let F := SheafOfModules.overFunctor X.ringCatSheaf (W ij)
    let adj := SheafOfModules.overPushforwardOverAdj
      (R := X.ringCatSheaf) (W ij)
    letI : PreservesColimitsOfSize.{0, 0} F :=
      adj.leftAdjoint_preservesColimits
    let e : F.obj M ⨿ F.obj N ≅ F.obj (M ⨿ N) :=
      asIso (coprodComparison F M N)
    letI : IsIso e.hom := inferInstance
    exact ⟨Psum.ofIsIso e.hom, inferInstance⟩
  let r : (M ⨿ N).QuasicoherentData :=
    { I := I
      X := W
      coversTop := by
        rw [Opens.coversTop_iff]
        exact hW
      presentation := fun ij => (D ij).1 }
  refine ⟨r, ?_⟩
  exact { isFinite_presentation := fun ij => (D ij).2 }

/-- Binary biproducts of finitely presented module sheaves are finitely
presented. -/
theorem isFinitePresentation_biprod
    (M N : X.Modules) [M.IsFinitePresentation] [N.IsFinitePresentation] :
    (M ⊞ N).IsFinitePresentation := by
  letI : (M ⨿ N).IsFinitePresentation :=
    isFinitePresentation_coprod M N
  exact
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
      (biprod.isoCoprod M N).symm inferInstance

section Graph

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable [HasKernels C] [HasBinaryBiproducts C]

private noncomputable def graphMap {A B : C} (f : A ⟶ B) :
    A ⊞ B ⟶ B :=
  biprod.desc f (-𝟙 B)

private noncomputable def graphFst {A B : C} (f : A ⟶ B) :
    kernel (graphMap f) ⟶ A :=
  kernel.ι (graphMap f) ≫ biprod.fst

set_option maxHeartbeats 1000000 in
private theorem graphFst_isIso {A B : C} (f : A ⟶ B) :
    IsIso (graphFst f) := by
  let s : A ⟶ A ⊞ B := biprod.lift (𝟙 A) f
  have hs : s ≫ graphMap f = 0 := by
    simp [s, graphMap, biprod.lift_desc]
  let t : A ⟶ kernel (graphMap f) :=
    kernel.lift (graphMap f) s hs
  refine ⟨⟨t, ?_, ?_⟩⟩
  · apply (cancel_mono (kernel.ι (graphMap f))).1
    rw [Category.assoc, kernel.lift_ι, Category.id_comp]
    apply biprod.hom_ext
    · simp [graphFst, s]
    · have hc := kernel.condition (graphMap f)
      simp only [graphMap, biprod.desc_eq, Preadditive.comp_add,
        Preadditive.comp_neg, Category.comp_id] at hc
      have heq := add_eq_zero_iff_eq_neg.mp hc
      simpa [graphMap, graphFst, s] using heq
  · simp [t, graphFst, s]

private noncomputable def graphMapWithIso {A B D : C}
    (f : A ⟶ D) (g : B ⟶ D) :
    A ⊞ B ⟶ D :=
  biprod.desc f (-g)

private noncomputable def graphFstWithIso {A B D : C}
    (f : A ⟶ D) (g : B ⟶ D) :
    kernel (graphMapWithIso f g) ⟶ A :=
  kernel.ι (graphMapWithIso f g) ≫ biprod.fst

private noncomputable def graphSndWithIso {A B D : C}
    (f : A ⟶ D) (g : B ⟶ D) :
    kernel (graphMapWithIso f g) ⟶ B :=
  kernel.ι (graphMapWithIso f g) ≫ biprod.snd

set_option maxHeartbeats 1000000 in
private theorem graphFstWithIso_isIso {A B D : C}
    (f : A ⟶ D) (g : B ⟶ D) [IsIso g] :
    IsIso (graphFstWithIso f g) := by
  let f' := f ≫ inv g
  have hcomp : graphMap f' ≫ g = graphMapWithIso f g := by
    apply biprod.hom_ext'
    · simp [graphMap, graphMapWithIso, f']
    · simp [graphMap, graphMapWithIso]
  let e : kernel (graphMapWithIso f g) ≅ kernel (graphMap f') :=
    (kernelIsoOfEq hcomp).symm ≪≫ kernelCompMono (graphMap f') g
  have he :
      graphFstWithIso f g = e.hom ≫ graphFst f' := by
    apply (cancel_mono (biprod.inl : A ⟶ A ⊞ B)).1
    simp [graphFstWithIso, graphFst, e]
  letI : IsIso (graphFst f') := graphFst_isIso f'
  rw [he]
  infer_instance

private theorem graphSndWithIso_isIso {A B D : C}
    (f : A ⟶ D) (g : B ⟶ D) [IsIso f] [IsIso g] :
    IsIso (graphSndWithIso f g) := by
  let p := graphFstWithIso f g
  let q := graphSndWithIso f g
  letI : IsIso p := graphFstWithIso_isIso f g
  have hrel : p ≫ f = q ≫ g := by
    have hc := kernel.condition (graphMapWithIso f g)
    simp only [graphMapWithIso, biprod.desc_eq, Preadditive.comp_add,
      Preadditive.comp_neg] at hc
    have heq := add_eq_zero_iff_eq_neg.mp hc
    change
      (kernel.ι (biprod.desc f (-g)) ≫ biprod.fst) ≫ f =
        (kernel.ι (biprod.desc f (-g)) ≫ biprod.snd) ≫ g
    simpa [Preadditive.neg_comp, Preadditive.comp_neg] using heq
  letI : IsIso (q ≫ g) := by
    rw [← hrel]
    infer_instance
  exact IsIso.of_isIso_comp_right q g

end Graph

private noncomputable def restrictionUnit
    {S Y : Scheme.{0}} (j : S ⟶ Y) [IsOpenImmersion j]
    (B : Y.Modules) :
    B ⟶ (Scheme.Modules.pushforward j).obj
      ((Scheme.Modules.restrictFunctor j).obj B) :=
  (Scheme.Modules.restrictAdjunction j).unit.app B

noncomputable def extendedGraphMap
    {S Y : Scheme.{0}} (j : S ⟶ Y) [IsOpenImmersion j]
    (A B : Y.Modules)
    (φ : (Scheme.Modules.restrictFunctor j).obj A ⟶
      (Scheme.Modules.restrictFunctor j).obj B) :
    A ⊞ B ⟶
      (Scheme.Modules.pushforward j).obj
        ((Scheme.Modules.restrictFunctor j).obj B) := by
  let adj := Scheme.Modules.restrictAdjunction j
  exact biprod.desc (adj.homEquiv A _ φ) (-restrictionUnit j B)

noncomputable def extendedGraph
    {S Y : Scheme.{0}} (j : S ⟶ Y) [IsOpenImmersion j]
    (A B : Y.Modules)
    (φ : (Scheme.Modules.restrictFunctor j).obj A ⟶
      (Scheme.Modules.restrictFunctor j).obj B) :
    Y.Modules :=
  kernel (extendedGraphMap j A B φ)

noncomputable def extendedGraphFst
    {S Y : Scheme.{0}} (j : S ⟶ Y) [IsOpenImmersion j]
    (A B : Y.Modules)
    (φ : (Scheme.Modules.restrictFunctor j).obj A ⟶
      (Scheme.Modules.restrictFunctor j).obj B) :
    extendedGraph j A B φ ⟶ A :=
  kernel.ι (extendedGraphMap j A B φ) ≫ biprod.fst

noncomputable def extendedGraphSnd
    {S Y : Scheme.{0}} (j : S ⟶ Y) [IsOpenImmersion j]
    (A B : Y.Modules)
    (φ : (Scheme.Modules.restrictFunctor j).obj A ⟶
      (Scheme.Modules.restrictFunctor j).obj B) :
    extendedGraph j A B φ ⟶ B :=
  kernel.ι (extendedGraphMap j A B φ) ≫ biprod.snd

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem restrict_extendedGraphFst_isIso
    {S Y : Scheme.{0}} (j : S ⟶ Y) [IsOpenImmersion j]
    (A B : Y.Modules)
    (φ : (Scheme.Modules.restrictFunctor j).obj A ⟶
      (Scheme.Modules.restrictFunctor j).obj B) :
    IsIso ((Scheme.Modules.restrictFunctor j).map
      (extendedGraphFst j A B φ)) := by
  let F := Scheme.Modules.restrictFunctor j
  let h := extendedGraphMap j A B φ
  letI : F.Additive := by
    constructor
    intro M N f g
    ext U x
    rfl
  letI : F.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive F
  letI : PreservesLimit (parallelPair h 0) F :=
    Submission.Coherence.restrictPreservesKernel j h
  letI : PreservesColimitsOfShape (Discrete WalkingPair) F := inferInstance
  letI : PreservesBinaryBiproduct A B F :=
    preservesBinaryBiproduct_of_preservesBinaryCoproduct F
  let eB : F.obj (A ⊞ B) ≅ F.obj A ⊞ F.obj B :=
    F.mapBiprod A B
  let a : (Scheme.Modules.restrictFunctor j).obj A ⟶
      (Scheme.Modules.restrictFunctor j).obj
        ((Scheme.Modules.pushforward j).obj
        ((Scheme.Modules.restrictFunctor j).obj B)) :=
    (Scheme.Modules.restrictFunctor j).map
      ((Scheme.Modules.restrictAdjunction j).homEquiv A
      ((Scheme.Modules.restrictFunctor j).obj B) φ)
  let b : (Scheme.Modules.restrictFunctor j).obj B ⟶
      (Scheme.Modules.restrictFunctor j).obj
        ((Scheme.Modules.pushforward j).obj
        ((Scheme.Modules.restrictFunctor j).obj B)) :=
    (Scheme.Modules.restrictFunctor j).map
      (restrictionUnit j B)
  let c := (Scheme.Modules.restrictFunctorAdjCounitIso j).app
    ((Scheme.Modules.restrictFunctor j).obj B)
  have hc :
      c.hom =
        (Scheme.Modules.restrictAdjunction j).counit.app
          ((Scheme.Modules.restrictFunctor j).obj B) := rfl
  have hb : b ≫ c.hom = 𝟙 _ :=
    by
      rw [hc]
      change
        (Scheme.Modules.restrictFunctor j).map
              ((Scheme.Modules.restrictAdjunction j).unit.app B) ≫
            (Scheme.Modules.restrictAdjunction j).counit.app
              ((Scheme.Modules.restrictFunctor j).obj B) =
          𝟙 ((Scheme.Modules.restrictFunctor j).obj B)
      exact (Scheme.Modules.restrictAdjunction j).left_triangle_components B
  letI : IsIso b := by
    letI : IsIso c.hom := c.isIso_hom
    letI : IsIso (b ≫ c.hom) := by
      refine ⟨⟨𝟙 _, ?_, ?_⟩⟩
      · rw [hb]
        exact Category.comp_id _
      · rw [hb]
        exact Category.id_comp _
    exact IsIso.of_isIso_comp_right b c.hom
  let h' := graphMapWithIso a b
  have hinl : biprod.inl ≫ eB.inv = F.map (biprod.inl : A ⟶ A ⊞ B) := by
    dsimp only [eB]
    rw [Functor.mapBiprod_inv]
    simp
  have hinr : biprod.inr ≫ eB.inv = F.map (biprod.inr : B ⟶ A ⊞ B) := by
    dsimp only [eB]
    rw [Functor.mapBiprod_inv]
    simp
  have hhInv : eB.inv ≫ F.map h = h' := by
    apply biprod.hom_ext'
    · calc
        biprod.inl ≫ (eB.inv ≫ F.map h) =
            (biprod.inl ≫ eB.inv) ≫ F.map h :=
          (Category.assoc _ _ _).symm
        _ = F.map biprod.inl ≫ F.map h := by rw [hinl]
        _ = F.map (biprod.inl ≫ h) := (F.map_comp _ _).symm
        _ = biprod.inl ≫ h' := by
          simp only [h', h, extendedGraphMap, graphMapWithIso,
            biprod.inl_desc, a]
          change
            (Scheme.Modules.restrictFunctor j).map
                ((Scheme.Modules.restrictAdjunction j).homEquiv A
                  ((Scheme.Modules.restrictFunctor j).obj B) φ) =
              (Scheme.Modules.restrictFunctor j).map
                ((Scheme.Modules.restrictAdjunction j).homEquiv A
                  ((Scheme.Modules.restrictFunctor j).obj B) φ)
          rfl
    · calc
        biprod.inr ≫ (eB.inv ≫ F.map h) =
            (biprod.inr ≫ eB.inv) ≫ F.map h :=
          (Category.assoc _ _ _).symm
        _ = F.map biprod.inr ≫ F.map h := by rw [hinr]
        _ = F.map (biprod.inr ≫ h) := (F.map_comp _ _).symm
        _ = biprod.inr ≫ h' := by
          simp only [h', h, extendedGraphMap, graphMapWithIso,
            biprod.inr_desc, b]
          ext U x
          rfl
  have hh' : eB.hom ≫ h' = F.map h := by
    calc
      eB.hom ≫ h' = eB.hom ≫ (eB.inv ≫ F.map h) := by
        rw [hhInv]
      _ = (eB.hom ≫ eB.inv) ≫ F.map h :=
        (Category.assoc _ _ _).symm
      _ = F.map h := by simp
  let eK : F.obj (kernel h) ≅ kernel h' :=
    PreservesKernel.iso F h ≪≫
      kernel.mapIso (f := F.map h) h' eB (Iso.refl _) hh'.symm
  let p : kernel h' ⟶ F.obj A := graphFstWithIso a b
  haveI hp : IsIso p := graphFstWithIso_isIso a b
  let e : F.obj (kernel h) ≅ F.obj A :=
    eK ≪≫ asIso p
  have he :
      F.map (extendedGraphFst j A B φ) = e.hom := by
    change F.map (kernel.ι h ≫ biprod.fst) =
      ((PreservesKernel.iso F h).hom ≫
        (kernel.mapIso (f := F.map h) h' eB (Iso.refl _)
          hh'.symm).hom) ≫
          (kernel.ι h' ≫ biprod.fst)
    have hfst : eB.hom ≫ biprod.fst = F.map (biprod.fst : A ⊞ B ⟶ A) := by
      dsimp only [eB]
      rw [Functor.mapBiprod_hom]
      simp
    rw [F.map_comp]
    let km : kernel (F.map h) ⟶ kernel h' :=
      kernel.map (F.map h) h' eB.hom (Iso.refl _).hom
        (by simpa using hh'.symm)
    have hmap :
        km ≫ kernel.ι h' =
          kernel.ι (F.map h) ≫ eB.hom :=
      kernel.lift_ι _ _ _
    change F.map (kernel.ι h) ≫ F.map biprod.fst =
      (kernelComparison h F ≫ km) ≫ (kernel.ι h' ≫ biprod.fst)
    symm
    calc
      (kernelComparison h F ≫ km) ≫ (kernel.ι h' ≫ biprod.fst) =
          kernelComparison h F ≫
            ((km ≫ kernel.ι h') ≫ biprod.fst) := by
        simp only [Category.assoc]
      _ = kernelComparison h F ≫
          ((kernel.ι (F.map h) ≫ eB.hom) ≫ biprod.fst) := by
        rw [hmap]
      _ = (kernelComparison h F ≫ kernel.ι (F.map h)) ≫
          (eB.hom ≫ biprod.fst) := by
        simp only [Category.assoc]
      _ = F.map (kernel.ι h) ≫ F.map biprod.fst := by
        rw [kernelComparison_comp_ι, hfst]
  rw [he]
  infer_instance

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem restrict_extendedGraphSnd_isIso
    {S Y : Scheme.{0}} (j : S ⟶ Y) [IsOpenImmersion j]
    (A B : Y.Modules)
    (φ : (Scheme.Modules.restrictFunctor j).obj A ⟶
      (Scheme.Modules.restrictFunctor j).obj B)
    [hφ : IsIso φ] :
    IsIso ((Scheme.Modules.restrictFunctor j).map
      (extendedGraphSnd j A B φ)) := by
  let F := Scheme.Modules.restrictFunctor j
  let adj := Scheme.Modules.restrictAdjunction j
  let u := adj.homEquiv A _ φ
  let a : (Scheme.Modules.restrictFunctor j).obj A ⟶
      (Scheme.Modules.restrictFunctor j).obj
        ((Scheme.Modules.pushforward j).obj
          ((Scheme.Modules.restrictFunctor j).obj B)) :=
    (Scheme.Modules.restrictFunctor j).map u
  let b : (Scheme.Modules.restrictFunctor j).obj B ⟶
      (Scheme.Modules.restrictFunctor j).obj
        ((Scheme.Modules.pushforward j).obj
          ((Scheme.Modules.restrictFunctor j).obj B)) :=
    (Scheme.Modules.restrictFunctor j).map (restrictionUnit j B)
  let c := (Scheme.Modules.restrictFunctorAdjCounitIso j).app
    ((Scheme.Modules.restrictFunctor j).obj B)
  have hc : c.hom = adj.counit.app
      ((Scheme.Modules.restrictFunctor j).obj B) := rfl
  have hb : b ≫ c.hom = 𝟙 _ := by
    rw [hc]
    change
      (Scheme.Modules.restrictFunctor j).map (adj.unit.app B) ≫
          adj.counit.app ((Scheme.Modules.restrictFunctor j).obj B) =
        𝟙 ((Scheme.Modules.restrictFunctor j).obj B)
    exact adj.left_triangle_components B
  letI : IsIso b := by
    letI : IsIso c.hom := c.isIso_hom
    letI : IsIso (b ≫ c.hom) := by
      refine ⟨⟨𝟙 _, ?_, ?_⟩⟩
      · rw [hb]
        exact Category.comp_id _
      · rw [hb]
        exact Category.id_comp _
    exact IsIso.of_isIso_comp_right b c.hom
  have haφ : a ≫ c.hom = φ := by
    exact (adj.homEquiv A (F.obj B)).symm_apply_apply φ
  letI : IsIso a := by
    letI : IsIso c.hom := c.isIso_hom
    letI : IsIso (a ≫ c.hom) := haφ ▸ hφ
    exact IsIso.of_isIso_comp_right a c.hom
  have hglobal :
      extendedGraphFst j A B φ ≫ u =
        extendedGraphSnd j A B φ ≫ restrictionUnit j B := by
    have hc := kernel.condition (extendedGraphMap j A B φ)
    simp only [extendedGraphMap, biprod.desc_eq, Preadditive.comp_add] at hc
    have heq := add_eq_zero_iff_eq_neg.mp hc
    let k := kernel.ι (biprod.desc
        ((Scheme.Modules.restrictAdjunction j).homEquiv A
          ((Scheme.Modules.restrictFunctor j).obj B) φ)
        (-restrictionUnit j B))
    change
      (k ≫ biprod.fst) ≫
            (Scheme.Modules.restrictAdjunction j).homEquiv A
              ((Scheme.Modules.restrictFunctor j).obj B) φ =
        (k ≫ biprod.snd) ≫
              restrictionUnit j B
    calc
      (k ≫ biprod.fst) ≫
            (Scheme.Modules.restrictAdjunction j).homEquiv A
              ((Scheme.Modules.restrictFunctor j).obj B) φ =
          -((k ≫ biprod.snd) ≫
            (-restrictionUnit j B)) := by
        simpa only [k, Category.assoc] using heq
      _ = (k ≫ biprod.snd) ≫
          restrictionUnit j B := by
        simp
  have hrel :
      F.map (extendedGraphFst j A B φ) ≫ a =
        F.map (extendedGraphSnd j A B φ) ≫ b := by
    change
      (Scheme.Modules.restrictFunctor j).map
          (extendedGraphFst j A B φ) ≫
        (Scheme.Modules.restrictFunctor j).map u =
        (Scheme.Modules.restrictFunctor j).map
          (extendedGraphSnd j A B φ) ≫
        (Scheme.Modules.restrictFunctor j).map (restrictionUnit j B)
    rw [← (Scheme.Modules.restrictFunctor j).map_comp,
      ← (Scheme.Modules.restrictFunctor j).map_comp, hglobal]
  letI : IsIso (F.map (extendedGraphFst j A B φ)) :=
    restrict_extendedGraphFst_isIso j A B φ
  letI : IsIso (F.map (extendedGraphSnd j A B φ) ≫ b) := by
    haveI : IsIso (F.map (extendedGraphFst j A B φ) ≫ a) :=
      IsIso.comp_isIso
    exact hrel ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ b

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 750000 in
theorem extendedGraph_isFinitePresentation
    {S Y : Scheme.{0}} [IsLocallyNoetherian Y]
    (j : S ⟶ Y) [IsOpenImmersion j]
    (A B : Y.Modules)
    [A.IsFinitePresentation] [B.IsFinitePresentation]
    [((Scheme.Modules.pushforward j).obj
      ((Scheme.Modules.restrictFunctor j).obj B)).IsQuasicoherent]
    (φ : (Scheme.Modules.restrictFunctor j).obj A ⟶
      (Scheme.Modules.restrictFunctor j).obj B) :
    (extendedGraph j A B φ).IsFinitePresentation := by
  letI : (A ⊞ B).IsFinitePresentation :=
    isFinitePresentation_biprod A B
  exact Submission.Coherence.isFinitePresentation_kernel_of_source
    (extendedGraphMap j A B φ)

private theorem good_of_iso
    {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of ℚ))
    {M N : Y.Modules} (e : M ≅ N) :
    Submission.ProperDevissage.Good g M →
      Submission.ProperDevissage.Good g N := by
  intro h n
  letI := Submission.sheafCohomologyModule g M n
  letI := Submission.sheafCohomologyModule g N n
  let eSheaf :=
    (SheafOfModules.toSheaf Y.ringCatSheaf).mapIso e
  let eH := Submission.AffineAcyclicity.sheafHCongr eSheaf n
  let eLinear : M.sheaf.H n ≃ₗ[ℚ] N.sheaf.H n :=
    eH.toLinearEquiv (map_rat_smul eH)
  letI : Module.Finite ℚ (M.sheaf.H n) := h n
  exact Module.Finite.equiv eLinear

private theorem good_iff_of_iso
    {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of ℚ))
    {M N : Y.Modules} (e : M ≅ N) :
    Submission.ProperDevissage.Good g M ↔
      Submission.ProperDevissage.Good g N :=
  ⟨good_of_iso g e, good_of_iso g e.symm⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem good_pushforward_iff_of_closedImmersion
    {S Y : Scheme.{0}} [IsLocallyNoetherian Y]
    (i : S ⟶ Y) [IsClosedImmersion i]
    (g : Y ⟶ Spec (CommRingCat.of ℚ))
    (M : S.Modules) [M.IsFinitePresentation] :
    Submission.ProperDevissage.Good (i ≫ g) M ↔
      Submission.ProperDevissage.Good g
        ((Scheme.Modules.pushforward i).obj M) := by
  let P := (Scheme.Modules.pushforward i).obj M
  haveI : P.IsFinitePresentation :=
    Submission.ProjectiveMorphisms.closedImmersion_isFinitePresentation i M
  have hpos : ∀ q : ℕ,
      IsZero (Submission.HigherDirectImage.rightDerivedPushforward
        i M (q + 1)) :=
    fun q =>
      Submission.ProjectiveMorphisms.closedImmersion_higherDirectImage_isZero_of_finitePresentation
          i M q
  constructor <;> intro h n
  · letI hMmodule : Module ℚ (M.sheaf.H n) :=
      Submission.sheafCohomologyModule (i ≫ g) M n
    letI hPmodule : Module ℚ (P.sheaf.H n) :=
      Submission.sheafCohomologyModule g P n
    letI : Module.Finite ℚ (M.sheaf.H n) := h n
    let eM :=
      Submission.HigherDirectImage.objGlobalSectionsAddEquivSheafH_Q
        (i ≫ g) M n
    let eP :=
      Submission.HigherDirectImage.objGlobalSectionsAddEquivSheafH_Q
        g P n
    let eC :=
      Submission.HigherDirectImage.compObjGlobalSectionsLinearEquiv_Q
        i g M hpos n
    let e : M.sheaf.H n ≃+ P.sheaf.H n :=
      eM.symm.trans (eC.toAddEquiv.trans eP)
    exact Module.Finite.equiv
      (e.toLinearEquiv (map_rat_smul e))
  · letI hMmodule : Module ℚ (M.sheaf.H n) :=
      Submission.sheafCohomologyModule (i ≫ g) M n
    letI hPmodule : Module ℚ (P.sheaf.H n) :=
      Submission.sheafCohomologyModule g P n
    letI : Module.Finite ℚ (P.sheaf.H n) := h n
    let eM :=
      Submission.HigherDirectImage.objGlobalSectionsAddEquivSheafH_Q
        (i ≫ g) M n
    let eP :=
      Submission.HigherDirectImage.objGlobalSectionsAddEquivSheafH_Q
        g P n
    let eC :=
      Submission.HigherDirectImage.compObjGlobalSectionsLinearEquiv_Q
        i g M hpos n
    let e : M.sheaf.H n ≃+ P.sheaf.H n :=
      eM.symm.trans (eC.toAddEquiv.trans eP)
    exact Module.Finite.equiv
      (e.toLinearEquiv (map_rat_smul e)).symm

theorem stalkSupport_pushforward_closedImmersion
    {S Y : Scheme.{0}} (i : S ⟶ Y) [IsClosedImmersion i]
    (M : S.Modules) :
    Submission.ProperSupport.stalkSupport
        ((Scheme.Modules.pushforward i).obj M) =
      i '' Submission.ProperSupport.stalkSupport M := by
  ext y
  constructor
  · intro hy
    by_cases hyrange : y ∈ Set.range i
    · obtain ⟨x, rfl⟩ := hyrange
      let e :
          (((Scheme.Modules.pushforward i).obj M).presheaf.stalk (i x)) ≅
            M.presheaf.stalk x :=
        @asIso _ _ _ _
          (M.presheaf.stalkPushforward AddCommGrpCat i.base x)
          (TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
            AddCommGrpCat i.isClosedEmbedding.isInducing M.presheaf x)
      exact ⟨x, (nontrivial_iff_of_iso e).mp hy, rfl⟩
    · have hzero :=
        Submission.ProjectiveMorphisms.pushforward_stalk_isZero_of_not_mem_range
          i.base i.isClosedEmbedding M.sheaf y hyrange
      exact
        ((not_nontrivial_iff_subsingleton.mpr
          (AddCommGrpCat.isZero_iff_subsingleton.mp hzero)) hy).elim
  · rintro ⟨x, hx, rfl⟩
    let e :
        (((Scheme.Modules.pushforward i).obj M).presheaf.stalk (i x)) ≅
          M.presheaf.stalk x :=
      @asIso _ _ _ _
        (M.presheaf.stalkPushforward AddCommGrpCat i.base x)
        (TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
          AddCommGrpCat i.isClosedEmbedding.isInducing M.presheaf x)
    exact (nontrivial_iff_of_iso e).mpr hx

theorem stalkSupport_kernel_subset
    {Y : Scheme.{0}} {M N : Y.Modules} (f : M ⟶ N) :
    Submission.ProperSupport.stalkSupport (kernel f) ⊆
      Submission.ProperSupport.stalkSupport M := by
  intro x hx
  contrapose! hx
  let F := SheafOfModules.toSheaf Y.ringCatSheaf
  let G :=
    TopCat.Sheaf.forget AddCommGrpCat Y.toTopCat ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat x
  letI : PreservesFiniteLimits F := by infer_instance
  letI : F.PreservesMonomorphisms :=
    preservesMonomorphisms_of_preservesLimitsOfShape F
  letI : G.PreservesMonomorphisms :=
    preservesMonomorphisms_of_preservesLimitsOfShape G
  have hM : IsZero (G.obj (F.obj M)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mpr
      (not_nontrivial_iff_subsingleton.mp hx)
  letI hmono : Mono (kernel.ι f) := equalizer.ι_mono
  let hFmono : Mono (F.map (kernel.ι f)) :=
    @Functor.PreservesMonomorphisms.preserves
      _ _ _ _ F (inferInstance : F.PreservesMonomorphisms)
        _ _ (kernel.ι f) hmono
  let hGmono : Mono (G.map (F.map (kernel.ι f))) :=
    @Functor.PreservesMonomorphisms.preserves
      _ _ _ _ G (inferInstance : G.PreservesMonomorphisms)
        _ _ (F.map (kernel.ι f)) hFmono
  have hzero :
      IsZero (G.obj (F.obj (kernel f))) :=
    @IsZero.of_mono AddCommGrpCat _ _
      (G.obj (F.obj (kernel f))) (G.obj (F.obj M))
      (G.map (F.map (kernel.ι f))) hGmono hM
  exact
    not_nontrivial_iff_subsingleton.mpr
      (AddCommGrpCat.isZero_iff_subsingleton.mp
        hzero)

theorem stalkSupport_cokernel_subset
    {Y : Scheme.{0}} {M N : Y.Modules} (f : M ⟶ N) :
    Submission.ProperSupport.stalkSupport (cokernel f) ⊆
      Submission.ProperSupport.stalkSupport N := by
  intro x hx
  contrapose! hx
  let F := SheafOfModules.toSheaf Y.ringCatSheaf
  let G :=
    TopCat.Sheaf.forget AddCommGrpCat Y.toTopCat ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat x
  letI : F.PreservesEpimorphisms :=
    Submission.ProjectiveSerre.TwistMultiplication.moduleToSheaf_preservesEpimorphisms Y
  letI : G.PreservesEpimorphisms :=
    preservesEpimorphisms_of_preservesColimitsOfShape G
  have hN : IsZero (G.obj (F.obj N)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mpr
      (not_nontrivial_iff_subsingleton.mp hx)
  letI hepi : Epi (cokernel.π f) := coequalizer.π_epi
  let hFepi : Epi (F.map (cokernel.π f)) :=
    @Functor.PreservesEpimorphisms.preserves
      _ _ _ _ F (inferInstance : F.PreservesEpimorphisms)
        _ _ (cokernel.π f) hepi
  let hGepi : Epi (G.map (F.map (cokernel.π f))) :=
    @Functor.PreservesEpimorphisms.preserves
      _ _ _ _ G (inferInstance : G.PreservesEpimorphisms)
        _ _ (F.map (cokernel.π f)) hFepi
  have hzero :
      IsZero (G.obj (F.obj (cokernel f))) :=
    @IsZero.of_epi AddCommGrpCat _ _
      (G.obj (F.obj N)) (G.obj (F.obj (cokernel f)))
      (G.map (F.map (cokernel.π f))) hGepi hN
  exact
    not_nontrivial_iff_subsingleton.mpr
      (AddCommGrpCat.isZero_iff_subsingleton.mp
        hzero)

set_option maxHeartbeats 3000000 in
theorem stalkSupport_ssubset_kernel_cokernel_of_open_isIso
    {S Y : Scheme.{0}}
    (j : S ⟶ Y) [IsOpenImmersion j]
    (s : S) (y : Y) (hsy : j s = y)
    {M N : Y.Modules} (f : M ⟶ N)
    [IsIso ((Scheme.Modules.restrictFunctor j).map f)]
    (Z : Set Y) (hy : y ∈ Z)
    (hM : Submission.ProperSupport.stalkSupport M ⊆ Z)
    (hN : Submission.ProperSupport.stalkSupport N ⊆ Z) :
    Submission.ProperSupport.stalkSupport (kernel f) ⊂ Z ∧
      Submission.ProperSupport.stalkSupport (cokernel f) ⊂ Z := by
  let F := Scheme.Modules.restrictFunctor j
  haveI : Mono (F.map f) := inferInstance
  haveI : Epi (F.map f) := inferInstance
  letI : PreservesLimit (parallelPair f 0) F :=
    Submission.Coherence.restrictPreservesKernel j f
  let eK : F.obj (kernel f) ≅ kernel (F.map f) :=
    PreservesKernel.iso F f
  let eQ : F.obj (cokernel f) ≅ cokernel (F.map f) :=
    PreservesCokernel.iso F f
  have hFK : IsZero (F.obj (kernel f)) :=
    (isZero_kernel_of_mono (F.map f)).of_iso eK
  have hFQ : IsZero (F.obj (cokernel f)) :=
    (isZero_cokernel_of_epi (F.map f)).of_iso eQ
  let G :=
    Scheme.Modules.toPresheaf S ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat s
  have hKs : IsZero ((F.obj (kernel f)).presheaf.stalk s) :=
    G.map_isZero hFK
  have hQs : IsZero ((F.obj (cokernel f)).presheaf.stalk s) :=
    G.map_isZero hFQ
  let eKy :=
    (Scheme.Modules.restrictStalkNatIso j s).app (kernel f) ≪≫
      (kernel f).presheaf.stalkCongr (Inseparable.of_eq hsy)
  let eQy :=
    (Scheme.Modules.restrictStalkNatIso j s).app (cokernel f) ≪≫
      (cokernel f).presheaf.stalkCongr (Inseparable.of_eq hsy)
  have hKy : IsZero ((kernel f).presheaf.stalk y) :=
    hKs.of_iso eKy.symm
  have hQy : IsZero ((cokernel f).presheaf.stalk y) :=
    hQs.of_iso eQy.symm
  have hyK : y ∉ Submission.ProperSupport.stalkSupport (kernel f) :=
    not_nontrivial_iff_subsingleton.mpr
      (AddCommGrpCat.isZero_iff_subsingleton.mp hKy)
  have hyQ : y ∉ Submission.ProperSupport.stalkSupport (cokernel f) :=
    not_nontrivial_iff_subsingleton.mpr
      (AddCommGrpCat.isZero_iff_subsingleton.mp hQy)
  constructor
  · refine Set.ssubset_iff_subset_ne.mpr
      ⟨(stalkSupport_kernel_subset f).trans hM, ?_⟩
    intro heq
    exact hyK (heq.symm ▸ hy)
  · refine Set.ssubset_iff_subset_ne.mpr
      ⟨(stalkSupport_cokernel_subset f).trans hN, ?_⟩
    intro heq
    exact hyQ (heq.symm ▸ hy)

theorem additiveShortExact_of_shortExact
    {Y : Scheme.{0}} (S : ShortComplex Y.Modules)
    (hS : S.ShortExact) :
    (Submission.ProperDevissage.additiveShortComplex S).ShortExact := by
  let F := SheafOfModules.toSheaf.{0} Y.ringCatSheaf
  letI : F.Additive := {}
  let hzero : F.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  letI : F.PreservesZeroMorphisms := hzero
  letI : PreservesFiniteLimits F := by
    infer_instance
  letI : F.PreservesMonomorphisms :=
    preservesMonomorphisms_of_preservesLimitsOfShape F
  letI : F.PreservesEpimorphisms :=
    Submission.ProjectiveSerre.TwistMultiplication.moduleToSheaf_preservesEpimorphisms Y
  letI : F.PreservesHomology :=
    Submission.ProjectiveSerre.TwistMultiplication.moduleToSheaf_preservesHomology Y
  haveI hf : Mono S.f := hS.mono_f
  haveI hg : Epi S.g := hS.epi_g
  let hleft : F.PreservesLeftHomologyOf S := inferInstance
  let hright : F.PreservesRightHomologyOf S := inferInstance
  let hmono : Mono (F.map S.f) :=
    @Functor.PreservesMonomorphisms.preserves
      _ _ _ _ F (inferInstance : F.PreservesMonomorphisms)
        _ _ S.f hf
  let hepi : Epi (F.map S.g) :=
    @Functor.PreservesEpimorphisms.preserves
      _ _ _ _ F (inferInstance : F.PreservesEpimorphisms)
        _ _ S.g hg
  let hmap :=
    @ShortComplex.ShortExact.map
      (C := Y.Modules)
      (D := Sheaf (Opens.grothendieckTopology Y.toTopCat)
        AddCommGrpCat.{0})
      (S := S)
      (inferInstance : Category Y.Modules)
      (inferInstance :
        Category (Sheaf (Opens.grothendieckTopology Y.toTopCat)
          AddCommGrpCat.{0}))
      (inferInstance : HasZeroMorphisms Y.Modules)
      (inferInstance :
        HasZeroMorphisms
          (Sheaf (Opens.grothendieckTopology Y.toTopCat)
            AddCommGrpCat.{0}))
      hS F
      hzero hleft hright hmono hepi
  simpa only [Submission.ProperDevissage.additiveShortComplex] using hmap

theorem good_target_of_good_source_kernel_cokernel
    {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of ℚ))
    {M N : Y.Modules} (f : M ⟶ N)
    (hM : Submission.ProperDevissage.Good g M)
    (hK : Submission.ProperDevissage.Good g (kernel f))
    (hQ : Submission.ProperDevissage.Good g (cokernel f)) :
    Submission.ProperDevissage.Good g N := by
  let S₁ := ShortComplex.mk (kernel.ι f) (Abelian.coimage.π f) (by simp)
  have hS₁ : S₁.ShortExact := by
    apply ShortComplex.ShortExact.mk'
    · exact ShortComplex.exact_cokernel (kernel.ι f)
    · infer_instance
    · infer_instance
  have hCoimage : Submission.ProperDevissage.Good g (Abelian.coimage f) :=
    Submission.ProperDevissage.good_X₃ g S₁
      (additiveShortExact_of_shortExact S₁ hS₁) hK hM
  have hImage : Submission.ProperDevissage.Good g (Abelian.image f) :=
    (good_iff_of_iso g (Abelian.coimageIsoImage f)).mp hCoimage
  let S₂ := ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (by simp)
  have hS₂ : S₂.ShortExact := by
    apply ShortComplex.ShortExact.mk'
    · exact ShortComplex.exact_kernel (cokernel.π f)
    · infer_instance
    · infer_instance
  exact Submission.ProperDevissage.good_X₂ g S₂
    (additiveShortExact_of_shortExact S₂ hS₂) hImage hQ

theorem good_source_of_good_target_kernel_cokernel
    {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of ℚ))
    {M N : Y.Modules} (f : M ⟶ N)
    (hN : Submission.ProperDevissage.Good g N)
    (hK : Submission.ProperDevissage.Good g (kernel f))
    (hQ : Submission.ProperDevissage.Good g (cokernel f)) :
    Submission.ProperDevissage.Good g M := by
  let S₂ := ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (by simp)
  have hS₂ : S₂.ShortExact := by
    apply ShortComplex.ShortExact.mk'
    · exact ShortComplex.exact_kernel (cokernel.π f)
    · infer_instance
    · infer_instance
  have hImage : Submission.ProperDevissage.Good g (Abelian.image f) :=
    Submission.ProperDevissage.good_X₁ g S₂
      (additiveShortExact_of_shortExact S₂ hS₂) hN hQ
  have hCoimage : Submission.ProperDevissage.Good g (Abelian.coimage f) :=
    (good_iff_of_iso g (Abelian.coimageIsoImage f)).mpr hImage
  let S₁ := ShortComplex.mk (kernel.ι f) (Abelian.coimage.π f) (by simp)
  have hS₁ : S₁.ShortExact := by
    apply ShortComplex.ShortExact.mk'
    · exact ShortComplex.exact_cokernel (kernel.ι f)
    · infer_instance
    · infer_instance
  exact Submission.ProperDevissage.good_X₂ g S₁
    (additiveShortExact_of_shortExact S₁ hS₁) hK hCoimage

private noncomputable def restrictIsoUnitOfFreeOver
    {Y : Scheme.{0}} (M : Y.Modules) (W : Y.Opens)
    (e : SheafOfModules.free PUnit ≅ M.over W) :
    (Scheme.Modules.restrictFunctor W.ι).obj M ≅
      SheafOfModules.unit (W : Scheme).ringCatSheaf :=
  ((Submission.ProjectiveTwistBaseChange.overEquivFreeIso W ≪≫
      (Scheme.Modules.overEquiv W).functor.mapIso e ≪≫
      (Scheme.Modules.overFunctorEquiv W).app M).symm ≪≫
    Limits.coproductUniqueIso
      (fun _ : PUnit =>
        SheafOfModules.unit (W : Scheme).ringCatSheaf))

private noncomputable def denseChowSheafIso
    {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of ℚ))
    (E : Submission.Chow.Envelope g) (d : ℤ) :
    (Scheme.Modules.restrictFunctor E.denseOpen.ι).obj
        ((Scheme.Modules.pushforward E.modification).obj
          (Submission.Chow.Envelope.twist (g := g) E d)) ≅
      (Scheme.Modules.pushforward E.denseIso.hom).obj
        ((Scheme.Modules.restrictFunctor
          (E.modification ⁻¹ᵁ E.denseOpen).ι).obj
            (Submission.Chow.Envelope.twist (g := g) E d)) :=
  (Submission.ModuleBeckChevalley.pushforwardRestrictIso
      E.modification E.denseOpen).app
        (Submission.Chow.Envelope.twist (g := g) E d) ≪≫
    (Scheme.Modules.pushforwardCongr E.denseIso_hom.symm).app
      ((Scheme.Modules.restrictFunctor
        (E.modification ⁻¹ᵁ E.denseOpen).ι).obj
          (Submission.Chow.Envelope.twist (g := g) E d))

private structure ChowComparisonOpen
    (Y : Scheme.{0}) [IrreducibleSpace Y] (A : Y.Modules) where
  source : Scheme.{0}
  immersion : source ⟶ Y
  isAffine : IsAffine source
  isOpenImmersion : IsOpenImmersion immersion
  generic : source
  maps_generic : immersion generic = genericPoint Y
  localIso :
    (Scheme.Modules.restrictFunctor immersion).obj A ≅
      SheafOfModules.unit source.ringCatSheaf

attribute [instance] ChowComparisonOpen.isAffine
attribute [instance] ChowComparisonOpen.isOpenImmersion

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 750000 in
set_option maxRecDepth 10000 in
private theorem exists_chowComparisonOpen
    {Y : Scheme.{0}} [IsIntegral Y] [IsNoetherian Y]
    (g : Y ⟶ Spec (CommRingCat.of ℚ)) [IsSeparated g]
    (E : Submission.Chow.Envelope g) (d : ℤ) :
    Nonempty
      (ChowComparisonOpen Y
        ((Scheme.Modules.pushforward E.modification).obj
          (Submission.Chow.Envelope.twist (g := g) E d))) := by
  let T := Submission.Chow.Envelope.twist (g := g) E d
  let A := (Scheme.Modules.pushforward E.modification).obj T
  let Z := E.modification ⁻¹ᵁ E.denseOpen
  let ηU : (E.denseOpen : Scheme) :=
    ⟨genericPoint Y,
      ((genericPoint_spec Y).mem_open_set_iff E.denseOpen.isOpen).mpr
        (by simpa using E.dense_denseOpen.nonempty)⟩
  let z : (Z : Scheme) := E.denseIso.inv ηU
  let x : E.source := Z.ι z
  obtain ⟨a, hxa⟩ :=
    Submission.ProjectiveTwistPullbackCoherence.exists_mem_standardOpen
      ℚ E.dimension E.absoluteImmersion x
  let V :=
    E.absoluteImmersion ⁻¹ᵁ
      Submission.ProjectiveSpace.standardOpen ℚ E.dimension a
  have hxZ : x ∈ Z.ι.opensRange := by
    exact ⟨z, rfl⟩
  have hx : x ∈ Z.ι.opensRange ⊓ V := ⟨hxZ, hxa⟩
  obtain ⟨W, hWaffine, hxW, hW⟩ :=
    exists_isAffineOpen_mem_and_subset hx
  let l : (W : Scheme) ⟶ (Z : Scheme) :=
    IsOpenImmersion.lift Z.ι W.ι (by
      rw [Set.range_subset_iff]
      intro w
      exact (hW w.2).1)
  have hl : l ≫ Z.ι = W.ι :=
    IsOpenImmersion.lift_fac Z.ι W.ι _
  let j : (W : Scheme) ⟶ Y := W.ι ≫ E.modification
  have hj : j = l ≫ E.denseIso.hom ≫ E.denseOpen.ι := by
    dsimp only [j]
    calc
      W.ι ≫ E.modification =
          (l ≫ Z.ι) ≫ E.modification := by rw [hl]
      _ = l ≫ (E.modification ∣_ E.denseOpen) ≫
          E.denseOpen.ι := by
            rw [Category.assoc, morphismRestrict_ι]
      _ = l ≫ E.denseIso.hom ≫ E.denseOpen.ι := by
            rw [E.denseIso_hom]
  haveI : IsOpenImmersion j := by
    rw [hj]
    infer_instance
  let ηW : (W : Scheme) := ⟨x, hxW⟩
  have hηW : j ηW = genericPoint Y := by
    change (W.ι ≫ E.modification) ηW = genericPoint Y
    rw [← hl]
    change E.modification (Z.ι (l ηW)) = genericPoint Y
    have hlη : l ηW = z := by
      apply Z.ι.isOpenEmbedding.injective
      change (l ≫ Z.ι) ηW = Z.ι z
      rw [hl]
      rfl
    have he : E.denseIso.hom z = ηU := by
      dsimp only [z]
      have h := congrArg (fun k => k ηU) E.denseIso.inv_hom_id
      change E.denseIso.hom (E.denseIso.inv ηU) = ηU at h
      exact h
    have hres :
        (E.modification ∣_ E.denseOpen) z = ηU := by
      have h :=
        congrArg (fun k : (Z : Scheme) ⟶ (E.denseOpen : Scheme) => k z)
          E.denseIso_hom
      exact h ▸ he
    calc
      E.modification (Z.ι (l ηW)) =
          E.modification (Z.ι z) := by rw [hlη]
      _ = E.denseOpen.ι ((E.modification ∣_ E.denseOpen) z) := by
        symm
        simpa only [Scheme.Hom.comp_apply] using
          congrArg (fun k : (Z : Scheme) ⟶ Y => k z)
            (morphismRestrict_ι E.modification E.denseOpen)
      _ = E.denseOpen.ι ηU := by rw [hres]
      _ = genericPoint Y := rfl
  have hWV : W ≤ V := fun w hw => (hW hw).2
  let eFree :=
    Submission.ProjectiveTwistPullbackCoherence.standardOpenFreeIsoOfLE
      ℚ E.dimension E.absoluteImmersion d a W hWV
  let eTW :
      (Scheme.Modules.restrictFunctor W.ι).obj T ≅
        SheafOfModules.unit (W : Scheme).ringCatSheaf :=
    restrictIsoUnitOfFreeOver T W eFree
  let FU := Scheme.Modules.restrictFunctor E.denseOpen.ι
  let Fe := Scheme.Modules.restrictFunctor E.denseIso.hom
  let Fl := Scheme.Modules.restrictFunctor l
  let TZ := (Scheme.Modules.restrictFunctor Z.ι).obj T
  let eDense := denseChowSheafIso g E d
  let eLocal :
      (Scheme.Modules.restrictFunctor j).obj A ≅
        SheafOfModules.unit (W : Scheme).ringCatSheaf :=
    (Scheme.Modules.restrictFunctorCongr hj).app A ≪≫
      (Scheme.Modules.restrictFunctorComp
        (l ≫ E.denseIso.hom) E.denseOpen.ι).app A ≪≫
      (Scheme.Modules.restrictFunctorComp
        l E.denseIso.hom).app (FU.obj A) ≪≫
      Fl.mapIso (Fe.mapIso eDense) ≪≫
      Fl.mapIso ((Scheme.Modules.restrictFunctorAdjCounitIso
        E.denseIso.hom).app TZ) ≪≫
      (Scheme.Modules.restrictFunctorComp l Z.ι).symm.app T ≪≫
      (Scheme.Modules.restrictFunctorCongr hl).app T ≪≫
      eTW
  exact
    ⟨ChowComparisonOpen.mk W j hWaffine inferInstance
      ηW hηW eLocal⟩

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem unit_isFinitePresentation
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] :
    (SheafOfModules.unit Y.ringCatSheaf).IsFinitePresentation := by
  let F : Y.Modules := SheafOfModules.free PUnit
  let q :=
    (SheafOfModules.free.generatingSections
      (R := Y.ringCatSheaf) PUnit).localGeneratorsData
  letI : q.IsFiniteType :=
    { isFiniteType := fun _ =>
        SheafOfModules.GeneratingSections.IsFiniteType.mk (finite := by
          change Finite PUnit
          infer_instance) }
  letI : F.IsFiniteType :=
    { exists_localGeneratorsData := ⟨q, inferInstance⟩ }
  letI : F.IsFinitePresentation :=
    Submission.isFinitePresentation_of_isFiniteType_of_isQuasicoherent F
  let e : SheafOfModules.free PUnit ≅
      SheafOfModules.unit Y.ringCatSheaf :=
    Limits.coproductUniqueIso
      (fun _ : PUnit => SheafOfModules.unit Y.ringCatSheaf)
  exact
    (SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_of_iso
      e inferInstance

set_option maxHeartbeats 3000000 in
private theorem stalkSupport_ssubset_univ_kernel_cokernel_of_open_isIso
    {S Y : Scheme.{0}} [IsIntegral Y]
    (j : S ⟶ Y) [IsOpenImmersion j]
    (ηS : S) (hη : j ηS = genericPoint Y)
    {M N : Y.Modules} (f : M ⟶ N)
    [IsIso ((Scheme.Modules.restrictFunctor j).map f)] :
    Submission.ProperSupport.stalkSupport (kernel f) ⊂ Set.univ ∧
      Submission.ProperSupport.stalkSupport (cokernel f) ⊂ Set.univ := by
  let F := Scheme.Modules.restrictFunctor j
  haveI : Mono (F.map f) := inferInstance
  haveI : Epi (F.map f) := inferInstance
  letI : PreservesLimit (parallelPair f 0) F :=
    Submission.Coherence.restrictPreservesKernel j f
  let eK : F.obj (kernel f) ≅ kernel (F.map f) :=
    PreservesKernel.iso F f
  let eQ : F.obj (cokernel f) ≅ cokernel (F.map f) :=
    PreservesCokernel.iso F f
  have hFK : IsZero (F.obj (kernel f)) :=
    (isZero_kernel_of_mono (F.map f)).of_iso eK
  have hFQ : IsZero (F.obj (cokernel f)) :=
    (isZero_cokernel_of_epi (F.map f)).of_iso eQ
  let G :=
    Scheme.Modules.toPresheaf S ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat ηS
  have hKηS : IsZero ((F.obj (kernel f)).presheaf.stalk ηS) :=
    G.map_isZero hFK
  have hQηS : IsZero ((F.obj (cokernel f)).presheaf.stalk ηS) :=
    G.map_isZero hFQ
  let eKη :=
    (Scheme.Modules.restrictStalkNatIso j ηS).app (kernel f) ≪≫
      (kernel f).presheaf.stalkCongr (Inseparable.of_eq hη)
  let eQη :=
    (Scheme.Modules.restrictStalkNatIso j ηS).app (cokernel f) ≪≫
      (cokernel f).presheaf.stalkCongr (Inseparable.of_eq hη)
  have hKη : IsZero ((kernel f).presheaf.stalk (genericPoint Y)) :=
    hKηS.of_iso eKη.symm
  have hQη : IsZero ((cokernel f).presheaf.stalk (genericPoint Y)) :=
    hQηS.of_iso eQη.symm
  exact
    ⟨Submission.ProperSupport.stalkSupport_ssubset_univ_of_subsingleton_generic_stalk
          (kernel f) (AddCommGrpCat.isZero_iff_subsingleton.mp hKη),
      Submission.ProperSupport.stalkSupport_ssubset_univ_of_subsingleton_generic_stalk
          (cokernel f) (AddCommGrpCat.isZero_iff_subsingleton.mp hQη)⟩

set_option maxHeartbeats 3000000 in
private theorem stalkSupport_ssubset_univ_kernel_cokernel_of_restrict_isIso
    {Y : Scheme.{0}} [IsIntegral Y]
    (U : Y.Opens) (hη : genericPoint Y ∈ U)
    {M N : Y.Modules} (f : M ⟶ N)
    [IsIso ((Scheme.Modules.restrictFunctor U.ι).map f)] :
    Submission.ProperSupport.stalkSupport (kernel f) ⊂ Set.univ ∧
      Submission.ProperSupport.stalkSupport (cokernel f) ⊂ Set.univ :=
  stalkSupport_ssubset_univ_kernel_cokernel_of_open_isIso
    U.ι ⟨genericPoint Y, hη⟩ rfl f

/-- The common open used by the finite-cover Chow construction is affine on a
separated integral scheme. -/
theorem finiteAffineCommonOpen_isAffine
    {Y : Scheme.{0}} [IsIntegral Y] [CompactSpace Y]
    [IsSeparated (terminal.from Y)] :
    IsAffineOpen (Submission.Chow.finiteAffineCommonOpen (X := Y)) := by
  letI : IsAffineHom (Limits.pullback.diagonal (terminal.from Y)) :=
    inferInstance
  apply IsAffineOpen.iInf
  intro i
  exact isAffineOpen_opensRange
    ((Submission.Chow.finiteAffineCover (X := Y)).f i)

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 750000 in
/-- Direct image from an affine open of a compact separated scheme preserves
quasicoherence. -/
theorem affineOpen_pushforward_isQuasicoherent
    {S Y : Scheme.{0}} [IsAffine S] [CompactSpace Y]
    [IsSeparated (terminal.from Y)]
    (j : S ⟶ Y) [IsOpenImmersion j]
    (M : S.Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward j).obj M).IsQuasicoherent := by
  let N := (Scheme.Modules.pushforward j).obj M
  let 𝒰 := Y.affineCover.finiteSubcover
  let V : 𝒰.I₀ → Y.affineOpens := fun i =>
    ⟨(𝒰.f i).opensRange, isAffineOpen_opensRange (𝒰.f i)⟩
  letI : IsAffineHom (Limits.pullback.diagonal (terminal.from Y)) :=
    inferInstance
  letI (i : 𝒰.I₀) :
      IsAffine (j ⁻¹ᵁ (V i).1 : Scheme) := by
    let hRange : IsAffineOpen j.opensRange :=
      isAffineOpen_opensRange j
    have hImage : IsAffineOpen (j ''ᵁ (j ⁻¹ᵁ (V i).1)) := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
      exact hRange.inf (V i).2
    exact (j.isAffineOpen_iff_of_isOpenImmersion).mp hImage
  letI (i : 𝒰.I₀) : IsAffine ((V i).1 : Scheme) :=
    (V i).2
  letI (i : 𝒰.I₀) :
      ((Scheme.Modules.restrictFunctor (V i).1.ι).obj N).IsQuasicoherent := by
    have hlocal :
        ((Scheme.Modules.pushforward (j ∣_ (V i).1)).obj
          ((Scheme.Modules.restrictFunctor
            (j ⁻¹ᵁ (V i).1).ι).obj M)).IsQuasicoherent :=
      affine_pushforward_isQuasicoherent
        (j ∣_ (V i).1)
        ((Scheme.Modules.restrictFunctor (j ⁻¹ᵁ (V i).1).ι).obj M)
    let e :=
      (Submission.ModuleBeckChevalley.pushforwardRestrictIso
        j (V i).1).app M
    exact
      (SheafOfModules.isQuasicoherent
        ((V i).1 : Scheme).ringCatSheaf).prop_of_iso e.symm hlocal
  letI (i : 𝒰.I₀) : (N.over (V i).1).IsQuasicoherent :=
    (presentationOverOfRestrict N (V i)).isQuasicoherent
  apply SheafOfModules.IsQuasicoherent.of_coversTop N
    (fun i => (V i).1)
  rw [Opens.coversTop_iff, IsOpenCover]
  exact 𝒰.iSup_opensRange

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem good_unit_of_strict_support
    {Y : Scheme.{0}} [IsIntegral Y] [IsNoetherian Y]
    (g : Y ⟶ Spec (CommRingCat.of ℚ)) [IsProper g]
    (hsmall : ∀ (N : Y.Modules), [N.IsFinitePresentation] →
      Submission.ProperSupport.stalkSupport N ⊂ Set.univ →
        Submission.ProperDevissage.Good g N) :
    Submission.ProperDevissage.Good g
      (SheafOfModules.unit Y.ringCatSheaf) := by
  let E := Submission.Chow.finiteAffineEnvelope g
  obtain ⟨d, hAfp, hAgood⟩ :=
    Submission.Chow.Envelope.exists_good_chowSheaf (g := g) E
  let T := Submission.Chow.Envelope.twist (g := g) E d
  let A := (Scheme.Modules.pushforward E.modification).obj T
  let O : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  letI : A.IsFinitePresentation := hAfp
  letI : O.IsFinitePresentation := unit_isFinitePresentation
  obtain ⟨C⟩ := exists_chowComparisonOpen g E d
  let φ :
      (Scheme.Modules.restrictFunctor C.immersion).obj A ≅
        (Scheme.Modules.restrictFunctor C.immersion).obj O :=
    C.localIso ≪≫ (Scheme.Modules.restrictUnitIso C.immersion).symm
  letI : IsIso φ.hom := φ.isIso_hom
  letI : IsSeparated (terminal.from Y) := by
    rw [← show g ≫ terminal.from (Spec (CommRingCat.of ℚ)) =
      terminal.from Y from terminal.hom_ext _ _]
    infer_instance
  let B := (Scheme.Modules.restrictFunctor C.immersion).obj O
  letI : B.IsQuasicoherent := inferInstance
  letI :
      ((Scheme.Modules.pushforward C.immersion).obj B).IsQuasicoherent :=
    affineOpen_pushforward_isQuasicoherent C.immersion B
  let G := extendedGraph C.immersion A O φ.hom
  let pA : G ⟶ A := extendedGraphFst C.immersion A O φ.hom
  let pO : G ⟶ O := extendedGraphSnd C.immersion A O φ.hom
  letI : G.IsFinitePresentation :=
    extendedGraph_isFinitePresentation C.immersion A O φ.hom
  letI : (kernel pA).IsFinitePresentation :=
    Submission.Coherence.isFinitePresentation_kernel_of_source pA
  letI : (cokernel pA).IsFinitePresentation :=
    Submission.Coherence.isFinitePresentation_cokernel pA
  letI : (kernel pO).IsFinitePresentation :=
    Submission.Coherence.isFinitePresentation_kernel_of_source pO
  letI : (cokernel pO).IsFinitePresentation :=
    Submission.Coherence.isFinitePresentation_cokernel pO
  haveI hpA :
      IsIso ((Scheme.Modules.restrictFunctor C.immersion).map pA) :=
    restrict_extendedGraphFst_isIso C.immersion A O φ.hom
  have hsA :=
    stalkSupport_ssubset_univ_kernel_cokernel_of_open_isIso
      C.immersion C.generic C.maps_generic pA
  have hG : Submission.ProperDevissage.Good g G :=
    good_source_of_good_target_kernel_cokernel g pA hAgood
      (hsmall (kernel pA) hsA.1)
      (hsmall (cokernel pA) hsA.2)
  haveI hpO :
      IsIso ((Scheme.Modules.restrictFunctor C.immersion).map pO) :=
    restrict_extendedGraphSnd_isIso C.immersion A O φ.hom
  have hsO :=
    stalkSupport_ssubset_univ_kernel_cokernel_of_open_isIso
      C.immersion C.generic C.maps_generic pO
  exact
    good_target_of_good_source_kernel_cokernel g pO hG
      (hsmall (kernel pO) hsO.1)
      (hsmall (cokernel pO) hsO.2)

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 750000 in
/-- Direct image from the common dense affine open is quasicoherent. -/
theorem commonOpen_pushforward_isQuasicoherent
    {Y : Scheme.{0}} [IsIntegral Y] [CompactSpace Y]
    [IsSeparated (terminal.from Y)]
    (M : (Submission.Chow.finiteAffineCommonOpen (X := Y) :
      Scheme).Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward
      (Submission.Chow.finiteAffineCommonOpen (X := Y) : Y.Opens).ι).obj
        M).IsQuasicoherent := by
  let U := Submission.Chow.finiteAffineCommonOpen (X := Y)
  let j := (U : Y.Opens).ι
  let N := (Scheme.Modules.pushforward j).obj M
  let 𝒰 := Submission.Chow.finiteAffineCover (X := Y)
  let V : 𝒰.I₀ → Y.affineOpens := fun i =>
    ⟨(𝒰.f i).opensRange, isAffineOpen_opensRange (𝒰.f i)⟩
  letI : IsAffine (U : Scheme) :=
    finiteAffineCommonOpen_isAffine (Y := Y)
  have hUV (i : 𝒰.I₀) : U ≤ (V i).1 := by
    dsimp [U, V]
    exact iInf_le _ i
  have hpre (i : 𝒰.I₀) : j ⁻¹ᵁ (V i).1 = ⊤ := by
    ext x
    simp only [Scheme.Hom.mem_preimage, SetLike.mem_coe, Opens.mem_top,
      iff_true]
    exact hUV i x.2
  letI (i : 𝒰.I₀) :
      IsAffine (j ⁻¹ᵁ (V i).1 : Scheme) := by
    rw [hpre i]
    exact isAffineOpen_top (U : Scheme)
  letI (i : 𝒰.I₀) : IsAffine ((V i).1 : Scheme) :=
    (V i).2
  letI (i : 𝒰.I₀) :
      ((Scheme.Modules.restrictFunctor (V i).1.ι).obj N).IsQuasicoherent := by
    have hlocal :
        ((Scheme.Modules.pushforward (j ∣_ (V i).1)).obj
          ((Scheme.Modules.restrictFunctor
            (j ⁻¹ᵁ (V i).1).ι).obj M)).IsQuasicoherent :=
      affine_pushforward_isQuasicoherent
        (j ∣_ (V i).1)
        ((Scheme.Modules.restrictFunctor (j ⁻¹ᵁ (V i).1).ι).obj M)
    let e :=
      (Submission.ModuleBeckChevalley.pushforwardRestrictIso
        j (V i).1).app M
    exact
      (SheafOfModules.isQuasicoherent
        ((V i).1 : Scheme).ringCatSheaf).prop_of_iso e.symm hlocal
  letI (i : 𝒰.I₀) : (N.over (V i).1).IsQuasicoherent :=
    (presentationOverOfRestrict N (V i)).isQuasicoherent
  apply SheafOfModules.IsQuasicoherent.of_coversTop N
    (fun i => (V i).1)
  rw [Opens.coversTop_iff, IsOpenCover]
  exact 𝒰.iSup_opensRange

end

end Submission.ProperDevissage
