import Submission.ProperSupportDevissage
import Submission.ProperSupport

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits

namespace Submission.ProperDevissage

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

theorem stalkSupport_biprod_subset
    {Y : Scheme.{0}} (M N : Y.Modules) :
    Submission.ProperSupport.stalkSupport (M ⊞ N) ⊆
      Submission.ProperSupport.stalkSupport M ∪
        Submission.ProperSupport.stalkSupport N := by
  intro x hx
  contrapose! hx
  have hxM : x ∉ Submission.ProperSupport.stalkSupport M :=
    fun h => hx (Or.inl h)
  have hxN : x ∉ Submission.ProperSupport.stalkSupport N :=
    fun h => hx (Or.inr h)
  let F₀ := SheafOfModules.toSheaf Y.ringCatSheaf
  let F₁ :=
    TopCat.Sheaf.forget AddCommGrpCat Y.toTopCat ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat x
  let F := F₀ ⋙ F₁
  have hM : IsZero (F.obj M) :=
    AddCommGrpCat.isZero_iff_subsingleton.mpr
      (not_nontrivial_iff_subsingleton.mp hxM)
  have hN : IsZero (F.obj N) :=
    AddCommGrpCat.isZero_iff_subsingleton.mpr
      (not_nontrivial_iff_subsingleton.mp hxN)
  letI : F₀.Additive := {}
  letI : F₁.Additive := by infer_instance
  letI hFadd : F.Additive :=
    { map_add := by
        intro A B f g
        change F₁.map (F₀.map (f + g)) =
          F₁.map (F₀.map f) + F₁.map (F₀.map g)
        rw [F₀.map_add]
        exact F₁.map_add }
  let a := F.map (biprod.fst : M ⊞ N ⟶ M)
  let b := F.map (biprod.inl : M ⟶ M ⊞ N)
  let c := F.map (biprod.snd : M ⊞ N ⟶ N)
  let d := F.map (biprod.inr : N ⟶ M ⊞ N)
  have ha : a = 0 := hM.eq_of_tgt a 0
  have hc : c = 0 := hN.eq_of_tgt c 0
  have hzero : IsZero (F.obj (M ⊞ N)) :=
    (IsZero.iff_id_eq_zero _).mpr <| by
      rw [← F.map_id, ← biprod.total, F.map_add, F.map_comp, F.map_comp]
      change a ≫ b + c ≫ d = 0
      rw [ha, hc]
      simp
  exact
    not_nontrivial_iff_subsingleton.mpr
      (AddCommGrpCat.isZero_iff_subsingleton.mp hzero)

theorem good_of_empty_stalkSupport
    {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of ℚ))
    (M : Y.Modules)
    (hM : Submission.ProperSupport.stalkSupport M = ∅) :
    Submission.ProperDevissage.Good g M := by
  have hzero : IsZero M.sheaf := by
    apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero M.sheaf).mpr
    intro y
    apply AddCommGrpCat.isZero_iff_subsingleton.mpr
    exact not_nontrivial_iff_subsingleton.mp <| by
      intro hy
      have : y ∈ Submission.ProperSupport.stalkSupport M := hy
      simp only [hM, Set.mem_empty_iff_false] at this
  intro n
  letI := Submission.sheafCohomologyModule g M n
  letI : Subsingleton (M.sheaf.H n) :=
    Sheaf.subsingleton_H_of_isZero hzero n
  infer_instance

private theorem mem_stalkSupport_of_restrict_iso
    {S Y : Scheme.{0}} (j : S ⟶ Y) [IsOpenImmersion j]
    (s : S) (M : Y.Modules) (N : S.Modules)
    (e : (Scheme.Modules.restrictFunctor j).obj M ≅ N)
    [Nontrivial (N.presheaf.stalk s)] :
    j s ∈ Submission.ProperSupport.stalkSupport M := by
  let F :=
    Scheme.Modules.toPresheaf S ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat s
  let eStalk := F.mapIso e
  letI : Nontrivial (F.obj N) := by
    change Nontrivial (N.presheaf.stalk s)
    infer_instance
  have hRestrict : Nontrivial
      (F.obj ((Scheme.Modules.restrictFunctor j).obj M)) :=
    eStalk.symm.addCommGroupIsoToAddEquiv.injective.nontrivial
  letI : Nontrivial
      (((Scheme.Modules.restrictFunctor j).obj M).presheaf.stalk s) := by
    exact hRestrict
  let eRestrict := (Scheme.Modules.restrictStalkNatIso j s).app M
  letI : Nontrivial
      ((Scheme.Modules.restrictFunctor j ⋙
        Scheme.Modules.toPresheaf S ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat s).obj M) := by
    exact hRestrict
  have hM : Nontrivial
      ((Scheme.Modules.toPresheaf Y ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat (j s)).obj M) :=
    eRestrict.addCommGroupIsoToAddEquiv.injective.nontrivial
  exact hM

private theorem not_mem_stalkSupport_of_restrict_iso_isZero
    {S Y : Scheme.{0}} (j : S ⟶ Y) [IsOpenImmersion j]
    (s : S) (M : Y.Modules) (N : S.Modules)
    (e : (Scheme.Modules.restrictFunctor j).obj M ≅ N)
    (hN : IsZero N) :
    j s ∉ Submission.ProperSupport.stalkSupport M := by
  let F :=
    Scheme.Modules.toPresheaf S ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat s
  let eStalk := F.mapIso e
  have hNStalk : IsZero (N.presheaf.stalk s) :=
    F.map_isZero hN
  have hRestrict :
      IsZero
        (((Scheme.Modules.restrictFunctor j).obj M).presheaf.stalk s) :=
    hNStalk.of_iso eStalk
  let eRestrict := (Scheme.Modules.restrictStalkNatIso j s).app M
  have hMStalk : IsZero (M.presheaf.stalk (j s)) :=
    hRestrict.of_iso eRestrict.symm
  exact not_nontrivial_iff_subsingleton.mpr
    (AddCommGrpCat.isZero_iff_subsingleton.mp hMStalk)

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 750000 in
theorem good_of_local_iso_under_support
    {S Y : Scheme.{0}} [IsNoetherian Y]
    (g : Y ⟶ Spec (CommRingCat.of ℚ)) [IsProper g]
    (j : S ⟶ Y) [IsOpenImmersion j] [IsAffine S]
    (s : S) (y : Y) (hsy : j s = y)
    (Z : Set Y) (hy : y ∈ Z)
    (A B : Y.Modules)
    [A.IsFinitePresentation] [B.IsFinitePresentation]
    (hAZ : Submission.ProperSupport.stalkSupport A ⊆ Z)
    (hBZ : Submission.ProperSupport.stalkSupport B ⊆ Z)
    (e : (Scheme.Modules.restrictFunctor j).obj A ≅
      (Scheme.Modules.restrictFunctor j).obj B)
    (hA : Submission.ProperDevissage.Good g A)
    (hsmall : ∀ (N : Y.Modules), [N.IsFinitePresentation] →
      Submission.ProperSupport.stalkSupport N ⊂ Z →
        Submission.ProperDevissage.Good g N) :
    Submission.ProperDevissage.Good g B := by
  letI : IsSeparated (terminal.from Y) := by
    rw [← show g ≫ terminal.from (Spec (CommRingCat.of ℚ)) =
      terminal.from Y from terminal.hom_ext _ _]
    infer_instance
  let φ := e.hom
  let B₀ := (Scheme.Modules.restrictFunctor j).obj B
  letI : B₀.IsQuasicoherent := inferInstance
  letI :
      ((Scheme.Modules.pushforward j).obj B₀).IsQuasicoherent :=
    affineOpen_pushforward_isQuasicoherent j B₀
  let G := extendedGraph j A B φ
  let pA : G ⟶ A := extendedGraphFst j A B φ
  let pB : G ⟶ B := extendedGraphSnd j A B φ
  letI : G.IsFinitePresentation :=
    extendedGraph_isFinitePresentation j A B φ
  letI : (kernel pA).IsFinitePresentation :=
    Submission.Coherence.isFinitePresentation_kernel_of_source pA
  letI : (cokernel pA).IsFinitePresentation :=
    Submission.Coherence.isFinitePresentation_cokernel pA
  letI : (kernel pB).IsFinitePresentation :=
    Submission.Coherence.isFinitePresentation_kernel_of_source pB
  letI : (cokernel pB).IsFinitePresentation :=
    Submission.Coherence.isFinitePresentation_cokernel pB
  have hGZ : Submission.ProperSupport.stalkSupport G ⊆ Z :=
    (stalkSupport_kernel_subset (extendedGraphMap j A B φ)).trans <|
      (stalkSupport_biprod_subset A B).trans
        (Set.union_subset hAZ hBZ)
  haveI hpA :
      IsIso ((Scheme.Modules.restrictFunctor j).map pA) :=
    restrict_extendedGraphFst_isIso j A B φ
  have hsA :=
    stalkSupport_ssubset_kernel_cokernel_of_open_isIso
      j s y hsy pA Z hy hGZ hAZ
  have hG : Submission.ProperDevissage.Good g G :=
    good_source_of_good_target_kernel_cokernel g pA hA
      (hsmall (kernel pA) hsA.1)
      (hsmall (cokernel pA) hsA.2)
  haveI hpB :
      IsIso ((Scheme.Modules.restrictFunctor j).map pB) :=
    restrict_extendedGraphSnd_isIso j A B φ
  have hsB :=
    stalkSupport_ssubset_kernel_cokernel_of_open_isIso
      j s y hsy pB Z hy hGZ hBZ
  exact
    good_target_of_good_source_kernel_cokernel g pB hG
      (hsmall (kernel pB) hsB.1)
      (hsmall (cokernel pB) hsB.2)

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 750000 in
theorem good_of_local_shortExact
    {S Y : Scheme.{0}} [IsLocallyNoetherian Y]
    [CompactSpace Y] [IsSeparated (terminal.from Y)]
    (g : Y ⟶ Spec (CommRingCat.of ℚ))
    (j : S ⟶ Y) [IsOpenImmersion j] [IsAffine S]
    (K : Y.Modules) [K.IsFinitePresentation]
    (T : ShortComplex S.Modules) (hT : T.ShortExact)
    [T.X₁.IsFinitePresentation] [T.X₂.IsFinitePresentation]
    [T.X₃.IsFinitePresentation]
    (e₂ : (Scheme.Modules.restrictFunctor j).obj K ≅ T.X₂)
    (Z : Set Y)
    (hKZ : Submission.ProperSupport.stalkSupport K ⊆ Z)
    (h₁ : ∀ (L : Y.Modules), [L.IsFinitePresentation] →
      Submission.ProperSupport.stalkSupport L ⊆ Z →
      ((Scheme.Modules.restrictFunctor j).obj L ≅ T.X₁) →
        Submission.ProperDevissage.Good g L)
    (h₃ : ∀ (Q : Y.Modules), [Q.IsFinitePresentation] →
      Submission.ProperSupport.stalkSupport Q ⊆ Z →
      ((Scheme.Modules.restrictFunctor j).obj Q ≅ T.X₃) →
        Submission.ProperDevissage.Good g Q) :
    Submission.ProperDevissage.Good g K := by
  let F := Scheme.Modules.restrictFunctor j
  let adj := Scheme.Modules.restrictAdjunction j
  let q : F.obj K ⟶ T.X₃ := e₂.hom ≫ T.g
  let u : K ⟶ (Scheme.Modules.pushforward j).obj T.X₃ :=
    adj.homEquiv K T.X₃ q
  let L := kernel u
  let Q := cokernel (kernel.ι u)
  letI :
      ((Scheme.Modules.pushforward j).obj T.X₃).IsQuasicoherent :=
    affineOpen_pushforward_isQuasicoherent j T.X₃
  letI : L.IsFinitePresentation :=
    Submission.Coherence.isFinitePresentation_kernel_of_source u
  letI : Q.IsFinitePresentation :=
    Submission.Coherence.isFinitePresentation_cokernel (kernel.ι u)
  letI : PreservesLimit (parallelPair u 0) F :=
    Submission.Coherence.restrictPreservesKernel j u
  let c : F.obj ((Scheme.Modules.pushforward j).obj T.X₃) ≅ T.X₃ :=
    (Scheme.Modules.restrictFunctorAdjCounitIso j).app T.X₃
  have hu : F.map u ≫ c.hom = e₂.hom ≫ T.g := by
    dsimp only [u, c, q]
    change F.map (adj.homEquiv K T.X₃ q) ≫ adj.counit.app T.X₃ = q
    exact (adj.homEquiv K T.X₃).symm_apply_apply q
  let eFK : F.obj L ≅ kernel (F.map u) :=
    PreservesKernel.iso F u
  let eMapK : kernel (F.map u) ≅ kernel T.g :=
    kernel.mapIso (f := F.map u) T.g e₂ c hu
  let eShortK : kernel T.g ≅ T.X₁ :=
    IsLimit.conePointUniqueUpToIso (limit.isLimit _) hT.fIsKernel
  let eL : F.obj L ≅ T.X₁ :=
    eFK ≪≫ eMapK ≪≫ eShortK
  have hι :
      F.map (kernel.ι u) ≫ e₂.hom = eL.hom ≫ T.f := by
    have hFK :
        eFK.hom ≫ kernel.ι (F.map u) =
          F.map (kernel.ι u) := by
      exact kernelComparison_comp_ι u F
    have hMap :
        eMapK.hom ≫ kernel.ι T.g =
          kernel.ι (F.map u) ≫ e₂.hom := by
      simp [eMapK]
    have hShort :
        eShortK.hom ≫ T.f = kernel.ι T.g := by
      exact IsLimit.conePointUniqueUpToIso_hom_comp
        (limit.isLimit _) hT.fIsKernel WalkingParallelPair.zero
    calc
      F.map (kernel.ι u) ≫ e₂.hom =
          (eFK.hom ≫ kernel.ι (F.map u)) ≫ e₂.hom := by
            rw [hFK]
      _ = eFK.hom ≫ (kernel.ι (F.map u) ≫ e₂.hom) :=
        Category.assoc _ _ _
      _ = eFK.hom ≫ (eMapK.hom ≫ kernel.ι T.g) := by rw [hMap]
      _ = (eFK.hom ≫ eMapK.hom) ≫ kernel.ι T.g :=
        (Category.assoc _ _ _).symm
      _ = (eFK.hom ≫ eMapK.hom) ≫ (eShortK.hom ≫ T.f) := by
        rw [hShort]
      _ = eL.hom ≫ T.f := by
        simp only [eL, Iso.trans_hom, Category.assoc]
  let eFQ : F.obj Q ≅ cokernel (F.map (kernel.ι u)) :=
    PreservesCokernel.iso F (kernel.ι u)
  let eMapQ : cokernel (F.map (kernel.ι u)) ≅ cokernel T.f :=
    cokernel.mapIso (f := F.map (kernel.ι u)) T.f eL e₂ hι
  let eShortQ : cokernel T.f ≅ T.X₃ :=
    IsColimit.coconePointUniqueUpToIso
      (colimit.isColimit _) hT.gIsCokernel
  let eQ : F.obj Q ≅ T.X₃ :=
    eFQ ≪≫ eMapQ ≪≫ eShortQ
  have hLZ : Submission.ProperSupport.stalkSupport L ⊆ Z :=
    (stalkSupport_kernel_subset u).trans hKZ
  have hQZ : Submission.ProperSupport.stalkSupport Q ⊆ Z :=
    (stalkSupport_cokernel_subset (kernel.ι u)).trans hKZ
  have hL : Submission.ProperDevissage.Good g L :=
    h₁ L hLZ eL
  have hQ : Submission.ProperDevissage.Good g Q :=
    h₃ Q hQZ eQ
  let E :=
    ShortComplex.mk (kernel.ι u) (cokernel.π (kernel.ι u))
      (cokernel.condition (kernel.ι u))
  have hE : E.ShortExact := by
    apply ShortComplex.ShortExact.mk'
    · exact ShortComplex.exact_cokernel (kernel.ι u)
    · infer_instance
    · infer_instance
  exact
    Submission.ProperDevissage.good_X₂ g E
      (additiveShortExact_of_shortExact E hE) hL hQ

noncomputable def tildeRestrictScalarsPushforwardIso
    {A B : CommRingCat.{0}} (φ : A ⟶ B) (M : ModuleCat B) :
    (tilde.functor A).obj ((ModuleCat.restrictScalars φ.hom).obj M) ≅
      (Scheme.Modules.pushforward (Spec.map φ)).obj
        ((tilde.functor B).obj M) := by
  let P :=
    (Scheme.Modules.pushforward (Spec.map φ)).obj
      ((tilde.functor B).obj M)
  haveI : IsIso ((tilde.functor B).obj M).fromTildeΓ :=
    AlgebraicGeometry.isIso_fromTildeΓ_iff.mpr
      ⟨M, ⟨Iso.refl _⟩⟩
  let hP : IsIso P.fromTildeΓ :=
    AlgebraicGeometry.isIso_fromTildeΓ_pushforward
      (φ := φ) ((tilde.functor B).obj M)
  let evalA : TopCat.Sheaf (ModuleCat A) (Spec A) ⥤ ModuleCat A :=
    TopCat.Sheaf.forget (ModuleCat A) (Spec A) ⋙
      (evaluation _ _).obj (.op ⊤)
  let eΓ₁ :=
    evalA.mapIso
      ((AlgebraicGeometry.pushforwardCompModulesSpecToSheafIso φ).app
        ((tilde.functor B).obj M))
  let htop : (Spec.map φ) ⁻¹ᵁ (⊤ : (Spec A).Opens) = ⊤ := by simp
  let eTopB :=
    (AlgebraicGeometry.modulesSpecToSheaf.obj
      ((tilde.functor B).obj M)).presheaf.mapIso
        (eqToIso htop.symm).op
  let eTopA := (ModuleCat.restrictScalars φ.hom).mapIso eTopB
  let eΓ :
      (AlgebraicGeometry.moduleSpecΓFunctor (R := A)).obj P ≅
        (ModuleCat.restrictScalars φ.hom).obj
          ((AlgebraicGeometry.moduleSpecΓFunctor (R := B)).obj
            ((tilde.functor B).obj M)) :=
    eΓ₁ ≪≫ eTopA
  let eM :
      (ModuleCat.restrictScalars φ.hom).obj
          ((AlgebraicGeometry.moduleSpecΓFunctor (R := B)).obj
            ((tilde.functor B).obj M)) ≅
        (ModuleCat.restrictScalars φ.hom).obj M :=
    (ModuleCat.restrictScalars φ.hom).mapIso
      ((tilde.toTildeΓNatIso.app M).symm)
  exact
    (tilde.functor A).mapIso (eΓ ≪≫ eM).symm ≪≫
      @asIso _ _ _ _ P.fromTildeΓ hP

noncomputable def tildeQuotientPushforwardIso
    (R : CommRingCat.{0}) (p : PrimeSpectrum R) :
    (tilde.functor R).obj
        (ModuleCat.of R (R ⧸ p.asIdeal)) ≅
      (Scheme.Modules.pushforward
        (Spec.map
          (CommRingCat.ofHom (Ideal.Quotient.mk p.asIdeal)))).obj
        (SheafOfModules.unit
          (Spec (CommRingCat.of (R ⧸ p.asIdeal))).ringCatSheaf) := by
  let B := CommRingCat.of (R ⧸ p.asIdeal)
  let φ : R ⟶ B :=
    CommRingCat.ofHom (Ideal.Quotient.mk p.asIdeal)
  let M := ModuleCat.of B B
  exact
    tildeRestrictScalarsPushforwardIso φ M ≪≫
      (Scheme.Modules.pushforward (Spec.map φ)).mapIso
        (tildeSelf (R := B))

theorem vanishingIdeal_closure_fromSpec_ideal
    {Y : Scheme.{0}} (U : Y.affineOpens)
    (p : PrimeSpectrum Γ(Y, U.1)) :
    (Scheme.IdealSheafData.vanishingIdeal (X := Y)
      (Closeds.closure {U.2.fromSpec p})).ideal U =
        p.asIdeal := by
  change PrimeSpectrum.vanishingIdeal
      (U.2.fromSpec ⁻¹' closure {U.2.fromSpec p}) =
    p.asIdeal
  let f := U.2.fromSpec
  have hclosure :
      f ⁻¹' closure ({f p} : Set Y) =
        closure (f ⁻¹' ({f p} : Set Y)) :=
    f.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      f.continuous _
  change PrimeSpectrum.vanishingIdeal
      (f ⁻¹' closure ({f p} : Set Y)) = p.asIdeal
  have hpre :
      f ⁻¹' ({f p} : Set Y) = {p} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact f.isOpenEmbedding.injective.eq_iff
  calc
    PrimeSpectrum.vanishingIdeal
        (f ⁻¹' closure ({f p} : Set Y)) =
        PrimeSpectrum.vanishingIdeal
          (closure (f ⁻¹' ({f p} : Set Y))) :=
      congrArg PrimeSpectrum.vanishingIdeal hclosure
    _ = PrimeSpectrum.vanishingIdeal (closure ({p} : Set _)) :=
      congrArg (fun t => PrimeSpectrum.vanishingIdeal (closure t)) hpre
    _ = p.asIdeal := by
      rw [PrimeSpectrum.vanishingIdeal_closure,
        PrimeSpectrum.vanishingIdeal_singleton]

set_option maxHeartbeats 3000000 in
noncomputable def restrictPushforwardSubschemeUnitIso
    {Y : Scheme.{0}} [IsLocallyNoetherian Y]
    (I : Scheme.IdealSheafData Y) (U : Y.affineOpens) :
    (Scheme.Modules.restrictFunctor U.2.fromSpec).obj
        ((Scheme.Modules.pushforward I.subschemeι).obj
          (SheafOfModules.unit I.subscheme.ringCatSheaf)) ≅
      (tilde.functor Γ(Y, U.1)).obj
        (ModuleCat.of Γ(Y, U.1) (Γ(Y, U.1) ⧸ I.ideal U)) := by
  let R := Γ(Y, U.1)
  let j := U.2.fromSpec
  let O : I.subscheme.Modules :=
    SheafOfModules.unit I.subscheme.ringCatSheaf
  let A : Y.Modules :=
    (Scheme.Modules.pushforward I.subschemeι).obj O
  let N : (Spec R).Modules :=
    (Scheme.Modules.restrictFunctor j).obj A
  letI : IsLocallyNoetherian I.subscheme := by
    rw [isLocallyNoetherian_iff_of_affine_openCover I.subschemeCover.openCover]
    intro V
    let V' : Y.affineOpens := V
    letI : IsNoetherianRing Γ(Y, V') :=
      IsLocallyNoetherian.component_noetherian V'
    exact isNoetherianRing_of_ringEquiv
      (Γ(Y, V') ⧸ I.ideal V')
      (Scheme.ΓSpecIso
        (CommRingCat.of (Γ(Y, V') ⧸
          I.ideal V'))).commRingCatIsoToRingEquiv.symm
  letI : O.IsFinitePresentation := unit_isFinitePresentation
  letI : A.IsFinitePresentation :=
    Submission.ProjectiveMorphisms.closedImmersion_isFinitePresentation
      I.subschemeι O
  letI : N.IsFinitePresentation :=
    Submission.ProjectiveMorphisms.restrict_isFinitePresentation j A
  letI : N.IsQuasicoherent := inferInstance
  let hN : IsIso N.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  have hopen : j ''ᵁ (⊤ : (Spec R).Opens) = U.1 := by
    rw [Scheme.Hom.image_top_eq_opensRange, U.2.opensRange_fromSpec]
  letI : IsIso (j.app U.1) :=
    j.isIso_app U.1 (by simp [j])
  have hcoeff :
      (j.appIso (⊤ : (Spec R).Opens)).inv ≫
          Y.presheaf.map (eqToHom hopen.symm).op =
        (Scheme.ΓSpecIso R).hom := by
    apply (cancel_mono (j.app U.1)).1
    rw [Category.assoc, U.2.ΓSpecIso_hom_fromSpec_app]
    rw [j.naturality]
    simp
    rw [← Functor.map_comp]
    congr 1
  let eOpen :=
    A.presheaf.mapIso (eqToIso hopen.symm).op
  let eSubAdd :=
    (forget₂ CommRingCat RingCat ⋙
      forget₂ RingCat AddCommGrpCat).mapIso
        (I.subschemeObjIso U)
  let eΓ :
      (moduleSpecΓFunctor (R := R)).obj N ≅
        ModuleCat.of R (R ⧸ I.ideal U) := by
    refine ModuleCat.isoMk (eOpen ≪≫ eSubAdd) ?_
    intro r
    ext x
    change Γ(A, j ''ᵁ (⊤ : (Spec R).Opens)) at x
    change
      Ideal.Quotient.mk (I.ideal U) r *
          (I.subschemeObjIso U).hom
            (A.presheaf.map (eqToHom hopen.symm).op x) =
        (I.subschemeObjIso U).hom
          (A.presheaf.map (eqToHom hopen.symm).op
            ((j.appIso (⊤ : (Spec R).Opens)).inv
                  ((Scheme.ΓSpecIso R).inv r) • x))
    rw [A.map_smul]
    let y : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U.1) :=
      A.presheaf.map (eqToHom hopen.symm).op x
    change
      Ideal.Quotient.mk (I.ideal U) r *
          (I.subschemeObjIso U).hom y =
        (I.subschemeObjIso U).hom
          (I.subschemeι.app U
              (Y.presheaf.map (eqToHom hopen.symm).op
                ((j.appIso (⊤ : (Spec R).Opens)).inv
                  ((Scheme.ΓSpecIso R).inv r))) * y)
    rw [map_mul]
    rw [Scheme.IdealSheafData.subschemeι_app]
    simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
    congr 1
    exact congrArg (Ideal.Quotient.mk (I.ideal U)) <| by
      calc
        r = (Scheme.ΓSpecIso R).hom
            ((Scheme.ΓSpecIso R).inv r) :=
          (Iso.inv_hom_id_apply (Scheme.ΓSpecIso R) r).symm
        _ = _ :=
          (ConcreteCategory.congr_hom hcoeff
            ((Scheme.ΓSpecIso R).inv r)).symm
  exact
    (@asIso _ _ _ _ N.fromTildeΓ hN).symm ≪≫
      (tilde.functor R).mapIso eΓ

noncomputable def primeClosureLocalIso
    {Y : Scheme.{0}} [IsLocallyNoetherian Y]
    (U : Y.affineOpens) (p : PrimeSpectrum Γ(Y, U.1)) :
    let I := Scheme.IdealSheafData.vanishingIdeal (X := Y)
      (Closeds.closure {U.2.fromSpec p})
    (Scheme.Modules.restrictFunctor U.2.fromSpec).obj
        ((Scheme.Modules.pushforward I.subschemeι).obj
          (SheafOfModules.unit I.subscheme.ringCatSheaf)) ≅
      (tilde.functor Γ(Y, U.1)).obj
        (ModuleCat.of Γ(Y, U.1) (Γ(Y, U.1) ⧸ p.asIdeal)) := by
  dsimp only
  let I := Scheme.IdealSheafData.vanishingIdeal (X := Y)
    (Closeds.closure {U.2.fromSpec p})
  have hI : I.ideal U = p.asIdeal :=
    vanishingIdeal_closure_fromSpec_ideal U p
  let eQ :
      ModuleCat.of Γ(Y, U.1) (Γ(Y, U.1) ⧸ I.ideal U) ≅
        ModuleCat.of Γ(Y, U.1) (Γ(Y, U.1) ⧸ p.asIdeal) :=
    (Ideal.quotientEquivAlgOfEq Γ(Y, U.1) hI).toLinearEquiv.toModuleIso
  exact restrictPushforwardSubschemeUnitIso I U ≪≫
    (tilde.functor Γ(Y, U.1)).mapIso eQ

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 12000 in
theorem good_of_isProper
    {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of ℚ)) [IsProper g]
    (M : Y.Modules) [M.IsFinitePresentation] :
    Submission.ProperDevissage.Good g M := by
  letI : IsNoetherian Y :=
    Submission.isNoetherian_of_isProper_toSpec_rat g
  letI : IsSeparated (terminal.from Y) := by
    rw [← show g ≫ terminal.from (Spec (CommRingCat.of ℚ)) =
      terminal.from Y from terminal.hom_ext _ _]
    infer_instance
  let ZM : Closeds Y :=
    ⟨Submission.ProperSupport.stalkSupport M,
      isClosed_stalkSupport M⟩
  let C : Closeds Y → Prop := fun Z =>
    ∀ (K : Y.Modules), [K.IsFinitePresentation] →
      Submission.ProperSupport.stalkSupport K ⊆ (Z : Set Y) →
        Submission.ProperDevissage.Good g K
  suffices h : C ZM by
    exact h M (by rfl)
  apply wellFounded_lt.induction ZM
  intro Z ih K _ hKZ
  by_cases hKempty :
      Submission.ProperSupport.stalkSupport K = ∅
  · exact good_of_empty_stalkSupport g K hKempty
  obtain ⟨y, hyK⟩ :=
    Set.nonempty_iff_ne_empty.mpr hKempty
  have hyZ : y ∈ (Z : Set Y) := hKZ hyK
  obtain ⟨_, ⟨U₀, hUaff, rfl⟩, hyU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ y) isOpen_univ
  let U : Y.affineOpens := ⟨U₀, hUaff⟩
  let R := Γ(Y, U.1)
  letI : IsNoetherianRing R :=
    IsLocallyNoetherian.component_noetherian U
  let j : Spec R ⟶ Y := U.2.fromSpec
  obtain ⟨p, hp⟩ : ∃ p : Spec R, j p = y := by
    have hyRange : y ∈ Set.range j := by
      rw [show Set.range j = (U.1 : Set Y) by
        exact U.2.range_fromSpec]
      exact hyU
    exact hyRange
  have hsmall :
      ∀ (N : Y.Modules), [N.IsFinitePresentation] →
        Submission.ProperSupport.stalkSupport N ⊂ (Z : Set Y) →
          Submission.ProperDevissage.Good g N := by
    intro N _ hNZ
    let ZN : Closeds Y :=
      ⟨Submission.ProperSupport.stalkSupport N,
        isClosed_stalkSupport N⟩
    exact ih ZN hNZ N (by rfl)
  let P : (Spec R).Modules → Prop := fun N =>
    ∀ (L : Y.Modules), [L.IsFinitePresentation] →
      Submission.ProperSupport.stalkSupport L ⊆ (Z : Set Y) →
      ((Scheme.Modules.restrictFunctor j).obj L ≅ N) →
        Submission.ProperDevissage.Good g L
  have hiso : ∀ {A B : (Spec R).Modules} (_ : A ≅ B),
      P A ↔ P B := by
    intro A B e
    constructor
    · intro hA L _ hLZ eL
      exact hA L hLZ (eL ≪≫ e.symm)
    · intro hB L _ hLZ eL
      exact hB L hLZ (eL ≪≫ e)
  have hzero : ∀ N : ModuleCat R, [Subsingleton N] →
      P ((tilde.functor R).obj N) := by
    intro N _ L _ hLZ eL
    have hNzero : IsZero N :=
      ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    have htildeZero : IsZero ((tilde.functor R).obj N) :=
      (tilde.functor R).map_isZero hNzero
    have hyNot :
        y ∉ Submission.ProperSupport.stalkSupport L := by
      rw [← hp]
      exact not_mem_stalkSupport_of_restrict_iso_isZero
        j p L ((tilde.functor R).obj N) eL htildeZero
    apply hsmall L
    rw [Set.ssubset_iff_subset_ne]
    refine ⟨hLZ, ?_⟩
    intro hEq
    exact hyNot (by simpa only [hEq] using hyZ)
  have hprime : ∀ q : PrimeSpectrum R,
      P ((tilde.functor R).obj
        (ModuleCat.of R (R ⧸ q.asIdeal))) := by
    intro q L _ hLZ eL
    have hqModule :
        q ∈ Module.support R (R ⧸ q.asIdeal) := by
      rw [Module.support_eq_zeroLocus,
        Ideal.annihilator_quotient]
      exact (PrimeSpectrum.mem_zeroLocus _ _).mpr le_rfl
    let Q : ModuleCat R :=
      ModuleCat.of R (R ⧸ q.asIdeal)
    letI : Nontrivial
        (((tilde.functor R).obj Q).presheaf.stalk q) :=
      (Submission.ProperSupport.mem_support_iff_tilde_stalk_nontrivial
        Q q).mp hqModule
    have hqy :
        j q ∈ Submission.ProperSupport.stalkSupport L :=
      mem_stalkSupport_of_restrict_iso j q L
        ((tilde.functor R).obj Q) eL
    have hqyZ : j q ∈ (Z : Set Y) := hLZ hqy
    let Zq : Closeds Y := Closeds.closure {j q}
    let I := Scheme.IdealSheafData.vanishingIdeal (X := Y) Zq
    let S := I.subscheme
    let i : S ⟶ Y := I.subschemeι
    letI : IsIntegral S :=
      vanishingIdeal_subscheme_isIntegral Zq
        isIrreducible_singleton.closure
    letI : IsNoetherian S :=
      Submission.isNoetherian_of_isProper i
    have hZqZ : Zq ≤ Z := by
      apply Closeds.closure_le.mpr
      simpa only [Set.singleton_subset_iff] using hqyZ
    have hiRange : Set.range i = (Zq : Set Y) := by
      rw [I.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]
    have hunit :
        Submission.ProperDevissage.Good (i ≫ g)
          (SheafOfModules.unit S.ringCatSheaf) := by
      apply good_unit_of_strict_support (i ≫ g)
      intro N _ hNs
      let PN := (Scheme.Modules.pushforward i).obj N
      letI : PN.IsFinitePresentation :=
        Submission.ProjectiveMorphisms.closedImmersion_isFinitePresentation
          i N
      have hPNsub :
          Submission.ProperSupport.stalkSupport PN ⊆ (Z : Set Y) := by
        rw [stalkSupport_pushforward_closedImmersion i N]
        exact (Set.image_subset_range i
          (Submission.ProperSupport.stalkSupport N)).trans <|
            hiRange.le.trans hZqZ
      obtain ⟨x, hx⟩ :=
        (Set.ne_univ_iff_exists_notMem
          (Submission.ProperSupport.stalkSupport N)).mp
          (Set.ssubset_univ_iff.mp hNs)
      have hixZ : i x ∈ (Z : Set Y) :=
        hZqZ ((Set.ext_iff.mp hiRange (i x)).mp
          (Set.mem_range_self x))
      have hixNot :
          i x ∉ Submission.ProperSupport.stalkSupport PN := by
        rw [stalkSupport_pushforward_closedImmersion i N]
        rintro ⟨x', hx', hxx'⟩
        exact hx (i.isClosedEmbedding.injective hxx' ▸ hx')
      have hPNstrict :
          Submission.ProperSupport.stalkSupport PN ⊂ (Z : Set Y) := by
        rw [Set.ssubset_iff_subset_ne]
        refine ⟨hPNsub, ?_⟩
        intro hEq
        exact hixNot (by simpa only [hEq] using hixZ)
      have hPNgood : Submission.ProperDevissage.Good g PN :=
        hsmall PN hPNstrict
      exact
        (good_pushforward_iff_of_closedImmersion i g N).mpr hPNgood
    let O : S.Modules := SheafOfModules.unit S.ringCatSheaf
    let A : Y.Modules := (Scheme.Modules.pushforward i).obj O
    letI : O.IsFinitePresentation := unit_isFinitePresentation
    letI : A.IsFinitePresentation :=
      Submission.ProjectiveMorphisms.closedImmersion_isFinitePresentation
        i O
    have hAgood : Submission.ProperDevissage.Good g A :=
      (good_pushforward_iff_of_closedImmersion i g O).mp hunit
    have hAZ :
        Submission.ProperSupport.stalkSupport A ⊆ (Z : Set Y) := by
      rw [stalkSupport_pushforward_closedImmersion i O]
      exact (Set.image_subset_range i
        (Submission.ProperSupport.stalkSupport O)).trans <|
          hiRange.le.trans hZqZ
    let eA :
        (Scheme.Modules.restrictFunctor j).obj A ≅
          (tilde.functor R).obj Q :=
      primeClosureLocalIso U q
    let e :
        (Scheme.Modules.restrictFunctor j).obj A ≅
          (Scheme.Modules.restrictFunctor j).obj L :=
      eA ≪≫ eL.symm
    exact good_of_local_iso_under_support
      g j q (j q) rfl Z hqyZ A L hAZ hLZ e hAgood hsmall
  letI : (tilde.functor R).Additive := by infer_instance
  letI : (tilde.functor R).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  have hext : ∀ T : ShortComplex (ModuleCat R),
      (T.map (tilde.functor R)).ShortExact →
      [(T.map (tilde.functor R)).X₁.IsFinitePresentation] →
      [(T.map (tilde.functor R)).X₂.IsFinitePresentation] →
      [(T.map (tilde.functor R)).X₃.IsFinitePresentation] →
      P ((tilde.functor R).obj T.X₁) →
      P ((tilde.functor R).obj T.X₃) →
      P ((tilde.functor R).obj T.X₂) := by
    intro T hT _ _ _ h₁ h₃ L _ hLZ eL
    exact good_of_local_shortExact g j L
      (T.map (tilde.functor R)) hT eL Z hLZ h₁ h₃
  let KU := (Scheme.Modules.restrictFunctor j).obj K
  letI : KU.IsFinitePresentation :=
    Submission.ProjectiveMorphisms.restrict_isFinitePresentation j K
  have hPKU : P KU :=
    Submission.ProperSupport.affine_induction_on_prime_quotients
      P hiso hzero hprime hext KU
  exact hPKU K hKZ (Iso.refl _)

end

end Submission.ProperDevissage
