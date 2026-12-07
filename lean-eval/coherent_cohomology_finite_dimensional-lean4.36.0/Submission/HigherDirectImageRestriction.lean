import Submission.ProjectiveSpace

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Submission.PresheafOfModules

noncomputable section

universe v v₁ v₂ u₁ u₂ u

open CategoryTheory Functor Opposite

variable {C : Type u₁} [Category.{v₁} C]
  {D : Type u₂} [Category.{v₂} D]
  {F G : C ⥤ D}
  {R : Dᵒᵖ ⥤ RingCat.{u}} {S : Cᵒᵖ ⥤ RingCat.{u}}

/-- Pushforwards of presheaves of modules along equal morphisms of presheaves
of rings are naturally isomorphic. -/
noncomputable def pushforwardCongr
    {φ ψ : S ⟶ F.op ⋙ R} (e : φ = ψ) :
    PresheafOfModules.pushforward.{v} φ ≅
      PresheafOfModules.pushforward.{v} ψ :=
  NatIso.ofComponents
    (fun M => PresheafOfModules.isoMk
      (fun U => (ModuleCat.restrictScalarsCongr (by subst e; rfl)).app _)
      (fun {_ _} _ => by subst e; rfl))
    (fun _ => by subst e; rfl)

/-- A natural transformation of indexing functors induces a natural
transformation between the corresponding pushforwards of module presheaves. -/
noncomputable def pushforwardNatTrans
    (φ : S ⟶ G.op ⋙ R) (α : F ⟶ G) :
    PresheafOfModules.pushforward.{v} φ ⟶
      PresheafOfModules.pushforward.{v}
        (φ ≫ Functor.whiskerRight (NatTrans.op α) R) where
  app M :=
    { app := fun U =>
        (ModuleCat.restrictScalars (φ.app U).hom).map
          (M.map (α.app U.unop).op)
      naturality := by
        intro U V i
        ext x
        change
          (M.presheaf.map (G.map i.unop).op ≫
              M.presheaf.map (α.app V.unop).op) x =
            (M.presheaf.map (α.app U.unop).op ≫
              M.presheaf.map (F.map i.unop).op) x
        simp only [← CategoryTheory.Functor.map_comp, ← op_comp,
          α.naturality] }
  naturality := by
    intro M N g
    ext U x
    exact congr($(g.naturality (α.app U.unop).op) x).symm

set_option backward.isDefEq.respectTransparency false in
/-- If `F ⊣ G`, compatible pushforwards of presheaves of modules along `F`
and `G` are adjoint. -/
noncomputable def pushforwardPushforwardAdj
    {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G)
    (φ : S ⟶ F.op ⋙ R)
    (ψ : R ⟶ G.op ⋙ S)
    (H₁ : Functor.whiskerRight (NatTrans.op adj.counit) R =
      ψ ≫ G.op.whiskerLeft φ)
    (H₂ : φ ≫ F.op.whiskerLeft ψ ≫
      Functor.whiskerRight (NatTrans.op adj.unit) S = 𝟙 S) :
    PresheafOfModules.pushforward.{v} φ ⊣
      PresheafOfModules.pushforward.{v} ψ where
  unit :=
    (PresheafOfModules.pushforwardId _).inv ≫
      pushforwardNatTrans (𝟙 _) adj.counit ≫
      (pushforwardCongr (by
        simpa only [Category.id_comp] using H₁)).hom ≫
      (PresheafOfModules.pushforwardComp _ _).inv
  counit :=
    (PresheafOfModules.pushforwardComp _ _).hom ≫
      pushforwardNatTrans _ adj.unit ≫
      (pushforwardCongr (by
        simpa only [Category.assoc] using H₂)).hom ≫
      (PresheafOfModules.pushforwardId _).hom
  left_triangle_components M := by
    ext U x
    change
      (M.presheaf.map (adj.counit.app (F.obj U.unop)).op ≫
          M.presheaf.map (F.map (adj.unit.app U.unop)).op) x = x
    rw [← Functor.map_comp, ← op_comp]
    have h :
        F.map (adj.unit.app U.unop) ≫
            adj.counit.app (F.obj U.unop) =
          𝟙 (F.obj U.unop) := by
      simpa only [Functor.comp_obj, Functor.id_obj] using
        adj.left_triangle_components U.unop
    rw [h]
    let x' : M.presheaf.obj (Opposite.op (F.obj U.unop)) := x
    change
      M.presheaf.map (𝟙 (Opposite.op (F.obj U.unop))) x' = x'
    simpa only [ConcreteCategory.id_apply] using
      ConcreteCategory.congr_hom
        (M.presheaf.map_id (Opposite.op (F.obj U.unop))) x'
  right_triangle_components M := by
    ext U x
    change
      (M.presheaf.map (G.map (adj.counit.app U.unop)).op ≫
          M.presheaf.map (adj.unit.app (G.obj U.unop)).op) x = x
    rw [← Functor.map_comp, ← op_comp]
    have h :
        adj.unit.app (G.obj U.unop) ≫
            G.map (adj.counit.app U.unop) =
          𝟙 (G.obj U.unop) := by
      simpa only [Functor.comp_obj, Functor.id_obj] using
        adj.right_triangle_components U.unop
    rw [h]
    let x' : M.presheaf.obj (Opposite.op (G.obj U.unop)) := x
    change
      M.presheaf.map (𝟙 (Opposite.op (G.obj U.unop))) x' = x'
    simpa only [ConcreteCategory.id_apply] using
      ConcreteCategory.congr_hom
        (M.presheaf.map_id (Opposite.op (G.obj U.unop))) x'

end

end Submission.PresheafOfModules

namespace Submission.HigherDirectImage

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable {X Y : Scheme.{0}}

/-- The morphism of ring-valued presheaves used by explicit restriction along
an open subscheme inclusion. -/
noncomputable def presheafRestrictRingHom (U : Y.Opens) :
    (U : Scheme).ringCatSheaf.obj ⟶
      U.ι.opensFunctor.op ⋙ Y.ringCatSheaf.obj :=
  let α : (U : Scheme).presheaf ⟶ U.ι.opensFunctor.op ⋙ Y.presheaf :=
    { app := fun V => (U.ι.appIso V.unop).inv }
  Functor.whiskerRight α (forget₂ CommRingCat RingCat)

/-- The explicit restriction functor on presheaves of modules along an open
subscheme inclusion. -/
noncomputable def presheafRestrictFunctor (U : Y.Opens) :
    Y.PresheafOfModules ⥤ (U : Scheme).PresheafOfModules :=
  PresheafOfModules.pushforward (presheafRestrictRingHom U)

/-- Explicit restriction of module presheaves is left adjoint to direct image
along an open immersion. -/
noncomputable def presheafRestrictAdjunction (U : Y.Opens) :
    presheafRestrictFunctor U ⊣
      PresheafOfModules.pushforward U.ι.toRingCatSheafHom.hom := by
  let α := presheafRestrictRingHom U
  change PresheafOfModules.pushforward α ⊣
    PresheafOfModules.pushforward U.ι.toRingCatSheafHom.hom
  refine Submission.PresheafOfModules.pushforwardPushforwardAdj
    (by exact U.ι.isOpenEmbedding.isOpenMap.adjunction) α
      U.ι.toRingCatSheafHom.hom ?_ ?_
  · ext V x
    exact congr($((U.ι.app_appIso_inv _).symm).hom x)
  · ext V x
    have h :
        (U.ι.appIso V.unop).inv ≫
            U.ι.app _ ≫
            (U : Scheme).presheaf.map
              (eqToHom (U.ι.preimage_image_eq V.unop).symm).op =
          𝟙 _ := by
      rw [Scheme.Hom.appIso_inv_app_assoc, ← Functor.map_comp,
        ← (U : Scheme).presheaf.map_id]
      rfl
    exact congr($h x)

/-- The explicit open restriction of a module presheaf agrees with Mathlib's
abstract presheaf pullback. -/
noncomputable def presheafRestrictIsoPullback (U : Y.Opens) :
    presheafRestrictFunctor U ≅
      PresheafOfModules.pullback U.ι.toRingCatSheafHom.hom :=
  (presheafRestrictAdjunction U).leftAdjointUniq
    (PresheafOfModules.pullbackPushforwardAdjunction
      U.ι.toRingCatSheafHom.hom)

/-- Cohomology over an ambient open agrees with cohomology of the restricted
module sheaf on the corresponding open subscheme. -/
noncomputable def hPrimeRestrictAddEquiv (M : X.Modules) (n : ℕ)
    (U : X.Opens) :
    M.sheaf.H' n U ≃+ ((Scheme.Modules.restrictFunctor U.ι).obj M).sheaf.H n :=
  (SheafCohomology.hPrimeAddEquivOver
      (Opens.grothendieckTopology X) M.sheaf n U).trans <|
    (Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
      U (M.sheaf.over U) n).trans <|
        Submission.AffineAcyclicity.sheafHCongr
          (Submission.AffineAcyclicity.overSheafEquivRestrict U M) n

lemma overSheafEquivRestrict_naturality {M N : X.Modules}
    (g : M ⟶ N) (U : X.Opens) :
    U.sheafEquivOver.functor.map
          (((Opens.grothendieckTopology X).overPullback
            AddCommGrpCat U).map
              ((SheafOfModules.toSheaf X.ringCatSheaf).map g)) ≫
        (Submission.AffineAcyclicity.overSheafEquivRestrict U N).hom =
      (Submission.AffineAcyclicity.overSheafEquivRestrict U M).hom ≫
        (SheafOfModules.toSheaf (U : Scheme).ringCatSheaf).map
          ((Scheme.Modules.restrictFunctor U.ι).map g) := by
  rfl

/-- The two open subschemes obtained by first restricting a morphism and then
taking a preimage, or by taking the preimage of the image open, are canonically
isomorphic. -/
noncomputable def morphismRestrictPreimageIso (f : X ⟶ Y)
    (U : Y.Opens) (V : (U : Scheme).Opens) :
    ((f ∣_ U) ⁻¹ᵁ V : Scheme) ≅
      (f ⁻¹ᵁ (U.ι ''ᵁ V) : Scheme) :=
  (f ⁻¹ᵁ U).ι.isoImage ((f ∣_ U) ⁻¹ᵁ V) ≪≫
    X.isoOfEq (image_morphismRestrict_preimage f U V)

@[reassoc]
lemma morphismRestrictPreimageIso_hom_ι (f : X ⟶ Y)
    (U : Y.Opens) (V : (U : Scheme).Opens) :
    (morphismRestrictPreimageIso f U V).hom ≫
        (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι =
      ((f ∣_ U) ⁻¹ᵁ V).ι ≫ (f ⁻¹ᵁ U).ι := by
  simp [morphismRestrictPreimageIso]

lemma morphismRestrictPreimageIso_appTop_localSection
    (f : X ⟶ Y) (U : Y.Opens) (V : (U : Scheme).Opens)
    (r : Γ((U : Scheme), V)) :
    (morphismRestrictPreimageIso f U V).hom.appTop
        ((f ⁻¹ᵁ (U.ι ''ᵁ V)).topIso.inv
          (f.appLE (U.ι ''ᵁ V) (f ⁻¹ᵁ (U.ι ''ᵁ V)) le_rfl
            ((U.ι.appIso V).inv r))) =
      ((f ∣_ U) ⁻¹ᵁ V).topIso.inv
        ((f ∣_ U).appLE V ((f ∣_ U) ⁻¹ᵁ V) le_rfl r) := by
  let D := U.ι ''ᵁ V
  let W := f ⁻¹ᵁ D
  let Z := (f ∣_ U) ⁻¹ᵁ V
  let E := morphismRestrictRestrict f U V
  have hw :
      (morphismRestrictPreimageIso f U V).hom ≫ f ∣_ D =
        (f ∣_ U ∣_ V) ≫ (U.ι.isoImage V).hom := by
    change E.hom.left ≫ (Arrow.mk (f ∣_ D)).hom =
      (Arrow.mk (f ∣_ U ∣_ V)).hom ≫ E.hom.right
    exact E.hom.w
  have hD :
      (f ∣_ D).appTop
          (D.topIso.inv ((U.ι.appIso V).inv r)) =
        W.topIso.inv
          (f.appLE D W le_rfl ((U.ι.appIso V).inv r)) := by
    change
      (f ∣_ D).app ⊤
          (D.topIso.inv ((U.ι.appIso V).inv r)) =
        W.topIso.inv
          (f.appLE D W le_rfl ((U.ι.appIso V).inv r))
    have htop := Scheme.Hom.resLE_app_top
      (f := f) (U := D) (V := W) (e := le_rfl)
    have hres := Scheme.Hom.resLE_eq_morphismRestrict
      (f := f) (U := D)
    rw [hres] at htop
    have hx := ConcreteCategory.congr_hom htop
      (D.topIso.inv ((U.ι.appIso V).inv r))
    calc
      (f ∣_ D).app ⊤
          (D.topIso.inv ((U.ι.appIso V).inv r)) =
        (D.topIso.hom ≫ f.appLE D W le_rfl ≫ W.topIso.inv)
          (D.topIso.inv ((U.ι.appIso V).inv r)) := hx
      _ = W.topIso.inv
          (f.appLE D W le_rfl ((U.ι.appIso V).inv r)) := by
            rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
              Iso.inv_hom_id_apply]
  have hV :
      (f ∣_ U ∣_ V).appTop (V.topIso.inv r) =
        Z.topIso.inv ((f ∣_ U).appLE V Z le_rfl r) := by
    let g := f ∣_ U
    change (g ∣_ V).app ⊤ (V.topIso.inv r) =
      Z.topIso.inv (g.appLE V Z le_rfl r)
    have htop := Scheme.Hom.resLE_app_top
      (f := g) (U := V) (V := Z) (e := le_rfl)
    have hres := Scheme.Hom.resLE_eq_morphismRestrict
      (f := g) (U := V)
    rw [hres] at htop
    have hx := ConcreteCategory.congr_hom htop (V.topIso.inv r)
    calc
      (g ∣_ V).app ⊤ (V.topIso.inv r) =
        (V.topIso.hom ≫ g.appLE V Z le_rfl ≫ Z.topIso.inv)
          (V.topIso.inv r) := hx
      _ = Z.topIso.inv (g.appLE V Z le_rfl r) := by
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
          Iso.inv_hom_id_apply]
  have hIso :
      (U.ι.isoImage V).hom.appTop
          (D.topIso.inv ((U.ι.appIso V).inv r)) =
        V.topIso.inv r := by
    change
      (U.ι.isoImage V).hom.app ⊤
          (D.topIso.inv ((U.ι.appIso V).inv r)) =
        V.topIso.inv r
    have eVD : V ≤ U.ι ⁻¹ᵁ D := by
      rw [U.ι.preimage_image_eq]
    have hmap :
        U.ι.resLE D V eVD = (U.ι.isoImage V).hom := by
      apply (cancel_mono D.ι).1
      rw [Scheme.Hom.resLE_comp_ι, Scheme.Hom.isoImage_hom_ι]
    have htop := Scheme.Hom.resLE_app_top
      (f := U.ι) (U := D) (V := V) (e := eVD)
    rw [hmap] at htop
    have hx := ConcreteCategory.congr_hom htop
      (D.topIso.inv ((U.ι.appIso V).inv r))
    have happ :
        U.ι.appLE D V eVD ((U.ι.appIso V).inv r) = r := by
      have he : eVD = (U.ι.preimage_image_eq V).ge :=
        Subsingleton.elim _ _
      rw [he, ← Scheme.Hom.appIso_hom', Iso.inv_hom_id_apply]
    calc
      (U.ι.isoImage V).hom.app ⊤
          (D.topIso.inv ((U.ι.appIso V).inv r)) =
        (D.topIso.hom ≫ U.ι.appLE D V eVD ≫ V.topIso.inv)
          (D.topIso.inv ((U.ι.appIso V).inv r)) := hx
      _ = V.topIso.inv r := by
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
          Iso.inv_hom_id_apply, happ]
  have happ : ((morphismRestrictPreimageIso f U V).hom ≫
        f ∣_ D).appTop =
      ((f ∣_ U ∣_ V) ≫ (U.ι.isoImage V).hom).appTop :=
    congrArg Scheme.Hom.appTop hw
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at happ
  have hr := ConcreteCategory.congr_hom happ
    (D.topIso.inv ((U.ι.appIso V).inv r))
  change
    (morphismRestrictPreimageIso f U V).hom.appTop
        (W.topIso.inv
          (f.appLE D W le_rfl ((U.ι.appIso V).inv r))) =
      Z.topIso.inv ((f ∣_ U).appLE V Z le_rfl r)
  rw [← hD, ← hV, ← hIso]
  simpa only [ConcreteCategory.comp_apply] using hr

/-- Iterated restriction of a module along a restricted morphism agrees with
restriction to the corresponding ambient preimage open. -/
noncomputable def restrictMorphismPreimageIso (f : X ⟶ Y)
    (M : X.Modules) (U : Y.Opens) (V : (U : Scheme).Opens) :
    (Scheme.Modules.restrictFunctor
      (morphismRestrictPreimageIso f U V).hom).obj
        ((Scheme.Modules.restrictFunctor
          (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι).obj M) ≅
      (Scheme.Modules.restrictFunctor ((f ∣_ U) ⁻¹ᵁ V).ι).obj
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M) :=
  (Scheme.Modules.restrictFunctorComp
      (morphismRestrictPreimageIso f U V).hom
      (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι).symm.app M ≪≫
    (Scheme.Modules.restrictFunctorCongr
      (morphismRestrictPreimageIso_hom_ι f U V)).app M ≪≫
    (Scheme.Modules.restrictFunctorComp
      ((f ∣_ U) ⁻¹ᵁ V).ι (f ⁻¹ᵁ U).ι).app M

/-- The underlying additive sheaves in `restrictMorphismPreimageIso`, after
transporting across the canonical isomorphism of open subschemes. -/
noncomputable def restrictMorphismPreimageSheafIso (f : X ⟶ Y)
    (M : X.Modules) (U : Y.Opens) (V : (U : Scheme).Opens) :
    (Submission.AffineAcyclicity.topSheafEquiv
      (Scheme.forgetToTop.mapIso
        (morphismRestrictPreimageIso f U V).symm)).functor.obj
        ((Scheme.Modules.restrictFunctor
          (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι).obj M).sheaf ≅
      ((Scheme.Modules.restrictFunctor ((f ∣_ U) ⁻¹ᵁ V).ι).obj
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M)).sheaf :=
  (Submission.AffineAcyclicity.restrictIsoTopSheafEquiv
      (morphismRestrictPreimageIso f U V).symm
      ((Scheme.Modules.restrictFunctor
        (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι).obj M)).symm ≪≫
    (SheafOfModules.toSheaf
      (((f ∣_ U) ⁻¹ᵁ V) : Scheme).ringCatSheaf).mapIso
        (restrictMorphismPreimageIso f M U V)

/-- Objectwise open-base-change for the cohomology presheaves defining higher
direct images. -/
noncomputable def cohomologyPresheafRestrictAddEquiv (f : X ⟶ Y)
    (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (V : (U : Scheme).Opens) :
    M.sheaf.H' n (f ⁻¹ᵁ (U.ι ''ᵁ V)) ≃+
      (((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M).sheaf.H'
        n ((f ∣_ U) ⁻¹ᵁ V)) :=
  (hPrimeRestrictAddEquiv M n (f ⁻¹ᵁ (U.ι ''ᵁ V))).trans <|
    (Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
      (Scheme.forgetToTop.mapIso
        (morphismRestrictPreimageIso f U V).symm)
      ((Scheme.Modules.restrictFunctor
        (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι).obj M).sheaf n).trans <|
      (Submission.AffineAcyclicity.sheafHCongr
        (restrictMorphismPreimageSheafIso f M U V) n).trans <|
        (hPrimeRestrictAddEquiv
          ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M)
          n ((f ∣_ U) ⁻¹ᵁ V)).symm

lemma restrictMorphismPreimageSheafIso_hom (f : X ⟶ Y)
    (M : X.Modules) (U : Y.Opens) (V : (U : Scheme).Opens) :
    (restrictMorphismPreimageSheafIso f M U V).hom =
      (Submission.AffineAcyclicity.restrictIsoTopSheafEquiv
        (morphismRestrictPreimageIso f U V).symm
        ((Scheme.Modules.restrictFunctor
          (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι).obj M)).inv ≫
        (SheafOfModules.toSheaf
          (((f ∣_ U) ⁻¹ᵁ V) : Scheme).ringCatSheaf).map
            (restrictMorphismPreimageIso f M U V).hom :=
  rfl

lemma cohomologyPresheafRestrictAddEquiv_apply (f : X ⟶ Y)
    (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (V : (U : Scheme).Opens)
    (x : M.sheaf.H' n (f ⁻¹ᵁ (U.ι ''ᵁ V))) :
    cohomologyPresheafRestrictAddEquiv f M n U V x =
      (hPrimeRestrictAddEquiv
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M)
        n ((f ∣_ U) ⁻¹ᵁ V)).symm
        (Submission.AffineAcyclicity.sheafHCongr
          (restrictMorphismPreimageSheafIso f M U V) n
          (Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
            (Scheme.forgetToTop.mapIso
              (morphismRestrictPreimageIso f U V).symm)
            ((Scheme.Modules.restrictFunctor
              (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι).obj M).sheaf n
            (hPrimeRestrictAddEquiv M n
              (f ⁻¹ᵁ (U.ι ''ᵁ V)) x))) :=
  rfl

set_option maxHeartbeats 2000000 in
theorem hPrimeRestrictAddEquiv_naturality {M N : X.Modules}
    (g : M ⟶ N) (n : ℕ) (U : X.Opens) (x : M.sheaf.H' n U) :
    hPrimeRestrictAddEquiv N n U
        (((Sheaf.cohomologyPresheafFunctor
          (Opens.grothendieckTopology X) n).map
            ((SheafOfModules.toSheaf X.ringCatSheaf).map g)).app (.op U) x) =
      Sheaf.H.map
        ((SheafOfModules.toSheaf (U : Scheme).ringCatSheaf).map
          ((Scheme.Modules.restrictFunctor U.ι).map g)) n
        (hPrimeRestrictAddEquiv M n U x) := by
  let J := Opens.grothendieckTopology X
  let g₀ := (SheafOfModules.toSheaf X.ringCatSheaf).map g
  let R := J.overPullback AddCommGrpCat U
  let E : Sheaf (J.over U) AddCommGrpCat ⥤
      Sheaf (Opens.grothendieckTopology (U : Scheme)) AddCommGrpCat :=
    U.sheafEquivOver.functor
  let eM := Submission.AffineAcyclicity.overSheafEquivRestrict U M
  let eN := Submission.AffineAcyclicity.overSheafEquivRestrict U N
  let gU := (SheafOfModules.toSheaf (U : Scheme).ringCatSheaf).map
    ((Scheme.Modules.restrictFunctor U.ι).map g)
  have h :
      E.map (R.map g₀) ≫ eN.hom = eM.hom ≫ gU := by
    exact overSheafEquivRestrict_naturality g U
  change Submission.AffineAcyclicity.sheafHCongr eN n
      (Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
        U (N.sheaf.over U) n
        (SheafCohomology.hPrimeAddEquivOver J N.sheaf n U
          (((Sheaf.cohomologyPresheafFunctor J n).map g₀).app (.op U) x))) =
    Sheaf.H.map gU n
      (Submission.AffineAcyclicity.sheafHCongr eM n
        (Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
          U (M.sheaf.over U) n
          (SheafCohomology.hPrimeAddEquivOver J M.sheaf n U x)))
  rw [SheafCohomology.hPrimeAddEquivOver_naturality]
  rw [Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv_naturality]
  exact Submission.AffineAcyclicity.sheafHCongr_naturality
    eM eN (E.map (R.map g₀)) gU h n _

set_option maxHeartbeats 5000000 in
theorem hPrimeRestrictAddEquiv_smul (f : X ⟶ Y) (M : X.Modules)
    (n : ℕ) (U : Y.Opens) (r : Γ(Y, U))
    (x : M.sheaf.H' n (f ⁻¹ᵁ U)) :
    letI := cohomologyPresheafModule f M n U
    let W := f ⁻¹ᵁ U
    let MW := (Scheme.Modules.restrictFunctor W.ι).obj M
    let t := f.appLE U W le_rfl r
    let tW := W.topIso.inv t
    hPrimeRestrictAddEquiv M n W (r • x) =
      Sheaf.H.map
        ((Submission.sheafCohomologyGlobalScalarRingHom MW tW).asHom) n
        (hPrimeRestrictAddEquiv M n W x) := by
  letI := cohomologyPresheafModule f M n U
  let W := f ⁻¹ᵁ U
  let MW := (Scheme.Modules.restrictFunctor W.ι).obj M
  let t := f.appLE U W le_rfl r
  let tW := W.topIso.inv t
  let g₀ := (localScalarRingHom f M U r).asHom
  let g₁ := W.sheafEquivOver.functor.map g₀
  let g₂ := (Submission.sheafCohomologyGlobalScalarRingHom MW tW).asHom
  let Eopen := Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
    W (M.sheaf.over W) n
  let eOver := Submission.AffineAcyclicity.overSheafEquivRestrict W M
  let Eover := Submission.AffineAcyclicity.sheafHCongr eOver n
  have hOver : g₁ ≫ eOver.hom = eOver.hom ≫ g₂ := by
    change W.sheafEquivOver.functor.map
        ((overGlobalScalarRingHom M W t).asHom) ≫ eOver.hom =
      eOver.hom ≫ g₂
    exact Submission.ProjectiveSpace.overSheafEquivRestrict_scalar W M t
  have hEopen (y : (M.sheaf.over W).H n) :
      Eopen (Sheaf.H.map g₀ n y) =
        Sheaf.H.map g₁ n (Eopen y) := by
    exact Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv_naturality
      W g₀ n y
  have hEover (y : (W.sheafEquivOver.functor.obj
      (M.sheaf.over W)).H n) :
      Eover (Sheaf.H.map g₁ n y) =
        Sheaf.H.map g₂ n (Eover y) := by
    exact Submission.AffineAcyclicity.sheafHCongr_naturality
      eOver eOver g₁ g₂ hOver n y
  change Eover (Eopen
      (SheafCohomology.hPrimeAddEquivOver
        (Opens.grothendieckTopology X) M.sheaf n W (r • x))) =
    Sheaf.H.map g₂ n
      (Eover (Eopen
        (SheafCohomology.hPrimeAddEquivOver
          (Opens.grothendieckTopology X) M.sheaf n W x)))
  rw [hPrimeAddEquivOver_smul_eq_map]
  rw [hEopen, hEover]

/-
noncomputable def hPrimeScalarMap (f : X ⟶ Y) (M : X.Modules)
    (n : ℕ) (U : Y.Opens) (r : Γ(Y, U)) :
    M.sheaf.H' n (f ⁻¹ᵁ U) →+
      M.sheaf.H' n (f ⁻¹ᵁ U) :=
  let W := f ⁻¹ᵁ U
  let MW := (Scheme.Modules.restrictFunctor W.ι).obj M
  let E := hPrimeRestrictAddEquiv M n W
  let tW := W.topIso.inv (f.appLE U W le_rfl r)
  E.symm.toAddMonoidHom.comp <|
    (Sheaf.H.map
      ((Submission.sheafCohomologyGlobalScalarRingHom MW tW).asHom) n).comp
        E.toAddMonoidHom

lemma hPrimeScalarMap_apply (f : X ⟶ Y) (M : X.Modules)
    (n : ℕ) (U : Y.Opens) (r : Γ(Y, U))
    (x : M.sheaf.H' n (f ⁻¹ᵁ U)) :
    hPrimeScalarMap f M n U r x =
      (hPrimeRestrictAddEquiv M n (f ⁻¹ᵁ U)).symm
        (Sheaf.H.map
          ((Submission.sheafCohomologyGlobalScalarRingHom
            ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M)
            ((f ⁻¹ᵁ U).topIso.inv
              (f.appLE U (f ⁻¹ᵁ U) le_rfl r))).asHom) n
          (hPrimeRestrictAddEquiv M n (f ⁻¹ᵁ U) x)) :=
  rfl

set_option maxHeartbeats 5000000 in
theorem hPrimeScalarMap_eq_smul (f : X ⟶ Y) (M : X.Modules)
    (n : ℕ) (U : Y.Opens) (r : Γ(Y, U))
    (x : M.sheaf.H' n (f ⁻¹ᵁ U)) :
    letI := cohomologyPresheafModule f M n U
    hPrimeScalarMap f M n U r x = r • x := by
  let W := f ⁻¹ᵁ U
  let MW := (Scheme.Modules.restrictFunctor W.ι).obj M
  let E := hPrimeRestrictAddEquiv M n W
  let tW := W.topIso.inv (f.appLE U W le_rfl r)
  let g := (Submission.sheafCohomologyGlobalScalarRingHom MW tW).asHom
  letI := cohomologyPresheafModule f M n U
  apply E.injective
  change Sheaf.H.map g n (E x) = E (r • x)
  rw [hPrimeRestrictAddEquiv_smul]

set_option maxHeartbeats 5000000 in
theorem restrictMorphismPreimageSheafIso_scalar
    (f : X ⟶ Y) (M : X.Modules) (U : Y.Opens)
    (V : (U : Scheme).Opens) (r : Γ((U : Scheme), V)) :
    let D := U.ι ''ᵁ V
    let W := f ⁻¹ᵁ D
    let Z := (f ∣_ U) ⁻¹ᵁ V
    let MU := (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M
    let MW := (Scheme.Modules.restrictFunctor W.ι).obj M
    let MZ := (Scheme.Modules.restrictFunctor Z.ι).obj MU
    let e := morphismRestrictPreimageIso f U V
    let H := Scheme.forgetToTop.mapIso e.symm
    let s : Γ(Y, D) := (U.ι.appIso V).inv r
    let t := f.appLE D W le_rfl s
    let tW := W.topIso.inv t
    let tZ := Z.topIso.inv ((f ∣_ U).appLE V Z le_rfl r)
    let eMid := restrictMorphismPreimageSheafIso f M U V
    let g₂ := (Submission.sheafCohomologyGlobalScalarRingHom MW tW).asHom
    let g₃ := (Submission.AffineAcyclicity.topSheafEquiv H).functor.map g₂
    let g₅ := (Submission.sheafCohomologyGlobalScalarRingHom MZ tZ).asHom
    g₃ ≫ eMid.hom = eMid.hom ≫ g₅ := by
  let D := U.ι ''ᵁ V
  let W := f ⁻¹ᵁ D
  let Z := (f ∣_ U) ⁻¹ᵁ V
  let MU := (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M
  let MW := (Scheme.Modules.restrictFunctor W.ι).obj M
  let MZ := (Scheme.Modules.restrictFunctor Z.ι).obj MU
  let e := morphismRestrictPreimageIso f U V
  let H := Scheme.forgetToTop.mapIso e.symm
  let s : Γ(Y, D) := (U.ι.appIso V).inv r
  let t := f.appLE D W le_rfl s
  let tW := W.topIso.inv t
  let tZ := Z.topIso.inv ((f ∣_ U).appLE V Z le_rfl r)
  let eRestrict :=
    Submission.AffineAcyclicity.restrictIsoTopSheafEquiv e.symm MW
  let eModule := restrictMorphismPreimageIso f M U V
  let eSheaf := (SheafOfModules.toSheaf Z.toScheme.ringCatSheaf).mapIso eModule
  let eMid := restrictMorphismPreimageSheafIso f M U V
  let g₂ := (Submission.sheafCohomologyGlobalScalarRingHom MW tW).asHom
  let g₃ := (Submission.AffineAcyclicity.topSheafEquiv H).functor.map g₂
  let g₄ := (Submission.sheafCohomologyGlobalScalarRingHom
    (MW.restrict e.hom) (e.hom.appTop tW)).asHom
  let g₄Z := (Submission.sheafCohomologyGlobalScalarRingHom
    (MW.restrict e.hom) tZ).asHom
  let g₅ := (Submission.sheafCohomologyGlobalScalarRingHom MZ tZ).asHom
  have ht : e.hom.appTop tW = tZ :=
    morphismRestrictPreimageIso_appTop_localSection f U V r
  have hRestrict :
      g₄ ≫ eRestrict.hom = eRestrict.hom ≫ g₃ :=
    Submission.ProjectiveSpace.restrictIsoTopSheafEquiv_scalar
      e.symm MW tW
  have hRestrictInv :
      g₃ ≫ eRestrict.inv = eRestrict.inv ≫ g₄ := by
    apply eRestrict.comp_inv_eq.mpr
    calc
      g₃ = eRestrict.inv ≫ eRestrict.hom ≫ g₃ :=
        (eRestrict.inv_hom_id_assoc g₃).symm
      _ = eRestrict.inv ≫ (g₄ ≫ eRestrict.hom) := by
        exact congrArg (fun k => eRestrict.inv ≫ k) hRestrict.symm
      _ = (eRestrict.inv ≫ g₄) ≫ eRestrict.hom :=
        (Category.assoc _ _ _).symm
  have hg₄ : g₄ = g₄Z := by
    dsimp only [g₄, g₄Z]
    rw [ht]
  have hModule :
      g₄Z ≫ eSheaf.hom = eSheaf.hom ≫ g₅ :=
    Submission.ProjectiveSpace.moduleIsoSheaf_scalar eModule tZ
  change g₃ ≫ eRestrict.inv ≫ eSheaf.hom =
    eRestrict.inv ≫ eSheaf.hom ≫ g₅
  calc
    (g₃ ≫ eRestrict.inv) ≫ eSheaf.hom =
        (eRestrict.inv ≫ g₄) ≫ eSheaf.hom := by
          exact congrArg (fun k => k ≫ eSheaf.hom) hRestrictInv
    _ = eRestrict.inv ≫ (g₄Z ≫ eSheaf.hom) := by
      rw [hg₄]
      exact Category.assoc _ _ _
    _ = eRestrict.inv ≫ (eSheaf.hom ≫ g₅) := by
      exact congrArg (fun k => eRestrict.inv ≫ k) hModule
    _ = (eRestrict.inv ≫ eSheaf.hom) ≫ g₅ :=
      (Category.assoc _ _ _).symm

set_option maxHeartbeats 2000000 in
theorem restrictMorphismPreimageSheafCohomology_smul
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (V : (U : Scheme).Opens) (r : Γ((U : Scheme), V))
    (y : let W := f ⁻¹ᵁ (U.ι ''ᵁ V)
      let MW := (Scheme.Modules.restrictFunctor W.ι).obj M
      ((Submission.AffineAcyclicity.topSheafEquiv
        (Scheme.forgetToTop.mapIso
          (morphismRestrictPreimageIso f U V).symm)).functor.obj
            MW.sheaf).H n) :
    let W := f ⁻¹ᵁ (U.ι ''ᵁ V)
    let Z := (f ∣_ U) ⁻¹ᵁ V
    let MU := (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M
    let MW := (Scheme.Modules.restrictFunctor W.ι).obj M
    let MZ := (Scheme.Modules.restrictFunctor Z.ι).obj MU
    let e := morphismRestrictPreimageIso f U V
    let H := Scheme.forgetToTop.mapIso e.symm
    let tW := W.topIso.inv
      (f.appLE (U.ι ''ᵁ V) W le_rfl ((U.ι.appIso V).inv r))
    let tZ := Z.topIso.inv ((f ∣_ U).appLE V Z le_rfl r)
    let eMid := restrictMorphismPreimageSheafIso f M U V
    let Emid := Submission.AffineAcyclicity.sheafHCongr eMid n
    let g₂ := (Submission.sheafCohomologyGlobalScalarRingHom MW tW).asHom
    let g₃ := (Submission.AffineAcyclicity.topSheafEquiv H).functor.map g₂
    let g₅ := (Submission.sheafCohomologyGlobalScalarRingHom MZ tZ).asHom
    Emid (Sheaf.H.map g₃ n y) = Sheaf.H.map g₅ n (Emid y) := by
  exact Submission.AffineAcyclicity.sheafHCongr_naturality
    _ _ _ _
      (restrictMorphismPreimageSheafIso_scalar f M U V r) n y

lemma cohomologyPresheafRestrictTopAddEquiv_apply (f : X ⟶ Y)
    (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (V : (U : Scheme).Opens)
    (x : M.sheaf.H' n (f ⁻¹ᵁ (U.ι ''ᵁ V))) :
    cohomologyPresheafRestrictTopAddEquiv f M n U V x =
      Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
        (Scheme.forgetToTop.mapIso
          (morphismRestrictPreimageIso f U V).symm)
        ((Scheme.Modules.restrictFunctor
          (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι).obj M).sheaf n
        (hPrimeRestrictAddEquiv M n
          (f ⁻¹ᵁ (U.ι ''ᵁ V)) x) :=
  rfl

lemma cohomologyPresheafRestrictForwardAddEquiv_apply (f : X ⟶ Y)
    (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (V : (U : Scheme).Opens)
    (x : M.sheaf.H' n (f ⁻¹ᵁ (U.ι ''ᵁ V))) :
    cohomologyPresheafRestrictForwardAddEquiv f M n U V x =
      Submission.AffineAcyclicity.sheafHCongr
        (restrictMorphismPreimageSheafIso f M U V) n
        (cohomologyPresheafRestrictTopAddEquiv f M n U V x) :=
  rfl

set_option maxHeartbeats 10000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem cohomologyPresheafRestrictTopAddEquiv_smul
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (V : (U : Scheme).Opens) (r : Γ((U : Scheme), V))
    (x : M.sheaf.H' n (f ⁻¹ᵁ (U.ι ''ᵁ V))) :
    let D := U.ι ''ᵁ V
    let W := f ⁻¹ᵁ D
    let MW := (Scheme.Modules.restrictFunctor W.ι).obj M
    let H := Scheme.forgetToTop.mapIso
      (morphismRestrictPreimageIso f U V).symm
    let tW := W.topIso.inv
      (f.appLE D W le_rfl ((U.ι.appIso V).inv r))
    let g₂ := (Submission.sheafCohomologyGlobalScalarRingHom MW tW).asHom
    let g₃ := (Submission.AffineAcyclicity.topSheafEquiv H).functor.map g₂
    cohomologyPresheafRestrictTopAddEquiv f M n U V
        (hPrimeScalarMap f M n D ((U.ι.appIso V).inv r) x) =
      Sheaf.H.map g₃ n
        (cohomologyPresheafRestrictTopAddEquiv f M n U V x) := by
  dsimp only
  let D := U.ι ''ᵁ V
  let W := f ⁻¹ᵁ D
  let MW := (Scheme.Modules.restrictFunctor W.ι).obj M
  let H := Scheme.forgetToTop.mapIso
    (morphismRestrictPreimageIso f U V).symm
  let s : Γ(Y, D) := (U.ι.appIso V).inv r
  let tW := W.topIso.inv (f.appLE D W le_rfl s)
  let E₀ := hPrimeRestrictAddEquiv M n W
  let Etop := Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
    H MW.sheaf n
  let g₂ := (Submission.sheafCohomologyGlobalScalarRingHom MW tW).asHom
  let g₃ := (Submission.AffineAcyclicity.topSheafEquiv H).functor.map g₂
  have hE₀ :
      E₀ (hPrimeScalarMap f M n D s x) =
        Sheaf.H.map g₂ n (E₀ x) := by
    rw [hPrimeScalarMap_apply]
    change E₀ (E₀.symm (Sheaf.H.map g₂ n (E₀ x))) =
      Sheaf.H.map g₂ n (E₀ x)
    rw [E₀.apply_symm_apply]
  have hEtop (y : MW.sheaf.H n) :
      Etop (Sheaf.H.map g₂ n y) =
        Sheaf.H.map g₃ n (Etop y) :=
    Submission.AffineAcyclicity.topSheafCohomologyAddEquiv_naturality
      H g₂ n y
  rw [cohomologyPresheafRestrictTopAddEquiv_apply,
    cohomologyPresheafRestrictTopAddEquiv_apply]
  change Etop (E₀ (hPrimeScalarMap f M n D s x)) =
    Sheaf.H.map g₃ n (Etop (E₀ x))
  rw [hE₀, hEtop]

set_option maxHeartbeats 10000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem cohomologyPresheafRestrictForwardAddEquiv_smul
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (V : (U : Scheme).Opens) (r : Γ((U : Scheme), V))
    (x : M.sheaf.H' n (f ⁻¹ᵁ (U.ι ''ᵁ V))) :
    let D := U.ι ''ᵁ V
    let W := f ⁻¹ᵁ D
    let Z := (f ∣_ U) ⁻¹ᵁ V
    let MU := (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M
    let MW := (Scheme.Modules.restrictFunctor W.ι).obj M
    let MZ := (Scheme.Modules.restrictFunctor Z.ι).obj MU
    let tZ := Z.topIso.inv ((f ∣_ U).appLE V Z le_rfl r)
    cohomologyPresheafRestrictForwardAddEquiv f M n U V
        (hPrimeScalarMap f M n D ((U.ι.appIso V).inv r) x) =
      Sheaf.H.map
        ((Submission.sheafCohomologyGlobalScalarRingHom MZ tZ).asHom) n
        (cohomologyPresheafRestrictForwardAddEquiv f M n U V x) := by
  dsimp only
  let D := U.ι ''ᵁ V
  let W := f ⁻¹ᵁ D
  let Z := (f ∣_ U) ⁻¹ᵁ V
  let MU := (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M
  let MW := (Scheme.Modules.restrictFunctor W.ι).obj M
  let MZ := (Scheme.Modules.restrictFunctor Z.ι).obj MU
  let e := morphismRestrictPreimageIso f U V
  let H := Scheme.forgetToTop.mapIso e.symm
  let s : Γ(Y, D) := (U.ι.appIso V).inv r
  let t := f.appLE D W le_rfl s
  let tW := W.topIso.inv t
  let tZ := Z.topIso.inv ((f ∣_ U).appLE V Z le_rfl r)
  let Etop := cohomologyPresheafRestrictTopAddEquiv f M n U V
  let eMid := restrictMorphismPreimageSheafIso f M U V
  let Emid := Submission.AffineAcyclicity.sheafHCongr eMid n
  let g₂ := (Submission.sheafCohomologyGlobalScalarRingHom MW tW).asHom
  let g₃ := (Submission.AffineAcyclicity.topSheafEquiv H).functor.map g₂
  let g₅ := (Submission.sheafCohomologyGlobalScalarRingHom MZ tZ).asHom
  have hEtop :
      Etop (hPrimeScalarMap f M n D s x) =
        Sheaf.H.map g₃ n (Etop x) :=
    cohomologyPresheafRestrictTopAddEquiv_smul
      f M n U V r x
  have hEmid (y : ((Submission.AffineAcyclicity.topSheafEquiv H).functor.obj
      MW.sheaf).H n) :
      Emid (Sheaf.H.map g₃ n y) =
        Sheaf.H.map g₅ n (Emid y) :=
    restrictMorphismPreimageSheafCohomology_smul f M n U V r y
  rw [cohomologyPresheafRestrictForwardAddEquiv_apply,
    cohomologyPresheafRestrictForwardAddEquiv_apply]
  change Emid (Etop (hPrimeScalarMap f M n D s x)) =
    Sheaf.H.map g₅ n (Emid (Etop x))
  rw [hEtop, hEmid]

set_option maxHeartbeats 10000000 in
theorem cohomologyPresheafRestrictAddEquiv_scalarMap
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (V : (U : Scheme).Opens) (r : Γ((U : Scheme), V))
    (x : M.sheaf.H' n (f ⁻¹ᵁ (U.ι ''ᵁ V))) :
    let D := U.ι ''ᵁ V
    let MU := (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M
    cohomologyPresheafRestrictAddEquiv f M n U V
        (hPrimeScalarMap f M n D ((U.ι.appIso V).inv r) x) =
      hPrimeScalarMap (f ∣_ U) MU n V r
        (cohomologyPresheafRestrictAddEquiv f M n U V x) := by
  dsimp only
  let D := U.ι ''ᵁ V
  let Z := (f ∣_ U) ⁻¹ᵁ V
  let MU := (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M
  let MZ := (Scheme.Modules.restrictFunctor Z.ι).obj MU
  let tZ := Z.topIso.inv ((f ∣_ U).appLE V Z le_rfl r)
  let Eforward := cohomologyPresheafRestrictForwardAddEquiv f M n U V
  let E₁ := hPrimeRestrictAddEquiv MU n Z
  let g₅ := (Submission.sheafCohomologyGlobalScalarRingHom MZ tZ).asHom
  have hForward :
      Eforward (hPrimeScalarMap f M n D ((U.ι.appIso V).inv r) x) =
        Sheaf.H.map g₅ n (Eforward x) :=
    cohomologyPresheafRestrictForwardAddEquiv_smul
      f M n U V r x
  rw [cohomologyPresheafRestrictAddEquiv_apply,
    cohomologyPresheafRestrictAddEquiv_apply]
  rw [hPrimeScalarMap_apply (f ∣_ U) MU n V r]
  change E₁.symm
      (Eforward (hPrimeScalarMap f M n D ((U.ι.appIso V).inv r) x)) =
    E₁.symm (Sheaf.H.map g₅ n (E₁ (E₁.symm (Eforward x))))
  rw [hForward, E₁.apply_symm_apply]

set_option maxHeartbeats 5000000 in
theorem cohomologyPresheafRestrictAddEquiv_smul_explicit
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (V : (U : Scheme).Opens) (r : Γ((U : Scheme), V))
    (x : M.sheaf.H' n (f ⁻¹ᵁ (U.ι ''ᵁ V))) :
    let D := U.ι ''ᵁ V
    letI := cohomologyPresheafModule f M n D
    let MU := (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M
    letI := cohomologyPresheafModule (f ∣_ U) MU n V
    cohomologyPresheafRestrictAddEquiv f M n U V
        ((U.ι.appIso V).inv r • x) =
      r • cohomologyPresheafRestrictAddEquiv f M n U V x := by
  dsimp only
  let D := U.ι ''ᵁ V
  let MU := (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M
  letI := cohomologyPresheafModule f M n D
  letI := cohomologyPresheafModule (f ∣_ U) MU n V
  rw [← hPrimeScalarMap_eq_smul f M n D ((U.ι.appIso V).inv r) x]
  rw [← hPrimeScalarMap_eq_smul (f ∣_ U) MU n V r
    (cohomologyPresheafRestrictAddEquiv f M n U V x)]
  exact cohomologyPresheafRestrictAddEquiv_scalarMap
    f M n U V r x

theorem cohomologyPresheafRestrictAddEquiv_smul
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (V : (U : Scheme).Opens) (r : Γ((U : Scheme), V))
    (x : ((presheafRestrictFunctor U).obj
      (cohomologyPresheaf f M n)).obj (.op V)) :
    let MU := (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M
    letI := cohomologyPresheafModule (f ∣_ U) MU n V
    cohomologyPresheafRestrictAddEquiv f M n U V (r • x) =
      r • cohomologyPresheafRestrictAddEquiv f M n U V x := by
  let D := U.ι ''ᵁ V
  let MU := (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M
  let x₀ : M.sheaf.H' n (f ⁻¹ᵁ D) := x
  letI := cohomologyPresheafModule f M n D
  letI := cohomologyPresheafModule (f ∣_ U) MU n V
  change cohomologyPresheafRestrictAddEquiv f M n U V
      ((U.ι.appIso V).inv r • x₀) =
    r • cohomologyPresheafRestrictAddEquiv f M n U V x₀
  exact cohomologyPresheafRestrictAddEquiv_smul_explicit
    f M n U V r x₀

-/
/-- Restriction along an open immersion commutes with module sheafification,
after expressing restriction as pullback. -/
noncomputable def restrictSheafificationIso (U : Y.Opens)
    (P : Y.PresheafOfModules) :
    (Scheme.Modules.restrictFunctor U.ι).obj
        ((PresheafOfModules.sheafification
          (𝟙 Y.ringCatSheaf.obj)).obj P) ≅
      (PresheafOfModules.sheafification
        (𝟙 (U : Scheme).ringCatSheaf.obj)).obj
          ((PresheafOfModules.pullback U.ι.toRingCatSheafHom.hom).obj P) :=
  ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app
      ((PresheafOfModules.sheafification
        (𝟙 Y.ringCatSheaf.obj)).obj P)) ≪≫
    (SheafOfModules.sheafificationCompPullback
      U.ι.toRingCatSheafHom).app P

/-- The desired higher-direct-image restriction isomorphism follows from the
corresponding module-presheaf base-change isomorphism. -/
noncomputable def higherDirectImage_restrictIsoOfPresheafIso
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (e :
      (PresheafOfModules.pullback U.ι.toRingCatSheafHom.hom).obj
          (cohomologyPresheaf f M n) ≅
        cohomologyPresheaf (f ∣_ U)
          ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M) n) :
    (Scheme.Modules.restrictFunctor U.ι).obj (obj f M n) ≅
      obj (f ∣_ U)
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M) n :=
  restrictSheafificationIso U (cohomologyPresheaf f M n) ≪≫
    (PresheafOfModules.sheafification
      (𝟙 (U : Scheme).ringCatSheaf.obj)).mapIso e

end

end Submission.HigherDirectImage
