import Submission.ProbeAssembly

open CategoryTheory CategoryTheory.Limits
open Opposite Simplicial TopologicalSpace
open AlgebraicGeometry

namespace Submission.Cech

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

lemma formalCoproductFromTerminal_map_naturality
    {C : Type} [Category C] [HasFiniteProducts C]
    {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{0}} (g : P ⟶ Q)
    (T : C) (hT : IsTerminal T) (X : FormalCoproduct C) :
    formalCoproductFromTerminal P T hT X ≫
        Limits.Pi.map (fun i => g.app (.op (X.obj i))) =
      g.app (.op T) ≫ formalCoproductFromTerminal Q T hT X := by
  apply Pi.hom_ext _ _ fun i => ?_
  simp only [formalCoproductFromTerminal, Category.assoc,
    Pi.lift_comp_π, Pi.map_π, Pi.lift_comp_π_assoc]
  exact g.naturality _

set_option backward.isDefEq.respectTransparency false in
lemma augmentation_naturality
    {T : Type} [TopologicalSpace T] {κ : Type}
    (U : κ → Opens T) {P Q : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{0}}
    (g : P ⟶ Q) :
    augmentation U P ≫ (CategoryTheory.cechComplexFunctor U).map g =
      (CochainComplex.single₀ AddCommGrpCat.{0}).map (g.app (.op ⊤)) ≫
        augmentation U Q := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
      dsimp [augmentation, augmentationOfIsTerminal]
      simp only [
        CochainComplex.fromSingle₀Equiv_symm_apply_f_zero,
        CochainComplex.single₀_map_f_zero]
      change formalCoproductFromTerminal P ⊤ isTerminalTop
          ((FormalCoproduct.mk κ U).cech.obj (op ⦋0⦌)) ≫
            Limits.Pi.map (fun i => g.app (.op
              (((FormalCoproduct.mk κ U).cech.obj (op ⦋0⦌)).obj i))) =
        g.app (.op ⊤) ≫ formalCoproductFromTerminal Q ⊤ isTerminalTop
          ((FormalCoproduct.mk κ U).cech.obj (op ⦋0⦌))
      exact formalCoproductFromTerminal_map_naturality g ⊤ isTerminalTop _
  | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.up ℕ) 0 (P.obj (.op ⊤)) (n + 1) (by omega)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
lemma homEquivSections_naturality
    {T : Type} [TopologicalSpace T]
    {F G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (g : F ⟶ G) :
    AddCommGrpCat.ofHom (homEquivSections F).toAddMonoidHom ≫ g.hom.app (.op ⊤) =
      ((preadditiveCoyoneda.obj (.op (sheafCohomologyUnit (T := T)))).map g) ≫
        AddCommGrpCat.ofHom (homEquivSections G).toAddMonoidHom := by
  ext x
  change g.hom.app (.op ⊤) (homEquivSections F x) = homEquivSections G (x ≫ g)
  let adj := constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat.{0} isTerminalTop
  change g.hom.app (.op ⊤)
      (AddCommGrpCat.uliftZMultiplesAddEquiv _ (adj.homAddEquiv _ F x)) =
    AddCommGrpCat.uliftZMultiplesAddEquiv _ (adj.homAddEquiv _ G (x ≫ g))
  rw [show adj.homAddEquiv _ G (x ≫ g) =
      adj.homAddEquiv _ F x ≫ ((sheafSections _ _).obj (.op ⊤)).map g by
    exact adj.homEquiv_naturality_right x g]
  rfl

noncomputable def globalSectionsToCechNatTrans
    {T : Type} [TopologicalSpace T] {κ : Type} (U : κ → Opens T) :
    (preadditiveCoyoneda.obj (.op (sheafCohomologyUnit (T := T))) ⋙
        CochainComplex.single₀ AddCommGrpCat.{0}) ⟶
      sheafCechFunctor U where
  app F := (CochainComplex.single₀ AddCommGrpCat.{0}).map
      (AddCommGrpCat.ofHom (homEquivSections F).toAddMonoidHom) ≫
    augmentation U F.obj
  naturality F G g := by
    apply HomologicalComplex.Hom.ext
    funext n
    cases n with
    | zero =>
        dsimp
        simp only [
          CochainComplex.single₀_map_f_zero]
        rw [Category.assoc]
        have haug := HomologicalComplex.congr_hom
          (augmentation_naturality U g.hom) 0
        simp only [HomologicalComplex.comp_f,
          CochainComplex.single₀_map_f_zero] at haug
        slice_rhs 2 3 => erw [haug]
        rw [← Category.assoc]
        exact congrArg (fun k => k ≫ (augmentation U G.obj).f 0)
          (homEquivSections_naturality g).symm
    | succ n =>
        exact (HomologicalComplex.isZero_single_obj_X
          (ComplexShape.up ℕ) 0
          ((preadditiveCoyoneda.obj (.op sheafCohomologyUnit)).obj F)
          (n + 1) (by omega)).eq_of_src _ _

noncomputable def singleFlipXIso (K : CochainComplex AddCommGrpCat.{0} ℕ) (p : ℕ) :
    (leftSingleBicomplex K).X p ≅
      ((rightSingleBicomplex K).flip).X p :=
  HomologicalComplex.Hom.isoOfComponents (fun q => by
    by_cases hp : p = 0
    · subst p
      exact Iso.refl _
    · exact IsZero.iso
        ((HomologicalComplex.eval AddCommGrpCat.{0} (ComplexShape.up ℕ) q).map_isZero
          (HomologicalComplex.isZero_single_obj_X
            (ComplexShape.up ℕ) 0 K p hp))
        (HomologicalComplex.isZero_single_obj_X
          (ComplexShape.up ℕ) 0 (K.X q) p hp)) (by
    intro q q' hqq
    by_cases hp : p = 0
    · subst p
      rfl
    · exact ((HomologicalComplex.eval AddCommGrpCat.{0} (ComplexShape.up ℕ) q).map_isZero
          (HomologicalComplex.isZero_single_obj_X
            (ComplexShape.up ℕ) 0 K p hp)).eq_of_src _ _)

noncomputable def singleFlipIso (K : CochainComplex AddCommGrpCat.{0} ℕ) :
    leftSingleBicomplex K ≅ (rightSingleBicomplex K).flip :=
  HomologicalComplex.Hom.isoOfComponents (singleFlipXIso K) (by
    intro p p' hpp
    apply HomologicalComplex.hom_ext
    intro q
    change (singleFlipXIso K p).hom.f q ≫ 0 =
      0 ≫ (singleFlipXIso K p').hom.f q
    simp)

theorem quasiIso_total_of_isIso
    {K L : ProbeAssembly.Bicomplex} (f : K ⟶ L) [IsIso f] :
    QuasiIso (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) := by
  apply quasiIso_total_of_rowwise
  intro p
  infer_instance

noncomputable def globalSectionsToResolutionCechCore
    {T : Type} [TopologicalSpace T] {κ : Type} (U : κ → Opens T)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (R : InjectiveResolution F) :
    HomologicalComplex₂.flip
      (((preadditiveCoyoneda.obj (.op (sheafCohomologyUnit (T := T))) ⋙
        CochainComplex.single₀ AddCommGrpCat.{0}).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj R.cocomplex) ⟶
      resolutionCechBicomplex U R :=
  (HomologicalComplex₂.flipFunctor AddCommGrpCat.{0}
    (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map
      ((NatTrans.mapHomologicalComplex (globalSectionsToCechNatTrans U)
        (ComplexShape.up ℕ)).app R.cocomplex)

set_option backward.isDefEq.respectTransparency false in
theorem globalSectionsToResolutionCechCore_quasiIso
    {T : Type} [TopologicalSpace T] {κ : Type} [Finite κ]
    (U : κ → Opens T) (hU : iSup U = ⊤)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (R : InjectiveResolution F) :
    QuasiIso (HomologicalComplex₂.total.map
      (globalSectionsToResolutionCechCore U R) (ComplexShape.up ℕ)) := by
  apply quasiIso_total_of_columnwise
  intro q
  change QuasiIso ((globalSectionsToCechNatTrans U).app (R.cocomplex.X q))
  let e := homEquivSections (R.cocomplex.X q)
  letI : IsIso (AddCommGrpCat.ofHom e.toAddMonoidHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 e.bijective
  letI : QuasiIso (augmentation U (R.cocomplex.X q).obj) :=
    augmentation_quasiIso_of_injective U hU (R.cocomplex.X q)
  dsimp only [globalSectionsToCechNatTrans]
  infer_instance

noncomputable def globalSectionsToResolutionCech
    {T : Type} [TopologicalSpace T] {κ : Type} (U : κ → Opens T)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (R : InjectiveResolution F) :
    globalSectionsBicomplex R ⟶ resolutionCechBicomplex U R := by
  let P := preadditiveCoyoneda.obj (.op (sheafCohomologyUnit (T := T)))
  let S := CochainComplex.single₀ AddCommGrpCat.{0}
  let e : P ⋙ S ≅ P ⋙ S := Iso.refl _
  let compIso := Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℕ)
  exact (singleFlipIso (sheafGlobalSectionsComplex R)).hom ≫
    (HomologicalComplex₂.flipFunctor AddCommGrpCat.{0}
      (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map
        (compIso.hom.app R.cocomplex) ≫
    globalSectionsToResolutionCechCore U R

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem globalSectionsToTotal_quasiIso
    {T : Type} [TopologicalSpace T] {κ : Type} [Finite κ]
    (U : κ → Opens T) (hU : iSup U = ⊤)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (R : InjectiveResolution F) :
    QuasiIso ((globalSectionsBicomplexTotalIso R).inv ≫
      HomologicalComplex₂.total.map (globalSectionsToResolutionCech U R)
        (ComplexShape.up ℕ)) := by
  letI : QuasiIso (HomologicalComplex₂.total.map
      (globalSectionsToResolutionCechCore U R) (ComplexShape.up ℕ)) :=
    globalSectionsToResolutionCechCore_quasiIso U hU R
  rw [globalSectionsToResolutionCech,
    HomologicalComplex₂.total.map_comp,
    HomologicalComplex₂.total.map_comp,
    ← Category.assoc, ← Category.assoc]
  let a := (globalSectionsBicomplexTotalIso R).inv
  let b := HomologicalComplex₂.total.map
    (singleFlipIso (sheafGlobalSectionsComplex R)).hom (ComplexShape.up ℕ)
  let P := preadditiveCoyoneda.obj (.op (sheafCohomologyUnit (T := T)))
  let S := CochainComplex.single₀ AddCommGrpCat.{0}
  let e : P ⋙ S ≅ P ⋙ S := Iso.refl _
  let compIso := Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℕ)
  let c := HomologicalComplex₂.total.map
    ((HomologicalComplex₂.flipFunctor AddCommGrpCat.{0}
      (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map
        (compIso.hom.app R.cocomplex)) (ComplexShape.up ℕ)
  let d := HomologicalComplex₂.total.map
    (globalSectionsToResolutionCechCore U R) (ComplexShape.up ℕ)
  change QuasiIso (((a ≫ b) ≫ c) ≫ d)
  letI : QuasiIso a := by dsimp [a]; infer_instance
  letI : QuasiIso b := by
    dsimp [b]
    apply quasiIso_total_of_isIso
  letI : QuasiIso c := by
    dsimp [c]
    apply quasiIso_total_of_isIso
  letI : QuasiIso d := by dsimp [d]; infer_instance
  letI : QuasiIso (a ≫ b) := quasiIso_comp a b
  letI : QuasiIso ((a ≫ b) ≫ c) := quasiIso_comp (a ≫ b) c
  exact quasiIso_comp ((a ≫ b) ≫ c) d

noncomputable def coefficientCechToResolutionCech
    {T : Type} [TopologicalSpace T] {κ : Type} (U : κ → Opens T)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (R : InjectiveResolution F) :
    coefficientCechBicomplex U F ⟶ resolutionCechBicomplex U R := by
  let flipF := HomologicalComplex₂.flipFunctor AddCommGrpCat.{0}
    (ComplexShape.up ℕ) (ComplexShape.up ℕ)
  let K := complex U F.obj
  let singleIso := HomologicalComplex.singleMapHomologicalComplex
    (sheafCechFunctor U) (ComplexShape.up ℕ) 0
  exact (flipF.mapIso (singleFlipIso K)).inv ≫
    flipF.map (singleIso.inv.app F) ≫
    flipF.map
      (((sheafCechFunctor U).mapHomologicalComplex (ComplexShape.up ℕ)).map R.ι)

end
end Submission.Cech

open CategoryTheory CategoryTheory.Limits
open Opposite TopologicalSpace

namespace Submission.Cech

noncomputable section

universe u v

abbrev representableResolutionComplex {C : Type u} [Category.{v} C]
    [Preadditive C] [HasZeroObject C]
    (A : C) {F : C} (R : InjectiveResolution F) :
    CochainComplex AddCommGrpCat.{v} ℕ :=
  ((preadditiveCoyoneda.obj (.op A)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj R.cocomplex

lemma representableResolution_exactAt_succ
    {C : Type u} [Category.{v} C] [Abelian C]
    (A : C) [HasExt C] {F : C} (R : InjectiveResolution F) (n : ℕ)
    [Subsingleton (Abelian.Ext A F (n + 1))] :
    (representableResolutionComplex A R).ExactAt (n + 1) := by
  rw [cochain_exactAt_succ_iff]
  intro z hz
  change A ⟶ R.cocomplex.X (n + 1) at z
  change z ≫ R.cocomplex.d (n + 1) (n + 2) = 0 at hz
  have hext : R.extMk z (n + 2) rfl hz = 0 := Subsingleton.elim _ _
  obtain ⟨b, hb⟩ :=
    (R.extMk_eq_zero_iff z (n + 2) rfl hz n rfl).mp hext
  exact ⟨b, hb⟩

end
end Submission.Cech

namespace Submission.Cech
noncomputable section

universe u v

noncomputable def representableResolutionMap
    {C : Type u} [Category.{v} C] [Abelian C]
    (A : C) {F : C} (R : InjectiveResolution F) :
    (CochainComplex.single₀ AddCommGrpCat.{v}).obj
        ((preadditiveCoyoneda.obj (.op A)).obj F) ⟶
      representableResolutionComplex A R :=
  (HomologicalComplex.singleMapHomologicalComplex
      (preadditiveCoyoneda.obj (.op A)) (ComplexShape.up ℕ) 0).inv.app F ≫
    ((preadditiveCoyoneda.obj (.op A)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map R.ι

set_option backward.isDefEq.respectTransparency false in
theorem representableResolutionMap_quasiIso
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt C]
    (A : C) {F : C} (R : InjectiveResolution F)
    (hpos : ∀ n : ℕ, Subsingleton (Abelian.Ext A F (n + 1))) :
    QuasiIso (representableResolutionMap A R) := by
  rw [quasiIso_iff]
  intro q
  cases q with
  | zero =>
      rw [quasiIsoAt_iff]
      apply ProbeAssembly.shortComplex_quasiIso_of_element_conditions
      · intro z hz
        change A ⟶ R.cocomplex.X 0 at z
        have hz' : z ≫ R.cocomplex.d 0 1 = 0 := by
          change (fun g : A ⟶ R.cocomplex.X 0 =>
            g ≫ R.cocomplex.d 0 ((ComplexShape.up ℕ).next 0)) z = 0 at hz
          rw [CochainComplex.next] at hz
          simpa using hz
        let z₁ := R.exact₀.lift z hz'
        refine ⟨z₁, ?_, 0, ?_⟩
        · rfl
        · have heq : z₁ ≫ R.ι.f 0 - z = 0 := by
            rw [R.exact₀.lift_f]
            simp
          simp [representableResolutionMap, representableResolutionComplex,
            preadditiveCoyoneda, preadditiveCoyonedaObj_map]
          change (fun g : A ⟶ F => g ≫ R.ι.f 0) ((fun g => g) z₁) - z = 0
          exact heq
      · intro z hz b hb
        change A ⟶ F at z
        have hb' : z ≫ R.ι.f 0 = 0 := by
          have hb' := hb
          simp [representableResolutionMap, representableResolutionComplex,
            preadditiveCoyoneda, preadditiveCoyonedaObj_map] at hb'
          change (fun g : A ⟶ F => g ≫ R.ι.f 0) ((fun g => g) z) = 0 at hb'
          exact hb'
        have hz0 : z = 0 := by
          apply (cancel_mono (R.ι.f 0)).1
          simpa using hb'
        refine ⟨0, ?_⟩
        change 0 = z
        exact hz0.symm
  | succ n =>
      apply (quasiIsoAt_iff_exactAt (representableResolutionMap A R)
        (n + 1) (HomologicalComplex.ExactAt.of_isZero
          (HomologicalComplex.isZero_single_obj_X
            (ComplexShape.up ℕ) 0
            ((preadditiveCoyoneda.obj (.op A)).obj F) (n + 1) (by omega)))).2
      letI : Subsingleton (Abelian.Ext A F (n + 1)) := hpos n
      exact representableResolution_exactAt_succ A R n

noncomputable def sectionsToResolution_homologyZeroIso
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt C]
    (A : C) {F : C} (R : InjectiveResolution F)
    (hpos : ∀ n : ℕ, Subsingleton (Abelian.Ext A F (n + 1))) :
    ((preadditiveCoyoneda.obj (.op A)).obj F) ≅
      (representableResolutionComplex A R).homology 0 := by
  let h := representableResolutionMap A R
  letI : QuasiIso h := representableResolutionMap_quasiIso A R hpos
  exact (HomologicalComplex.singleObjHomologySelfIso
    (ComplexShape.up ℕ) 0 ((preadditiveCoyoneda.obj (.op A)).obj F)).symm ≪≫
      asIso (HomologicalComplex.homologyMap h 0)

lemma sectionsToResolution_homologyZeroIso_hom
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt C]
    (A : C) {F : C} (R : InjectiveResolution F)
    (hpos : ∀ n : ℕ, Subsingleton (Abelian.Ext A F (n + 1))) :
    (sectionsToResolution_homologyZeroIso A R hpos).hom =
      (HomologicalComplex.singleObjHomologySelfIso
        (ComplexShape.up ℕ) 0
          ((preadditiveCoyoneda.obj (.op A)).obj F)).inv ≫
        HomologicalComplex.homologyMap (representableResolutionMap A R) 0 := by
  rfl

end
end Submission.Cech

namespace Submission.Cech
noncomputable section

set_option backward.isDefEq.respectTransparency false in
lemma cechXDegreeIso_naturality
    {T : Type} [TopologicalSpace T] {m : ℕ} (U : Fin m → Opens T)
    {P Q : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{0}} (g : P ⟶ Q)
    (p : ℕ) :
    ((CategoryTheory.cechComplexFunctor U).map g).f p ≫
        (cechXDegreeIso U Q p).hom =
      (cechXDegreeIso U P p).hom ≫
        Limits.Pi.map (fun x : Fin (p + 1) → Fin m =>
          g.app (.op (cechIntersection U x))) := by
  apply Pi.hom_ext _ _ fun x => ?_
  rw [Category.assoc]
  erw [cechXDegreeIso_hom_π]
  slice_rhs 2 3 => rw [Limits.Pi.map_π]
  slice_rhs 1 2 => erw [cechXDegreeIso_hom_π]
  unfold CategoryTheory.cechComplexFunctor
  rw [FormalCoproduct.cochainComplexFunctor_map_f]
  erw [Limits.Pi.map_π_assoc]
  convert congrArg
    (fun k => Pi.π (fun x : Fin (p + 1) → Fin m =>
      P.obj (op (∏ᶜ (U ∘ x)))) x ≫ k)
    (g.naturality (cechIntersectionIso U x).inv.op).symm using 1 <;>
    rfl

end
end Submission.Cech

namespace Submission.Cech
noncomputable section

noncomputable def representableEvaluationNatIso
    {T : Type} [TopologicalSpace T] (W : Opens T) :
    preadditiveCoyoneda.obj (.op
      ((presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj
        (yoneda.obj W ⋙ AddCommGrpCat.free))) ≅
      (sheafSections (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj (.op W) :=
  NatIso.ofComponents (fun F =>
    (Probe.sheafifiedFreeYonedaAddEquiv
      (Opens.grothendieckTopology T) F W).toAddCommGrpIso) (fun g => by
        ext a
        exact Probe.sheafifiedFreeYonedaAddEquiv_naturality
          (Opens.grothendieckTopology T) g W a)

noncomputable def finiteRepresentableFunctor
    {T : Type} [TopologicalSpace T] {α : Type} (W : α → Opens T) :
    Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  Functor.pi' (fun x => preadditiveCoyoneda.obj (.op
    ((presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj
      (yoneda.obj (W x) ⋙ AddCommGrpCat.free)))) ⋙ Pi.functor α

noncomputable def finiteEvaluationFunctor
    {T : Type} [TopologicalSpace T] {α : Type} (W : α → Opens T) :
    Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  Functor.pi' (fun x =>
    (sheafSections (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj (.op (W x))) ⋙
      Pi.functor α

noncomputable def finiteRepresentableEvaluationNatIso
    {T : Type} [TopologicalSpace T] {α : Type} (W : α → Opens T) :
    finiteRepresentableFunctor W ≅ finiteEvaluationFunctor W :=
by
  let F := Functor.pi' (fun x => preadditiveCoyoneda.obj (.op
    ((presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj
      (yoneda.obj (W x) ⋙ AddCommGrpCat.free))))
  let G := Functor.pi' (fun x =>
    (sheafSections (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj (.op (W x)))
  let e : F ≅ G := NatIso.pi' (F := F) (G := G) (fun x => by
    change preadditiveCoyoneda.obj (.op
      ((presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj
        (yoneda.obj (W x) ⋙ AddCommGrpCat.free))) ≅
      (sheafSections (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj (.op (W x))
    exact representableEvaluationNatIso (W x))
  exact Functor.isoWhiskerRight e (Pi.functor α)

end
end Submission.Cech

namespace Submission.Cech
noncomputable section

noncomputable def cechDegreeEvaluationNatIso
    {T : Type} [TopologicalSpace T] {m : ℕ} (U : Fin m → Opens T) (p : ℕ) :
    sheafCechFunctor U ⋙
        HomologicalComplex.eval AddCommGrpCat.{0} (ComplexShape.up ℕ) p ≅
      finiteEvaluationFunctor (fun x : Fin (p + 1) → Fin m =>
        cechIntersection U x) :=
  NatIso.ofComponents (fun F => cechXDegreeIso U F.obj p) (fun g => by
    exact cechXDegreeIso_naturality U g.hom p)

end
end Submission.Cech

namespace Submission.Cech
noncomputable section

noncomputable def finiteRepresentableFamilyFunctor
    {T : Type} [TopologicalSpace T] {α : Type} (W : α → Opens T)
    : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0} ⥤
        Discrete α ⥤ AddCommGrpCat.{0} where
  obj F := Discrete.functor (fun x =>
    (preadditiveCoyoneda.obj (.op
      ((presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj
        (yoneda.obj (W x) ⋙ AddCommGrpCat.free)))).obj F)
  map g := Discrete.natTrans (fun x =>
    (preadditiveCoyoneda.obj (.op
      ((presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj
        (yoneda.obj (W x.as) ⋙ AddCommGrpCat.free)))).map g)
  map_id F := by
    ext ⟨x⟩
    simp
  map_comp g h := by
    ext ⟨x⟩
    simp

instance finiteRepresentableFamilyFunctor_additive
    {T : Type} [TopologicalSpace T] {α : Type} (W : α → Opens T) :
    (finiteRepresentableFamilyFunctor W).Additive where
  map_add := by
    intro F G f g
    apply NatTrans.ext
    funext x
    rcases x with ⟨x⟩
    exact (preadditiveCoyoneda.obj (.op
      ((presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj
        (yoneda.obj (W x) ⋙ AddCommGrpCat.free)))).map_add

noncomputable def finiteRepresentableFamilyResolutionMap
    {T : Type} [TopologicalSpace T] {α : Type} (W : α → Opens T)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (R : InjectiveResolution F) :
    (CochainComplex.single₀ (Discrete α ⥤ AddCommGrpCat.{0})).obj
        ((finiteRepresentableFamilyFunctor W).obj F) ⟶
      (((finiteRepresentableFamilyFunctor W).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj R.cocomplex) :=
  (HomologicalComplex.singleMapHomologicalComplex
      (finiteRepresentableFamilyFunctor W) (ComplexShape.up ℕ) 0).inv.app F ≫
    ((finiteRepresentableFamilyFunctor W).mapHomologicalComplex
      (ComplexShape.up ℕ)).map R.ι

set_option backward.isDefEq.respectTransparency false in
theorem finiteRepresentableFamilyResolutionMap_quasiIso
    {T : Type} [TopologicalSpace T] {α : Type} [Finite α] (W : α → Opens T)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (R : InjectiveResolution F)
    (hpos : ∀ x n, Subsingleton (F.H' (n + 1) (W x))) :
    QuasiIso (finiteRepresentableFamilyResolutionMap W R) := by
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  rintro ⟨x⟩
  let A :=
    ((presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj
      (yoneda.obj (W x) ⋙ AddCommGrpCat.free))
  let E := (evaluation (Discrete α) AddCommGrpCat.{0}).obj ⟨x⟩
  let P := preadditiveCoyoneda.obj (.op A)
  let e : finiteRepresentableFamilyFunctor W ⋙ E ≅ P :=
    NatIso.ofComponents (fun _ => Iso.refl _)
  let sourceIso := (HomologicalComplex.singleMapHomologicalComplex E
    (ComplexShape.up ℕ) 0).app ((finiteRepresentableFamilyFunctor W).obj F)
  let targetIso := (Functor.mapHomologicalComplexCompIso e
    (ComplexShape.up ℕ)).app R.cocomplex
  let g := (E.mapHomologicalComplex (ComplexShape.up ℕ)).map
    (finiteRepresentableFamilyResolutionMap W R)
  let h := representableResolutionMap A R
  have hcomm : sourceIso.hom ≫ h = g ≫ targetIso.hom := by
    apply HomologicalComplex.Hom.ext
    funext n
    cases n <;> rfl
  haveI : QuasiIso h := representableResolutionMap_quasiIso A R (hpos x)
  exact quasiIso_of_arrow_mk_iso h g
    (Arrow.isoMk' g h sourceIso targetIso hcomm).symm

end
end Submission.Cech

namespace Submission.Cech
noncomputable section

noncomputable def finiteRepresentableLimitResolutionMap
    {T : Type} [TopologicalSpace T] {α : Type} [Finite α] (W : α → Opens T)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (R : InjectiveResolution F) :
    ((Limits.lim (J := Discrete α) (C := AddCommGrpCat.{0})).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj
        ((CochainComplex.single₀ (Discrete α ⥤ AddCommGrpCat.{0})).obj
          ((finiteRepresentableFamilyFunctor W).obj F)) ⟶
    ((Limits.lim (J := Discrete α) (C := AddCommGrpCat.{0})).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj
        (((finiteRepresentableFamilyFunctor W).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj R.cocomplex) :=
  ((Limits.lim (J := Discrete α) (C := AddCommGrpCat.{0})).mapHomologicalComplex
    (ComplexShape.up ℕ)).map (finiteRepresentableFamilyResolutionMap W R)

set_option synthInstance.maxHeartbeats 100000 in
theorem finiteRepresentableLimitResolutionMap_quasiIso
    {T : Type} [TopologicalSpace T] {α : Type} [Finite α] (W : α → Opens T)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (R : InjectiveResolution F)
    (hpos : ∀ x n, Subsingleton (F.H' (n + 1) (W x))) :
    QuasiIso (finiteRepresentableLimitResolutionMap W R) := by
  let L := Limits.lim (J := Discrete α) (C := AddCommGrpCat.{0})
  letI : L.Additive := Functor.additive_of_preserves_binary_products L
  letI : QuasiIso (finiteRepresentableFamilyResolutionMap W R) :=
    finiteRepresentableFamilyResolutionMap_quasiIso W R hpos
  dsimp [finiteRepresentableLimitResolutionMap]
  infer_instance

noncomputable def finiteRepresentableLimitNatIso
    {T : Type} [TopologicalSpace T] {α : Type} [Finite α] (W : α → Opens T) :
    finiteRepresentableFamilyFunctor W ⋙
        Limits.lim (J := Discrete α) (C := AddCommGrpCat.{0}) ≅
      finiteRepresentableFunctor W := by
  let P := Functor.pi' (fun x => preadditiveCoyoneda.obj (.op
    ((presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj
      (yoneda.obj (W x) ⋙ AddCommGrpCat.free))))
  let E := piEquivalenceFunctorDiscrete α AddCommGrpCat.{0}
  let e₁ : finiteRepresentableFamilyFunctor W ≅ P ⋙ E.functor :=
    NatIso.ofComponents (fun _ => Iso.refl _)
  exact Functor.isoWhiskerRight e₁
      (Limits.lim (J := Discrete α) (C := AddCommGrpCat.{0})) ≪≫
    Functor.isoWhiskerLeft P
      (piEquivalenceFunctorDiscreteCompLim (C := AddCommGrpCat.{0}) α)

instance finiteRepresentableFunctor_additive
    {T : Type} [TopologicalSpace T] {α : Type} [Finite α]
    (W : α → Opens T) : (finiteRepresentableFunctor W).Additive := by
  let L := Limits.lim (J := Discrete α) (C := AddCommGrpCat.{0})
  letI : L.Additive := Functor.additive_of_preserves_binary_products L
  exact Functor.additive_of_iso (finiteRepresentableLimitNatIso W)

noncomputable def finiteRepresentableResolutionMap
    {T : Type} [TopologicalSpace T] {α : Type} [Finite α] (W : α → Opens T)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (R : InjectiveResolution F) :
    (CochainComplex.single₀ AddCommGrpCat.{0}).obj
        ((finiteRepresentableFunctor W).obj F) ⟶
      (((finiteRepresentableFunctor W).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj R.cocomplex) := by
  let L := Limits.lim (J := Discrete α) (C := AddCommGrpCat.{0})
  letI : L.Additive := Functor.additive_of_preserves_binary_products L
  let e := finiteRepresentableLimitNatIso W
  let sourceIso₁ := (HomologicalComplex.singleMapHomologicalComplex L
    (ComplexShape.up ℕ) 0).app ((finiteRepresentableFamilyFunctor W).obj F)
  let sourceIso₂ := (CochainComplex.single₀ AddCommGrpCat.{0}).mapIso (e.app F)
  let sourceIso := sourceIso₁ ≪≫ sourceIso₂
  let targetIso := (Functor.mapHomologicalComplexCompIso e
    (ComplexShape.up ℕ)).app R.cocomplex
  exact sourceIso.inv ≫ finiteRepresentableLimitResolutionMap W R ≫ targetIso.hom

set_option backward.isDefEq.respectTransparency false in
theorem finiteRepresentableResolutionMap_quasiIso
    {T : Type} [TopologicalSpace T] {α : Type} [Finite α] (W : α → Opens T)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (R : InjectiveResolution F)
    (hpos : ∀ x n, Subsingleton (F.H' (n + 1) (W x))) :
    QuasiIso (finiteRepresentableResolutionMap W R) := by
  let L := Limits.lim (J := Discrete α) (C := AddCommGrpCat.{0})
  letI : L.Additive := Functor.additive_of_preserves_binary_products L
  let e := finiteRepresentableLimitNatIso W
  let sourceIso₁ := (HomologicalComplex.singleMapHomologicalComplex L
    (ComplexShape.up ℕ) 0).app ((finiteRepresentableFamilyFunctor W).obj F)
  let sourceIso₂ := (CochainComplex.single₀ AddCommGrpCat.{0}).mapIso (e.app F)
  let sourceIso := sourceIso₁ ≪≫ sourceIso₂
  let targetIso := (Functor.mapHomologicalComplexCompIso e
    (ComplexShape.up ℕ)).app R.cocomplex
  let a := sourceIso.inv
  let g := finiteRepresentableLimitResolutionMap W R
  let c := targetIso.hom
  change QuasiIso ((a ≫ g) ≫ c)
  letI : QuasiIso a := by dsimp [a]; infer_instance
  haveI : QuasiIso g := finiteRepresentableLimitResolutionMap_quasiIso W R hpos
  letI : QuasiIso c := by dsimp [c]; infer_instance
  letI : QuasiIso (a ≫ g) := quasiIso_comp a g
  exact quasiIso_comp (a ≫ g) c

end
end Submission.Cech

namespace Submission.Cech
noncomputable section

universe u₁ v₁ u₂ v₂

noncomputable def resolutionUnitMap
    {C : Type u₁} [Category.{v₁} C] [Abelian C]
    {D : Type u₂} [Category.{v₂} D] [Abelian D]
    (P : C ⥤ D) [P.Additive] {F : C} (R : InjectiveResolution F) :
    (CochainComplex.single₀ D).obj (P.obj F) ⟶
      (P.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex :=
  (HomologicalComplex.singleMapHomologicalComplex P
    (ComplexShape.up ℕ) 0).inv.app F ≫
  (P.mapHomologicalComplex (ComplexShape.up ℕ)).map R.ι

set_option backward.isDefEq.respectTransparency false in
theorem resolutionUnitMap_quasiIso_iff_of_natIso
    {C : Type u₁} [Category.{v₁} C] [Abelian C]
    {D : Type u₂} [Category.{v₂} D] [Abelian D]
    {P Q : C ⥤ D} [P.Additive] [Q.Additive] (e : P ≅ Q)
    {F : C} (R : InjectiveResolution F) :
    QuasiIso (resolutionUnitMap P R) ↔ QuasiIso (resolutionUnitMap Q R) := by
  let sourceIso := (CochainComplex.single₀ D).mapIso (e.app F)
  let targetIso := (NatIso.mapHomologicalComplex e
    (ComplexShape.up ℕ)).app R.cocomplex
  let p := resolutionUnitMap P R
  let q := resolutionUnitMap Q R
  have hcomm : sourceIso.hom ≫ q = p ≫ targetIso.hom := by
    apply HomologicalComplex.Hom.ext
    funext n
    cases n with
    | zero =>
      simp [sourceIso, targetIso, p, q, resolutionUnitMap]
    | succ n =>
      simp [sourceIso, targetIso, p, q, resolutionUnitMap]
  exact quasiIso_iff_of_arrow_mk_iso p q
    (Arrow.isoMk' p q sourceIso targetIso hcomm)

end
end Submission.Cech

namespace Submission.Cech
noncomputable section

universe u₁ v₁ u₂ v₂ u₃ v₃

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem resolutionUnitMap_comp_quasiIso
    {C : Type u₁} [Category.{v₁} C] [Abelian C]
    {D : Type u₂} [Category.{v₂} D] [Abelian D]
    {E : Type u₃} [Category.{v₃} E] [Abelian E]
    (P : C ⥤ D) [P.Additive] (L : D ⥤ E) [L.Additive]
    [L.PreservesHomology]
    {F : C} (R : InjectiveResolution F)
    [QuasiIso (resolutionUnitMap P R)] :
    QuasiIso (resolutionUnitMap (P ⋙ L) R) := by
  let sourceIso := (HomologicalComplex.singleMapHomologicalComplex L
    (ComplexShape.up ℕ) 0).app (P.obj F)
  let e : P ⋙ L ≅ P ⋙ L := Iso.refl _
  let targetIso := (Functor.mapHomologicalComplexCompIso e
    (ComplexShape.up ℕ)).app R.cocomplex
  let p := (L.mapHomologicalComplex (ComplexShape.up ℕ)).map
    (resolutionUnitMap P R)
  let q := resolutionUnitMap (P ⋙ L) R
  have hcomm : sourceIso.hom ≫ q = p ≫ targetIso.hom := by
    apply HomologicalComplex.Hom.ext
    funext n
    cases n with
    | zero =>
      simp [sourceIso, targetIso, p, q, e, resolutionUnitMap]
    | succ n =>
      simp [sourceIso, targetIso, p, q, e, resolutionUnitMap]
  haveI : QuasiIso p := by dsimp [p]; infer_instance
  exact quasiIso_of_arrow_mk_iso p q
    (Arrow.isoMk' p q sourceIso targetIso hcomm)

set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
theorem finiteRepresentableStandardResolutionMap_quasiIso
    {T : Type} [TopologicalSpace T] {α : Type} [Finite α] (W : α → Opens T)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (R : InjectiveResolution F)
    (hpos : ∀ x n, Subsingleton (F.H' (n + 1) (W x))) :
    QuasiIso (resolutionUnitMap (finiteRepresentableFunctor W) R) := by
  let L := Limits.lim (J := Discrete α) (C := AddCommGrpCat.{0})
  letI : L.Additive := Functor.additive_of_preserves_binary_products L
  haveI : QuasiIso (resolutionUnitMap
      (finiteRepresentableFamilyFunctor W) R) := by
    change QuasiIso (finiteRepresentableFamilyResolutionMap W R)
    exact finiteRepresentableFamilyResolutionMap_quasiIso W R hpos
  haveI : QuasiIso (resolutionUnitMap
      (finiteRepresentableFamilyFunctor W ⋙ L) R) :=
    resolutionUnitMap_comp_quasiIso (finiteRepresentableFamilyFunctor W) L R
  exact (resolutionUnitMap_quasiIso_iff_of_natIso
    (finiteRepresentableLimitNatIso W) R).mp inferInstance

end
end Submission.Cech

namespace Submission.Cech
noncomputable section

instance finiteEvaluationFunctor_additive
    {T : Type} [TopologicalSpace T] {α : Type} [Finite α]
    (W : α → Opens T) : (finiteEvaluationFunctor W).Additive :=
  Functor.additive_of_iso (finiteRepresentableEvaluationNatIso W)

set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
theorem finiteEvaluationResolutionMap_quasiIso
    {T : Type} [TopologicalSpace T] {α : Type} [Finite α] (W : α → Opens T)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (R : InjectiveResolution F)
    (hpos : ∀ x n, Subsingleton (F.H' (n + 1) (W x))) :
    QuasiIso (resolutionUnitMap (finiteEvaluationFunctor W) R) := by
  haveI : QuasiIso (resolutionUnitMap (finiteRepresentableFunctor W) R) :=
    finiteRepresentableStandardResolutionMap_quasiIso W R hpos
  exact (resolutionUnitMap_quasiIso_iff_of_natIso
    (finiteRepresentableEvaluationNatIso W) R).mp inferInstance

instance sheafCechEval_additive
    {T : Type} [TopologicalSpace T] {m : ℕ} (U : Fin m → Opens T)
    (p : ℕ) : (sheafCechFunctor U ⋙
      HomologicalComplex.eval AddCommGrpCat.{0} (ComplexShape.up ℕ) p).Additive :=
  Functor.additive_of_iso (cechDegreeEvaluationNatIso U p).symm

instance sheafCechFunctor_additive
    {T : Type} [TopologicalSpace T] {m : ℕ} (U : Fin m → Opens T) :
    (sheafCechFunctor U).Additive where
  map_add := by
    intro F G f g
    apply HomologicalComplex.Hom.ext
    funext p
    let Q := sheafCechFunctor U ⋙
      HomologicalComplex.eval AddCommGrpCat.{0} (ComplexShape.up ℕ) p
    letI : Q.Additive := sheafCechEval_additive U p
    exact Q.map_add

set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
theorem cechDegreeResolutionMap_quasiIso
    {T : Type} [TopologicalSpace T] {m : ℕ} (U : Fin m → Opens T)
    (p : ℕ) {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (R : InjectiveResolution F)
    (hpos : ∀ (x : Fin (p + 1) → Fin m) (n : ℕ),
      Subsingleton (F.H' (n + 1) (cechIntersection U x))) :
    QuasiIso (resolutionUnitMap
      (sheafCechFunctor U ⋙
        HomologicalComplex.eval AddCommGrpCat.{0} (ComplexShape.up ℕ) p) R) := by
  let Q := sheafCechFunctor U ⋙
    HomologicalComplex.eval AddCommGrpCat.{0} (ComplexShape.up ℕ) p
  letI : Q.Additive :=
    Functor.additive_of_iso (cechDegreeEvaluationNatIso U p).symm
  haveI : QuasiIso (resolutionUnitMap
      (finiteEvaluationFunctor (fun x : Fin (p + 1) → Fin m =>
        cechIntersection U x)) R) :=
    finiteEvaluationResolutionMap_quasiIso _ R hpos
  exact (resolutionUnitMap_quasiIso_iff_of_natIso
    (cechDegreeEvaluationNatIso U p) R).mpr inferInstance

set_option backward.defeqAttrib.useBackward true in
theorem coefficientCechToResolutionCechCore_quasiIso
    {T : Type} [TopologicalSpace T] {m : ℕ} (U : Fin m → Opens T)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (R : InjectiveResolution F)
    (hpos : ∀ (p : ℕ) (x : Fin (p + 1) → Fin m) (n : ℕ),
      Subsingleton (F.H' (n + 1) (cechIntersection U x))) :
    QuasiIso (HomologicalComplex₂.total.map
      (coefficientCechToResolutionCech U R) (ComplexShape.up ℕ)) := by
  apply quasiIso_total_of_rowwise
  intro p
  let Q := sheafCechFunctor U ⋙
    HomologicalComplex.eval AddCommGrpCat.{0} (ComplexShape.up ℕ) p
  letI : Q.Additive :=
    Functor.additive_of_iso (cechDegreeEvaluationNatIso U p).symm
  haveI : QuasiIso (resolutionUnitMap
      (sheafCechFunctor U ⋙
        HomologicalComplex.eval AddCommGrpCat.{0} (ComplexShape.up ℕ) p) R) :=
    cechDegreeResolutionMap_quasiIso U p R (hpos p)
  let E := HomologicalComplex.eval AddCommGrpCat.{0} (ComplexShape.up ℕ) p
  let Q := sheafCechFunctor U ⋙ E
  let e : sheafCechFunctor U ⋙ E ≅ Q := Iso.refl _
  let targetIso := (Functor.mapHomologicalComplexCompIso e
    (ComplexShape.up ℕ)).app R.cocomplex
  let g := (coefficientCechToResolutionCech U R).f p
  let h := resolutionUnitMap Q R
  let sourceIso : (coefficientCechBicomplex U F).X p ≅
      (CochainComplex.single₀ AddCommGrpCat.{0}).obj (Q.obj F) := by
    change ((rightSingleBicomplex (complex U F.obj)).X p) ≅
      (CochainComplex.single₀ AddCommGrpCat.{0}).obj ((complex U F.obj).X p)
    exact Iso.refl _
  have hcomm : h = g ≫ targetIso.hom := by
    apply HomologicalComplex.Hom.ext
    funext q
    cases q with
    | zero =>
      simp [h, g, Q, E, e, targetIso, resolutionUnitMap,
        coefficientCechToResolutionCech, singleFlipIso, singleFlipXIso]
      change ((CategoryTheory.cechComplexFunctor U).map (R.ι.f 0).hom).f p =
        ((CategoryTheory.cechComplexFunctor U).map (R.ι.f 0).hom).f p
      rfl
    | succ q =>
      exact (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.up ℕ) 0 ((complex U F.obj).X p) (q + 1)
          (by omega)).eq_of_src _ _
  exact quasiIso_of_arrow_mk_iso h g
    (Arrow.isoMk' g h sourceIso targetIso (by
      apply HomologicalComplex.Hom.ext
      funext q
      have hq := HomologicalComplex.congr_hom hcomm q
      cases q with
      | zero =>
        change h.f 0 = g.f 0 ≫ targetIso.hom.f 0
        exact hq
      | succ q =>
        exact (HomologicalComplex.isZero_single_obj_X
          (ComplexShape.up ℕ) 0 ((complex U F.obj).X p) (q + 1)
            (by omega)).eq_of_src _ _)).symm

set_option maxHeartbeats 1000000 in
theorem coefficientCechToResolutionCechCore_quasiIso_of_affine
    {X : Scheme.{0}} [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent]
    {m : ℕ} (U : Fin m → X.Opens)
    (hAffine : ∀ (p : ℕ) (x : Fin (p + 1) → Fin m),
      IsAffineOpen (cechIntersection U x))
    (R : InjectiveResolution M.sheaf) :
    QuasiIso (HomologicalComplex₂.total.map
      (coefficientCechToResolutionCech U R) (ComplexShape.up ℕ)) := by
  apply coefficientCechToResolutionCechCore_quasiIso U R
  intro p x n
  have hzero := isZero_sheafH_intersection M U x (hAffine p x) n
  letI : Subsingleton
      ((M.sheaf.over (cechIntersection U x)).H (n + 1)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp hzero
  exact (Submission.SheafCohomology.hPrimeAddEquivOver
    (Opens.grothendieckTopology X) M.sheaf (n + 1)
      (cechIntersection U x)).toEquiv.subsingleton

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem cechToTotal_quasiIso
    {X : Scheme.{0}} [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent]
    {m : ℕ} (U : Fin m → X.Opens)
    (hAffine : ∀ (p : ℕ) (x : Fin (p + 1) → Fin m),
      IsAffineOpen (cechIntersection U x))
    (R : InjectiveResolution M.sheaf) :
    QuasiIso ((coefficientCechBicomplexTotalIso U M.sheaf).inv ≫
      HomologicalComplex₂.total.map
        (coefficientCechToResolutionCech U R) (ComplexShape.up ℕ)) := by
  let a := (coefficientCechBicomplexTotalIso U M.sheaf).inv
  let b := HomologicalComplex₂.total.map
    (coefficientCechToResolutionCech U R) (ComplexShape.up ℕ)
  letI : QuasiIso a := by dsimp [a]; infer_instance
  letI : QuasiIso b := by
    dsimp [b]
    exact coefficientCechToResolutionCechCore_quasiIso_of_affine
      M U hAffine R
  exact quasiIso_comp a b

noncomputable def cechToResolutionTotal
    {X : Scheme.{0}} [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent]
    {m : ℕ} (U : Fin m → X.Opens) :
    complex U M.sheaf.obj ⟶
      resolutionCechTotal U (injectiveResolution M.sheaf) :=
  (coefficientCechBicomplexTotalIso U M.sheaf).inv ≫
    HomologicalComplex₂.total.map
      (coefficientCechToResolutionCech U (injectiveResolution M.sheaf))
        (ComplexShape.up ℕ)

noncomputable def globalSectionsToResolutionTotal
    {X : Scheme.{0}} (M : X.Modules)
    {m : ℕ} (U : Fin m → X.Opens) :
    sheafGlobalSectionsComplex (injectiveResolution M.sheaf) ⟶
      resolutionCechTotal U (injectiveResolution M.sheaf) :=
  (globalSectionsBicomplexTotalIso (injectiveResolution M.sheaf)).inv ≫
    HomologicalComplex₂.total.map
      (globalSectionsToResolutionCech U (injectiveResolution M.sheaf))
        (ComplexShape.up ℕ)

set_option maxHeartbeats 1600000 in
noncomputable def cechHomologyAddEquivResolutionTotal
    {X : Scheme.{0}} [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent]
    {m : ℕ} (U : Fin m → X.Opens)
    (hAffine : ∀ (p : ℕ) (x : Fin (p + 1) → Fin m),
      IsAffineOpen (cechIntersection U x))
    (n : ℕ) :
    ((complex U M.sheaf.obj).homology n : AddCommGrpCat.{0}) ≃+
      (resolutionCechTotal U (injectiveResolution M.sheaf)).homology n := by
  letI : QuasiIso (cechToResolutionTotal M U) :=
    cechToTotal_quasiIso M U hAffine (injectiveResolution M.sheaf)
  exact (asIso (HomologicalComplex.homologyMap
    (cechToResolutionTotal M U) n)).addCommGroupIsoToAddEquiv

set_option maxHeartbeats 1600000 in
noncomputable def resolutionTotalHomologyAddEquivGlobalSections
    {X : Scheme.{0}} (M : X.Modules)
    {m : ℕ} (U : Fin m → X.Opens) (hU : iSup U = ⊤)
    (n : ℕ) :
    ((resolutionCechTotal U (injectiveResolution M.sheaf)).homology n :
      AddCommGrpCat.{0}) ≃+
      (sheafGlobalSectionsComplex
        (injectiveResolution M.sheaf)).homology n := by
  letI : QuasiIso (globalSectionsToResolutionTotal M U) :=
    globalSectionsToTotal_quasiIso U hU (injectiveResolution M.sheaf)
  exact (asIso (HomologicalComplex.homologyMap
    (globalSectionsToResolutionTotal M U) n)).symm.addCommGroupIsoToAddEquiv

noncomputable def globalSectionsHomologyAddEquivExtended
    {X : Scheme.{0}} (M : X.Modules) (n : ℕ) :
    ((sheafGlobalSectionsComplex
      (injectiveResolution M.sheaf)).homology n : AddCommGrpCat.{0}) ≃+
      ((extendUpNat).obj
        (sheafGlobalSectionsComplex
          (injectiveResolution M.sheaf))).homology (n : ℤ) :=
  (extendUpNatHomologyIso
    (sheafGlobalSectionsComplex (injectiveResolution M.sheaf)) n).symm.addCommGroupIsoToAddEquiv

noncomputable def extendedGlobalSectionsHomologyAddEquivHomComplex
    {X : Scheme.{0}} (M : X.Modules) (n : ℕ) :
    (((extendUpNat).obj
      (sheafGlobalSectionsComplex
        (injectiveResolution M.sheaf))).homology (n : ℤ) : AddCommGrpCat.{0}) ≃+
      (sheafHomComplex (injectiveResolution M.sheaf)).homology (n : ℤ) :=
  ((HomologicalComplex.homologyFunctor AddCommGrpCat.{0}
    (ComplexShape.up ℤ) (n : ℤ)).mapIso
      (globalSectionsComplexIsoHomComplex
        (injectiveResolution M.sheaf))).addCommGroupIsoToAddEquiv

noncomputable def homComplexHomologyAddEquivSheafHOfResolution
    {T : Type} [TopologicalSpace T]
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (I : InjectiveResolution F) (n : ℕ) :
    ((sheafHomComplex I).homology (n : ℤ) : AddCommGrpCat.{0}) ≃+ F.H n :=
  (CochainComplex.HomComplex.homologyAddEquiv
    ((CochainComplex.singleFunctor
      (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
        (sheafCohomologyUnit (T := T)))
    I.cochainComplex (n : ℤ)).trans I.extAddEquivCohomologyClass.symm

noncomputable def homComplexHomologyAddEquivSheafH
    {X : Scheme.{0}} (M : X.Modules) (n : ℕ) :
    ((sheafHomComplex
      (injectiveResolution M.sheaf)).homology (n : ℤ) : AddCommGrpCat.{0}) ≃+
      M.sheaf.H n :=
  homComplexHomologyAddEquivSheafHOfResolution
    (injectiveResolution M.sheaf) n

noncomputable def globalSectionsHomologyAddEquivSheafHOfResolution
    {T : Type} [TopologicalSpace T]
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (I : InjectiveResolution F) (n : ℕ) :
    ((sheafGlobalSectionsComplex I).homology n : AddCommGrpCat.{0}) ≃+
      F.H n :=
  ((extendUpNatHomologyIso (sheafGlobalSectionsComplex I) n).symm
      |>.addCommGroupIsoToAddEquiv).trans
    (((HomologicalComplex.homologyFunctor AddCommGrpCat.{0}
      (ComplexShape.up ℤ) (n : ℤ)).mapIso
        (globalSectionsComplexIsoHomComplex I)
          |>.addCommGroupIsoToAddEquiv).trans
      ((CochainComplex.HomComplex.homologyAddEquiv
        ((CochainComplex.singleFunctor
          (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
            (sheafCohomologyUnit (T := T)))
        I.cochainComplex (n : ℤ)).trans I.extAddEquivCohomologyClass.symm))

set_option maxHeartbeats 1800000 in
noncomputable def addEquivSheafH
    {X : Scheme.{0}} [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent]
    {m : ℕ} (U : Fin m → X.Opens) (hU : iSup U = ⊤)
    (hAffine : ∀ (p : ℕ) (x : Fin (p + 1) → Fin m),
      IsAffineOpen (cechIntersection U x))
    (n : ℕ) :
    ((complex U M.sheaf.obj).homology n : AddCommGrpCat.{0}) ≃+ M.sheaf.H n :=
  (cechHomologyAddEquivResolutionTotal M U hAffine n).trans
    ((resolutionTotalHomologyAddEquivGlobalSections M U hU n).trans
      ((globalSectionsHomologyAddEquivExtended M n).trans
        ((extendedGlobalSectionsHomologyAddEquivHomComplex M n).trans
          (homComplexHomologyAddEquivSheafH M n))))

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma rightTotalIso_hom_naturality
    {K L : CochainComplex AddCommGrpCat.{0} ℕ} (f : K ⟶ L) :
    HomologicalComplex₂.total.map
        (((CochainComplex.single₀ AddCommGrpCat.{0}).mapHomologicalComplex
          (ComplexShape.up ℕ)).map f) (ComplexShape.up ℕ) ≫
      (rightTotalIso L).hom =
    (rightTotalIso K).hom ≫ f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  simp only [HomologicalComplex.comp_f]
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  by_cases hq : q = 0
  · subst q
    have hp : p = n := by simpa using hpq
    subst p
    change ((((CochainComplex.single₀ AddCommGrpCat.{0}).mapHomologicalComplex
        (ComplexShape.up ℕ)).map f).f n).f 0 ≫
          (rightSingleBicomplex L).ιTotal (ComplexShape.up ℕ)
            n 0 n hpq ≫ rightTotalXHom L n =
      (rightSingleBicomplex K).ιTotal (ComplexShape.up ℕ)
          n 0 n hpq ≫ rightTotalXHom K n ≫ f.f n
    simp only [ιTotal_rightTotalXHom]
    rw [ιTotal_rightTotalXHom_assoc]
    rfl
  · exact (HomologicalComplex.isZero_single_obj_X
      (ComplexShape.up ℕ) 0 (K.X p) q hq).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
lemma rightTotalIso_inv_naturality
    {K L : CochainComplex AddCommGrpCat.{0} ℕ} (f : K ⟶ L) :
    f ≫ (rightTotalIso L).inv =
      (rightTotalIso K).inv ≫
        HomologicalComplex₂.total.map
          (((CochainComplex.single₀ AddCommGrpCat.{0}).mapHomologicalComplex
            (ComplexShape.up ℕ)).map f) (ComplexShape.up ℕ) := by
  apply (cancel_epi (rightTotalIso K).hom).1
  simp only [← Category.assoc]
  rw [← rightTotalIso_hom_naturality]
  simp

set_option backward.isDefEq.respectTransparency false in
lemma leftTotalIso_hom_naturality
    {K L : CochainComplex AddCommGrpCat.{0} ℕ} (f : K ⟶ L) :
    HomologicalComplex₂.total.map
        ((CochainComplex.single₀
          (CochainComplex AddCommGrpCat.{0} ℕ)).map f)
          (ComplexShape.up ℕ) ≫
      (leftTotalIso L).hom =
    (leftTotalIso K).hom ≫ f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  simp only [HomologicalComplex.comp_f]
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  by_cases hp : p = 0
  · subst p
    have hq : q = n := by simpa using hpq
    subst q
    change ((((CochainComplex.single₀
        (CochainComplex AddCommGrpCat.{0} ℕ)).map f).f 0).f n ≫
          (leftSingleBicomplex L).ιTotal (ComplexShape.up ℕ)
            0 n n hpq ≫ leftTotalXHom L n) =
      (leftSingleBicomplex K).ιTotal (ComplexShape.up ℕ)
          0 n n hpq ≫ leftTotalXHom K n ≫ f.f n
    simp only [ιTotal_leftTotalXHom]
    rw [ιTotal_leftTotalXHom_assoc]
    rfl
  · exact ((HomologicalComplex.eval AddCommGrpCat.{0}
      (ComplexShape.up ℕ) q).map_isZero
        (HomologicalComplex.isZero_single_obj_X
          (ComplexShape.up ℕ) 0 K p hp)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
lemma leftTotalIso_inv_naturality
    {K L : CochainComplex AddCommGrpCat.{0} ℕ} (f : K ⟶ L) :
    f ≫ (leftTotalIso L).inv =
      (leftTotalIso K).inv ≫
        HomologicalComplex₂.total.map
          ((CochainComplex.single₀
            (CochainComplex AddCommGrpCat.{0} ℕ)).map f)
              (ComplexShape.up ℕ) := by
  apply (cancel_epi (leftTotalIso K).hom).1
  simp only [← Category.assoc]
  rw [← leftTotalIso_hom_naturality]
  simp

set_option maxHeartbeats 1000000 in
lemma sheafHomologyAddEquiv_naturality
    {T : Type} [TopologicalSpace T]
    {F G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (RF : InjectiveResolution F) (RG : InjectiveResolution G)
    {g : F ⟶ G} (φ : InjectiveResolution.Hom RF RG g)
    (n : ℕ) (x : (sheafHomComplex RF).homology (n : ℤ)) :
    let K := (CochainComplex.singleFunctor
      (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
        (sheafCohomologyUnit (T := T))
    let dF := CochainComplex.HomComplex.leftHomologyData
      K RF.cochainComplex (n : ℤ)
    let dG := CochainComplex.HomComplex.leftHomologyData
      K RG.cochainComplex (n : ℤ)
    let ψ := sheafHomComplexMap RF φ
    (CochainComplex.HomComplex.homologyAddEquiv K RG.cochainComplex (n : ℤ))
        (HomologicalComplex.homologyMap ψ (n : ℤ) x) =
      (ConcreteCategory.hom (ShortComplex.leftHomologyMap'
        ((HomologicalComplex.shortComplexFunctor AddCommGrpCat.{0}
          (ComplexShape.up ℤ) (n : ℤ)).map ψ) dF dG))
        ((CochainComplex.HomComplex.homologyAddEquiv
          K RF.cochainComplex (n : ℤ)) x) := by
  dsimp
  let dF := CochainComplex.HomComplex.leftHomologyData
    ((CochainComplex.singleFunctor
      (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
        (sheafCohomologyUnit (T := T))) RF.cochainComplex (n : ℤ)
  let dG := CochainComplex.HomComplex.leftHomologyData
    ((CochainComplex.singleFunctor
      (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
        (sheafCohomologyUnit (T := T))) RG.cochainComplex (n : ℤ)
  let ψ := sheafHomComplexMap RF φ
  let ψsc := (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{0}
    (ComplexShape.up ℤ) (n : ℤ)).map ψ
  have hNat := ShortComplex.LeftHomologyData.leftHomologyIso_hom_naturality
    ψsc dF dG
  change (ConcreteCategory.hom dG.homologyIso.hom)
      ((ConcreteCategory.hom (HomologicalComplex.homologyMap ψ (n : ℤ))) x) =
    (ConcreteCategory.hom (ShortComplex.leftHomologyMap' ψsc dF dG))
      ((ConcreteCategory.hom dF.homologyIso.hom) x)
  calc
    _ = (ConcreteCategory.hom
        (HomologicalComplex.homologyMap ψ (n : ℤ) ≫
          dG.homologyIso.hom)) x := rfl
    _ = (ConcreteCategory.hom
        (dF.homologyIso.hom ≫
          ShortComplex.leftHomologyMap' ψsc dF dG)) x :=
      congrArg (fun k => k x) hNat.symm
    _ = _ := rfl

set_option maxHeartbeats 1000000 in
lemma extSheafH_naturality {T : Type} [TopologicalSpace T]
    {F G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (g : F ⟶ G) (RF : InjectiveResolution F)
    (RG : InjectiveResolution G) (φ : InjectiveResolution.Hom RF RG g)
    (n : ℕ) (x : (sheafHomComplex RF).homology (n : ℤ)) :
    let eF := (CochainComplex.HomComplex.homologyAddEquiv
      ((CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
          (sheafCohomologyUnit (T := T))) RF.cochainComplex (n : ℤ)).trans
        RF.extAddEquivCohomologyClass.symm
    let eG := (CochainComplex.HomComplex.homologyAddEquiv
      ((CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
          (sheafCohomologyUnit (T := T))) RG.cochainComplex (n : ℤ)).trans
        RG.extAddEquivCohomologyClass.symm
    eG (HomologicalComplex.homologyMap (sheafHomComplexMap RF φ) (n : ℤ) x) =
      (eF x).comp (Abelian.Ext.mk₀ g) (add_zero n) := by
  dsimp
  let K := (CochainComplex.singleFunctor
    (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
      (sheafCohomologyUnit (T := T))
  let hF := CochainComplex.HomComplex.homologyAddEquiv
    K RF.cochainComplex (n : ℤ)
  let hG := CochainComplex.HomComplex.homologyAddEquiv
    K RG.cochainComplex (n : ℤ)
  let cF := RF.extAddEquivCohomologyClass (X := sheafCohomologyUnit)
    (n := n)
  let cG := RG.extAddEquivCohomologyClass (X := sheafCohomologyUnit)
    (n := n)
  let α := cF.symm (hF x)
  obtain ⟨f, hf, hα⟩ := RF.extMk_surjective α (n + 1) rfl
  have hxClass : hF x = cF (RF.extMk f (n + 1) rfl hf) := by
    rw [hα]
    exact (cF.apply_symm_apply (hF x)).symm
  have hx : x = hF.symm (cF (RF.extMk f (n + 1) rfl hf)) := by
    apply hF.injective
    rw [hF.apply_symm_apply]
    exact hxClass
  rw [hx]
  dsimp [hF, hG, cF, cG, K]
  simp only [AddEquiv.apply_symm_apply]
  rw [AddEquiv.symm_apply_apply]
  rw [RF.extMk_comp_mk₀ f (n + 1) rfl hf φ]
  apply RG.extAddEquivCohomologyClass.injective
  rw [AddEquiv.apply_symm_apply]
  change _ = RG.extEquivCohomologyClass
    (RG.extMk (f ≫ φ.hom.f n) (n + 1) rfl (by simp [reassoc_of% hf]))
  rw [CategoryTheory.InjectiveResolution.extEquivCohomologyClass_extMk]
  rw [show RF.extAddEquivCohomologyClass (RF.extMk f (n + 1) rfl hf) =
      RF.extEquivCohomologyClass (RF.extMk f (n + 1) rfl hf) by rfl]
  rw [RF.extEquivCohomologyClass_extMk]
  rw [sheafHomologyAddEquiv_naturality RF RG φ n]
  rw [AddEquiv.apply_symm_apply]
  let K₀ := (CochainComplex.singleFunctor
    (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
      (sheafCohomologyUnit (T := T))
  let dF := CochainComplex.HomComplex.leftHomologyData
    K₀ RF.cochainComplex (n : ℤ)
  let dG := CochainComplex.HomComplex.leftHomologyData
    K₀ RG.cochainComplex (n : ℤ)
  let ψ := sheafHomComplexMap RF φ
  let ψsc := (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{0}
    (ComplexShape.up ℤ) (n : ℤ)).map ψ
  have hzF : f ≫ (RF.cochainComplexXIso (n : ℤ) n rfl).inv ≫
      RF.cochainComplex.d (n : ℤ) ((n : ℤ) + 1) = 0 := by
    rw [RF.cochainComplex_d (n : ℤ) ((n : ℤ) + 1) n (n + 1)
      rfl (by omega)]
    simp only [Iso.inv_hom_id_assoc]
    rw [← Category.assoc, hf, zero_comp]
  have hzF' :
      (f ≫ (RF.cochainComplexXIso (n : ℤ) n rfl).inv) ≫
        RF.cochainComplex.d (n : ℤ) ((n : ℤ) + 1) = 0 := by
    rw [Category.assoc]
    exact hzF
  let zF := CochainComplex.HomComplex.Cocycle.fromSingleMk
    (f ≫ (RF.cochainComplexXIso (n : ℤ) n rfl).inv)
      (zero_add (n : ℤ)) ((n : ℤ) + 1) rfl hzF'
  have hcycles : (ConcreteCategory.hom
      (ShortComplex.cyclesMap' ψsc dF dG)) zF =
    zF.postcomp φ.hom' := by
    apply (AddCommGrpCat.mono_iff_injective dG.i).mp inferInstance
    have hi := ConcreteCategory.congr_hom
      (ShortComplex.cyclesMap'_i ψsc dF dG) zF
    have hpost :
        (ConcreteCategory.hom ψsc.τ₂)
            ((ConcreteCategory.hom dF.i) zF) =
          (ConcreteCategory.hom dG.i) (zF.postcomp φ.hom') := by
      change (sheafHomComplexMap RF φ).f (n : ℤ) zF.1 =
        (zF.postcomp φ.hom').1
      exact sheafHomComplexMap_f_apply RF φ (n : ℤ) zF.1
    exact hi.trans hpost
  have hcoeff :
      (f ≫ (RF.cochainComplexXIso (n : ℤ) n rfl).inv) ≫
          φ.hom'.f (n : ℤ) =
        (f ≫ φ.hom.f n) ≫
          (RG.cochainComplexXIso (n : ℤ) n rfl).inv := by
    rw [InjectiveResolution.Hom.hom'_f φ (n : ℤ) n rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hzG :
      ((f ≫ φ.hom.f n) ≫
          (RG.cochainComplexXIso (n : ℤ) n rfl).inv) ≫
          RG.cochainComplex.d (n : ℤ) ((n : ℤ) + 1) = 0 := by
    rw [RG.cochainComplex_d (n : ℤ) ((n : ℤ) + 1) n (n + 1)
      rfl (by omega)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [φ.hom.comm_assoc]
    simp only [← Category.assoc, hf, zero_comp]
  have hzpost : zF.postcomp φ.hom' =
      CochainComplex.HomComplex.Cocycle.fromSingleMk
        ((f ≫ φ.hom.f n) ≫
          (RG.cochainComplexXIso (n : ℤ) n rfl).inv)
        (zero_add (n : ℤ)) ((n : ℤ) + 1) rfl
          hzG := by
    rw [← CochainComplex.HomComplex.Cocycle.fromSingleMk_postcomp]
    ext : 1
    apply (CochainComplex.HomComplex.Cochain.fromSingleEquiv
      (zero_add (n : ℤ))).injective
    simpa using hcoeff
  have hπ := ConcreteCategory.congr_hom
    (ShortComplex.leftHomologyπ_naturality' ψsc dF dG) zF
  calc
    _ = (ConcreteCategory.hom dG.π)
        ((ConcreteCategory.hom
          (ShortComplex.cyclesMap' ψsc dF dG)) zF) := hπ
    _ = (ConcreteCategory.hom dG.π) (zF.postcomp φ.hom') :=
      congrArg (ConcreteCategory.hom dG.π) hcycles
    _ = _ := by
      rw [hzpost]
      rfl

set_option maxHeartbeats 5000000 in
theorem addEquivSheafH_naturality
    {X : Scheme.{0}} [IsLocallyNoetherian X]
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (g : M ⟶ N) {m : ℕ} (U : Fin m → X.Opens) (hU : iSup U = ⊤)
    (hAffine : ∀ (p : ℕ) (x : Fin (p + 1) → Fin m),
      IsAffineOpen (cechIntersection U x))
    (n : ℕ) (x₀ : (complex U M.sheaf.obj).homology n) :
    addEquivSheafH N U hU hAffine n
        (HomologicalComplex.homologyMap
          (complexMap U ((SheafOfModules.toSheaf X.ringCatSheaf).map g)) n x₀) =
      Sheaf.H.map ((SheafOfModules.toSheaf X.ringCatSheaf).map g) n
        (addEquivSheafH M U hU hAffine n x₀) := by
  let g₀ : M.sheaf ⟶ N.sheaf :=
    (SheafOfModules.toSheaf X.ringCatSheaf).map g
  let RF := injectiveResolution M.sheaf
  let RG := injectiveResolution N.sheaf
  let φ := Probe.ExtLift.descHom RF RG g₀
  let φCech := ((sheafCechFunctor U).mapHomologicalComplex
    (ComplexShape.up ℕ)).map φ.hom
  let resolutionMap :=
    (HomologicalComplex₂.flipFunctor AddCommGrpCat.{0}
      (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map φCech
  let globalMap := sheafGlobalSectionsComplexMap RF φ
  let homMap := sheafHomComplexMap RF φ
  let coefficientMap :=
    (((CochainComplex.single₀ AddCommGrpCat.{0}).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (complexMap U g₀))
  have hCoefficient : coefficientMap ≫
      coefficientCechToResolutionCech U RG =
    coefficientCechToResolutionCech U RF ≫ resolutionMap := by
    apply HomologicalComplex.Hom.ext
    funext p
    apply HomologicalComplex.hom_ext
    intro q
    cases q with
    | zero =>
      simp [coefficientMap, resolutionMap, φCech,
        coefficientCechToResolutionCech, φ]
      change ((sheafCechFunctor U).map g₀).f p ≫
          ((sheafCechFunctor U).map (RG.ι.f 0)).f p =
        ((sheafCechFunctor U).map (RF.ι.f 0)).f p ≫
          ((sheafCechFunctor U).map (φ.hom.f 0)).f p
      have hι : g₀ ≫ RG.ι.f 0 = RF.ι.f 0 ≫ φ.hom.f 0 := by
        simpa using φ.ι_f_zero_comp_hom_f_zero.symm
      have hc := congrArg (fun k => ((sheafCechFunctor U).map k).f p) hι
      exact (HomologicalComplex.congr_hom
        ((sheafCechFunctor U).map_comp g₀ (RG.ι.f 0)).symm p).trans
          (hc.trans (HomologicalComplex.congr_hom
            ((sheafCechFunctor U).map_comp
              (RF.ι.f 0) (φ.hom.f 0)) p))
    | succ q =>
      exact (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.up ℕ) 0 ((complex U M.sheaf.obj).X p) (q + 1)
          (by omega)).eq_of_src _ _
  let globalBicomplexMap :=
    (CochainComplex.single₀ (CochainComplex AddCommGrpCat.{0} ℕ)).map globalMap
  have hGlobal : globalBicomplexMap ≫
      globalSectionsToResolutionCech U RG =
    globalSectionsToResolutionCech U RF ≫ resolutionMap := by
    apply HomologicalComplex.Hom.ext
    funext p
    apply HomologicalComplex.hom_ext
    intro q
    cases p with
    | zero =>
      simp [globalBicomplexMap, globalMap,
        globalSectionsToResolutionCech,
        globalSectionsToResolutionCechCore, resolutionMap, φCech]
      exact HomologicalComplex.congr_hom
        ((globalSectionsToCechNatTrans U).naturality (φ.hom.f q)) 0
    | succ p =>
      exact ((HomologicalComplex.eval AddCommGrpCat.{0}
        (ComplexShape.up ℕ) q).map_isZero
          (HomologicalComplex.isZero_single_obj_X
            (ComplexShape.up ℕ) 0 (sheafGlobalSectionsComplex RF)
              (p + 1) (by omega))).eq_of_src _ _
  let coefficientTotalMap := HomologicalComplex₂.total.map coefficientMap
    (ComplexShape.up ℕ)
  let resolutionTotalMap := HomologicalComplex₂.total.map resolutionMap
    (ComplexShape.up ℕ)
  have hCoefficientTotal : coefficientTotalMap ≫
      HomologicalComplex₂.total.map
        (coefficientCechToResolutionCech U RG) (ComplexShape.up ℕ) =
    HomologicalComplex₂.total.map
        (coefficientCechToResolutionCech U RF) (ComplexShape.up ℕ) ≫
      resolutionTotalMap := by
    dsimp [coefficientTotalMap, resolutionTotalMap]
    exact (HomologicalComplex₂.total.map_comp coefficientMap
      (coefficientCechToResolutionCech U RG)
        (ComplexShape.up ℕ)).symm.trans
      ((congrArg (fun k => HomologicalComplex₂.total.map k
        (ComplexShape.up ℕ)) hCoefficient).trans
          (HomologicalComplex₂.total.map_comp
            (coefficientCechToResolutionCech U RF) resolutionMap
              (ComplexShape.up ℕ)))
  have hColumnSquare : complexMap U g₀ ≫ cechToResolutionTotal N U =
    cechToResolutionTotal M U ≫ resolutionTotalMap := by
    change complexMap U g₀ ≫ (rightTotalIso (complex U N.sheaf.obj)).inv ≫
          HomologicalComplex₂.total.map
            (coefficientCechToResolutionCech U RG) (ComplexShape.up ℕ) =
      (rightTotalIso (complex U M.sheaf.obj)).inv ≫
        HomologicalComplex₂.total.map
          (coefficientCechToResolutionCech U RF) (ComplexShape.up ℕ) ≫
        resolutionTotalMap
    have hRight : complexMap U g₀ ≫
        (rightTotalIso (complex U N.sheaf.obj)).inv =
      (rightTotalIso (complex U M.sheaf.obj)).inv ≫
        coefficientTotalMap := by
      simpa only [coefficientTotalMap, coefficientMap] using
        rightTotalIso_inv_naturality (complexMap U g₀)
    exact (congrArg (fun k => k ≫ HomologicalComplex₂.total.map
      (coefficientCechToResolutionCech U RG)
        (ComplexShape.up ℕ)) hRight).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun k =>
          (rightTotalIso (complex U M.sheaf.obj)).inv ≫ k)
            hCoefficientTotal).trans (Category.assoc _ _ _).symm))
  let globalBicomplexTotalMap := HomologicalComplex₂.total.map
    globalBicomplexMap (ComplexShape.up ℕ)
  have hGlobalTotal : globalBicomplexTotalMap ≫
      HomologicalComplex₂.total.map
        (globalSectionsToResolutionCech U RG) (ComplexShape.up ℕ) =
    HomologicalComplex₂.total.map
        (globalSectionsToResolutionCech U RF) (ComplexShape.up ℕ) ≫
      resolutionTotalMap := by
    dsimp [globalBicomplexTotalMap, resolutionTotalMap]
    exact (HomologicalComplex₂.total.map_comp globalBicomplexMap
      (globalSectionsToResolutionCech U RG)
        (ComplexShape.up ℕ)).symm.trans
      ((congrArg (fun k => HomologicalComplex₂.total.map k
        (ComplexShape.up ℕ)) hGlobal).trans
          (HomologicalComplex₂.total.map_comp
            (globalSectionsToResolutionCech U RF) resolutionMap
              (ComplexShape.up ℕ)))
  have hRowSquare : globalMap ≫ globalSectionsToResolutionTotal N U =
    globalSectionsToResolutionTotal M U ≫ resolutionTotalMap := by
    change globalMap ≫ (leftTotalIso (sheafGlobalSectionsComplex RG)).inv ≫
          HomologicalComplex₂.total.map
            (globalSectionsToResolutionCech U RG) (ComplexShape.up ℕ) =
      (leftTotalIso (sheafGlobalSectionsComplex RF)).inv ≫
        HomologicalComplex₂.total.map
          (globalSectionsToResolutionCech U RF) (ComplexShape.up ℕ) ≫
        resolutionTotalMap
    have hLeft : globalMap ≫
        (leftTotalIso (sheafGlobalSectionsComplex RG)).inv =
      (leftTotalIso (sheafGlobalSectionsComplex RF)).inv ≫
        globalBicomplexTotalMap := by
      simpa only [globalBicomplexTotalMap, globalBicomplexMap] using
        leftTotalIso_inv_naturality globalMap
    exact (congrArg (fun k => k ≫ HomologicalComplex₂.total.map
      (globalSectionsToResolutionCech U RG)
        (ComplexShape.up ℕ)) hLeft).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun k =>
          (leftTotalIso (sheafGlobalSectionsComplex RF)).inv ≫ k)
            hGlobalTotal).trans (Category.assoc _ _ _).symm))
  have hColumn (x : (complex U M.sheaf.obj).homology n) :
      cechHomologyAddEquivResolutionTotal N U hAffine n
          (HomologicalComplex.homologyMap (complexMap U g₀) n x) =
        HomologicalComplex.homologyMap resolutionTotalMap n
          (cechHomologyAddEquivResolutionTotal M U hAffine n x) := by
    change HomologicalComplex.homologyMap
        (cechToResolutionTotal N U) n
          (HomologicalComplex.homologyMap (complexMap U g₀) n x) =
      HomologicalComplex.homologyMap resolutionTotalMap n
        (HomologicalComplex.homologyMap
          (cechToResolutionTotal M U) n x)
    have h : HomologicalComplex.homologyMap (complexMap U g₀) n ≫
        HomologicalComplex.homologyMap
          (cechToResolutionTotal N U) n =
      HomologicalComplex.homologyMap
          (cechToResolutionTotal M U) n ≫
        HomologicalComplex.homologyMap resolutionTotalMap n := by
      exact
        (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
          ((congrArg (fun k => HomologicalComplex.homologyMap k n)
              hColumnSquare).trans
            (HomologicalComplex.homologyMap_comp _ _ n))
    change (ConcreteCategory.hom
        (HomologicalComplex.homologyMap (complexMap U g₀) n ≫
          HomologicalComplex.homologyMap
            (cechToResolutionTotal N U) n)) x =
      (ConcreteCategory.hom
        (HomologicalComplex.homologyMap
            (cechToResolutionTotal M U) n ≫
          HomologicalComplex.homologyMap resolutionTotalMap n)) x
    exact congrArg (fun k => k x) h
  have hRow
      (x : (resolutionCechTotal U RF).homology n) :
      resolutionTotalHomologyAddEquivGlobalSections N U hU n
          (HomologicalComplex.homologyMap resolutionTotalMap n x) =
        HomologicalComplex.homologyMap globalMap n
          (resolutionTotalHomologyAddEquivGlobalSections M U hU n x) := by
    let rowF := HomologicalComplex.homologyMap
      (globalSectionsToResolutionTotal M U) n
    let rowG := HomologicalComplex.homologyMap
      (globalSectionsToResolutionTotal N U) n
    let totalMap := HomologicalComplex.homologyMap resolutionTotalMap n
    let sectionsMap := HomologicalComplex.homologyMap globalMap n
    have hForward : sectionsMap ≫ rowG = rowF ≫ totalMap := by
      dsimp [sectionsMap, rowG, rowF, totalMap]
      exact
        (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
          ((congrArg (fun k => HomologicalComplex.homologyMap k n)
              hRowSquare).trans
            (HomologicalComplex.homologyMap_comp _ _ n))
    letI : QuasiIso (globalSectionsToResolutionTotal M U) :=
      globalSectionsToTotal_quasiIso U hU RF
    letI : QuasiIso (globalSectionsToResolutionTotal N U) :=
      globalSectionsToTotal_quasiIso U hU RG
    letI : IsIso rowF := by dsimp [rowF]; infer_instance
    letI : IsIso rowG := by dsimp [rowG]; infer_instance
    change sectionsMap ≫ (asIso rowG).hom =
      (asIso rowF).hom ≫ totalMap at hForward
    have hInverse : totalMap ≫ (asIso rowG).inv =
        (asIso rowF).inv ≫ sectionsMap := by
      apply (asIso rowG).comp_inv_eq.mpr
      exact ((asIso rowF).eq_inv_comp.mpr hForward.symm).trans
        (Category.assoc _ _ _).symm
    change (ConcreteCategory.hom (asIso rowG).inv)
        ((ConcreteCategory.hom totalMap) x) =
      (ConcreteCategory.hom sectionsMap)
        ((ConcreteCategory.hom (asIso rowF).inv) x)
    calc
      _ = (ConcreteCategory.hom
          (totalMap ≫ (asIso rowG).inv)) x := rfl
      _ = (ConcreteCategory.hom
          ((asIso rowF).inv ≫ sectionsMap)) x :=
        congrArg (fun k => k x) hInverse
      _ = _ := rfl
  have hExtension
      (x : (sheafGlobalSectionsComplex RF).homology n) :
      globalSectionsHomologyAddEquivExtended N n
          (HomologicalComplex.homologyMap globalMap n x) =
        HomologicalComplex.homologyMap
          ((extendUpNat).map globalMap) (n : ℤ)
            (globalSectionsHomologyAddEquivExtended M n x) := by
    let eF := extendUpNatHomologyIso (sheafGlobalSectionsComplex RF) n
    let eG := extendUpNatHomologyIso (sheafGlobalSectionsComplex RG) n
    let sectionsMap := HomologicalComplex.homologyMap globalMap n
    let extendedMap := HomologicalComplex.homologyMap
      ((extendUpNat).map globalMap) (n : ℤ)
    have hForward : extendedMap ≫ eG.hom = eF.hom ≫ sectionsMap := by
      exact extendUpNatHomologyIso_naturality globalMap n
    have hInverse : sectionsMap ≫ eG.inv = eF.inv ≫ extendedMap := by
      apply eG.comp_inv_eq.mpr
      calc
        sectionsMap = eF.inv ≫ (extendedMap ≫ eG.hom) :=
          eF.eq_inv_comp.mpr hForward.symm
        _ = (eF.inv ≫ extendedMap) ≫ eG.hom :=
          (Category.assoc _ _ _).symm
    change (ConcreteCategory.hom eG.inv)
        ((ConcreteCategory.hom sectionsMap) x) =
      (ConcreteCategory.hom extendedMap)
        ((ConcreteCategory.hom eF.inv) x)
    calc
      _ = (ConcreteCategory.hom (sectionsMap ≫ eG.inv)) x := rfl
      _ = (ConcreteCategory.hom (eF.inv ≫ extendedMap)) x :=
        congrArg (fun k => k x) hInverse
      _ = _ := rfl
  have hHomComplex
      (x : ((extendUpNat).obj
        (sheafGlobalSectionsComplex RF)).homology (n : ℤ)) :
      extendedGlobalSectionsHomologyAddEquivHomComplex N n
          (HomologicalComplex.homologyMap
            ((extendUpNat).map globalMap) (n : ℤ) x) =
        HomologicalComplex.homologyMap homMap (n : ℤ)
          (extendedGlobalSectionsHomologyAddEquivHomComplex M n x) := by
    let eF := globalSectionsComplexIsoHomComplex RF
    let eG := globalSectionsComplexIsoHomComplex RG
    let extendedMap := HomologicalComplex.homologyMap
      ((extendUpNat).map globalMap) (n : ℤ)
    let homologyHomMap := HomologicalComplex.homologyMap homMap (n : ℤ)
    have hChain : (extendUpNat).map globalMap ≫ eG.hom =
        eF.hom ≫ homMap := by
      exact globalSectionsComplexIsoHomComplex_naturality RF φ
    have hForward : extendedMap ≫
        HomologicalComplex.homologyMap eG.hom (n : ℤ) =
      HomologicalComplex.homologyMap eF.hom (n : ℤ) ≫
        homologyHomMap := by
      calc
        _ = HomologicalComplex.homologyMap
            ((extendUpNat).map globalMap ≫ eG.hom) (n : ℤ) :=
          (HomologicalComplex.homologyMap_comp _ _ (n : ℤ)).symm
        _ = HomologicalComplex.homologyMap
            (eF.hom ≫ homMap) (n : ℤ) :=
          congrArg (fun k => HomologicalComplex.homologyMap k (n : ℤ)) hChain
        _ = _ := HomologicalComplex.homologyMap_comp _ _ (n : ℤ)
    change (ConcreteCategory.hom
        (HomologicalComplex.homologyMap eG.hom (n : ℤ)))
          ((ConcreteCategory.hom extendedMap) x) =
      (ConcreteCategory.hom homologyHomMap)
        ((ConcreteCategory.hom
          (HomologicalComplex.homologyMap eF.hom (n : ℤ))) x)
    calc
      _ = (ConcreteCategory.hom
          (extendedMap ≫ HomologicalComplex.homologyMap
            eG.hom (n : ℤ))) x := rfl
      _ = (ConcreteCategory.hom
          (HomologicalComplex.homologyMap eF.hom (n : ℤ) ≫
            homologyHomMap)) x := congrArg (fun k => k x) hForward
      _ = _ := rfl
  have hExt (x : (sheafHomComplex RF).homology (n : ℤ)) :
      homComplexHomologyAddEquivSheafH N n
          (HomologicalComplex.homologyMap homMap (n : ℤ) x) =
        Sheaf.H.map g₀ n (homComplexHomologyAddEquivSheafH M n x) := by
    exact extSheafH_naturality g₀ RF RG φ n x
  change homComplexHomologyAddEquivSheafH N n
      (extendedGlobalSectionsHomologyAddEquivHomComplex N n
        (globalSectionsHomologyAddEquivExtended N n
          (resolutionTotalHomologyAddEquivGlobalSections N U hU n
            (cechHomologyAddEquivResolutionTotal N U hAffine n
              (HomologicalComplex.homologyMap (complexMap U g₀) n x₀))))) =
    Sheaf.H.map g₀ n
      (homComplexHomologyAddEquivSheafH M n
        (extendedGlobalSectionsHomologyAddEquivHomComplex M n
          (globalSectionsHomologyAddEquivExtended M n
            (resolutionTotalHomologyAddEquivGlobalSections M U hU n
              (cechHomologyAddEquivResolutionTotal M U hAffine n x₀)))))
  rw [hColumn, hRow, hExtension, hHomComplex, hExt]

end
end Submission.Cech
