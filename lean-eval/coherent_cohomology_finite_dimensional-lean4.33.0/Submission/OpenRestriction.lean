import ChallengeDeps


open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace Submission
namespace OpenRestriction

noncomputable def lanObjIsoColimit
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    (L : C ⥤ D) (F : C ⥤ AddCommGrpCat.{u})
    [∀ (H : C ⥤ AddCommGrpCat.{u}), L.HasLeftKanExtension H] (X : D) :
    (L.lan.obj F).obj X ≅ colimit (CostructuredArrow.proj L X ⋙ F) :=
  L.leftKanExtensionObjIsoColimit F X

@[reassoc]
lemma ι_lanObjIsoColimit_inv
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    (L : C ⥤ D) (F : C ⥤ AddCommGrpCat.{u})
    [∀ (H : C ⥤ AddCommGrpCat.{u}), L.HasLeftKanExtension H]
    (X : D) (s : CostructuredArrow L X) :
    colimit.ι (CostructuredArrow.proj L X ⋙ F) s ≫ (lanObjIsoColimit L F X).inv =
      (L.lanUnit.app F).app s.left ≫ (L.lan.obj F).map s.hom := by
  exact Functor.ι_leftKanExtensionObjIsoColimit_inv L F X s

@[reassoc]
lemma ι_lanObjIsoColimit_hom
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    (L : C ⥤ D) (F : C ⥤ AddCommGrpCat.{u})
    [∀ (H : C ⥤ AddCommGrpCat.{u}), L.HasLeftKanExtension H]
    (X : D) (s : CostructuredArrow L X) :
    (L.lanUnit.app F).app s.left ≫ (L.lan.obj F).map s.hom ≫
        (lanObjIsoColimit L F X).hom =
      colimit.ι (CostructuredArrow.proj L X ⋙ F) s := by
  exact Functor.ι_leftKanExtensionObjIsoColimit_hom L F X s

set_option backward.isDefEq.respectTransparency false in
lemma lan_map_conjugate
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    (L : C ⥤ D)
    [∀ (F : C ⥤ AddCommGrpCat.{u}), L.HasLeftKanExtension F]
    {F G : C ⥤ AddCommGrpCat.{u}} (α : F ⟶ G) (X : D) :
    colimMap (Functor.whiskerLeft (CostructuredArrow.proj L X) α) =
      (lanObjIsoColimit L F X).inv ≫
        (L.lan.map α).app X ≫
        (lanObjIsoColimit L G X).hom := by
  apply colimit.hom_ext
  intro s
  rw [ι_colimMap]
  simp only [Category.assoc, ι_lanObjIsoColimit_inv_assoc]
  rw [← ι_lanObjIsoColimit_hom L G X s]
  simp only [Functor.whiskerLeft_app]
  change α.app s.left ≫ (L.lanUnit.app G).app s.left ≫
      (L.lan.obj G).map s.hom ≫ (lanObjIsoColimit L G X).hom = _
  have h := congr_app (L.lanUnit.naturality α) s.left
  dsimp at h ⊢
  rw [← Category.assoc, ← Category.assoc, h]
  simp only [Category.assoc]
  change (L.lanUnit.app F).app s.left ≫
      (L.lan.map α).app (L.obj s.left) ≫ (L.lan.obj G).map s.hom ≫
        (lanObjIsoColimit L G X).hom = _
  simpa only [Category.assoc] using congrArg
    (fun k => (L.lanUnit.app F).app s.left ≫ k ≫ (lanObjIsoColimit L G X).hom)
    ((L.lan.map α).naturality s.hom).symm

lemma overForgetOp_costructured_isFiltered {T : Type u} [TopologicalSpace T]
    (U : Opens T) (V : (Opens T)ᵒᵖ) (h : V.unop ≤ U) :
    IsFiltered (CostructuredArrow (Over.forget U).op V) := by
  let t : CostructuredArrow (Over.forget U).op V :=
    CostructuredArrow.mk (Y := op (Over.mk (homOfLE h))) (𝟙 V)
  have ht : IsTerminal t := by
    refine IsTerminal.ofUniqueHom (fun s => ?_) (fun s m => ?_)
    · let f : t.left.unop ⟶ s.left.unop := Over.homMk s.hom.unop
      exact CostructuredArrow.homMk f.op
    · apply CostructuredArrow.hom_ext
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      exact Subsingleton.elim _ _
  exact IsFiltered.of_isTerminal _ ht

lemma overForgetOp_costructured_isEmpty {T : Type u} [TopologicalSpace T]
    (U : Opens T) (V : (Opens T)ᵒᵖ) (h : ¬ V.unop ≤ U) :
    IsEmpty (CostructuredArrow (Over.forget U).op V) := by
  constructor
  intro s
  exact h (le_trans (leOfHom s.hom.unop) (leOfHom s.left.unop.hom))

noncomputable instance overForgetOp_lan_preservesMonomorphisms
    {T : Type u} [TopologicalSpace T] (U : Opens T) :
    ((Over.forget U).op.lan :
      ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}).PreservesMonomorphisms where
  preserves {F G} α _ := by
    letI (V : (Opens T)ᵒᵖ) : Mono (((Over.forget U).op.lan.map α).app V) := by
      let β := Functor.whiskerLeft (CostructuredArrow.proj (Over.forget U).op V) α
      letI : Mono β := by
        letI (s : CostructuredArrow (Over.forget U).op V) : Mono (β.app s) := by
          change Mono (α.app s.left)
          infer_instance
        exact NatTrans.mono_of_mono_app _
      have hβ : Mono (colimMap β) := by
        by_cases h : V.unop ≤ U
        · letI : IsFiltered (CostructuredArrow (Over.forget U).op V) :=
            overForgetOp_costructured_isFiltered U V h
          change Mono (colim.map β)
          infer_instance
        · letI : IsEmpty (CostructuredArrow (Over.forget U).op V) :=
            overForgetOp_costructured_isEmpty U V h
          exact Limits.IsInitial.mono_from
            ((isColimitEquivIsInitialOfIsEmpty AddCommGrpCat
              (colimit.cocone (CostructuredArrow.proj (Over.forget U).op V ⋙ F))).1
                (colimit.isColimit _)) _
      have eq := lan_map_conjugate (Over.forget U).op α V
      have eq' : ((Over.forget U).op.lan.map α).app V =
          (lanObjIsoColimit (Over.forget U).op F V).hom ≫ colimMap β ≫
            (lanObjIsoColimit (Over.forget U).op G V).inv := by
        rw [eq]
        simp
      rw [eq']
      infer_instance
    exact NatTrans.mono_of_mono_app _

noncomputable instance extensionByZero_preservesMonomorphisms
    {T : Type u} [TopologicalSpace T] (U : Opens T) :
    (Functor.sheafPullbackConstruction.sheafPullback (Over.forget U)
      AddCommGrpCat.{u} ((Opens.grothendieckTopology T).over U)
      (Opens.grothendieckTopology T)).PreservesMonomorphisms := by
  constructor
  intro F G f hf
  change Mono ((presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).map
    ((Over.forget U).op.lan.map
      ((sheafToPresheaf ((Opens.grothendieckTopology T).over U) AddCommGrpCat.{u}).map f)))
  infer_instance

noncomputable instance overPullback_preservesInjectiveObjects
    {T : Type u} [TopologicalSpace T] (U : Opens T) :
    ((Opens.grothendieckTopology T).overPullback AddCommGrpCat.{u} U).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Over.forget U)
      AddCommGrpCat.{u} ((Opens.grothendieckTopology T).over U)
      (Opens.grothendieckTopology T))

noncomputable instance overPullback_preservesFiniteColimits
    {T : Type u} [TopologicalSpace T] (U : Opens T) :
    PreservesFiniteColimits
      ((Opens.grothendieckTopology T).overPullback AddCommGrpCat.{u} U) := by
  apply preservesFiniteColimits_of_preservesFiniteColimitsOfSize.{u}
  intro K category finite
  let adj := (Over.forgetAdjStar U).sheafPushforwardContinuous
    (E := AddCommGrpCat.{u}) ((Opens.grothendieckTopology T).over U)
      (Opens.grothendieckTopology T)
  exact adj.leftAdjoint_preservesColimits.preservesColimitsOfShape

lemma overMapOp_costructured_isFiltered {T : Type u} [TopologicalSpace T]
    {U V : Opens T} (k : V ⟶ U) (W : (Over U)ᵒᵖ) (h : W.unop.left ≤ V) :
    IsFiltered (CostructuredArrow (Over.map k).op W) := by
  let A : Over V := Over.mk (homOfLE h)
  let q : W.unop ⟶ (Over.map k).obj A := Over.homMk (𝟙 _)
  let t : CostructuredArrow (Over.map k).op W :=
    CostructuredArrow.mk (Y := op A) q.op
  have ht : IsTerminal t := by
    refine IsTerminal.ofUniqueHom (fun s => ?_) (fun s m => ?_)
    · let g : t.left.unop ⟶ s.left.unop := Over.homMk s.hom.unop.left
      exact CostructuredArrow.homMk g.op
    · apply CostructuredArrow.hom_ext
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      exact Subsingleton.elim _ _
  exact IsFiltered.of_isTerminal _ ht

lemma overMapOp_costructured_isEmpty {T : Type u} [TopologicalSpace T]
    {U V : Opens T} (k : V ⟶ U) (W : (Over U)ᵒᵖ) (h : ¬ W.unop.left ≤ V) :
    IsEmpty (CostructuredArrow (Over.map k).op W) := by
  constructor
  intro s
  exact h (le_trans (leOfHom s.hom.unop.left) (leOfHom s.left.unop.hom))

noncomputable instance overMapOp_lan_preservesMonomorphisms
    {T : Type u} [TopologicalSpace T] {U V : Opens T} (k : V ⟶ U) :
    ((Over.map k).op.lan :
      ((Over V)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ (Over U)ᵒᵖ ⥤
        AddCommGrpCat.{u}).PreservesMonomorphisms where
  preserves {F G} α _ := by
    letI (W : (Over U)ᵒᵖ) : Mono (((Over.map k).op.lan.map α).app W) := by
      let β := Functor.whiskerLeft (CostructuredArrow.proj (Over.map k).op W) α
      letI : Mono β := by
        letI (s : CostructuredArrow (Over.map k).op W) : Mono (β.app s) := by
          change Mono (α.app s.left)
          infer_instance
        exact NatTrans.mono_of_mono_app _
      have hβ : Mono (colimMap β) := by
        by_cases h : W.unop.left ≤ V
        · letI : IsFiltered (CostructuredArrow (Over.map k).op W) :=
            overMapOp_costructured_isFiltered k W h
          change Mono (colim.map β)
          infer_instance
        · letI : IsEmpty (CostructuredArrow (Over.map k).op W) :=
            overMapOp_costructured_isEmpty k W h
          exact Limits.IsInitial.mono_from
            ((isColimitEquivIsInitialOfIsEmpty AddCommGrpCat
              (colimit.cocone (CostructuredArrow.proj (Over.map k).op W ⋙ F))).1
                (colimit.isColimit _)) _
      have eq := lan_map_conjugate (Over.map k).op α W
      have eq' : ((Over.map k).op.lan.map α).app W =
          (lanObjIsoColimit (Over.map k).op F W).hom ≫ colimMap β ≫
            (lanObjIsoColimit (Over.map k).op G W).inv := by
        rw [eq]
        simp
      rw [eq']
      infer_instance
    exact NatTrans.mono_of_mono_app _

noncomputable instance overMap_extensionByZero_preservesMonomorphisms
    {T : Type u} [TopologicalSpace T] {U V : Opens T} (k : V ⟶ U) :
    (Functor.sheafPullbackConstruction.sheafPullback (Over.map k)
      AddCommGrpCat.{u} ((Opens.grothendieckTopology T).over V)
      ((Opens.grothendieckTopology T).over U)).PreservesMonomorphisms := by
  constructor
  intro F G g hg
  change Mono ((presheafToSheaf ((Opens.grothendieckTopology T).over U)
    AddCommGrpCat.{u}).map ((Over.map k).op.lan.map
      ((sheafToPresheaf ((Opens.grothendieckTopology T).over V)
        AddCommGrpCat.{u}).map g)))
  infer_instance

noncomputable instance overMapPullback_preservesInjectiveObjects
    {T : Type u} [TopologicalSpace T] {U V : Opens T} (k : V ⟶ U) :
    ((Opens.grothendieckTopology T).overMapPullback
      AddCommGrpCat.{u} k).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Over.map k)
      AddCommGrpCat.{u} ((Opens.grothendieckTopology T).over V)
      ((Opens.grothendieckTopology T).over U))

noncomputable instance overMapPullback_preservesFiniteColimits
    {T : Type u} [TopologicalSpace T] {U V : Opens T} (k : V ⟶ U) :
    PreservesFiniteColimits
      ((Opens.grothendieckTopology T).overMapPullback AddCommGrpCat.{u} k) := by
  apply preservesFiniteColimits_of_preservesFiniteColimitsOfSize.{u}
  intro K category finite
  let adj := (Over.mapPullbackAdj k).sheafPushforwardContinuous
    (E := AddCommGrpCat.{u}) ((Opens.grothendieckTopology T).over V)
      ((Opens.grothendieckTopology T).over U)
  exact adj.leftAdjoint_preservesColimits.preservesColimitsOfShape

noncomputable instance overMapPullback_preservesFiniteLimits
    {T : Type u} [TopologicalSpace T] {U V : Opens T} (k : V ⟶ U) :
    PreservesFiniteLimits
      ((Opens.grothendieckTopology T).overMapPullback AddCommGrpCat.{u} k) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{u}
  intro K category finite
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Over.map k)
    AddCommGrpCat.{u} ((Opens.grothendieckTopology T).over V)
      ((Opens.grothendieckTopology T).over U)
  exact adj.rightAdjoint_preservesLimits.preservesLimitsOfShape

noncomputable instance overMapPullback_additive
    {T : Type u} [TopologicalSpace T] {U V : Opens T} (k : V ⟶ U) :
    ((Opens.grothendieckTopology T).overMapPullback
      AddCommGrpCat.{u} k).Additive where
  map_add := by
    intro F G f g
    apply (sheafToPresheaf _ _).map_injective
    ext W
    rfl

noncomputable instance overPullback_additive
    {T : Type u} [TopologicalSpace T] (U : Opens T) :
    ((Opens.grothendieckTopology T).overPullback AddCommGrpCat.{u} U).Additive :=
  Functor.additive_of_preserves_binary_products _

end OpenRestriction
end Submission
