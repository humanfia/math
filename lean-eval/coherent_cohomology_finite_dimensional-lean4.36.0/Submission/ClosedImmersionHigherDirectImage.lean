import Submission.HigherDirectImage
import Submission.AffineGenerators
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Exact

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Abelian
open Topology

namespace Submission.ProjectiveMorphisms

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe u

lemma pushforward_stalk_isZero_of_not_mem_range
    {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : IsClosedEmbedding f)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (y : Y) (hy : y ∉ Set.range f) :
    IsZero (((TopCat.Sheaf.forget AddCommGrpCat.{u} Y) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).obj
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F)) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  apply subsingleton_of_forall_eq 0
  intro t
  let V : Opens Y := ⟨(Set.range f)ᶜ, hf.isClosed_range.isOpen_compl⟩
  have hyV : y ∈ V := by simpa [V] using hy
  let P := (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F
  obtain ⟨U, hUV, hyU, s, hs⟩ := P.presheaf.exists_le_germ_eq t hyV
  have hpre : (Opens.map f).obj U = ⊥ := by
    ext x
    constructor
    · intro hx
      have hfxU : f x ∈ U := hx
      have hfxV : f x ∈ V := hUV hfxU
      change f x ∉ Set.range f at hfxV
      exact (hfxV ⟨x, rfl⟩).elim
    · intro hx
      exact hx.elim
  letI : Subsingleton (P.presheaf.obj (.op U)) := by
    change Subsingleton (F.obj.obj (.op ((Opens.map f).obj U)))
    let hT := TopCat.Sheaf.isTerminalOfEqEmpty F hpre
    exact AddCommGrpCat.isZero_iff_subsingleton.mp hT.isZero
  have hs0 : s = 0 := Subsingleton.elim _ _
  rw [← hs, hs0]
  exact map_zero _

noncomputable def stalkPushforwardPresheafNatTrans
    {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) :
    TopCat.Presheaf.pushforward AddCommGrpCat.{u} f ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x) ⟶
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x where
  app F := F.stalkPushforward AddCommGrpCat.{u} f x
  naturality F G g := by
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
        ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map g) ≫
          G.stalkPushforward AddCommGrpCat.{u} f x =
      F.stalkPushforward AddCommGrpCat.{u} f x ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map g
    apply ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).obj F).stalk_hom_ext
    intro U hx
    calc
      ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).obj F).germ U (f x) hx ≫
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
            ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map g) ≫
              G.stalkPushforward AddCommGrpCat.{u} f x) =
        (((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map g).app (.op U) ≫
          ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).obj G).germ U (f x) hx) ≫
            G.stalkPushforward AddCommGrpCat.{u} f x := by
              rw [← Category.assoc]
              rw [TopCat.Presheaf.stalkFunctor_map_germ]
      _ = ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).obj F).germ U (f x) hx ≫
            (F.stalkPushforward AddCommGrpCat.{u} f x ≫
              (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map g) := by
              rw [TopCat.Presheaf.pushforward_map_app]
              simp only [unop_op]
              rw [Category.assoc]
              rw [TopCat.Presheaf.stalkPushforward_germ]
              erw [← TopCat.Presheaf.stalkFunctor_map_germ]
              erw [TopCat.Presheaf.stalkPushforward_germ_assoc]

noncomputable def stalkPushforwardPresheafNatIso
    {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : IsInducing f) (x : X) :
    TopCat.Presheaf.pushforward AddCommGrpCat.{u} f ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x) ≅
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x :=
  NatIso.ofComponents (fun F => by
    let h : IsIso (F.stalkPushforward AddCommGrpCat.{u} f x) :=
      TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
        AddCommGrpCat.{u} hf F x
    exact @asIso _ _ _ _ (F.stalkPushforward AddCommGrpCat.{u} f x) h)
    (fun g => (stalkPushforwardPresheafNatTrans f x).naturality g)

noncomputable instance presheafPushforward_additive
    {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).Additive where
  map_add := by
    intro _ _ _ _
    rfl

instance presheafPushforward_preservesZeroMorphisms
    {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).PreservesZeroMorphisms where
  map_zero _ _ := rfl

noncomputable instance sheafPushforward_additive
    {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).Additive where
  map_add := by
    intro _ _ _ _
    rfl

instance sheafPushforward_preservesZeroMorphisms
    {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).PreservesZeroMorphisms where
  map_zero _ _ := rfl

theorem closedEmbedding_pushforward_map_exact
    {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : IsClosedEmbedding f)
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
    (hS : S.Exact) :
    (@ShortComplex.map _ _ _ _ _ _ S
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f)
      (sheafPushforward_preservesZeroMorphisms f)).Exact := by
  letI : (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).PreservesZeroMorphisms :=
    sheafPushforward_preservesZeroMorphisms f
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro y
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    let Kx := TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
    let Ky := TopCat.Sheaf.forget AddCommGrpCat.{u} Y ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)
    let hKx : Kx.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_comp _ _
    let hKy : Ky.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_comp _ _
    let hPush : (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).PreservesZeroMorphisms :=
      sheafPushforward_preservesZeroMorphisms f
    let e₁ :
        Ky.obj ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj S.X₁) ≅
          Kx.obj S.X₁ := by
      let h : IsIso (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f S.X₁.obj x) :=
        TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
          AddCommGrpCat.{u} hf.isInducing S.X₁.obj x
      exact @asIso _ _ _ _
        (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f S.X₁.obj x) h
    let e₂ :
        Ky.obj ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj S.X₂) ≅
          Kx.obj S.X₂ := by
      let h : IsIso (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f S.X₂.obj x) :=
        TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
          AddCommGrpCat.{u} hf.isInducing S.X₂.obj x
      exact @asIso _ _ _ _
        (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f S.X₂.obj x) h
    let e₃ :
        Ky.obj ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj S.X₃) ≅
          Kx.obj S.X₃ := by
      let h : IsIso (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f S.X₃.obj x) :=
        TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
          AddCommGrpCat.{u} hf.isInducing S.X₃.obj x
      exact @asIso _ _ _ _
        (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f S.X₃.obj x) h
    let e :
        (@ShortComplex.map _ _ _ _ _ _
          (@ShortComplex.map _ _ _ _ _ _ S
            (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f) hPush)
          Ky hKy) ≅
        (@ShortComplex.map _ _ _ _ _ _ S Kx hKx) :=
      ShortComplex.isoMk e₁ e₂ e₃
        (by exact ((stalkPushforwardPresheafNatTrans f x).naturality S.f.hom).symm)
        (by exact ((stalkPushforwardPresheafNatTrans f x).naturality S.g.hom).symm)
    exact (ShortComplex.exact_iff_of_iso e).2
      ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).1 hS x)
  · exact ShortComplex.exact_of_isZero_X₂ _
      (pushforward_stalk_isZero_of_not_mem_range f hf S.X₂ y hy)

open AlgebraicGeometry

variable {X Y : Scheme.{u}}

theorem closedImmersion_exact (i : X ⟶ Y) [IsClosedImmersion i]
    (S : ShortComplex
      (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
    (hS : S.Exact) :
    (@ShortComplex.map _ _ _ _ _ _ S
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i.base)
      (sheafPushforward_preservesZeroMorphisms i.base)).Exact := by
  letI := sheafPushforward_preservesZeroMorphisms i.base
  exact closedEmbedding_pushforward_map_exact i.base i.isClosedEmbedding S hS

noncomputable instance closedImmersion_pushforward_preservesHomology
    (i : X ⟶ Y) [IsClosedImmersion i] :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i.base).PreservesHomology := by
  letI := sheafPushforward_preservesZeroMorphisms i.base
  exact Functor.preservesHomology_of_map_exact _ (closedImmersion_exact i)

set_option maxHeartbeats 2000000 in
noncomputable def restrictPushforwardIso (i : X ⟶ Y) (M : X.Modules)
    (U : Y.Opens) :
    (Scheme.Modules.restrictFunctor U.ι).obj
        ((Scheme.Modules.pushforward i).obj M) ≅
      (Scheme.Modules.pushforward (i ∣_ U)).obj
        ((Scheme.Modules.restrictFunctor (i ⁻¹ᵁ U).ι).obj M) := by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk (fun V => ?_) ?_
  · let h := image_morphismRestrict_preimage i U V.unop
    refine ModuleCat.isoMk (M.presheaf.mapIso (eqToIso h).op) ?_
    intro r
    change Γ(Y, U.ι ''ᵁ V.unop) at r
    ext x
    change Γ(M, i ⁻¹ᵁ (U.ι ''ᵁ V.unop)) at x
    change
      ((i ⁻¹ᵁ U).ι.appIso ((i ∣_ U) ⁻¹ᵁ V.unop)).inv
          ((i ∣_ U).app V.unop r) •
            M.presheaf.map (eqToHom h).op x =
        M.presheaf.map (eqToHom h).op
          (i.app (U.ι ''ᵁ V.unop) ((U.ι.appIso V.unop).inv r) • x)
    rw [M.map_smul]
    congr 1
    rw [morphismRestrict_app]
    rw [Scheme.Opens.ι_appIso, Scheme.Opens.ι_appIso]
    dsimp only [Iso.refl, ConcreteCategory.id_apply]
    change
      (i.app (U.ι ''ᵁ V.unop) ≫
          X.presheaf.map (eqToHom h).op).hom r =
        (X.presheaf.map (eqToHom h).op).hom
          ((i.app (U.ι ''ᵁ V.unop)).hom r)
    exact ConcreteCategory.comp_apply _ _ _
  · intro V W f
    ext x
    change Γ(M, i ⁻¹ᵁ (U.ι ''ᵁ V.unop)) at x
    change M.presheaf.map _ (M.presheaf.map _ x) =
      M.presheaf.map _ (M.presheaf.map _ x)
    rw [← M.presheaf.map_comp_apply, ← M.presheaf.map_comp_apply]
    rfl

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
noncomputable def restrictQuasicoherentData
    {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
    (M : X.Modules) [M.IsFinitePresentation] :
    (M.restrict f).QuasicoherentData := by
  let α : Y.presheaf ⟶ f.opensFunctor.op ⋙ X.presheaf :=
    { app U := (f.appIso U.unop).inv }
  let φ : Y.ringCatSheaf ⟶
      (f.opensFunctor.sheafPushforwardContinuous RingCat.{0}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj
        X.ringCatSheaf :=
    ⟨Functor.whiskerRight α (forget₂ CommRingCat RingCat)⟩
  have hφ : IsIso φ := by
    haveI : IsIso α := NatIso.isIso_of_isIso_app _
    rw [← isIso_iff_of_reflects_iso _ (ObjectProperty.ι _)]
    dsimp [φ]
    infer_instance
  let q := (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose
  letI : q.IsFinitePresentation :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose_spec
  let h : ∀ (Z : Y.Opens) (W : X.Opens) (g : f.opensFunctor.obj Z ⟶ W),
      PreservesColimitsOfSize.{0, 0} <|
        SheafOfModules.pushforward.{0}
          (R := X.ringCatSheaf.over W)
          (F := Over.post (X := Z) f.opensFunctor ⋙ Over.map g)
          (((Over.forget Z).sheafPushforwardContinuous RingCat.{0}
            ((Opens.grothendieckTopology Y).over Z)
            (Opens.grothendieckTopology Y)).map φ) := by
    intro Z W g
    let G' := Over.post (X := Z) f.opensFunctor ⋙ Over.map g
    let a : Y.ringCatSheaf.over Z ⟶
        (G'.sheafPushforwardContinuous RingCat.{0}
          ((Opens.grothendieckTopology Y).over Z)
          ((Opens.grothendieckTopology X).over W)).obj
          (X.ringCatSheaf.over W) :=
      ((Over.forget Z).sheafPushforwardContinuous RingCat.{0}
        ((Opens.grothendieckTopology Y).over Z)
        (Opens.grothendieckTopology Y)).map φ
    haveI : IsIso a := by dsimp [a]; infer_instance
    haveI : (Over.post (X := Z) f.opensFunctor).IsContinuous
        ((Opens.grothendieckTopology Y).over Z)
        ((Opens.grothendieckTopology X).over (f.opensFunctor.obj Z)) :=
      inferInstance
    haveI : (Over.map g).IsContinuous
        ((Opens.grothendieckTopology X).over (f.opensFunctor.obj Z))
        ((Opens.grothendieckTopology X).over W) := inferInstance
    haveI : G'.IsContinuous
        ((Opens.grothendieckTopology Y).over Z)
        ((Opens.grothendieckTopology X).over W) :=
      Functor.isContinuous_comp _ _ _
        ((Opens.grothendieckTopology X).over (f.opensFunctor.obj Z)) _
    haveI : (Over.post (X := Z) f.opensFunctor).IsCocontinuous
        ((Opens.grothendieckTopology Y).over Z)
        ((Opens.grothendieckTopology X).over (f.opensFunctor.obj Z)) :=
      inferInstance
    haveI : (Over.map g).IsCocontinuous
        ((Opens.grothendieckTopology X).over (f.opensFunctor.obj Z))
        ((Opens.grothendieckTopology X).over W) := inferInstance
    haveI : G'.IsCocontinuous
        ((Opens.grothendieckTopology Y).over Z)
        ((Opens.grothendieckTopology X).over W) :=
      isCocontinuous_comp _ _
        ((Opens.grothendieckTopology Y).over Z)
        ((Opens.grothendieckTopology X).over (f.opensFunctor.obj Z))
    haveI : (SheafOfModules.pushforward.{0} a).IsLeftAdjoint :=
      SheafOfModules.isLeftAdjoint_pushforward_of_isIso a
    change PreservesColimitsOfSize.{0, 0} (SheafOfModules.pushforward a)
    infer_instance
  exact q.pushforward f.opensFunctor φ
    (Scheme.Modules.restrictUnitIso f) h

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem restrict_isFinitePresentation
    {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
    (M : X.Modules) [M.IsFinitePresentation] :
    (M.restrict f).IsFinitePresentation := by
  let q := restrictQuasicoherentData f M
  refine ⟨q, ?_⟩
  constructor
  intro j
  have hgen : (q.presentation j).generators.IsFiniteType := by
    constructor
    change Finite
      ((SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose
        |>.presentation j.2.1).generators.I
    letI := (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose_spec
    infer_instance
  have hrel : (q.presentation j).relations.IsFiniteType := by
    constructor
    change Finite
      ((SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose
        |>.presentation j.2.1).relations.I
    letI := (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose_spec
    infer_instance
  exact
    { isFiniteType_generators := hgen
      isFiniteType_relations := hrel }

theorem restrictAdjunction_unit_isIso_of_isIso
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] [IsIso f]
    (M : Y.Modules) :
    IsIso ((Scheme.Modules.restrictAdjunction f).unit.app M) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro U
  rw [Scheme.Modules.restrictAdjunction_unit_app_app]
  have h : f ''ᵁ f ⁻¹ᵁ U = U := by
    apply Opens.ext
    exact Set.image_preimage_eq _
      (ConcreteCategory.bijective_of_isIso f.base).2
  have hi : homOfLE (f.image_preimage_le U) = eqToHom h := Subsingleton.elim _ _
  rw [hi]
  exact inferInstanceAs (IsIso (M.presheaf.mapIso (eqToIso h).op).hom)

noncomputable def affinePushforwardComparison
    {S T S' T' : Scheme.{0}} (f : S ⟶ T)
    (eS : S ≅ S') (eT : T ≅ T') (M : S.Modules) :
    (Scheme.Modules.pushforward (eS.inv ≫ f ≫ eT.hom)).obj
        ((Scheme.Modules.restrictFunctor eS.inv).obj M) ≅
      (Scheme.Modules.restrictFunctor eT.inv).obj
        ((Scheme.Modules.pushforward f).obj M) := by
  let M' := (Scheme.Modules.restrictFunctor eS.inv).obj M
  let N := (Scheme.Modules.pushforward f).obj M
  let N' := (Scheme.Modules.restrictFunctor eT.inv).obj N
  let uS : M ≅ (Scheme.Modules.pushforward eS.inv).obj M' :=
    @asIso _ _ _ _ ((Scheme.Modules.restrictAdjunction eS.inv).unit.app M)
      (restrictAdjunction_unit_isIso_of_isIso eS.inv M)
  let uT : N ≅ (Scheme.Modules.pushforward eT.inv).obj N' :=
    @asIso _ _ _ _ ((Scheme.Modules.restrictAdjunction eT.inv).unit.app N)
      (restrictAdjunction_unit_isIso_of_isIso eT.inv N)
  exact
    (Scheme.Modules.pushforwardComp (eS.inv ≫ f) eT.hom).symm.app M' ≪≫
      (Scheme.Modules.pushforward eT.hom).mapIso
        ((Scheme.Modules.pushforwardComp eS.inv f).symm.app M') ≪≫
      (Scheme.Modules.pushforward eT.hom).mapIso
        ((Scheme.Modules.pushforward f).mapIso uS.symm) ≪≫
      (Scheme.Modules.pushforward eT.hom).mapIso uT ≪≫
      (Scheme.Modules.pushforwardComp eT.inv eT.hom).app N' ≪≫
      (Scheme.Modules.pushforwardCongr eT.inv_hom_id).app N' ≪≫
      (Scheme.Modules.pushforwardId T').app N'

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem isFinitePresentation_of_finite_global_sections_on_spec
    (A : CommRingCat.{0}) [IsNoetherianRing A]
    (N : (Spec A).Modules) [N.IsQuasicoherent]
    [Module.Finite A ((moduleSpecΓFunctor (R := A)).obj N)] :
    N.IsFinitePresentation := by
  let P := Submission.Coherence.finitePresentationOfFiniteSections N
  letI : P.IsFinite := inferInstance
  let q := P.quasicoherentData
  refine ⟨q, ?_⟩
  constructor
  intro V
  refine
    { isFiniteType_generators := ?_
      isFiniteType_relations := ?_ }
  · constructor
    change Finite P.generators.I
    infer_instance
  · constructor
    change Finite P.relations.I
    infer_instance

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem affine_closedImmersion_isFinitePresentation
    {S T : Scheme.{0}} [IsAffine S] [IsAffine T]
    [IsLocallyNoetherian T] (f : S ⟶ T) [IsClosedImmersion f]
    (M : S.Modules) [M.IsFinitePresentation] :
    ((Scheme.Modules.pushforward f).obj M).IsFinitePresentation := by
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
      affinePushforwardComparison f eS eT M
  letI : M'.IsFinitePresentation := restrict_isFinitePresentation eS.inv M
  haveI : IsClosedImmersion g := inferInstance
  haveI : IsClosedImmersion (Spec.map φ) := hg ▸ inferInstance
  have hφ : Function.Surjective φ := by
    intro b
    obtain ⟨a, ha⟩ := (Spec.map φ).app_surjective ⊤
      (isAffineOpen_top (Spec A)) ((Scheme.ΓSpecIso B).inv b)
    change (Spec.map φ).appTop a = (Scheme.ΓSpecIso B).inv b at ha
    refine ⟨(Scheme.ΓSpecIso A).hom a, ?_⟩
    calc
      φ ((Scheme.ΓSpecIso A).hom a) =
          (Scheme.ΓSpecIso B).hom ((Spec.map φ).appTop a) := by
        exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality φ) a).symm
      _ = (Scheme.ΓSpecIso B).hom ((Scheme.ΓSpecIso B).inv b) := by rw [ha]
      _ = b := by simp
  letI : RingHomSurjective φ.hom := ⟨hφ⟩
  haveI : IsIso M'.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M'
  haveI : IsIso P.fromTildeΓ :=
    isIso_fromTildeΓ_pushforward (φ := φ) M'
  letI : P.IsQuasicoherent :=
    (isQuasicoherent_iff_isIso_fromTildeΓ P).2 inferInstance
  letI : N'.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf).prop_of_iso e inferInstance
  obtain ⟨G, hG⟩ := Submission.exists_finiteGeneratingSections_of_isFiniteType B M'
  letI : G.IsFiniteType := hG
  letI hfiniteM' : Module.Finite B ((moduleSpecΓFunctor (R := B)).obj M') :=
    Submission.Coherence.finiteModuleOfFiniteGeneratingSections M' G
  let Rφ := (ModuleCat.restrictScalars φ.hom).obj
    ((moduleSpecΓFunctor (R := B)).obj M')
  letI hfiniteRφ : Module.Finite A Rφ := by
    algebraize [φ.hom]
    letI : Module A ((moduleSpecΓFunctor (R := B)).obj M') := Rφ.isModule
    letI : IsScalarTower A B ((moduleSpecΓFunctor (R := B)).obj M') :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    constructor
    exact hfiniteM'.fg_top.restrictScalars_of_surjective hφ
  let evalA : TopCat.Sheaf (ModuleCat A) (Spec A) ⥤ ModuleCat A :=
    TopCat.Sheaf.forget (ModuleCat A) (Spec A) ⋙
      (evaluation _ _).obj (.op ⊤)
  let eΓ₁ := evalA.mapIso ((pushforwardCompModulesSpecToSheafIso φ).app M')
  let htop : (Spec.map φ) ⁻¹ᵁ (⊤ : (Spec A).Opens) = ⊤ := by simp
  let eTopB := (modulesSpecToSheaf.obj M').presheaf.mapIso (eqToIso htop.symm).op
  let eTopA := (ModuleCat.restrictScalars φ.hom).mapIso eTopB
  let eΓ : (moduleSpecΓFunctor (R := A)).obj P ≅ Rφ := eΓ₁ ≪≫ eTopA
  letI hfiniteP : Module.Finite A ((moduleSpecΓFunctor (R := A)).obj P) :=
    Module.Finite.equiv eΓ.symm.toLinearEquiv
  letI hfiniteN' : Module.Finite A ((moduleSpecΓFunctor (R := A)).obj N') :=
    Module.Finite.equiv ((moduleSpecΓFunctor (R := A)).mapIso e).toLinearEquiv
  letI : IsNoetherianRing A :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top T⟩
  letI : N'.IsFinitePresentation :=
    isFinitePresentation_of_finite_global_sections_on_spec A N'
  let Nback := (Scheme.Modules.restrictFunctor eT.hom).obj N'
  letI : Nback.IsFinitePresentation := restrict_isFinitePresentation eT.hom N'
  let eBack : Nback ≅ N :=
    (Scheme.Modules.restrictFunctorComp eT.hom eT.inv).symm.app N ≪≫
      (Scheme.Modules.restrictFunctorCongr eT.hom_inv_id).app N ≪≫
      (Scheme.Modules.restrictFunctorId.app N)
  exact (SheafOfModules.isFinitePresentation T.ringCatSheaf).prop_of_iso eBack inferInstance

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 500000 in
noncomputable def affine_closedImmersion_finitePresentationData
    {S T : Scheme.{0}} [IsAffine S] [IsAffine T]
    [IsLocallyNoetherian T] (f : S ⟶ T) [IsClosedImmersion f]
    (M : S.Modules) [M.IsFinitePresentation] :
    { P : ((Scheme.Modules.pushforward f).obj M).Presentation // P.IsFinite } := by
  let N := (Scheme.Modules.pushforward f).obj M
  letI : N.IsFinitePresentation := affine_closedImmersion_isFinitePresentation f M
  let A : CommRingCat.{0} := Γ(T, ⊤)
  let e : T ≅ Spec A := T.isoSpec
  let N' := (Scheme.Modules.restrictFunctor e.inv).obj N
  letI : N'.IsFinitePresentation := restrict_isFinitePresentation e.inv N
  let hG := Submission.exists_finiteGeneratingSections_of_isFiniteType A N'
  let G := hG.choose
  letI : G.IsFiniteType := hG.choose_spec
  letI : IsNoetherianRing A :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top T⟩
  let P' := Submission.Coherence.finitePresentationOfFiniteGeneratingSections N' G
  letI : P'.IsFinite := inferInstance
  let H := Scheme.Modules.restrictFunctor e.hom
  let hH : PreservesColimitsOfSize.{0, 0} H := inferInstance
  let PH := @SheafOfModules.Presentation.map
    (C := (Spec A).Opens)
    (J := Opens.grothendieckTopology (Spec A))
    (R := (Spec A).ringCatSheaf)
    (C' := T.Opens)
    (J' := Opens.grothendieckTopology T)
    (S := T.ringCatSheaf) (M := _)
    _ _ _ _ _ _ P' H hH (Scheme.Modules.restrictUnitIso e.hom).symm
  let eBack : H.obj N' ≅ N :=
    (Scheme.Modules.restrictFunctorComp e.hom e.inv).symm.app N ≪≫
      (Scheme.Modules.restrictFunctorCongr e.hom_inv_id).app N ≪≫
      (Scheme.Modules.restrictFunctorId.app N)
  let P := PH.ofIsIso eBack.hom
  refine ⟨P, ?_⟩
  refine
    { isFiniteType_generators := ?_
      isFiniteType_relations := ?_ }
  · constructor
    change Finite P'.generators.I
    infer_instance
  · constructor
    change Finite P'.relations.I
    infer_instance

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 500000 in
noncomputable def closedImmersion_finitePresentationDataOnAffineOpen
    {X Y : Scheme.{0}} [IsLocallyNoetherian Y]
    (i : X ⟶ Y) [IsClosedImmersion i]
    (M : X.Modules) [M.IsFinitePresentation] (U : Y.affineOpens) :
    { P : (((Scheme.Modules.pushforward i).obj M).over U.1).Presentation // P.IsFinite } := by
  let N := (Scheme.Modules.pushforward i).obj M
  let V : X.Opens := i ⁻¹ᵁ U.1
  let MU := (Scheme.Modules.restrictFunctor V.ι).obj M
  let fU : (V : Scheme.{0}) ⟶ (U.1 : Scheme.{0}) := i ∣_ U.1
  letI : MU.IsFinitePresentation := restrict_isFinitePresentation V.ι M
  letI : IsAffine (U.1 : Scheme.{0}) := U.2
  letI : IsAffine (V : Scheme.{0}) := isAffine_of_isAffineHom fU
  let D := affine_closedImmersion_finitePresentationData fU MU
  let P₀ := D.1
  letI : P₀.IsFinite := D.2
  let ePush := restrictPushforwardIso i M U.1
  let P₁ := P₀.ofIsIso ePush.inv
  let E := Scheme.Modules.overEquiv U.1
  let eNU : E.functor.obj (N.over U.1) ≅ N.restrict U.1.ι :=
    (Scheme.Modules.overFunctorEquiv U.1).app N
  let P₂ := P₁.ofIsIso eNU.inv
  let P₃ := P₂.map E.inverse
    (U.1.sheafOfModulesEquivOverInverseUnit Y.ringCatSheaf).symm
  let P := P₃.ofIsIso (E.unitIso.app (N.over U.1)).inv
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

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem closedImmersion_isFinitePresentation
    {X Y : Scheme.{0}} [IsLocallyNoetherian Y]
    (i : X ⟶ Y) [IsClosedImmersion i]
    (M : X.Modules) [M.IsFinitePresentation] :
    ((Scheme.Modules.pushforward i).obj M).IsFinitePresentation := by
  let N := (Scheme.Modules.pushforward i).obj M
  let D (U : Y.affineOpens) :=
    closedImmersion_finitePresentationDataOnAffineOpen i M U
  let q : N.QuasicoherentData :=
    { I := Y.affineOpens
      X := fun U => U.1
      coversTop := by
        rw [Opens.coversTop_iff, IsOpenCover]
        exact iSup_affineOpens_eq_top Y
      presentation := fun U => (D U).1 }
  refine ⟨q, ?_⟩
  constructor
  intro U
  exact (D U).2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 0 in
theorem isZero_sheafH_over_affineOpen
    {X : Scheme.{0}} [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent]
    (W : X.Opens) (hW : IsAffineOpen W) (n : ℕ) :
    IsZero (AddCommGrpCat.of ((M.sheaf.over W).H (n + 1))) := by
  letI : IsAffine (W : Scheme) := hW
  let MW := M.restrict W.ι
  letI : MW.IsQuasicoherent := by
    dsimp [MW]
    infer_instance
  have hMW := AffineAcyclicity.isZero_sheafH (W : Scheme) MW n
  rw [AddCommGrpCat.isZero_iff_subsingleton] at hMW
  letI : Subsingleton (MW.sheaf.H (n + 1)) := hMW
  let e : W.sheafEquivOver.functor.obj (M.sheaf.over W) ≅ MW.sheaf :=
    AffineAcyclicity.overSheafEquivRestrict W M
  let eCoh := AffineAcyclicity.sheafHCongr e (n + 1)
  letI : Subsingleton
      ((W.sheafEquivOver.functor.obj (M.sheaf.over W)).H (n + 1)) :=
    ⟨fun x y => eCoh.injective (hMW.elim _ _)⟩
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  change Subsingleton ((M.sheaf.over W).H (n + 1))
  refine ⟨fun x y => ?_⟩
  apply (AffineAcyclicity.openImmersionPushforwardAddEquiv
    W (M.sheaf.over W) (n + 1)).injective
  exact Subsingleton.elim _ _

theorem cohomologyPresheaf_value_isZero_of_affine
    {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    (f : X ⟶ Y) (M : X.Modules) [M.IsQuasicoherent]
    (n : ℕ) (U : Y.Opens) (hU : IsAffineOpen U) [IsAffineHom f] :
    IsZero (((Opens.map f.base).op ⋙ M.sheaf.cohomologyPresheaf (n + 1)).obj (.op U)) := by
  let W : X.Opens := f ⁻¹ᵁ U
  have hW : IsAffineOpen W := hU.preimage f
  have hOver := isZero_sheafH_over_affineOpen M W hW n
  rw [AddCommGrpCat.isZero_iff_subsingleton] at hOver ⊢
  change Subsingleton (M.sheaf.H' (n + 1) W)
  let e := SheafCohomology.hPrimeAddEquivOver
    (Opens.grothendieckTopology X) M.sheaf (n + 1) W
  exact ⟨fun x y => e.injective (hOver.elim _ _)⟩

set_option maxHeartbeats 2000000 in
theorem closedImmersion_higherDirectImage_isZero_of_finitePresentation
    {X Y : Scheme.{0}} [IsLocallyNoetherian Y]
    (i : X ⟶ Y) [IsClosedImmersion i]
    (M : X.Modules) [M.IsFinitePresentation] (n : ℕ) :
    IsZero (HigherDirectImage.rightDerivedPushforward i M (n + 1)) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian i
  let P := (Opens.map i.base).op ⋙ M.sheaf.cohomologyPresheaf (n + 1)
  change IsZero ((presheafToSheaf (Opens.grothendieckTopology Y)
    AddCommGrpCat).obj P)
  apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero
    (X := Y.toLocallyRingedSpace.toTopCat)
    ((presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat).obj P)).2
  intro y
  have hPStalk : IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).obj P) := by
    rw [AddCommGrpCat.isZero_iff_subsingleton]
    apply subsingleton_of_forall_eq 0
    intro t
    obtain ⟨U, hyU, hU, s, hs⟩ :=
      TopCat.Presheaf.exists_mem_germ_eq_of_isBasis
        Y.isBasis_affineOpens P y t
    have hPU := cohomologyPresheaf_value_isZero_of_affine i M n U hU
    letI : Subsingleton (P.obj (.op U)) :=
      AddCommGrpCat.isZero_iff_subsingleton.mp hPU
    rw [← hs, Subsingleton.elim s 0]
    exact map_zero _
  let α := CategoryTheory.toSheafify
    (Opens.grothendieckTopology Y) P
  have hα : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map α) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat P
  let e := @asIso _ _ _ _
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map α) hα
  exact hPStalk.of_iso e.symm

end

end Submission.ProjectiveMorphisms
