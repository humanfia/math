-- Reused from LOT o166, session x0614, commit e93eb20, Submission/Obl/hs304_concrete_character_measures/NativeGerms.lean.
import Submission.Lib.HS304CharacterGeometry
import Submission.Obl.hs304_concrete_character_measures.NativeQuotient

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# Germs on the punctured target

Morphisms between restrictions of test objects to the punctured target `X \ {b}` are
compared after shrinking to an open neighbourhood of the complement of `U` (`AgreeNear`).
-/

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance nativeGermsLocal1 (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativeGermsLocal2 (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance nativeGermsLocal3 {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-- Restriction functors along open embeddings agree for equal maps. -/
theorem restrict_congr {j : ℕ} (T : Geometry j) {X V : TestSpace} {i i' : C(V.top, X.top)}
    (h : i = i') (hi : Topology.IsOpenEmbedding i) (hi' : Topology.IsOpenEmbedding i') :
    T.localTheory.restrict X V i hi = T.localTheory.restrict X V i' hi' := by
  subst h
  rfl

variable {j : ℕ} (T : Geometry j) (X : TestSpace) (U : Opens X.top) (b : X.top)

/-- Two morphisms on the punctured target agree after shrinking around `X \ U`. -/
def AgreeNear {A B : LocalCategory (T.localData (puncture X b))} (x y : A ⟶ B) : Prop :=
  ∃ (V : TestSpace) (l : C(V.top, (puncture X b).top)) (hl : Topology.IsOpenEmbedding l),
    (U : Set X.top)ᶜ ⊆ Set.range ((punctureInclusion X b).comp l) ∧
    (T.localTheory.restrict (puncture X b) V l hl).functor.map x =
      (T.localTheory.restrict (puncture X b) V l hl).functor.map y

variable {T X U b}

theorem AgreeNear.refl (hb : b ∈ U) {A B : LocalCategory (T.localData (puncture X b))}
    (x : A ⟶ B) : AgreeNear T X U b x x := by
  refine ⟨puncture X b, ContinuousMap.id _, Topology.IsOpenEmbedding.id, ?_, rfl⟩
  intro y hy
  have hyb : y ≠ b := fun h => hy (h ▸ hb)
  exact ⟨⟨y, hyb⟩, rfl⟩

theorem AgreeNear.symm {A B : LocalCategory (T.localData (puncture X b))} {x y : A ⟶ B}
    (h : AgreeNear T X U b x y) : AgreeNear T X U b y x := by
  obtain ⟨V, l, hl, hc, he⟩ := h
  exact ⟨V, l, hl, hc, he.symm⟩

theorem map_eq_of_natIso {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (e : F ≅ G) {A B : C} {x y : A ⟶ B} (h : F.map x = F.map y) : G.map x = G.map y := by
  rw [← NatIso.naturality_1 e x, ← NatIso.naturality_1 e y, h]

/-- A smaller shrinking inside an open embedding into the puncture. -/
theorem restrict_map_eq_of_factor {V₁ V : TestSpace}
    (l₁ : C(V₁.top, (puncture X b).top)) (hl₁ : Topology.IsOpenEmbedding l₁)
    (m : C(V.top, V₁.top)) (hm : Topology.IsOpenEmbedding m)
    (l : C(V.top, (puncture X b).top)) (hl : Topology.IsOpenEmbedding l)
    (hfac : l₁.comp m = l) {A B : LocalCategory (T.localData (puncture X b))} {x y : A ⟶ B}
    (h : (T.localTheory.restrict (puncture X b) V₁ l₁ hl₁).functor.map x =
      (T.localTheory.restrict (puncture X b) V₁ l₁ hl₁).functor.map y) :
    (T.localTheory.restrict (puncture X b) V l hl).functor.map x =
      (T.localTheory.restrict (puncture X b) V l hl).functor.map y := by
  obtain ⟨e⟩ := T.localTheory.restrictionComposition (puncture X b) V₁ V l₁ m hl₁ hm
    (hfac ▸ hl)
  rw [← restrict_congr T hfac (hfac ▸ hl) hl]
  refine map_eq_of_natIso e.iso ?_
  change (T.localTheory.restrict V₁ V m hm).functor.map
      ((T.localTheory.restrict (puncture X b) V₁ l₁ hl₁).functor.map x) =
    (T.localTheory.restrict V₁ V m hm).functor.map
      ((T.localTheory.restrict (puncture X b) V₁ l₁ hl₁).functor.map y)
  rw [h]

/-- A map into the range of an open embedding factors continuously, as an open embedding. -/
theorem exists_factor_through {Y Z V : TestSpace} (g : C(Z.top, Y.top))
    (hg : Topology.IsOpenEmbedding g) (l : C(V.top, Y.top)) (hl : Topology.IsOpenEmbedding l)
    (hr : Set.range l ⊆ Set.range g) :
    ∃ m : C(V.top, Z.top), Topology.IsOpenEmbedding m ∧ g.comp m = l := by
  let e := hg.isEmbedding.toHomeomorph
  let m : C(V.top, Z.top) :=
    ⟨fun v => e.symm ⟨l v, hr ⟨v, rfl⟩⟩, e.symm.continuous.comp (by fun_prop)⟩
  have hfac : g.comp m = l := by
    ext v
    change g (e.symm ⟨l v, hr ⟨v, rfl⟩⟩) = l v
    have h := congrArg Subtype.val (e.apply_symm_apply ⟨l v, hr ⟨v, rfl⟩⟩)
    rwa [Topology.IsEmbedding.toHomeomorph_apply_coe] at h
  refine ⟨m, ?_, hfac⟩
  have hcomp : Topology.IsOpenEmbedding (g ∘ m) := by
    have : (g ∘ m : V.top → Y.top) = l := congrArg DFunLike.coe hfac
    rw [this]; exact hl
  exact (Topology.IsOpenEmbedding.of_comp_iff m hg).1 hcomp

/-- Two shrinkings around `X \ U` have a common refinement. -/
theorem exists_common_shrinking {V₁ V₂ : TestSpace}
    (l₁ : C(V₁.top, (puncture X b).top)) (hl₁ : Topology.IsOpenEmbedding l₁)
    (l₂ : C(V₂.top, (puncture X b).top)) (hl₂ : Topology.IsOpenEmbedding l₂)
    (hc₁ : (U : Set X.top)ᶜ ⊆ Set.range ((punctureInclusion X b).comp l₁))
    (hc₂ : (U : Set X.top)ᶜ ⊆ Set.range ((punctureInclusion X b).comp l₂)) :
    ∃ (V : TestSpace) (l : C(V.top, (puncture X b).top)) (hl : Topology.IsOpenEmbedding l)
      (m₁ : C(V.top, V₁.top)) (hm₁ : Topology.IsOpenEmbedding m₁)
      (m₂ : C(V.top, V₂.top)) (hm₂ : Topology.IsOpenEmbedding m₂),
      (U : Set X.top)ᶜ ⊆ Set.range ((punctureInclusion X b).comp l) ∧
      l₁.comp m₁ = l ∧ l₂.comp m₂ = l := by
  let W : Opens (puncture X b).top :=
    ⟨Set.range l₁ ∩ Set.range l₂, hl₁.isOpen_range.inter hl₂.isOpen_range⟩
  let l := openTestInclusion (puncture X b) W
  have hl := openTestInclusion_isOpenEmbedding (puncture X b) W
  obtain ⟨m₁, hm₁, h₁⟩ := exists_factor_through l₁ hl₁ l hl (by
    rintro _ ⟨w, rfl⟩; exact w.property.1)
  obtain ⟨m₂, hm₂, h₂⟩ := exists_factor_through l₂ hl₂ l hl (by
    rintro _ ⟨w, rfl⟩; exact w.property.2)
  refine ⟨_, l, hl, m₁, hm₁, m₂, hm₂, ?_, h₁, h₂⟩
  intro x hx
  obtain ⟨v₁, hv₁⟩ := hc₁ hx
  obtain ⟨v₂, hv₂⟩ := hc₂ hx
  have hinj : l₁ v₁ = l₂ v₂ := by
    apply Subtype.ext
    exact hv₁.trans hv₂.symm
  exact ⟨⟨l₁ v₁, ⟨v₁, rfl⟩, ⟨v₂, hinj.symm⟩⟩, hv₁⟩

theorem AgreeNear.common {A B A' B' : LocalCategory (T.localData (puncture X b))}
    {x y : A ⟶ B} {x' y' : A' ⟶ B'} (h : AgreeNear T X U b x y)
    (h' : AgreeNear T X U b x' y') :
    ∃ (V : TestSpace) (l : C(V.top, (puncture X b).top)) (hl : Topology.IsOpenEmbedding l),
      (U : Set X.top)ᶜ ⊆ Set.range ((punctureInclusion X b).comp l) ∧
      (T.localTheory.restrict (puncture X b) V l hl).functor.map x =
        (T.localTheory.restrict (puncture X b) V l hl).functor.map y ∧
      (T.localTheory.restrict (puncture X b) V l hl).functor.map x' =
        (T.localTheory.restrict (puncture X b) V l hl).functor.map y' := by
  obtain ⟨V₁, l₁, hl₁, hc₁, he₁⟩ := h
  obtain ⟨V₂, l₂, hl₂, hc₂, he₂⟩ := h'
  obtain ⟨V, l, hl, m₁, hm₁, m₂, hm₂, hc, h₁, h₂⟩ :=
    exists_common_shrinking l₁ hl₁ l₂ hl₂ hc₁ hc₂
  exact ⟨V, l, hl, hc, restrict_map_eq_of_factor l₁ hl₁ m₁ hm₁ l hl h₁ he₁,
    restrict_map_eq_of_factor l₂ hl₂ m₂ hm₂ l hl h₂ he₂⟩

theorem AgreeNear.trans {A B : LocalCategory (T.localData (puncture X b))} {x y z : A ⟶ B}
    (h : AgreeNear T X U b x y) (h' : AgreeNear T X U b y z) : AgreeNear T X U b x z := by
  obtain ⟨V, l, hl, hc, e₁, e₂⟩ := h.common h'
  exact ⟨V, l, hl, hc, e₁.trans e₂⟩

theorem AgreeNear.comp_left {A B C : LocalCategory (T.localData (puncture X b))}
    (z : A ⟶ B) {x y : B ⟶ C} (h : AgreeNear T X U b x y) :
    AgreeNear T X U b (z ≫ x) (z ≫ y) := by
  obtain ⟨V, l, hl, hc, e⟩ := h
  exact ⟨V, l, hl, hc, by rw [Functor.map_comp, Functor.map_comp, e]⟩

theorem AgreeNear.comp_right {A B C : LocalCategory (T.localData (puncture X b))}
    {x y : A ⟶ B} (h : AgreeNear T X U b x y) (z : B ⟶ C) :
    AgreeNear T X U b (x ≫ z) (y ≫ z) := by
  obtain ⟨V, l, hl, hc, e⟩ := h
  exact ⟨V, l, hl, hc, by rw [Functor.map_comp, Functor.map_comp, e]⟩

theorem AgreeNear.add {A B : LocalCategory (T.localData (puncture X b))}
    {x y x' y' : A ⟶ B} (h : AgreeNear T X U b x y) (h' : AgreeNear T X U b x' y') :
    AgreeNear T X U b (x + x') (y + y') := by
  obtain ⟨V, l, hl, hc, e₁, e₂⟩ := h.common h'
  have := (T.localTheory.restrict (puncture X b) V l hl).additive
  exact ⟨V, l, hl, hc, by rw [Functor.map_add, Functor.map_add, e₁, e₂]⟩

theorem AgreeNear.neg {A B : LocalCategory (T.localData (puncture X b))}
    {x y : A ⟶ B} (h : AgreeNear T X U b x y) : AgreeNear T X U b (-x) (-y) := by
  obtain ⟨V, l, hl, hc, e⟩ := h
  have := (T.localTheory.restrict (puncture X b) V l hl).additive
  exact ⟨V, l, hl, hc, by rw [Functor.map_neg, Functor.map_neg, e]⟩

/-- A morphism whose restriction vanishes near `X \ U` is killed by a denominator. -/
theorem killed_of_agreeNear (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T)
    {M B : TestCategory X.top} (w : M ⟶ B)
    (h : AgreeNear T X U b ((coreRestriction T X b).map w) 0) :
    ∃ (C₀ : TestCategory X.top) (s : C₀ ⟶ M), (supportIn T X U).trW s ∧ s ≫ w = 0 := by
  obtain ⟨V, l, hl, hc, e⟩ := h
  have hk : Topology.IsOpenEmbedding ((punctureInclusion X b).comp l) :=
    (punctureInclusion_open X b).comp hl
  have hcover : (Set.range (openTestInclusion X U))ᶜ ⊆
      Set.range ((punctureInclusion X b).comp l) := by
    intro x hx
    apply hc
    intro hxU
    exact hx ⟨⟨x, hxU⟩, rfl⟩
  have hG' := hG X (openTestSpace X U) (openTestInclusion X U)
    (openTestInclusion_isOpenEmbedding X U) V ((punctureInclusion X b).comp l) hk hcover
  obtain ⟨eC⟩ := T.localTheory.restrictionComposition X (puncture X b) V
    (punctureInclusion X b) l (punctureInclusion_open X b) hl hk
  have hadd := (T.localTheory.restrict X V ((punctureInclusion X b).comp l) hk).additive
  have hadd' := (T.localTheory.restrict (puncture X b) V l hl).additive
  have hadd'' := (T.localTheory.restrict X (puncture X b) (punctureInclusion X b)
    (punctureInclusion_open X b)).additive
  have hzero : ((T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X V ((punctureInclusion X b).comp l) hk).functor).map w = 0 := by
    change (T.localTheory.restrict X V ((punctureInclusion X b).comp l) hk).functor.map
      ((T.inclusionDuality X).functor.map w) = 0
    have h2 := map_eq_of_natIso eC.iso (x := (T.inclusionDuality X).functor.map w) (y := 0) (by
      change (T.localTheory.restrict (puncture X b) V l hl).functor.map
          ((T.localTheory.restrict X (puncture X b) (punctureInclusion X b)
            (punctureInclusion_open X b)).functor.map ((T.inclusionDuality X).functor.map w)) =
        (T.localTheory.restrict (puncture X b) V l hl).functor.map
          ((T.localTheory.restrict X (puncture X b) (punctureInclusion X b)
            (punctureInclusion_open X b)).functor.map 0)
      rw [Functor.map_zero]
      exact e)
    rw [h2, Functor.map_zero]
  obtain ⟨C₀, s, hs, hsw⟩ := hG'.2 M B w hzero
  exact ⟨C₀, s, (supportIn_trW_eq T X U).symm ▸ hs, hsw⟩

local instance germSupportTriangulated : (supportIn T X U).IsTriangulated :=
  supportIn_isTriangulated T X U

variable (T X U b) in
/-- `q` is a quotient morphism represented by a roof whose numerator is the restricted
denominator followed by `f`, after shrinking around `X \ U`. -/
def IsGerm {A B : TestCategory X.top}
    (f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B)
    (q : (supportIn T X U).trW.Q.obj A ⟶ (supportIn T X U).trW.Q.obj B) : Prop :=
  ∃ (M : TestCategory X.top) (s : M ⟶ A) (t : M ⟶ B) (hs : (supportIn T X U).trW s),
    q = (Localization.isoOfHom (supportIn T X U).trW.Q (supportIn T X U).trW s hs).inv ≫
      (supportIn T X U).trW.Q.map t ∧
    AgreeNear T X U b ((coreRestriction T X b).map s ≫ f) ((coreRestriction T X b).map t)

/-- Refining the denominator of a roof does not change the quotient morphism. -/
theorem roof_eq_of_precomp {M M' A B : TestCategory X.top} (u : M' ⟶ M) (s : M ⟶ A)
    (t : M ⟶ B) (hs : (supportIn T X U).trW s) (hus : (supportIn T X U).trW (u ≫ s)) :
    (Localization.isoOfHom (supportIn T X U).trW.Q (supportIn T X U).trW s hs).inv ≫
        (supportIn T X U).trW.Q.map t =
      (Localization.isoOfHom (supportIn T X U).trW.Q (supportIn T X U).trW (u ≫ s) hus).inv ≫
        (supportIn T X U).trW.Q.map (u ≫ t) := by
  let Q := (supportIn T X U).trW.Q
  let e := Localization.isoOfHom Q (supportIn T X U).trW s hs
  let e' := Localization.isoOfHom Q (supportIn T X U).trW (u ≫ s) hus
  have key : e'.inv ≫ Q.map u = e.inv := by
    rw [← cancel_mono e.hom, Iso.inv_hom_id, Category.assoc]
    change e'.inv ≫ Q.map u ≫ Q.map s = 𝟙 _
    rw [← Functor.map_comp]
    exact e'.inv_hom_id
  rw [Functor.map_comp, ← Category.assoc, key]

theorem AgreeNear.sub_zero (hb : b ∈ U) {A B : LocalCategory (T.localData (puncture X b))}
    {x y : A ⟶ B} (h : AgreeNear T X U b x y) : AgreeNear T X U b (x - y) 0 := by
  have := h.add (AgreeNear.refl hb (-y))
  rwa [← sub_eq_add_neg, add_neg_cancel] at this

theorem isoOfHom_inv_congr {M A : TestCategory X.top} {g g' : M ⟶ A} (h : g = g')
    (hg : (supportIn T X U).trW g) (hg' : (supportIn T X U).trW g') :
    (Localization.isoOfHom (supportIn T X U).trW.Q (supportIn T X U).trW g hg).inv =
      (Localization.isoOfHom (supportIn T X U).trW.Q (supportIn T X U).trW g' hg').inv := by
  subst h
  rfl

theorem coreRestriction_additive : (coreRestriction T X b).Additive := by
  have := (T.inclusionDuality X).additive
  have := (T.localTheory.restrict X (puncture X b) (punctureInclusion X b)
    (punctureInclusion_open X b)).additive
  change ((T.inclusionDuality X).functor ⋙ _).Additive
  infer_instance

set_option maxHeartbeats 1000000 in
/-- **Uniqueness of germ lifts.** -/
theorem IsGerm.unique (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T)
    (hb : b ∈ U) {A B : TestCategory X.top}
    {f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B}
    {q₁ q₂ : (supportIn T X U).trW.Q.obj A ⟶ (supportIn T X U).trW.Q.obj B}
    (h₁ : IsGerm T X U b f q₁) (h₂ : IsGerm T X U b f q₂) : q₁ = q₂ := by
  have hR := coreRestriction_additive (T := T) (X := X) (b := b)
  let Q := (supportIn T X U).trW.Q
  let R := coreRestriction T X b
  obtain ⟨M₁, s₁, t₁, hs₁, rfl, a₁⟩ := h₁
  obtain ⟨M₂, s₂, t₂, hs₂, rfl, a₂⟩ := h₂
  obtain ⟨ψ, hψ⟩ := MorphismProperty.HasRightCalculusOfFractions.exists_rightFraction
    (W := (supportIn T X U).trW) (MorphismProperty.LeftFraction.mk s₂ s₁ hs₁)
  have hψ' : ψ.s ≫ s₂ = ψ.f ≫ s₁ := hψ
  have hs₃ : (supportIn T X U).trW (ψ.s ≫ s₂) :=
    (supportIn T X U).trW.comp_mem _ _ ψ.hs hs₂
  have hs₃' : (supportIn T X U).trW (ψ.f ≫ s₁) := hψ' ▸ hs₃
  rw [roof_eq_of_precomp ψ.f s₁ t₁ hs₁ hs₃', roof_eq_of_precomp ψ.s s₂ t₂ hs₂ hs₃,
    isoOfHom_inv_congr hψ'.symm hs₃' hs₃]
  congr 1
  have hdiff : AgreeNear T X U b (R.map (ψ.f ≫ t₁ - ψ.s ≫ t₂)) 0 := by
    rw [R.map_sub]
    apply AgreeNear.sub_zero hb
    have e₁ : AgreeNear T X U b (R.map (ψ.f ≫ s₁) ≫ f) (R.map (ψ.f ≫ t₁)) := by
      rw [R.map_comp, R.map_comp, Category.assoc]
      exact a₁.comp_left _
    have e₂ : AgreeNear T X U b (R.map (ψ.s ≫ s₂) ≫ f) (R.map (ψ.s ≫ t₂)) := by
      rw [R.map_comp, R.map_comp, Category.assoc]
      exact a₂.comp_left _
    rw [hψ'] at e₂
    exact e₁.symm.trans e₂
  obtain ⟨C₀, s₄, hs₄, hk⟩ := killed_of_agreeNear hG _ hdiff
  have := Localization.inverts Q (supportIn T X U).trW s₄ hs₄
  rw [← sub_eq_zero, ← Q.map_sub, ← cancel_epi (Q.map s₄), ← Q.map_comp, hk, Q.map_zero,
    comp_zero]

theorem cover_of_mem (hb : b ∈ U) :
    (Set.range (openTestInclusion X U))ᶜ ⊆ Set.range (punctureInclusion X b) := by
  intro x hx
  have hxU : x ∉ U := fun h => hx ⟨⟨x, h⟩, rfl⟩
  have hxb : x ≠ b := fun h => hxU (h ▸ hb)
  exact ⟨⟨x, hxb⟩, rfl⟩

/-- **Existence of germ lifts**, from the shared germ localization statement. -/
theorem IsGerm.exists (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T)
    (hb : b ∈ U) {A B : TestCategory X.top}
    (f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B) :
    ∃ q, IsGerm T X U b f q := by
  have hG' := hG X (openTestSpace X U) (openTestInclusion X U)
    (openTestInclusion_isOpenEmbedding X U) (puncture X b) (punctureInclusion X b)
    (punctureInclusion_open X b) (cover_of_mem hb)
  obtain ⟨V, l, hl, hc, C₀, s, t, hs, -, heq⟩ := hG'.1 A B f
  have hs' : (supportIn T X U).trW s := (supportIn_trW_eq T X U).symm ▸ hs
  refine ⟨_, C₀, s, t, hs', rfl, V, l, hl, ?_, ?_⟩
  · intro x hx
    apply hc
    rintro ⟨y, rfl⟩
    exact hx y.property
  · rw [Functor.map_comp]
    exact heq.symm

theorem IsGerm.map (hb : b ∈ U) {A B : TestCategory X.top} (f : A ⟶ B) :
    IsGerm T X U b ((coreRestriction T X b).map f) ((supportIn T X U).trW.Q.map f) := by
  refine ⟨A, 𝟙 A, f, (supportIn T X U).trW.id_mem A, ?_, ?_⟩
  · rw [Localization.isoOfHom_id_inv, Category.id_comp]
  · rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact AgreeNear.refl hb _

set_option maxHeartbeats 1000000 in
theorem IsGerm.comp (hb : b ∈ U) {A B C : TestCategory X.top}
    {f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B}
    {g : (coreRestriction T X b).obj B ⟶ (coreRestriction T X b).obj C}
    {q : (supportIn T X U).trW.Q.obj A ⟶ (supportIn T X U).trW.Q.obj B}
    {q' : (supportIn T X U).trW.Q.obj B ⟶ (supportIn T X U).trW.Q.obj C}
    (h : IsGerm T X U b f q) (h' : IsGerm T X U b g q') : IsGerm T X U b (f ≫ g) (q ≫ q') := by
  let Q := (supportIn T X U).trW.Q
  let R := coreRestriction T X b
  obtain ⟨M₁, s₁, t₁, hs₁, rfl, a₁⟩ := h
  obtain ⟨M₂, s₂, t₂, hs₂, rfl, a₂⟩ := h'
  obtain ⟨ψ, hψ⟩ := MorphismProperty.HasRightCalculusOfFractions.exists_rightFraction
    (W := (supportIn T X U).trW) (MorphismProperty.LeftFraction.mk t₁ s₂ hs₂)
  have hψ' : ψ.s ≫ t₁ = ψ.f ≫ s₂ := hψ
  have hs₃ : (supportIn T X U).trW (ψ.s ≫ s₁) :=
    (supportIn T X U).trW.comp_mem _ _ ψ.hs hs₁
  refine ⟨ψ.X', ψ.s ≫ s₁, ψ.f ≫ t₂, hs₃, ?_, ?_⟩
  · let e₁ := Localization.isoOfHom Q (supportIn T X U).trW s₁ hs₁
    let e₂ := Localization.isoOfHom Q (supportIn T X U).trW s₂ hs₂
    let eψ := Localization.isoOfHom Q (supportIn T X U).trW ψ.s ψ.hs
    let e₃ := Localization.isoOfHom Q (supportIn T X U).trW (ψ.s ≫ s₁) hs₃
    have h₃ : e₃ = eψ ≪≫ e₁ := by
      ext
      change Q.map (ψ.s ≫ s₁) = Q.map ψ.s ≫ Q.map s₁
      rw [Q.map_comp]
    have hmid : Q.map t₁ ≫ e₂.inv = eψ.inv ≫ Q.map ψ.f := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      change Q.map ψ.s ≫ Q.map t₁ = Q.map ψ.f ≫ Q.map s₂
      rw [← Q.map_comp, ← Q.map_comp, hψ']
    change (e₁.inv ≫ Q.map t₁) ≫ e₂.inv ≫ Q.map t₂ = e₃.inv ≫ Q.map (ψ.f ≫ t₂)
    rw [h₃, Iso.trans_inv, Q.map_comp, Category.assoc, ← Category.assoc (Q.map t₁), hmid]
    simp only [Category.assoc]
  · have e₁ : AgreeNear T X U b (R.map (ψ.s ≫ s₁) ≫ f ≫ g) (R.map (ψ.s ≫ t₁) ≫ g) := by
      have := (a₁.comp_right g).comp_left (R.map ψ.s)
      simpa only [R.map_comp, Category.assoc] using this
    have e₂ : AgreeNear T X U b (R.map (ψ.f ≫ s₂) ≫ g) (R.map (ψ.f ≫ t₂)) := by
      have := a₂.comp_left (R.map ψ.f)
      simpa only [R.map_comp, Category.assoc] using this
    rw [hψ'] at e₁
    exact e₁.trans e₂

set_option maxHeartbeats 1000000 in
theorem IsGerm.add (hb : b ∈ U) {A B : TestCategory X.top}
    {f g : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B}
    {q q' : (supportIn T X U).trW.Q.obj A ⟶ (supportIn T X U).trW.Q.obj B}
    (h : IsGerm T X U b f q) (h' : IsGerm T X U b g q') : IsGerm T X U b (f + g) (q + q') := by
  have hR := coreRestriction_additive (T := T) (X := X) (b := b)
  let Q := (supportIn T X U).trW.Q
  let R := coreRestriction T X b
  obtain ⟨M₁, s₁, t₁, hs₁, rfl, a₁⟩ := h
  obtain ⟨M₂, s₂, t₂, hs₂, rfl, a₂⟩ := h'
  obtain ⟨ψ, hψ⟩ := MorphismProperty.HasRightCalculusOfFractions.exists_rightFraction
    (W := (supportIn T X U).trW) (MorphismProperty.LeftFraction.mk s₂ s₁ hs₁)
  have hψ' : ψ.s ≫ s₂ = ψ.f ≫ s₁ := hψ
  have hs₃ : (supportIn T X U).trW (ψ.s ≫ s₂) :=
    (supportIn T X U).trW.comp_mem _ _ ψ.hs hs₂
  have hs₃' : (supportIn T X U).trW (ψ.f ≫ s₁) := hψ' ▸ hs₃
  rw [roof_eq_of_precomp ψ.f s₁ t₁ hs₁ hs₃', roof_eq_of_precomp ψ.s s₂ t₂ hs₂ hs₃,
    isoOfHom_inv_congr hψ'.symm hs₃' hs₃, ← Preadditive.comp_add, ← Q.map_add]
  refine ⟨ψ.X', ψ.s ≫ s₂, ψ.f ≫ t₁ + ψ.s ≫ t₂, hs₃, rfl, ?_⟩
  rw [Preadditive.comp_add, R.map_add]
  apply AgreeNear.add
  · rw [hψ', R.map_comp, R.map_comp, Category.assoc]
    exact a₁.comp_left _
  · rw [R.map_comp, R.map_comp, Category.assoc]
    exact a₂.comp_left _

theorem IsGerm.zero (hb : b ∈ U) {A B : TestCategory X.top} :
    IsGerm T X U b (0 : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B) 0 := by
  have hR := coreRestriction_additive (T := T) (X := X) (b := b)
  have h := IsGerm.map (T := T) (U := U) hb (0 : A ⟶ B)
  rwa [Functor.map_zero, Functor.map_zero] at h

variable (T U) in
/-- The canonical lift of punctured morphisms to the quotient. -/
def germHom (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T) (hb : b ∈ U)
    (A B : TestCategory X.top) :
    ((coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B) →+
      ((supportIn T X U).trW.Q.obj A ⟶ (supportIn T X U).trW.Q.obj B) where
  toFun f := Classical.choose (IsGerm.exists hG hb f)
  map_zero' := (IsGerm.unique hG hb (Classical.choose_spec (IsGerm.exists hG hb _))
    (IsGerm.zero hb))
  map_add' f g := IsGerm.unique hG hb (Classical.choose_spec (IsGerm.exists hG hb _))
    ((Classical.choose_spec (IsGerm.exists hG hb f)).add hb
      (Classical.choose_spec (IsGerm.exists hG hb g)))

variable (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T) (hb : b ∈ U)

theorem germHom_isGerm {A B : TestCategory X.top}
    (f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B) :
    IsGerm T X U b f (germHom T U hG hb A B f) :=
  Classical.choose_spec (IsGerm.exists hG hb f)

theorem germHom_unique {A B : TestCategory X.top}
    {f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B}
    {q : (supportIn T X U).trW.Q.obj A ⟶ (supportIn T X U).trW.Q.obj B}
    (h : IsGerm T X U b f q) : q = germHom T U hG hb A B f :=
  IsGerm.unique hG hb h (germHom_isGerm hG hb f)

theorem germHom_map {A B : TestCategory X.top} (f : A ⟶ B) :
    germHom T U hG hb A B ((coreRestriction T X b).map f) = (supportIn T X U).trW.Q.map f :=
  (germHom_unique hG hb (IsGerm.map hb f)).symm

theorem germHom_id (A : TestCategory X.top) :
    germHom T U hG hb A A (𝟙 _) = 𝟙 _ := by
  have h := germHom_map hG hb (𝟙 A)
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h

theorem germHom_comp {A B C : TestCategory X.top}
    (f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B)
    (g : (coreRestriction T X b).obj B ⟶ (coreRestriction T X b).obj C) :
    germHom T U hG hb A C (f ≫ g) = germHom T U hG hb A B f ≫ germHom T U hG hb B C g :=
  (germHom_unique hG hb ((germHom_isGerm hG hb f).comp hb (germHom_isGerm hG hb g))).symm

/-- The geometric inclusion into the local category is a triangulated functor. -/
theorem inclusion_isTriangulated (Y : TestSpace) :
    letI := (T.inclusionDuality Y).commShift
    (T.inclusionDuality Y).functor.IsTriangulated := by
  letI := (T.inclusionDuality Y).commShift
  exact ⟨fun Tr hTr => (T.inclusionDuality Y).distinguished Tr hTr⟩

theorem restrict_isTriangulated (Y Z : TestSpace) (i : C(Z.top, Y.top))
    (hi : Topology.IsOpenEmbedding i) :
    letI := (T.localTheory.restrict Y Z i hi).commShift
    (T.localTheory.restrict Y Z i hi).functor.IsTriangulated := by
  letI := (T.localTheory.restrict Y Z i hi).commShift
  exact ⟨fun Tr hTr => (T.localTheory.restrict Y Z i hi).distinguished Tr hTr⟩

include hb in
/-- A denominator becomes invertible after restriction near `X \ U`. -/
theorem trW_shrink_isIso {M A : TestCategory X.top} (s : M ⟶ A)
    (hs : (supportIn T X U).trW s) :
    ∃ (V : TestSpace) (l : C(V.top, (puncture X b).top)) (hl : Topology.IsOpenEmbedding l),
      (U : Set X.top)ᶜ ⊆ Set.range ((punctureInclusion X b).comp l) ∧
      IsIso ((T.localTheory.restrict (puncture X b) V l hl).functor.map
        ((coreRestriction T X b).map s)) := by
  have := testSpace_t2 X
  obtain ⟨Z, g, h, hTr, hZ⟩ := hs
  obtain ⟨K, hK, hKU, hKz⟩ := hZ
  let W : Opens (puncture X b).top :=
    ⟨{p | p.val ∉ K}, (hK.isClosed.preimage continuous_subtype_val).isOpen_compl⟩
  let V := openTestSpace (puncture X b) W
  let l := openTestInclusion (puncture X b) W
  have hl := openTestInclusion_isOpenEmbedding (puncture X b) W
  refine ⟨V, l, hl, ?_, ?_⟩
  · intro x hx
    have hxb : x ≠ b := fun h => hx (h ▸ hb)
    exact ⟨⟨⟨x, hxb⟩, fun hxK => hx (hKU hxK)⟩, rfl⟩
  · letI := (T.inclusionDuality X).commShift
    letI := (T.localTheory.restrict X (puncture X b) (punctureInclusion X b)
      (punctureInclusion_open X b)).commShift
    letI := (T.localTheory.restrict (puncture X b) V l hl).commShift
    have := inclusion_isTriangulated (T := T) X
    have := restrict_isTriangulated (T := T) X (puncture X b) (punctureInclusion X b)
      (punctureInclusion_open X b)
    have := restrict_isTriangulated (T := T) (puncture X b) V l hl
    let F := (T.inclusionDuality X).functor ⋙ (T.localTheory.restrict X (puncture X b)
      (punctureInclusion X b) (punctureInclusion_open X b)).functor ⋙
        (T.localTheory.restrict (puncture X b) V l hl).functor
    have hF : F.mapTriangle.obj (Triangle.mk s g h) ∈ distTriang _ := F.map_distinguished _ hTr
    have hzero : IsZero (F.obj Z) := by
      refine IsZero.of_full_of_faithful_of_isZero (localInclusion (T.localData V)) _ ?_
      let e : (localInclusion (T.localData V)).obj (F.obj Z) ≅
          (T.localTheory.ambientRestriction (puncture X b) V l hl).functor.obj
            ((T.localTheory.ambientRestriction X (puncture X b) (punctureInclusion X b)
              (punctureInclusion_open X b)).functor.obj Z.obj) :=
        (T.localTheory.restrictionUnderlying (puncture X b) V l hl).app _ ≪≫
          (T.localTheory.ambientRestriction (puncture X b) V l hl).functor.mapIso
            ((T.localTheory.restrictionUnderlying X (puncture X b) (punctureInclusion X b)
              (punctureInclusion_open X b)).app _ ≪≫
              (T.localTheory.ambientRestriction X (puncture X b) (punctureInclusion X b)
                (punctureInclusion_open X b)).functor.mapIso
                ((localInclusion (T.localData X)).mapIso ((T.inclusionUnderlying X).app Z)))
      refine IsZero.of_iso ?_ e
      refine isZero_of_forall_stalkZero _ fun r v => ?_
      rw [stalkZero_restriction_iff, stalkZero_restriction_iff]
      exact (hKz _ v.property r).1
    exact (Triangle.isZero₃_iff_isIso₁ _ hF).1 hzero

theorem restrict_isIso_of_factor {V₁ V : TestSpace}
    (l₁ : C(V₁.top, (puncture X b).top)) (hl₁ : Topology.IsOpenEmbedding l₁)
    (m : C(V.top, V₁.top)) (hm : Topology.IsOpenEmbedding m)
    (l : C(V.top, (puncture X b).top)) (hl : Topology.IsOpenEmbedding l)
    (hfac : l₁.comp m = l) {A B : LocalCategory (T.localData (puncture X b))} {z : A ⟶ B}
    (h : IsIso ((T.localTheory.restrict (puncture X b) V₁ l₁ hl₁).functor.map z)) :
    IsIso ((T.localTheory.restrict (puncture X b) V l hl).functor.map z) := by
  obtain ⟨e⟩ := T.localTheory.restrictionComposition (puncture X b) V₁ V l₁ m hl₁ hm
    (hfac ▸ hl)
  rw [← restrict_congr T hfac (hfac ▸ hl) hl, ← NatIso.naturality_1 e.iso z]
  exact ((e.iso.app A).symm ≪≫ (T.localTheory.restrict V₁ V m hm).functor.mapIso
    (asIso ((T.localTheory.restrict (puncture X b) V₁ l₁ hl₁).functor.map z)) ≪≫
      e.iso.app B).isIso_hom

variable (T X U b) in
/-- `z` becomes invertible after shrinking around `X \ U`. -/
def IsoNear {A B : LocalCategory (T.localData (puncture X b))} (z : A ⟶ B) : Prop :=
  ∃ (V : TestSpace) (l : C(V.top, (puncture X b).top)) (hl : Topology.IsOpenEmbedding l),
    (U : Set X.top)ᶜ ⊆ Set.range ((punctureInclusion X b).comp l) ∧
    IsIso ((T.localTheory.restrict (puncture X b) V l hl).functor.map z)

theorem AgreeNear.cancel_right {A B C : LocalCategory (T.localData (puncture X b))}
    {x y : A ⟶ B} {z : B ⟶ C} (h : AgreeNear T X U b (x ≫ z) (y ≫ z))
    (hz : IsoNear T X U b z) : AgreeNear T X U b x y := by
  obtain ⟨V₁, l₁, hl₁, hc₁, he₁⟩ := h
  obtain ⟨V₂, l₂, hl₂, hc₂, hi₂⟩ := hz
  obtain ⟨V, l, hl, m₁, hm₁, m₂, hm₂, hc, h₁, h₂⟩ :=
    exists_common_shrinking l₁ hl₁ l₂ hl₂ hc₁ hc₂
  have he := restrict_map_eq_of_factor l₁ hl₁ m₁ hm₁ l hl h₁ he₁
  have hi := restrict_isIso_of_factor l₂ hl₂ m₂ hm₂ l hl h₂ hi₂
  refine ⟨V, l, hl, hc, ?_⟩
  rw [Functor.map_comp, Functor.map_comp] at he
  exact (cancel_mono _).1 he

theorem IsoNear.comp_iso {A B C : LocalCategory (T.localData (puncture X b))}
    {z : A ⟶ B} (hz : IsoNear T X U b z) (w : B ≅ C) :
    IsoNear T X U b (z ≫ w.hom) := by
  obtain ⟨V, l, hl, hc, hi⟩ := hz
  refine ⟨V, l, hl, hc, ?_⟩
  rw [Functor.map_comp]
  infer_instance

/-- Agreement near `X \ U` is preserved by the local duality of the puncture. -/
theorem AgreeNear.dual {A B : LocalCategory (T.localData (puncture X b))} {x y : A ⟶ B}
    (h : AgreeNear T X U b x y) :
    AgreeNear T X U b ((T.localTheory.duality (puncture X b)).map x)
      ((T.localTheory.duality (puncture X b)).map y) := by
  obtain ⟨V, l, hl, hc, e⟩ := h
  refine ⟨V, l, hl, hc, ?_⟩
  let F := (T.localTheory.restrict (puncture X b) V l hl).toDualityFunctor
  have nx := F.naturality x
  have ny := F.naturality y
  rw [← cancel_mono (F.compare A).hom]
  change F.functor.map _ ≫ _ = F.functor.map _ ≫ _
  rw [nx, ny]
  rw [e]

variable (T X b) in
/-- The restriction to the puncture as a duality-preserving functor. -/
abbrev punctureFunctor : DualityFunctor (T.duality X) (T.localTheory.duality (puncture X b)) where
  functor := coreRestriction T X b
  comparison := ((T.inclusionDuality X).toDualityFunctor.comp
    (T.localTheory.restrict X (puncture X b) (punctureInclusion X b)
      (punctureInclusion_open X b)).toDualityFunctor).comparison
  coherent := ((T.inclusionDuality X).toDualityFunctor.comp
    (T.localTheory.restrict X (puncture X b) (punctureInclusion X b)
      (punctureInclusion_open X b)).toDualityFunctor).coherent

/-- The duality preserves the denominators. -/
theorem trW_dualMap {M A : TestCategory X.top} {s : M ⟶ A} (hs : (supportIn T X U).trW s) :
    (supportIn T X U).trW ((T.duality X).map s) := by
  obtain ⟨Z, g, h, hTr, hZ⟩ := hs
  letI := (T.duality X).commShift
  exact ObjectProperty.trW.mk' (supportIn T X U) ((T.exact X).1 _ hTr)
    (supportIn_dual T X U hZ)

/-- Dualizing a roof through a duality-preserving functor. -/
theorem DualityFunctor.dual_roof {C E : Type*} [Category* C] [Category* E] [Preadditive C]
    [HasShift C ℤ] [Preadditive E] [HasShift E ℤ]
    {D : Submission.Lib.HS304SheafWitt.Duality C} {Db : Submission.Lib.HS304SheafWitt.Duality E}
    (F : Submission.Lib.HS304SheafWitt.DualityFunctor D Db)
    {M A B N : C} (s : M ⟶ A) (t : M ⟶ B) (u : N ⟶ D.obj B) (v : N ⟶ D.obj A)
    (es : F.functor.obj M ≅ F.functor.obj A) (hes : es.hom = F.functor.map s)
    (eu : F.functor.obj N ≅ F.functor.obj (D.obj B)) (heu : eu.hom = F.functor.map u)
    (huv : u ≫ D.map t = v ≫ D.map s) :
    (F.compare B).hom ≫ Db.map (es.inv ≫ F.functor.map t) ≫ (F.compare A).inv =
      eu.inv ≫ F.functor.map v := by
  rw [← cancel_epi eu.hom, Iso.hom_inv_id_assoc, heu, Duality.map_comp]
  have nt := F.naturality t
  have ns := F.naturality s
  calc F.functor.map u ≫ (F.compare B).hom ≫
        (Db.map (F.functor.map t) ≫ Db.map es.inv) ≫ (F.compare A).inv
      = F.functor.map (u ≫ D.map t) ≫ (F.compare M).hom ≫ Db.map es.inv ≫
          (F.compare A).inv := by
        rw [F.functor.map_comp, Category.assoc, ← reassoc_of% nt]
        simp only [Category.assoc]
    _ = F.functor.map v ≫ (F.functor.map (D.map s) ≫ (F.compare M).hom) ≫ Db.map es.inv ≫
          (F.compare A).inv := by
        rw [huv, F.functor.map_comp]; simp only [Category.assoc]
    _ = F.functor.map v ≫ (F.compare A).hom ≫ Db.map (es.inv ≫ es.hom) ≫
          (F.compare A).inv := by
        rw [ns, Duality.map_comp, hes]; simp only [Category.assoc]
    _ = F.functor.map v := by
        rw [Iso.inv_hom_id, Duality.map_id, Category.id_comp, Iso.hom_inv_id,
          Category.comp_id]

include hb in
set_option maxHeartbeats 1000000 in
/-- **Germs commute with the dualities.** -/
theorem IsGerm.dual {A B : TestCategory X.top}
    {f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B}
    {q : (supportIn T X U).trW.Q.obj A ⟶ (supportIn T X U).trW.Q.obj B}
    (h : IsGerm T X U b f q) :
    IsGerm T X U b
      (((punctureFunctor T X b).compare B).hom ≫
        (T.localTheory.duality (puncture X b)).map f ≫ ((punctureFunctor T X b).compare A).inv)
      (((nativeProjection T X U).compare B).hom ≫ (nativeDuality T X U).map q ≫
        ((nativeProjection T X U).compare A).inv) := by
  obtain ⟨M, s, t, hs, rfl, a⟩ := h
  have hDs := trW_dualMap hs
  obtain ⟨ψ, hψ⟩ := MorphismProperty.HasRightCalculusOfFractions.exists_rightFraction
    (W := (supportIn T X U).trW)
    (MorphismProperty.LeftFraction.mk ((T.duality X).map t) ((T.duality X).map s) hDs)
  have hψ' : ψ.s ≫ (T.duality X).map t = ψ.f ≫ (T.duality X).map s := hψ
  refine ⟨ψ.X', ψ.s, ψ.f, ψ.hs, ?_, ?_⟩
  · exact DualityFunctor.dual_roof (nativeProjection T X U).toDualityFunctor s t ψ.s ψ.f
      _ rfl _ rfl hψ'
  · have hz : IsoNear T X U b ((coreRestriction T X b).map ((T.duality X).map s) ≫
        ((punctureFunctor T X b).compare M).hom) := by
      obtain ⟨V, l, hl, hc, hi⟩ := trW_shrink_isIso hb ((T.duality X).map s) hDs
      exact IsoNear.comp_iso ⟨V, l, hl, hc, hi⟩ _
    refine AgreeNear.cancel_right ?_ hz
    have nt := (punctureFunctor T X b).naturality t
    have ns := (punctureFunctor T X b).naturality s
    have e₁ : ((coreRestriction T X b).map ψ.s ≫ ((punctureFunctor T X b).compare B).hom ≫
        (T.localTheory.duality (puncture X b)).map f ≫
          ((punctureFunctor T X b).compare A).inv) ≫
        (coreRestriction T X b).map ((T.duality X).map s) ≫
          ((punctureFunctor T X b).compare M).hom =
        (coreRestriction T X b).map ψ.s ≫ ((punctureFunctor T X b).compare B).hom ≫
          ((T.localTheory.duality (puncture X b)).map f ≫
            (T.localTheory.duality (puncture X b)).map ((coreRestriction T X b).map s)) := by
      have ns' : (coreRestriction T X b).map ((T.duality X).map s) ≫
          ((punctureFunctor T X b).compare M).hom =
          ((punctureFunctor T X b).compare A).hom ≫
            (T.localTheory.duality (puncture X b)).map ((coreRestriction T X b).map s) := ns
      simp only [Category.assoc]
      rw [ns', Iso.inv_hom_id_assoc]
    have e₂ : (coreRestriction T X b).map ψ.f ≫
        (coreRestriction T X b).map ((T.duality X).map s) ≫
          ((punctureFunctor T X b).compare M).hom =
        (coreRestriction T X b).map ψ.s ≫ ((punctureFunctor T X b).compare B).hom ≫
          (T.localTheory.duality (puncture X b)).map ((coreRestriction T X b).map t) := by
      have nt' : (coreRestriction T X b).map ((T.duality X).map t) ≫
          ((punctureFunctor T X b).compare M).hom =
          ((punctureFunctor T X b).compare B).hom ≫
            (T.localTheory.duality (puncture X b)).map ((coreRestriction T X b).map t) := nt
      rw [← nt', ← Category.assoc, ← Functor.map_comp, ← hψ', Functor.map_comp, Category.assoc]
    rw [e₁, e₂, ← Duality.map_comp]
    exact ((a.dual).comp_left _).comp_left _

end

end Submission.Obl.hs304_concrete_character_measures
