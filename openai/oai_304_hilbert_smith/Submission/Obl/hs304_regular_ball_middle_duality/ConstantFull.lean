import Submission.Lib.HS304MiddleDuality
import Mathlib.Topology.Sheaves.Abelian

set_option autoImplicit false

namespace Submission.Obl.hs304_regular_ball_middle_duality

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

variable {Y : TopCat.{0}}

/-- The constant presheaf with real vector space coefficients. -/
abbrev constPre (Y : TopCat.{0}) (W : ModuleCat.{0} ℝ) : TopCat.Presheaf (ModuleCat.{0} ℝ) Y :=
  (Functor.const (Opens Y)ᵒᵖ).obj W

/-- Its sheafification. -/
abbrev constSheafify (Y : TopCat.{0}) (W : ModuleCat.{0} ℝ) : TopCat.Presheaf (ModuleCat.{0} ℝ) Y :=
  sheafify (Opens.grothendieckTopology Y) (constPre Y W)

/-- The sheafification unit of the constant presheaf. -/
abbrev constUnit (Y : TopCat.{0}) (W : ModuleCat.{0} ℝ) : constPre Y W ⟶ constSheafify Y W :=
  toSheafify (Opens.grothendieckTopology Y) (constPre Y W)

theorem constUnit_res (W : ModuleCat.{0} ℝ) {O O' : Opens Y} (i : O' ⟶ O) (w : W) :
    (constSheafify Y W).map i.op ((constUnit Y W).app (op O) w) = (constUnit Y W).app (op O') w := by
  have h := (constUnit Y W).naturality i.op
  have h2 := congrArg (fun g => g w) h
  simp only [ModuleCat.comp_apply] at h2
  exact h2.symm

/-- Every section of the sheafified constant presheaf is locally a constant. -/
theorem constSheafify_locally (W : ModuleCat.{0} ℝ) {O : Opens Y}
    (t : (constSheafify Y W).obj (op O)) (y : Y) (hy : y ∈ O) :
    ∃ (O' : Opens Y) (_ : y ∈ O') (i : O' ⟶ O) (w : W),
      (constSheafify Y W).map i.op t = (constUnit Y W).app (op O') w := by
  have hiso := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{0} ℝ)
    (constPre Y W)
  have hsurj : Function.Surjective ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) y).map
      (constUnit Y W)) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp hiso).2
  obtain ⟨g, hg⟩ := hsurj ((constSheafify Y W).germ O y hy t)
  obtain ⟨N, hyN, w, rfl⟩ := (constPre Y W).exists_germ_eq g
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hg
  obtain ⟨O', hyO', iN, iO, heq⟩ := (constSheafify Y W).germ_eq y hyN hy _ _ hg
  refine ⟨O', hyO', iO, w, ?_⟩
  rw [← heq, constUnit_res]

/-- A constant whose germ vanishes somewhere is zero. -/
theorem constUnit_germ_eq_zero (W : ModuleCat.{0} ℝ) {O : Opens Y} (y : Y) (hy : y ∈ O) (w : W)
    (h : (constSheafify Y W).germ O y hy ((constUnit Y W).app (op O) w) = 0) : w = 0 := by
  have hiso := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{0} ℝ)
    (constPre Y W)
  have hinj : Function.Injective ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) y).map
      (constUnit Y W)) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp hiso).1
  have h1 : (constPre Y W).germ O y hy w = (constPre Y W).germ O y hy 0 := by
    apply hinj
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply,
      h, map_zero, map_zero]
  obtain ⟨O', hyO', i1, i2, heq⟩ := (constPre Y W).germ_eq y hy hy w 0 h1
  exact heq

/-- On a preconnected space a global section of a constant sheaf with one
vanishing germ vanishes. -/
theorem constSheafify_eq_zero_of_germ [PreconnectedSpace Y] (W : ModuleCat.{0} ℝ)
    (t : (constSheafify Y W).obj (op ⊤)) (y₀ : Y)
    (h : (constSheafify Y W).germ ⊤ y₀ trivial t = 0) : t = 0 := by
  let S : Set Y := {y | (constSheafify Y W).germ ⊤ y trivial t = 0}
  have hopen : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨O, hyO, i1, i2, heq⟩ := (constSheafify Y W).germ_eq (U := ⊤) (V := ⊤) y trivial trivial t 0
      (by rw [map_zero]; exact hy)
    refine ⟨O, fun y' hy' => ?_, O.isOpen, hyO⟩
    show (constSheafify Y W).germ ⊤ y' trivial t = 0
    rw [← TopCat.Presheaf.germ_res_apply (constSheafify Y W) i1 y' hy', heq, map_zero, map_zero]
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨O, hyO, i, w, hw⟩ := constSheafify_locally W t y trivial
    refine ⟨O, fun y' hy' hS => hy ?_, O.isOpen, hyO⟩
    have h1 : (constSheafify Y W).germ O y' hy' ((constUnit Y W).app (op O) w) = 0 := by
      rw [← hw, TopCat.Presheaf.germ_res_apply]
      exact hS
    have hw0 := constUnit_germ_eq_zero W y' hy' w h1
    show (constSheafify Y W).germ ⊤ y trivial t = 0
    rw [← TopCat.Presheaf.germ_res_apply (constSheafify Y W) i y hyO, hw, hw0, map_zero, map_zero]
  have hS : S = Set.univ := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨y₀, h⟩)
  refine TopCat.Presheaf.section_ext
    ((presheafToSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)).obj (constPre Y W))
    ⊤ t 0 (fun y hy => ?_)
  have hy' : y ∈ S := hS ▸ Set.mem_univ y
  rw [map_zero]
  exact hy'

/-- On a nonempty preconnected space the constants are all global sections. -/
theorem constUnit_top_bijective [PreconnectedSpace Y] (y₀ : Y) (W : ModuleCat.{0} ℝ) :
    Function.Bijective ((constUnit Y W).app (op ⊤)) := by
  constructor
  · intro a b hab
    have h1 : (constUnit Y W).app (op ⊤) (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have h0 : (constSheafify Y W).germ ⊤ y₀ trivial ((constUnit Y W).app (op ⊤) (a - b)) = 0 := by
      rw [h1, map_zero]
    exact sub_eq_zero.mp (constUnit_germ_eq_zero W (O := ⊤) y₀ trivial (a - b) h0)
  · intro t
    obtain ⟨O, hyO, i, w, hw⟩ := constSheafify_locally W t y₀ trivial
    refine ⟨w, ?_⟩
    have h0 := constSheafify_eq_zero_of_germ W (t - (constUnit Y W).app (op ⊤) w) y₀ (by
      rw [map_sub, ← TopCat.Presheaf.germ_res_apply _ i y₀ hyO t, hw,
        ← TopCat.Presheaf.germ_res_apply _ i y₀ hyO ((constUnit Y W).app (op ⊤) w),
        constUnit_res, sub_self])
    exact (sub_eq_zero.mp h0).symm

/-- On a nonempty preconnected space every map of constant sheaves is constant. -/
theorem constantSheaf_map_surjective [PreconnectedSpace Y] (y₀ : Y) {V W : ModuleCat.{0} ℝ}
    (s : (constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)).obj V ⟶
      (constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)).obj W) :
    ∃ f : V ⟶ W, (constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)).map f = s := by
  let e := LinearEquiv.ofBijective ((constUnit Y W).app (op ⊤)).hom (constUnit_top_bijective y₀ W)
  let s₀ : V →ₗ[ℝ] (constSheafify Y W).obj (op ⊤) :=
    ((constUnit Y V).app (op ⊤) ≫ s.hom.app (op ⊤)).hom
  let f : V ⟶ W := ModuleCat.ofHom (e.symm.toLinearMap ∘ₗ s₀)
  have hf : ∀ v : V, (constUnit Y W).app (op ⊤) (f v) =
      s.hom.app (op ⊤) ((constUnit Y V).app (op ⊤) v) := by
    intro v
    exact e.apply_symm_apply (s₀ v)
  refine ⟨f, ?_⟩
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _
    ((constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)).obj W).property
  change toSheafify _ (constPre Y V) ≫ sheafifyMap _ ((Functor.const _).map f) =
    toSheafify _ (constPre Y V) ≫ s.hom
  rw [← toSheafify_naturality]
  ext O v
  obtain ⟨O⟩ := O
  let i : O ⟶ ⊤ := homOfLE le_top
  change (constUnit Y W).app (op O) (f v) = s.hom.app (op O) ((constUnit Y V).app (op O) v)
  rw [← constUnit_res W i, hf, ← constUnit_res V i]
  have hn := congrArg (fun g => g ((constUnit Y V).app (op ⊤) v)) (s.hom.naturality i.op)
  simp only at hn
  exact hn.symm

/-- The degree-zero single functor into the bounded-below derived category is full. -/
theorem plusSingle_map_surjective {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {A B : C} (g : (DerivedCategory.Plus.singleFunctor C 0).obj A ⟶
      (DerivedCategory.Plus.singleFunctor C 0).obj B) :
    ∃ s : A ⟶ B, (DerivedCategory.Plus.singleFunctor C 0).map s = g := by
  obtain ⟨s, hs⟩ := (DerivedCategory.singleFunctor C 0).map_surjective
    (DerivedCategory.Plus.ι.map g)
  exact ⟨s, DerivedCategory.Plus.ι.map_injective hs⟩

open Submission.Lib.HS304SheafWitt

local instance fullDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

/-- On a nonempty preconnected Euclidean open set, the specified finite
constants are full: every local morphism between them is a linear map. -/
theorem finiteConstants_map_surjective {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    [PreconnectedSpace U] (x₀ : U) {V W : FGModuleCat.{0} ℝ}
    (g : (M.finiteConstants U).obj V ⟶ (M.finiteConstants U).obj W) :
    ∃ f : V ⟶ W, (M.finiteConstants U).map f = g := by
  let Y := (TestSpace.euclideanOpen (2 * j + 3) U).top
  let β := M.finiteConstantsUnderlying U
  let ι := localInclusion (L (TestSpace.euclideanOpen (2 * j + 3) U))
  let g' := β.inv.app V ≫ ι.map g ≫ β.hom.app W
  obtain ⟨s, hs⟩ := plusSingle_map_surjective (C := RealSheaf Y) g'
  have : PreconnectedSpace Y := ‹PreconnectedSpace U›
  obtain ⟨f', hf'⟩ := constantSheaf_map_surjective (Y := Y) x₀ s
  obtain ⟨f, hf⟩ := (forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).map_surjective f'
  refine ⟨f, ι.map_injective ?_⟩
  have hn := β.hom.naturality f
  have hmap : (forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ) ⋙ constantComplexFunctor Y).map f =
      g' := by
    change (DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).map
      ((constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)).map
        ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).map f)) = g'
    rw [hf, hf', hs]
  rw [hmap] at hn
  change ι.map ((M.finiteConstants U).map f) = ι.map g
  have h2 : ι.map ((M.finiteConstants U).map f) = β.hom.app V ≫ g' ≫ β.inv.app W := by
    rw [← Category.assoc, ← hn]
    simp only [Functor.comp_map, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    rfl
  rw [h2]
  simp only [g', Category.assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc]
  exact Category.comp_id _

end

end Submission.Obl.hs304_regular_ball_middle_duality
