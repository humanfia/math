import Submission.Obl.hs304_semialgebraic_regular_thick_closure.ConstantFrames

-- The sheafification-lift and stalk-bijectivity pattern for constant sheaves follows
-- Submission.Lib.HS304SheafCharacters.ConstantSheafComparison (this LOT tree).
/-!
# Constant restricted sheaves versus constant frames

For an actual open embedding `i : U → X` of test spaces, the naive restriction
`openSheafRestriction i hi` has the stalks of the original sheaf at the image
points. Consequently the restriction of `F` is isomorphic to the canonical
constant sheaf of a finite-dimensional real vector space exactly when `F` has
a constant frame over the image open, and it is zero exactly when the stalks
of `F` at the image points vanish.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_regular_thick_closure

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat
open Submission.Lib.HS304SheafWitt

noncomputable section

section Pullback

variable {X U : TestSpace} (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)

/-- The open image of an open subset of the domain. -/
abbrev imageOpen (N : Opens U.top) : Opens X.top := hi.isOpenMap.functor.obj N

theorem mem_imageOpen {N : Opens U.top} {y : U.top} (hy : y ∈ N) : i y ∈ imageOpen i hi N :=
  ⟨y, hy, rfl⟩

/-- The comparison of stalks of the restricted sheaf with stalks at image points. -/
def pullbackStalk (F : RealSheaf X.top) (y : U.top) :
    ((openSheafRestriction i hi).obj F).presheaf.stalk y ⟶ F.presheaf.stalk (i y) :=
  colimit.desc ((OpenNhds.inclusion y).op ⋙ ((openSheafRestriction i hi).obj F).presheaf)
    { pt := F.presheaf.stalk (i y)
      ι :=
        { app := fun N => F.presheaf.germ (imageOpen i hi N.unop.1) (i y)
            (mem_imageOpen i hi N.unop.2)
          naturality := by
            intro N₁ N₂ g
            simp only [Functor.comp_obj, Functor.op_obj, Functor.const_obj_obj,
              Functor.comp_map, Functor.op_map, Functor.const_obj_map, Category.comp_id]
            exact F.presheaf.germ_res (hi.isOpenMap.functor.map
              ((OpenNhds.inclusion y).map g.unop)) (i y) _ } }

/-- The stalk comparison sends germs to germs. -/
theorem pullbackStalk_germ (F : RealSheaf X.top) (N : Opens U.top) (y : U.top) (hy : y ∈ N)
    (s : ((openSheafRestriction i hi).obj F).presheaf.obj (op N)) :
    (pullbackStalk i hi F y).hom
        (((openSheafRestriction i hi).obj F).presheaf.germ N y hy s) =
      F.presheaf.germ (imageOpen i hi N) (i y) (mem_imageOpen i hi hy) s := by
  change (colimit.ι ((OpenNhds.inclusion y).op ⋙ ((openSheafRestriction i hi).obj F).presheaf)
    (op ⟨N, hy⟩) ≫ pullbackStalk i hi F y).hom s = _
  rw [pullbackStalk, colimit.ι_desc]
  rfl

theorem pullbackStalk_bijective (F : RealSheaf X.top) (y : U.top) :
    Function.Bijective (pullbackStalk i hi F y).hom := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    obtain ⟨N, hyN, s, rfl⟩ := ((openSheafRestriction i hi).obj F).presheaf.exists_germ_eq t
    rw [pullbackStalk_germ] at ht
    obtain ⟨M, hMN, hxM, hM⟩ := exists_res_eq_zero F (i y) (mem_imageOpen i hi hyN) s ht
    let N' : Opens U.top := N ⊓ (Opens.comap i M)
    have hyN' : y ∈ N' := ⟨hyN, hxM⟩
    have hN'N : N' ≤ N := inf_le_left
    have himg : imageOpen i hi N' ≤ M := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz.2
    have hres : resL ((openSheafRestriction i hi).obj F) hN'N s = 0 := by
      change (F.presheaf.map (hi.isOpenMap.functor.map (homOfLE hN'N)).op).hom s = 0
      have hcomp : (hi.isOpenMap.functor.map (homOfLE hN'N)).op =
          (homOfLE hMN).op ≫ (homOfLE himg).op := rfl
      rw [hcomp, Functor.map_comp]
      change (F.presheaf.map (homOfLE himg).op).hom ((F.presheaf.map (homOfLE hMN).op).hom s) = 0
      have hM' : (F.presheaf.map (homOfLE hMN).op).hom s = 0 := hM
      rw [hM', map_zero]
    rw [← germL_resL ((openSheafRestriction i hi).obj F) hN'N y hyN', hres, map_zero]
  · intro v
    obtain ⟨M, hxM, s, rfl⟩ := F.presheaf.exists_germ_eq v
    let N : Opens U.top := Opens.comap i M
    have hyN : y ∈ N := hxM
    have himg : imageOpen i hi N ≤ M := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    refine ⟨((openSheafRestriction i hi).obj F).presheaf.germ N y hyN (resL F himg s), ?_⟩
    exact (pullbackStalk_germ i hi F N y hyN _).trans (germL_resL F himg (i y) _ s)

/-- The stalk comparison as a linear equivalence. -/
def pullbackStalkEquiv (F : RealSheaf X.top) (y : U.top) :
    ((openSheafRestriction i hi).obj F).presheaf.stalk y ≃ₗ[ℝ] F.presheaf.stalk (i y) :=
  LinearEquiv.ofBijective (pullbackStalk i hi F y).hom (pullbackStalk_bijective i hi F y)

/-- Constant frames over the image transfer to the restricted sheaf, and back. -/
theorem isConstOn_pullback_iff (F : RealSheaf X.top) :
    IsConstOn ((openSheafRestriction i hi).obj F) ⊤ ↔ IsConstOn F (imageOpen i hi ⊤) := by
  have key : ∀ {ι : Type} [Fintype ι]
      (s : ι → ((openSheafRestriction i hi).obj F).presheaf.obj (op ⊤)) (y : U.top),
      frameGerm F (W := imageOpen i hi ⊤) s (i y) (mem_imageOpen i hi (Set.mem_univ y)) =
        (pullbackStalkEquiv i hi F y).toLinearMap ∘ₗ
          frameGerm ((openSheafRestriction i hi).obj F) (W := ⊤) s y (Set.mem_univ y) := by
    intro ι _ s y
    apply LinearMap.ext
    intro c
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      pullbackStalkEquiv, LinearEquiv.ofBijective_apply]
    exact (pullbackStalk_germ i hi F ⊤ y (Set.mem_univ y) _).symm
  constructor
  · rintro ⟨ι, _, s, hs⟩
    refine ⟨ι, inferInstance, s, ?_⟩
    intro x hx
    obtain ⟨y, -, rfl⟩ := hx
    have hb : Function.Bijective (frameGerm F (W := imageOpen i hi ⊤) s (i y)
        (mem_imageOpen i hi (Set.mem_univ y))) := by
      rw [key s y, LinearMap.coe_comp]
      exact (pullbackStalkEquiv i hi F y).bijective.comp (hs y (Set.mem_univ y))
    exact hb
  · rintro ⟨ι, _, s, hs⟩
    refine ⟨ι, inferInstance, s, ?_⟩
    intro y _
    have h := hs (i y) (mem_imageOpen i hi (Set.mem_univ y))
    rw [key s y, LinearMap.coe_comp] at h
    exact (Function.Bijective.of_comp_iff' (pullbackStalkEquiv i hi F y).bijective _).mp h

/-- Vanishing of the restriction is vanishing of the stalks at image points. -/
theorem isZero_pullback_iff (F : RealSheaf X.top) :
    IsZero ((openSheafRestriction i hi).obj F) ↔
      ∀ x : X.top, x ∈ imageOpen i hi ⊤ → Subsingleton (F.presheaf.stalk x) := by
  constructor
  · rintro hG _ ⟨y, -, rfl⟩
    have h := stalk_subsingleton_of_isZero hG y
    exact (pullbackStalkEquiv i hi F y).symm.injective.subsingleton
  · intro h
    rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
    intro y
    rw [ModuleCat.isZero_iff_subsingleton]
    have := h (i y) (mem_imageOpen i hi (Set.mem_univ y))
    exact (pullbackStalkEquiv i hi F y).injective.subsingleton

end Pullback

section Constant

variable {Y : TopCat.{0}}

theorem memTop (y : Y) : y ∈ (⊤ : Opens Y) := by simp

/-- The constant presheaf. -/
abbrev constPresheaf (V : ModuleCat.{0} ℝ) : TopCat.Presheaf (ModuleCat.{0} ℝ) Y :=
  (Functor.const (Opens Y)ᵒᵖ).obj V

theorem constPresheaf_germ_bijective (V : ModuleCat.{0} ℝ) (y : Y) :
    Function.Bijective ((constPresheaf (Y := Y) V).germ ⊤ y (memTop y)).hom := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h' : (constPresheaf (Y := Y) V).germ ⊤ y (memTop y) v =
        (constPresheaf (Y := Y) V).germ ⊤ y (memTop y) 0 := by
      rw [map_zero]; exact hv
    obtain ⟨W, _, iU, iV, e⟩ :=
      TopCat.Presheaf.germ_eq (constPresheaf (Y := Y) V) (U := ⊤) (V := ⊤) y (memTop y)
        (memTop y) v 0 h'
    exact e
  · intro t
    obtain ⟨W, hyW, v, rfl⟩ := TopCat.Presheaf.exists_germ_eq (constPresheaf (Y := Y) V) t
    refine ⟨v, ?_⟩
    exact (TopCat.Presheaf.germ_res_apply (constPresheaf (Y := Y) V)
      (homOfLE (le_top : W ≤ ⊤)) y hyW v).symm

/-- The canonical constant sheaf. -/
abbrev constSheaf (V : ModuleCat.{0} ℝ) : RealSheaf Y :=
  (constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)).obj V

/-- The constant sections of the constant sheaf. -/
abbrev constSection (V : ModuleCat.{0} ℝ) :
    V →ₗ[ℝ] (constSheaf (Y := Y) V).presheaf.obj (op ⊤) :=
  ((toSheafify (Opens.grothendieckTopology Y) (constPresheaf (Y := Y) V)).app (op ⊤)).hom

theorem constSection_germ_bijective (V : ModuleCat.{0} ℝ) (y : Y) :
    Function.Bijective (germL (constSheaf (Y := Y) V) ⊤ y (memTop y) ∘ₗ constSection V) := by
  have heq : germL (constSheaf (Y := Y) V) ⊤ y (memTop y) ∘ₗ constSection V =
      ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) y).map
        (toSheafify (Opens.grothendieckTopology Y) (constPresheaf (Y := Y) V))).hom ∘ₗ
          ((constPresheaf (Y := Y) V).germ ⊤ y (memTop y)).hom := by
    apply LinearMap.ext
    intro v
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ y (memTop y)
      (toSheafify (Opens.grothendieckTopology Y) (constPresheaf (Y := Y) V)) v).symm
  have hiso := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{0} ℝ)
    (constPresheaf (Y := Y) V)
  have hb := (ConcreteCategory.isIso_iff_bijective _).mp hiso
  have hc := hb.comp (constPresheaf_germ_bijective V y)
  rw [heq]
  exact hc

theorem isConstOn_constSheaf (V : ModuleCat.{0} ℝ) [Module.Finite ℝ V] :
    IsConstOn (constSheaf (Y := Y) V) ⊤ := by
  let b := Module.finBasis ℝ V
  refine ⟨Fin (Module.finrank ℝ V), inferInstance, fun k => constSection V (b k), ?_⟩
  intro y _
  have heq : frameGerm (constSheaf (Y := Y) V) (W := ⊤) (fun k => constSection V (b k)) y
      (memTop y) = (germL (constSheaf (Y := Y) V) ⊤ y (memTop y) ∘ₗ constSection V) ∘ₗ
        b.equivFun.symm.toLinearMap := by
    apply LinearMap.ext
    intro c
    simp only [frameGerm, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Fintype.linearCombination_apply, Module.Basis.equivFun_symm_apply, map_sum, map_smul]
  rw [heq, LinearMap.coe_comp]
  exact (constSection_germ_bijective V y).comp b.equivFun.symm.bijective

theorem nonempty_iso_constSheaf (G : RealSheaf Y) {ι : Type} [Fintype ι]
    (s : ι → G.presheaf.obj (op ⊤)) (hs : IsFrame G ⊤ s) :
    Nonempty (G ≅ constSheaf (Y := Y) (ModuleCat.of ℝ (ι → ℝ))) := by
  let η : constPresheaf (Y := Y) (ModuleCat.of ℝ (ι → ℝ)) ⟶ G.presheaf :=
    { app := fun N => ModuleCat.ofHom
        (resL G (le_top : N.unop ≤ ⊤) ∘ₗ Fintype.linearCombination ℝ s)
      naturality := by
        intro N₁ N₂ g
        ext v
        change (G.presheaf.map (homOfLE (le_top : N₂.unop ≤ ⊤)).op).hom
            (Fintype.linearCombination ℝ s v) =
          (G.presheaf.map g).hom ((G.presheaf.map (homOfLE (le_top : N₁.unop ≤ ⊤)).op).hom
            (Fintype.linearCombination ℝ s v))
        rw [← ModuleCat.comp_apply, ← CategoryTheory.Functor.map_comp]
        rfl }
  let φ : constSheaf (Y := Y) (ModuleCat.of ℝ (ι → ℝ)) ⟶ G :=
    ObjectProperty.homMk (sheafifyLift (Opens.grothendieckTopology Y) η G.property)
  have hφ : toSheafify (Opens.grothendieckTopology Y) (constPresheaf (Y := Y)
      (ModuleCat.of ℝ (ι → ℝ))) ≫ φ.hom = η :=
    toSheafify_sheafifyLift _ η G.property
  have hstalk : ∀ y : Y, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) y).map φ.hom) := by
    intro y
    have hT := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{0} ℝ)
      (constPresheaf (Y := Y) (ModuleCat.of ℝ (ι → ℝ)))
    have hη : ∀ v, ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) y).map η).hom
        (((constPresheaf (Y := Y) (ModuleCat.of ℝ (ι → ℝ))).germ ⊤ y (memTop y)).hom v) =
          frameGerm G (W := ⊤) s y (memTop y) v := by
      intro v
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
      change germL G ⊤ y (memTop y) (resL G le_top (Fintype.linearCombination ℝ s v)) = _
      rw [germL_resL]
      rfl
    have hηb : Function.Bijective ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) y).map η).hom := by
      have h2 := hs y (memTop y)
      have h3 : (frameGerm G (W := ⊤) s y (memTop y) : _ → _) =
          ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) y).map η).hom ∘
            ((constPresheaf (Y := Y) (ModuleCat.of ℝ (ι → ℝ))).germ ⊤ y (memTop y)).hom := by
        funext v
        exact (hη v).symm
      rw [h3] at h2
      exact (Function.Bijective.of_comp_iff _ (constPresheaf_germ_bijective _ y)).mp h2
    have hcomp : (TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) y).map η =
        (TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) y).map
          (toSheafify (Opens.grothendieckTopology Y) (constPresheaf (Y := Y)
            (ModuleCat.of ℝ (ι → ℝ)))) ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) y).map φ.hom := by
      rw [← hφ]
      exact CategoryTheory.Functor.map_comp _ _ _
    have hηiso : IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) y).map η) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hηb
    rw [hcomp] at hηiso
    exact IsIso.of_isIso_comp_left ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) y).map
      (toSheafify (Opens.grothendieckTopology Y) (constPresheaf (Y := Y)
        (ModuleCat.of ℝ (ι → ℝ))))) ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) y).map φ.hom)
  have : IsIso φ := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso φ
  exact ⟨(asIso φ).symm⟩

end Constant

end

end Submission.Obl.hs304_semialgebraic_regular_thick_closure
