import Submission.Lib.HS304SheafWitt
import Mathlib.CategoryTheory.Abelian.Injective.Ext

/-!
Adapted from this LOT tree, o202, session x0735,
`Submission/Obl/hs304_closed_ball_costalk_vanishing/GlobalSections.lean`,
commit 73d53ce. Only the constant/global-sections bridge is needed here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_closed_ball_constant_positive_acyclic

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- A linear map from the real line is determined by the image of one. -/
def realLineHomEquiv (M : ModuleCat.{0} ℝ) : (ModuleCat.of ℝ ℝ ⟶ M) ≃ M where
  toFun f := f 1
  invFun s := ModuleCat.ofHom
    { toFun := fun r => r • s
      map_add' := fun r q => add_smul r q s
      map_smul' := fun r q => mul_smul r q s }
  left_inv f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change r • f.hom 1 = f.hom r
    rw [← f.hom.map_smul]
    congr 1
    exact mul_one r
  right_inv s := one_smul ℝ s

/-- The actual real constant sheaf represents global sections. -/
def constantHomSectionEquiv (X : TopCat.{0}) (F : RealSheaf X) :
    (realConstant X ⟶ F) ≃ F.obj.obj (op ⊤) :=
  ((constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat ℝ)
    (isTerminalTop : IsTerminal (⊤ : Opens X))).homEquiv (ModuleCat.of ℝ ℝ) F).trans
      (realLineHomEquiv _)

/-- The global-section description respects target sheaf morphisms. -/
theorem constantHomSectionEquiv_comp {X : TopCat.{0}} {F G : RealSheaf X}
    (f : realConstant X ⟶ F) (g : F ⟶ G) :
    constantHomSectionEquiv X G (f ≫ g) =
      g.hom.app (op ⊤) (constantHomSectionEquiv X F f) := by
  let adj := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat ℝ)
    (isTerminalTop : IsTerminal (⊤ : Opens X))
  exact congrArg (fun h : ModuleCat.of ℝ ℝ ⟶ G.obj.obj (op ⊤) => h 1)
    (adj.homEquiv_naturality_right f g)

local instance globalSectionsDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- Degree-zero sheaves in the bounded-below category have the usual Ext groups. -/
def singleHomExtEquiv (X : TopCat.{0}) [HasExt (RealSheaf X)]
    (F G : RealSheaf X) (k : ℕ) :
    ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj F ⟶
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj G)⟦(k : ℤ)⟧) ≃
      Abelian.Ext F G k := by
  let e₁ := (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0).app F
  let e₂ := (DerivedCategory.Plus.ι.commShiftIso (k : ℤ)).app
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj G) ≪≫
    (shiftFunctor _ (k : ℤ)).mapIso
      ((DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0).app G)
  exact (Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).homEquiv.trans
    ((Iso.homCongr e₁ e₂).trans Abelian.Ext.homEquiv.symm)

theorem constantHomSectionEquiv_zero (X : TopCat.{0}) (F : RealSheaf X) :
    constantHomSectionEquiv X F 0 = 0 := by
  simpa using constantHomSectionEquiv_comp (𝟙 (realConstant X)) (0 : realConstant X ⟶ F)

/-- Computing Ext from constants is exactly computing cohomology of global sections
of an actual injective resolution. -/
theorem constant_ext_subsingleton_iff_global_primitives (X : TopCat.{0})
    [HasExt (RealSheaf X)] (Y : RealSheaf X) (I : InjectiveResolution Y) (k : ℕ) :
    Subsingleton (Abelian.Ext (realConstant X) Y k) ↔
      ∀ s : (I.cochainComplex.X (k : ℤ)).obj.obj (op ⊤),
        (I.cochainComplex.d (k : ℤ) (k + 1)).hom.app (op ⊤) s = 0 →
        ∃ u : (I.cochainComplex.X ((k : ℤ) - 1)).obj.obj (op ⊤),
          (I.cochainComplex.d ((k : ℤ) - 1) k).hom.app (op ⊤) u = s := by
  constructor
  · intro h s hs
    let f := (constantHomSectionEquiv X (I.cochainComplex.X (k : ℤ))).symm s
    have hf : f ≫ I.cochainComplex.d (k : ℤ) (k + 1) = 0 := by
      apply (constantHomSectionEquiv X (I.cochainComplex.X ((k : ℤ) + 1))).injective
      rw [constantHomSectionEquiv_comp, constantHomSectionEquiv_zero]
      rw [show constantHomSectionEquiv X (I.cochainComplex.X (k : ℤ)) f = s from
        Equiv.apply_symm_apply _ _]
      exact hs
    let c := CochainComplex.HomComplex.Cocycle.fromSingleMk f (zero_add (k : ℤ))
      ((k : ℤ) + 1) rfl hf
    have hc : CochainComplex.HomComplex.CohomologyClass.mk c = 0 := by
      have he : I.extEquivCohomologyClass.symm
          (CochainComplex.HomComplex.CohomologyClass.mk c) = 0 := h.elim _ _
      simpa using congrArg I.extEquivCohomologyClass he
    obtain ⟨g, hg⟩ := (CochainComplex.HomComplex.Cocycle.fromSingleMk_mem_coboundaries_iff
      f (zero_add (k : ℤ)) ((k : ℤ) + 1) rfl hf ((k : ℤ) - 1) (by omega)).mp
        ((CochainComplex.HomComplex.CohomologyClass.mk_eq_zero_iff c).mp hc)
    refine ⟨constantHomSectionEquiv X (I.cochainComplex.X ((k : ℤ) - 1)) g, ?_⟩
    rw [← constantHomSectionEquiv_comp, hg]
    exact Equiv.apply_symm_apply _ _
  · intro H
    refine subsingleton_of_forall_eq 0 (fun α => ?_)
    apply I.extEquivCohomologyClass.injective
    rw [I.extEquivCohomologyClass_zero]
    obtain ⟨c, hc⟩ := (I.extEquivCohomologyClass α).mk_surjective
    rw [← hc]
    obtain ⟨f, hf, rfl⟩ := CochainComplex.HomComplex.Cocycle.fromSingleMk_surjective c
      (k : ℤ) (zero_add _) ((k : ℤ) + 1) rfl
    rw [CochainComplex.HomComplex.CohomologyClass.mk_eq_zero_iff,
      CochainComplex.HomComplex.Cocycle.fromSingleMk_mem_coboundaries_iff f
        (zero_add _) ((k : ℤ) + 1) rfl hf ((k : ℤ) - 1) (by omega)]
    let s := constantHomSectionEquiv X (I.cochainComplex.X (k : ℤ)) f
    have hs : (I.cochainComplex.d (k : ℤ) (k + 1)).hom.app (op ⊤) s = 0 := by
      rw [← constantHomSectionEquiv_comp, hf, constantHomSectionEquiv_zero]
    obtain ⟨u, hdu⟩ := H s hs
    let g := (constantHomSectionEquiv X (I.cochainComplex.X ((k : ℤ) - 1))).symm u
    refine ⟨g, ?_⟩
    apply (constantHomSectionEquiv X (I.cochainComplex.X (k : ℤ))).injective
    rw [constantHomSectionEquiv_comp]
    rw [show constantHomSectionEquiv X (I.cochainComplex.X ((k : ℤ) - 1)) g = u from
      Equiv.apply_symm_apply _ _]
    exact hdu

/-- Literal derived Hom from constants vanishes exactly when every global cocycle
in an injective resolution has a primitive. -/
theorem constant_derived_subsingleton_iff_global_primitives (X : TopCat.{0})
    (Y : RealSheaf X) (I : InjectiveResolution Y) (k : ℕ) :
    Subsingleton (realConstantComplex X ⟶
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj Y)⟦(k : ℤ)⟧) ↔
      ∀ s : (I.cochainComplex.X (k : ℤ)).obj.obj (op ⊤),
        (I.cochainComplex.d (k : ℤ) (k + 1)).hom.app (op ⊤) s = 0 →
        ∃ u : (I.cochainComplex.X ((k : ℤ) - 1)).obj.obj (op ⊤),
          (I.cochainComplex.d ((k : ℤ) - 1) k).hom.app (op ⊤) u = s := by
  letI : HasExt (RealSheaf X) := hasExt_of_hasDerivedCategory (RealSheaf X)
  let e := singleHomExtEquiv X (realConstant X) Y k
  have hE : Subsingleton (realConstantComplex X ⟶
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj Y)⟦(k : ℤ)⟧) ↔
        Subsingleton (Abelian.Ext (realConstant X) Y k) := by
    constructor
    · intro h
      exact @Function.Injective.subsingleton _ _ _ e.symm.injective h
    · intro h
      exact @Function.Injective.subsingleton _ _ _ e.injective h
  exact hE.trans (constant_ext_subsingleton_iff_global_primitives X Y I k)

end
end Submission.Obl.hs304_closed_ball_constant_positive_acyclic
