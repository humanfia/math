-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/ResolutionFacts.lean.
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.Framework
import Submission.Obl.hs304_compact_source_bounded.LocalExactness
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison
import Submission.Lib.HS304SheafWitt

/-!
The concrete hypotheses of the section-level framework for any injective resolution
of the actual constant sheaf. The degree-zero kernel is computed using the
augmentation and the canonical locally constant function model.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Obl.hs304_compact_source_bounded

noncomputable section

variable {X : TopCat.{0}} (I : InjectiveResolution (realConstant X))

/-- The augmentation into the integer-indexed resolution. -/
def resolutionAugmentation : realConstant X ⟶ I.cochainComplex.X 0 :=
  I.ι.f 0 ≫ (I.cochainComplexXIso 0 0 rfl).inv

local instance resolutionAugmentation_mono : Mono (resolutionAugmentation I) := by
  dsimp [resolutionAugmentation]
  infer_instance

theorem resolutionAugmentation_d (q : ℤ) :
    resolutionAugmentation I ≫ I.cochainComplex.d 0 q = 0 := by
  by_cases hq : q = 1
  · subst q
    rw [resolutionAugmentation, I.cochainComplex_d 0 1 0 1 rfl rfl]
    simp
  · rw [I.cochainComplex.shape 0 q (by simpa [eq_comm] using hq), comp_zero]

/-- The augmentation expressed with locally constant functions as its source. -/
def constantResolutionAugmentation :
    locallyConstantModuleSheaf ℝ X ⟶ I.cochainComplex.X 0 :=
  (constantSheafLocallyConstantIso ℝ X).inv ≫ resolutionAugmentation I

local instance constantResolutionAugmentation_mono :
    Mono (constantResolutionAugmentation I) := by
  dsimp [constantResolutionAugmentation]
  infer_instance

theorem constantResolutionAugmentation_d (q : ℤ) :
    constantResolutionAugmentation I ≫ I.cochainComplex.d 0 q = 0 := by
  rw [constantResolutionAugmentation, Category.assoc, resolutionAugmentation_d, comp_zero]

/-- Every zero cocycle is the augmentation of an actual locally constant section. -/
theorem constantResolution_zero_lift (W : Opens X)
    (s : (I.cochainComplex.X 0).obj.obj (op W))
    (hs : IsCocycle I.cochainComplex s) :
    ∃ a : LocallyConstant W ℝ,
      (constantResolutionAugmentation I).hom.app (op W) a = s := by
  let e := I.cochainComplexXIso 0 0 rfl
  let f := I.cochainComplexXIso 1 1 rfl
  let t := e.hom.hom.app (op W) s
  have ht : (I.cocomplex.d 0 1).hom.app (op W) t = 0 := by
    have hd := congrArg (fun g : I.cochainComplex.X 0 ⟶ I.cocomplex.X 1 =>
      g.hom.app (op W) s)
      (show I.cochainComplex.d 0 1 ≫ f.hom = e.hom ≫ I.cocomplex.d 0 1 by
        rw [I.cochainComplex_d 0 1 0 1 rfl rfl]
        simp [e, f])
    change f.hom.hom.app (op W) ((I.cochainComplex.d 0 1).hom.app (op W) s) =
      (I.cocomplex.d 0 1).hom.app (op W) t at hd
    rw [hs 1, map_zero] at hd
    exact hd.symm
  obtain ⟨a, ha⟩ := moduleSheaf_sections_exact_of_left_exact I.exact₀ inferInstance W t ht
  refine ⟨(constantSheafLocallyConstantIso ℝ X).hom.hom.app (op W) a, ?_⟩
  change ((constantSheafLocallyConstantIso ℝ X).inv ≫
    resolutionAugmentation I).hom.app (op W)
      ((constantSheafLocallyConstantIso ℝ X).hom.hom.app (op W) a) = s
  simp only [← ConcreteCategory.comp_apply]
  change ((constantSheafLocallyConstantIso ℝ X).hom ≫
    (constantSheafLocallyConstantIso ℝ X).inv ≫ resolutionAugmentation I).hom.app (op W) a = s
  rw [Iso.hom_inv_id_assoc]
  change (I.cochainComplexXIso 0 0 rfl).inv.hom.app (op W)
    ((I.ι.f 0).hom.app (op W) a) = s
  rw [ha]
  change e.inv.hom.app (op W) (e.hom.hom.app (op W) s) = s
  simp only [← ConcreteCategory.comp_apply]
  change (e.hom ≫ e.inv).hom.app (op W) s = s
  rw [Iso.hom_inv_id]
  rfl

/-- The image of the constant function one in the actual resolution. -/
def resolutionUnit : (I.cochainComplex.X 0).obj.obj (op ⊤) :=
  (constantResolutionAugmentation I).hom.app (op ⊤) (LocallyConstant.const _ 1)

theorem constantResolution_flasque : FlasqueResolution I.cochainComplex where
  flasque q := injective_moduleSheaf_isFlasque _
  exact p q hpq hq W s hs x hx :=
    cochain_local_lifting_of_exactAt I.cochainComplex p q hpq
      (I.cochainComplex.exactAt_of_isLE 0 q (by omega)) W s (hs (q + 1)) x hx
  neg q hq W s := by
    have hzero := CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 q hq
    have hid : (𝟙 (I.cochainComplex.X q) : I.cochainComplex.X q ⟶ _) = 0 :=
      hzero.eq_of_src _ _
    have h := congrArg (fun g : I.cochainComplex.X q ⟶ I.cochainComplex.X q =>
      g.hom.app (op W) s) hid
    exact h

theorem constantResolution_unit : UnitSection I.cochainComplex (resolutionUnit I) where
  cocycle q := by
    change ((constantResolutionAugmentation I) ≫ I.cochainComplex.d 0 q).hom.app
      (op ⊤) (LocallyConstant.const _ 1) = 0
    rw [constantResolutionAugmentation_d]
    rfl
  locally W s hs x hx := by
    obtain ⟨a, rfl⟩ := constantResolution_zero_lift I W s hs
    obtain ⟨V, hV, hxV, haV⟩ := a.isLocallyConstant.exists_open ⟨x, hx⟩
    let O : Opens X := ⟨Subtype.val '' V, W.isOpen.isOpenMap_subtype_val _ hV⟩
    have hOW : O ≤ W := by rintro _ ⟨y, hy, rfl⟩; exact y.2
    have hxO : x ∈ O := ⟨⟨x, hx⟩, hxV, rfl⟩
    refine ⟨O, hOW, hxO, a ⟨x, hx⟩, ?_⟩
    have hres : (locallyConstantModuleSheaf ℝ X).obj.map (homOfLE hOW).op a =
        a ⟨x, hx⟩ • (LocallyConstant.const O 1) := by
      apply LocallyConstant.ext
      intro y
      obtain ⟨v, hv, he⟩ := y.2
      change a ⟨y.1, hOW y.2⟩ = a ⟨x, hx⟩ * 1
      rw [mul_one]
      exact (congrArg a (Subtype.ext he.symm)).trans (haV v hv)
    rw [← ConcreteCategory.comp_apply,
      ← (constantResolutionAugmentation I).hom.naturality,
      ConcreteCategory.comp_apply, hres, map_smul]
    congr 1
    change (constantResolutionAugmentation I).hom.app (op O) (LocallyConstant.const O 1) =
      (I.cochainComplex.X 0).obj.map (homOfLE (le_top : O ≤ ⊤)).op
        ((constantResolutionAugmentation I).hom.app (op ⊤) (LocallyConstant.const _ 1))
    rw [← ConcreteCategory.comp_apply,
      ← (constantResolutionAugmentation I).hom.naturality,
      ConcreteCategory.comp_apply]
    rfl
  nonzero W hW := by
    have hmono : Mono (constantResolutionAugmentation I).hom :=
      inferInstanceAs (Mono ((TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X).map
        (constantResolutionAugmentation I)))
    have hinj := (ModuleCat.mono_iff_injective
      ((constantResolutionAugmentation I).hom.app (op W))).mp inferInstance
    intro h
    have heq : (LocallyConstant.const W (1 : ℝ)) = 0 := by
      apply hinj
      rw [map_zero]
      change (constantResolutionAugmentation I).hom.app (op W)
        ((locallyConstantModuleSheaf ℝ X).obj.map (homOfLE (le_top : W ≤ ⊤)).op
          (LocallyConstant.const _ 1)) = 0
      rw [← ConcreteCategory.comp_apply,
        (constantResolutionAugmentation I).hom.naturality, ConcreteCategory.comp_apply]
      exact h
    obtain ⟨x, hx⟩ := hW
    have he := congrArg (fun f : LocallyConstant W ℝ => f ⟨x, hx⟩) heq
    exact one_ne_zero he

end

end Submission.Obl.hs304_local_point_ball_models.NumericalBall
