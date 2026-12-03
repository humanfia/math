import Submission.Obl.hs304_regular_ball_global_form_normalization.LocalSplittings
import Submission.Obl.hs304_regular_ball_global_form_normalization.CochainSplittings
import Submission.Obl.hs304_regular_ball_global_form_normalization.RestrictionDerived
import Submission.Lib.HS304TestTopology.OpenExtension
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! Morphisms from finite constant sheaves into lower single degrees vanish locally. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_semialgebraic_regular_thick_closure

noncomputable section

local instance localExtDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance localExtDerivedSite (Y : Type) [TopologicalSpace Y] :
    HasDerivedCategory (CategoryTheory.Sheaf (Opens.grothendieckTopology Y)
      (ModuleCat.{0} ℝ)) := derivedChoice (TopCat.of Y)
local instance localExtAdditive {X : TopCat.{0}} (N : Opens X) :
    (coefficientRestriction ℝ N).Additive where
  map_add := by intros; rfl
local instance localExtExact {X : TopCat.{0}} (N : Opens X) :
    (coefficientRestriction ℝ N).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion N) (openInclusion_isOpenEmbedding N)
local instance localExtLimits {X : TopCat.{0}} (N : Opens X) :
    PreservesFiniteLimits (coefficientRestriction ℝ N) :=
  Functor.preservesFiniteLimits_of_preservesHomology _
local instance localExtColimits {X : TopCat.{0}} (N : Opens X) :
    PreservesFiniteColimits (coefficientRestriction ℝ N) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

variable {X : TopCat.{0}}

/-- A quasi-isomorphism onto a finite constant single complex splits as an
actual map of complexes on some neighbourhood of a specified point. -/
theorem cochain_toSingle_locally_split_on_subopens (V : FGModuleCat.{0} ℝ)
    {K : CochainComplex (RealSheaf X) ℤ} {r : ℤ} [K.IsStrictlyLE r]
    (s : K ⟶ (CochainComplex.singleFunctor (RealSheaf X) r).obj (constSheaf V.obj))
    [QuasiIsoAt s r] (x : X) :
    ∃ (N : Opens X), x ∈ N ∧ ∀ (Q : Opens X), Q ≤ N →
      IsSplitEpi (((coefficientRestriction ℝ Q).mapHomologicalComplex
        (ComplexShape.up ℤ)).map s) := by
  let p := s.f r ≫ (singleObjXSelf (ComplexShape.up ℤ) r (constSheaf V.obj)).hom
  have : Epi (s.f r) := toSingle_f_epi_of_quasiIso s
  have : Epi p := by dsimp only [p]; infer_instance
  obtain ⟨N, hxN, hN⟩ := locally_split_epi_to_constant_on_subopens V p x
  refine ⟨N, hxN, ?_⟩
  intro Q hQN
  obtain ⟨t, ht⟩ := hN Q hQN
  exact map_toSingle_split (coefficientRestriction ℝ Q) s t ht

/-- The single-neighbourhood version of local splitting. -/
theorem cochain_toSingle_locally_split (V : FGModuleCat.{0} ℝ)
    {K : CochainComplex (RealSheaf X) ℤ} {r : ℤ} [K.IsStrictlyLE r]
    (s : K ⟶ (CochainComplex.singleFunctor (RealSheaf X) r).obj (constSheaf V.obj))
    [QuasiIsoAt s r] (x : X) :
    ∃ (N : Opens X), x ∈ N ∧
      IsSplitEpi (((coefficientRestriction ℝ N).mapHomologicalComplex
        (ComplexShape.up ℤ)).map s) := by
  obtain ⟨N, hxN, hN⟩ := cochain_toSingle_locally_split_on_subopens V s x
  exact ⟨N, hxN, hN N le_rfl⟩

/-- Exact degreewise open restriction on the unbounded derived category. -/
def derivedCoefficientRestriction (N : Opens X) :
    DerivedCategory (RealSheaf X) ⥤ DerivedCategory (RealSheaf (TopCat.of N)) :=
  (coefficientRestriction ℝ N).mapDerivedCategory

local instance derivedCoefficientRestrictionAdditive (N : Opens X) :
    (derivedCoefficientRestriction N).Additive := mapDerivedCategory_additive _

set_option maxHeartbeats 600000 in
/-- Positive-degree extensions out of a finite constant sheaf vanish on a
neighbourhood. The target may be any actual complex supported in lower degrees. -/
theorem derived_hom_from_single_vanish_on_subopens (V : FGModuleCat.{0} ℝ)
    (r : ℤ) (K : CochainComplex (RealSheaf X) ℤ) (n : ℤ) (hn : n < r)
    [K.IsStrictlyLE n]
    (f : DerivedCategory.Q.obj ((CochainComplex.singleFunctor (RealSheaf X) r).obj
        (constSheaf V.obj)) ⟶ DerivedCategory.Q.obj K) (x : X) :
    ∃ (N : Opens X), x ∈ N ∧ ∀ (Q : Opens X), Q ≤ N →
      (derivedCoefficientRestriction Q).map f = 0 := by
  obtain ⟨E, hE, s, hs, g, rfl⟩ := DerivedCategory.right_fac_of_isStrictlyLE f r
  have : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso (RealSheaf X) s).mp hs
  obtain ⟨N, hxN, hsplit⟩ := cochain_toSingle_locally_split_on_subopens V s x
  refine ⟨N, hxN, ?_⟩
  intro P hPN
  let R := coefficientRestriction ℝ P
  let M := R.mapHomologicalComplex (ComplexShape.up ℤ)
  have : IsSplitEpi (M.map s) := hsplit P hPN
  let u := section_ (M.map s)
  have hu : u ≫ M.map g = 0 := by
    let e := (singleMapHomologicalComplex R (ComplexShape.up ℤ) r).app (constSheaf V.obj)
    apply (cancel_epi e.inv).mp
    rw [comp_zero]
    apply from_single_hom_ext
    exact (R.map_isZero (K.isZero_of_isStrictlyLE n r hn)).eq_of_tgt _ _
  have : IsIso (DerivedCategory.Q.map (M.map s)) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    infer_instance
  have hu' : DerivedCategory.Q.map u = inv (DerivedCategory.Q.map (M.map s)) := by
    apply (cancel_mono (DerivedCategory.Q.map (M.map s))).mp
    rw [IsIso.inv_hom_id, ← DerivedCategory.Q.map_comp]
    change DerivedCategory.Q.map (section_ (M.map s) ≫ M.map s) = _
    rw [IsSplitEpi.id, DerivedCategory.Q.map_id]
  have : IsIso (DerivedCategory.Q.map u) := by rw [hu']; infer_instance
  have hg : DerivedCategory.Q.map (M.map g) = 0 := by
    apply (cancel_epi (DerivedCategory.Q.map u)).mp
    rw [← DerivedCategory.Q.map_comp, hu, DerivedCategory.Q.map_zero, comp_zero]
  change R.mapDerivedCategory.map (inv (DerivedCategory.Q.map s) ≫
    DerivedCategory.Q.map g) = 0
  rw [Functor.map_comp, Functor.map_inv]
  suffices h : R.mapDerivedCategory.map (DerivedCategory.Q.map g) = 0 by
    rw [h, comp_zero]
  apply (cancel_mono (R.mapDerivedCategoryFactors.hom.app K)).mp
  rw [zero_comp, R.mapDerivedCategoryFactors_hom_naturality, hg, comp_zero]

/-- The single-neighbourhood version of positive-extension vanishing. -/
theorem derived_hom_from_single_vanish_near (V : FGModuleCat.{0} ℝ)
    (r : ℤ) (K : CochainComplex (RealSheaf X) ℤ) (n : ℤ) (hn : n < r)
    [K.IsStrictlyLE n]
    (f : DerivedCategory.Q.obj ((CochainComplex.singleFunctor (RealSheaf X) r).obj
        (constSheaf V.obj)) ⟶ DerivedCategory.Q.obj K) (x : X) :
    ∃ (N : Opens X), x ∈ N ∧ (derivedCoefficientRestriction N).map f = 0 := by
  obtain ⟨N, hxN, hN⟩ := derived_hom_from_single_vanish_on_subopens V r K n hn f x
  exact ⟨N, hxN, hN N le_rfl⟩

/-- Morphisms between finite constant sheaves in distinct degrees are zero
after restriction to some neighbourhood of a specified point. -/
theorem derived_constant_hom_vanish_on_subopens (V W : FGModuleCat.{0} ℝ)
    (r s : ℤ) (hrs : r ≠ s)
    (f : DerivedCategory.Q.obj ((CochainComplex.singleFunctor (RealSheaf X) r).obj
        (constSheaf V.obj)) ⟶
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor (RealSheaf X) s).obj
        (constSheaf W.obj))) (x : X) :
    ∃ (N : Opens X), x ∈ N ∧ ∀ (Q : Opens X), Q ≤ N →
      (derivedCoefficientRestriction Q).map f = 0 := by
  rcases lt_or_gt_of_ne hrs with h | h
  · have := DerivedCategory.subsingleton_hom_of_isStrictlyLE_of_isStrictlyGE
      ((CochainComplex.singleFunctor (RealSheaf X) r).obj (constSheaf V.obj))
      ((CochainComplex.singleFunctor (RealSheaf X) s).obj (constSheaf W.obj)) r s h
    refine ⟨⊤, memTop x, ?_⟩
    intro Q hQ
    rw [Subsingleton.elim f 0]
    exact (derivedCoefficientRestriction Q).map_zero _ _
  · exact derived_hom_from_single_vanish_on_subopens V r _ s h f x

/-- The single-neighbourhood version for distinct finite constant degrees. -/
theorem derived_constant_hom_vanish_near (V W : FGModuleCat.{0} ℝ)
    (r s : ℤ) (hrs : r ≠ s)
    (f : DerivedCategory.Q.obj ((CochainComplex.singleFunctor (RealSheaf X) r).obj
        (constSheaf V.obj)) ⟶
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor (RealSheaf X) s).obj
        (constSheaf W.obj))) (x : X) :
    ∃ (N : Opens X), x ∈ N ∧ (derivedCoefficientRestriction N).map f = 0 := by
  obtain ⟨N, hxN, hN⟩ := derived_constant_hom_vanish_on_subopens V W r s hrs f x
  exact ⟨N, hxN, hN N le_rfl⟩

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
