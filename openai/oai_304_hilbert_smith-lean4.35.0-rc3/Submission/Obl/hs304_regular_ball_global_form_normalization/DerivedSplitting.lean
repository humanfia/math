import Submission.Obl.hs304_regular_ball_global_form_normalization.LocalSplitting
import Submission.Obl.hs304_semialgebraic_regular_thick_closure.Regularity
import Submission.Obl.hs304_compact_source_germ_calculus.Support

/-! Actual derived local formality, with finite coefficients and finite support. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_semialgebraic_regular_thick_closure

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance derivedSite (Y : Type) [TopologicalSpace Y] :
    HasDerivedCategory (CategoryTheory.Sheaf (Opens.grothendieckTopology Y)
      (ModuleCat.{0} ℝ)) := derivedChoice (TopCat.of Y)
local instance {X : TopCat.{0}} (N : Opens X) : (coefficientRestriction ℝ N).Additive where
  map_add := by intro F G f g; rfl
local instance {X : TopCat.{0}} (N : Opens X) :
    (coefficientRestriction ℝ N).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion N) (openInclusion_isOpenEmbedding N)

/-- The zero-differential complex of the indicated actual constant sheaves. -/
abbrev constantGradedComplex (X : TopCat.{0}) (I : ℤ → Type) :
    CochainComplex (RealSheaf X) ℤ :=
  gradedComplex (fun r =>
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj
      (ModuleCat.of ℝ (I r → ℝ)))

/-- Finite coefficient support makes the zero-differential complex bounded below. -/
theorem constantGraded_boundedBelow (X : TopCat.{0}) (I : ℤ → Type)
    (S : Finset ℤ) (h : ∀ r, r ∉ S → IsEmpty (I r)) :
    ∃ a : ℤ, (constantGradedComplex X I).IsStrictlyGE a := by
  obtain ⟨a, ha⟩ := S.finite_toSet.bddBelow
  refine ⟨a, ?_⟩
  rw [CochainComplex.isStrictlyGE_iff]
  intro r hr
  have he : IsEmpty (I r) := h r (fun hmem => (not_le.mpr hr) (ha hmem))
  letI := he
  have hzero : IsZero (ModuleCat.of ℝ (I r → ℝ)) := ModuleCat.isZero_of_subsingleton _
  have adj := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ) isTerminalTop
  have : (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).IsLeftAdjoint :=
    adj.isLeftAdjoint
  exact (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).map_isZero hzero

/-- The same finite-support formal complex as an actual bounded-below complex. -/
def constantGradedPlus (X : TopCat.{0}) (I : ℤ → Type)
    (S : Finset ℤ) (h : ∀ r, r ∉ S → IsEmpty (I r)) :
    CochainComplex.Plus (RealSheaf X) :=
  ⟨constantGradedComplex X I, constantGraded_boundedBelow X I S h⟩

/-- A bounded derived sheaf with finite constant cohomology on `W` becomes
isomorphic to an actual finite constant graded complex on a smaller neighbourhood.
This is a statement about the actual exact derived restriction functor. -/
theorem regular_derived_formal_near {X : TopCat.{0}} (A : Ambient X)
    (W : Opens X) (hA : RegOn A W) (x : X) (hx : x ∈ W) :
    ∃ (N : Opens X) (_hNW : N ≤ W) (_hxN : x ∈ N)
      (I : ℤ → Type) (_hI : ∀ r, Fintype (I r)) (S : Finset ℤ)
      (hIS : ∀ r, r ∉ S → IsEmpty (I r)),
      Nonempty ((DerivedCategory.Plus.Q.obj (constantGradedPlus (TopCat.of N) I S hIS)) ≅
        (coefficientRestriction ℝ N).rightDerivedFunctorPlus.obj A) := by
  have : (DerivedCategory.Plus.Q (C := RealSheaf X)).EssSurj :=
    Localization.essSurj _ (CochainComplex.Plus.quasiIso (RealSheaf X))
  let K := (DerivedCategory.Plus.Q (C := RealSheaf X)).objPreimage A
  let e : DerivedCategory.Plus.Q.obj K ≅ A :=
    (DerivedCategory.Plus.Q (C := RealSheaf X)).objObjPreimageIso A
  let eh (r : ℤ) : cohomologySheaf X A r ≅ K.obj.homology r :=
    (DerivedCategory.Plus.homologyFunctor (RealSheaf X) r).mapIso e.symm ≪≫
      Submission.Obl.hs304_compact_source_germ_calculus.plusHomologyQIso K r
  obtain ⟨⟨a, b, hbound⟩, hframe⟩ := hA
  let S := Finset.Icc a b
  have hframeK (r : ℤ) : IsConstOn (K.obj.homology r) W := (hframe r).ofIso (eh r)
  have hzeroK (r : ℤ) (hr : r ∉ S) (y : X) (hy : y ∈ W) :
      Subsingleton ((K.obj.homology r).presheaf.stalk y) := by
    apply stalk_subsingleton_of_iso (eh r) y
    apply hbound r _ y hy
    have hr' : ¬ (a ≤ r ∧ r ≤ b) := by simpa only [S, Finset.mem_Icc] using hr
    omega
  obtain ⟨N, hNW, hxN, I, hI, hIS, f, hf⟩ :=
    finite_constant_complex_formal_near K.obj S W x hx hframeK hzeroK
  let C := constantGradedPlus (TopCat.of N) I S hIS
  let f' : C ⟶ (coefficientRestriction ℝ N).mapCochainComplexPlus.obj K :=
    ObjectProperty.homMk f
  have hq : IsIso (DerivedCategory.Plus.Q.map f') :=
    Localization.inverts (DerivedCategory.Plus.Q (C := RealSheaf (TopCat.of N)))
      (CochainComplex.Plus.quasiIso _) f' hf
  refine ⟨N, hNW, hxN, I, hI, S, hIS, ?_⟩
  exact ⟨@asIso _ _ _ _ (DerivedCategory.Plus.Q.map f') hq ≪≫
    (Submission.Lib.HS304DerivedSheaves.exactDerivedFactors (coefficientRestriction ℝ N)).app K ≪≫
      (coefficientRestriction ℝ N).rightDerivedFunctorPlus.mapIso e⟩

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
