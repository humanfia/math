-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.CoproductProjections
import Submission.Lib.HS304SheafCharacters.CoproductFiniteSupport
import Submission.Lib.HS304SheafCharacters.SheafStalkEpi

/-!
# Detecting zero maps into sheaf coproducts by coordinates

Finite support on stalks makes the coordinate projections jointly
monic, and makes the coproduct comparison of any additive sheaf-valued
functor a monomorphism.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Applying a finite-subset projector amounts to a finite sum of
coordinate projection and inclusion maps. -/
theorem coproductFiniteProjector_apply
    {K : Type} [Field K] {C : Type*} [Category* C] [Preadditive C] [Linear K C]
    {ι : Type} (F : ι → C) [HasCoproduct F]
    (U : C ⥤ ModuleCat.{0} K) [U.Additive] (t : Finset ι) (v : U.obj (∐ F)) :
    U.map (coproductSubsetProjector (K := K) F (t : Set ι)) v =
      ∑ i ∈ t, U.map (Sigma.ι F i) (U.map (coproductProjection F i) v) := by
  have heq := congrArg U.map (coproductFiniteProjector_eq_sum (K := K) F t)
  rw [Functor.map_sum] at heq
  simp only [Functor.map_comp] at heq
  have heval := congrArg (fun f => f v) heq
  simpa only [ModuleCat.hom_sum, ModuleCat.hom_comp, LinearMap.sum_apply,
    LinearMap.comp_apply] using heval

/-- Coordinates detect zero vectors after a coproduct-preserving
additive module-valued functor. -/
theorem coproduct_vector_eq_zero_of_projections
    {K : Type} [Field K] {C : Type*} [Category* C] [Preadditive C] [Linear K C]
    {ι : Type} (F : ι → C) [HasCoproduct F]
    (U : C ⥤ ModuleCat.{0} K) [U.Additive] [PreservesColimit (Discrete.functor F) U]
    (v : U.obj (∐ F)) (hv : ∀ i, U.map (coproductProjection F i) v = 0) : v = 0 := by
  obtain ⟨t, ht⟩ := exists_finite_coproduct_projector F U v
  have heval := coproductFiniteProjector_apply F U t v
  rw [ht] at heval
  simpa only [hv, map_zero, Finset.sum_const_zero] using heval

/-- The projections of an algebraic coproduct of module sheaves are
jointly monic. -/
theorem moduleSheaf_coproductProjection_jointly_monic
    {K : Type} [Field K] {X : TopCat.{0}} {ι : Type}
    (F : ι → TopCat.Sheaf (ModuleCat.{0} K) X)
    {A : TopCat.Sheaf (ModuleCat.{0} K) X} (f g : A ⟶ ∐ F)
    (h : ∀ i, f ≫ coproductProjection F i = g ≫ coproductProjection F i) : f = g := by
  apply moduleSheaf_hom_ext_stalks
  intro x
  ext v
  apply sub_eq_zero.mp
  apply coproduct_vector_eq_zero_of_projections F (sheafStalk x)
  intro i
  rw [map_sub, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, h i, sub_self]

/-- Coordinate projections commute with an additive functor's coproduct
comparison. -/
theorem sigmaComparison_coproductProjection
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (P : C ⥤ D) [P.Additive] {ι : Type*} (F : ι → C)
    [HasCoproduct F] [HasCoproduct (fun i => P.obj (F i))] (i : ι) :
    sigmaComparison P F ≫ P.map (coproductProjection F i) =
      coproductProjection (fun i => P.obj (F i)) i := by
  apply Sigma.hom_ext
  intro j
  rw [← Category.assoc, ι_comp_sigmaComparison, ← P.map_comp]
  by_cases hji : j = i
  · subst j
    simp
  · simp [ι_coproductProjection_ne F j i hji,
      ι_coproductProjection_ne (fun i => P.obj (F i)) j i hji]

/-- Any additive functor to module sheaves has monic coproduct comparison. -/
theorem moduleSheaf_sigmaComparison_mono
    {K : Type} [Field K] {C : Type*} [Category* C] [Preadditive C]
    {X : TopCat.{0}} (P : C ⥤ TopCat.Sheaf (ModuleCat.{0} K) X) [P.Additive]
    {ι : Type} (F : ι → C) [HasCoproduct F] : Mono (sigmaComparison P F) where
  right_cancellation f g h := by
    apply moduleSheaf_coproductProjection_jointly_monic (fun i => P.obj (F i))
    intro i
    rw [← sigmaComparison_coproductProjection P F i, ← Category.assoc,
      ← Category.assoc, h]

end

end Submission.Lib.HS304SheafCharacters
