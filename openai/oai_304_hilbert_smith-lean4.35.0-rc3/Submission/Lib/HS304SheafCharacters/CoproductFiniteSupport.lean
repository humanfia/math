-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.CoproductDiagonal
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Finite support after a coproduct-preserving module-valued functor

Every vector in an algebraic coproduct is fixed by the projector for some
finite index set. This statement uses the categorical coproduct, so it
applies directly to stalks of an arbitrary module-sheaf coproduct.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {C : Type*} [Category* C] [Preadditive C] [Linear K C]
    {ι : Type} (F : ι → C) [HasCoproduct F]
    (U : C ⥤ ModuleCat.{0} K) [PreservesColimit (Discrete.functor F) U]

/-- A coproduct-preserving module-valued functor sends every element into
finitely many summands, expressed by an actual subset projector. -/
theorem exists_finite_coproduct_projector (v : U.obj (∐ F)) :
    ∃ t : Finset ι, U.map (coproductSubsetProjector (K := K) F (t : Set ι)) v = v := by
  let Z : ι → ModuleCat.{0} K := fun i => U.obj (F i)
  let e : U.obj (∐ F) ≅ ModuleCat.of K (⨁ i, Z i) :=
    PreservesCoproduct.iso U F ≪≫ ModuleCat.coprodIsoDirectSum Z
  let w : ⨁ i, Z i := e.hom v
  have hv : e.inv w = v := by
    exact congrArg (fun f => f v) e.hom_inv_id
  have he (i : ι) (z : Z i) :
      e.inv (DirectSum.of (fun i => Z i) i z) = U.map (Sigma.ι F i) z := by
    have h : ModuleCat.ofHom (DirectSum.lof K ι (fun i => Z i) i) ≫ e.inv =
        U.map (Sigma.ι F i) := by
      simp only [e, Iso.trans_inv, ← Category.assoc, ModuleCat.lof_coprodIsoDirectSum_inv]
      rw [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
    exact congrArg (fun f => f z) h
  have hvsum : v = ∑ i ∈ w.support, e.inv (DirectSum.of (fun i => Z i) i (w i)) := by
    simpa only [map_sum, hv] using
      (congrArg (fun a => e.inv a) (DirectSum.sum_support_of w)).symm
  refine ⟨w.support, ?_⟩
  calc
    U.map (coproductSubsetProjector (K := K) F (w.support : Set ι)) v =
        U.map (coproductSubsetProjector (K := K) F (w.support : Set ι))
          (∑ i ∈ w.support, e.inv (DirectSum.of (fun i => Z i) i (w i))) :=
      congrArg _ hvsum
    _ = ∑ i ∈ w.support, U.map
        (coproductSubsetProjector (K := K) F (w.support : Set ι))
          (e.inv (DirectSum.of (fun i => Z i) i (w i))) := by simp only [map_sum]
    _ = ∑ i ∈ w.support, e.inv (DirectSum.of (fun i => Z i) i (w i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [he, ← ConcreteCategory.comp_apply, ← U.map_comp,
        ι_coproductSubsetProjector]
      simp only [Finset.mem_coe, ite_eq_left hi]
    _ = v := hvsum.symm

end

end Submission.Lib.HS304SheafCharacters
