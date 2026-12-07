import Mathlib.AlgebraicTopology.DoldKan.Equivalence
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso

noncomputable abbrev integralModel (n : ℕ) : SimplicialObject AddCommGrpCat.{0} :=
  CategoryTheory.Abelian.DoldKan.Γ.obj
    ((HomologicalComplex.single AddCommGrpCat (ComplexShape.down ℕ) n).obj
      (AddCommGrpCat.of ℤ))

noncomputable abbrev integralModelSet (n : ℕ) : SSet.{0} :=
  integralModel n ⋙ forget AddCommGrpCat

lemma integralModel_isZero_obj_zero (n : ℕ) (hn : 0 < n) :
    IsZero ((integralModel n).obj (op ⦋0⦌)) := by
  change IsZero (∐ fun A : SimplicialObject.Splitting.IndexSet (op ⦋0⦌) =>
    ((HomologicalComplex.single AddCommGrpCat (ComplexShape.down ℕ) n).obj
      (AddCommGrpCat.of ℤ)).X A.1.unop.len)
  rw [IsZero.iff_id_eq_zero]
  apply Sigma.hom_ext
  intro A
  apply (HomologicalComplex.isZero_single_obj_X _ n (AddCommGrpCat.of ℤ)
    A.1.unop.len ?_).eq_of_src
  have hlen : A.1.unop.len = 0 := Nat.eq_zero_of_le_zero (SimplexCategory.len_le_of_epi A.e)
  rw [hlen]
  exact Nat.ne_of_lt hn

lemma integralModelSet_zero_subsingleton (n : ℕ) (hn : 0 < n) :
    Subsingleton ((integralModelSet n).obj (op ⦋0⦌)) :=
  AddCommGrpCat.subsingleton_of_isZero (integralModel_isZero_obj_zero n hn)

lemma integralModelSet_connected (n : ℕ) (hn : 0 < n) :
    (integralModelSet n).IsConnected := by
  haveI := integralModelSet_zero_subsingleton n hn
  have hπ : Subsingleton (SSet.π₀ (integralModelSet n)) :=
    Function.Surjective.subsingleton SSet.π₀.mk_surjective
  haveI := hπ
  exact ⟨⟨0⟩⟩

end Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso
