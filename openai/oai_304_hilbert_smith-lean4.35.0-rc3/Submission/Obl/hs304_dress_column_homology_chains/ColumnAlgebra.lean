import Mathlib
import Submission.Obl.hs304_doldkan_homology_sequential_colimits.ExactColimits

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_dress_column_homology_chains

noncomputable section

universe v u v' u'

section CoproductCoordinates

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- A coproduct remains a coproduct after applying a coproduct-preserving functor
and choosing coordinates on each of its summands. -/
def coproductCoordinatesIsColimit {I : Type} (F : C ⥤ D) (K : I → C)
    [PreservesColimit (Discrete.functor K) F] {L : C}
    (ι : ∀ i, K i ⟶ L) (hι : IsColimit (Cofan.mk L ι))
    (M : D) (e : ∀ i, F.obj (K i) ≅ M) :
    IsColimit (Cofan.mk (F.obj L) (fun i ↦ (e i).inv ≫ F.map (ι i))) := by
  let h := isColimitCofanMkObjOfIsColimit F K ι hι
  refine Cofan.IsColimit.mk _
    (fun s ↦ Cofan.IsColimit.desc h (fun i ↦ (e i).hom ≫ s.inj i)) ?_ ?_
  · intro s i
    simpa using congrArg (fun k ↦ (e i).inv ≫ k)
      (Cofan.IsColimit.fac h (fun j ↦ (e j).hom ≫ s.inj j) i)
  · intro s m hm
    apply Cofan.IsColimit.hom_ext h
    intro i
    rw [Cofan.IsColimit.fac]
    apply (cancel_epi (e i).inv).1
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, cofan_mk_inj] using hm i

variable [HasCoproducts.{0} D]

/-- Natural coproduct coordinates identify a simplicial object with the free
simplicial object on its indexing simplicial set. -/
def simplicialCoproductIso (A : SSet.{0}) (T : SimplicialObject D) (M : D)
    (ι : ∀ n, A.obj n → (M ⟶ T.obj n))
    (hι : ∀ n, IsColimit (Cofan.mk (T.obj n) (ι n)))
    (hmap : ∀ {n m} (g : n ⟶ m) (a : A.obj n),
      ι n a ≫ T.map g = ι m (A.map g a)) :
    A ⋙ sigmaConst.obj M ≅ T := by
  let κ (n : SimplexCategoryᵒᵖ) :
      (A ⋙ sigmaConst.obj M).obj n ⟶ T.obj n := Sigma.desc (ι n)
  have hκ (n : SimplexCategoryᵒᵖ) : IsIso (κ n) :=
    (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).1 ⟨hι n⟩
  letI (n : SimplexCategoryᵒᵖ) : IsIso (κ n) := hκ n
  refine NatIso.ofComponents (fun n ↦ asIso (κ n)) ?_
  intro n m g
  apply Sigma.hom_ext
  intro a
  dsimp only [κ, Functor.comp_map, sigmaConst_obj_map, asIso_hom]
  simp only [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_comp_desc,
    Sigma.ι_comp_desc_assoc]
  exact (hmap g a).symm

/-- Coordinates on the summands of a natural coproduct decomposition give
a constant-coefficient simplicial object whenever every transition preserves
those coordinates. -/
def simplicialCoproductCoordinatesIso (A : SSet.{0}) (T : SimplicialObject D)
    (K : ∀ n, A.obj n → D) (ι : ∀ n a, K n a ⟶ T.obj n)
    (hι : ∀ n, IsColimit (Cofan.mk (T.obj n) (ι n)))
    (M : D) (e : ∀ n a, K n a ≅ M)
    (r : ∀ {n m} (g : n ⟶ m) (a : A.obj n), K n a ⟶ K m (A.map g a))
    (hr : ∀ {n m} (g : n ⟶ m) (a : A.obj n),
      ι n a ≫ T.map g = r g a ≫ ι m (A.map g a))
    (he : ∀ {n m} (g : n ⟶ m) (a : A.obj n),
      r g a ≫ (e m (A.map g a)).hom = (e n a).hom) :
    T ≅ A ⋙ sigmaConst.obj M := by
  let κ (n : SimplexCategoryᵒᵖ) (a : A.obj n) := (e n a).inv ≫ ι n a
  have hκ (n : SimplexCategoryᵒᵖ) : IsColimit (Cofan.mk (T.obj n) (κ n)) :=
    coproductCoordinatesIsColimit (𝟭 D) (K n) (ι n) (hι n) M (e n)
  refine (simplicialCoproductIso A T M κ hκ ?_).symm
  intro n m g a
  dsimp only [κ]
  rw [Category.assoc, hr g a, ← Category.assoc]
  congr 1
  apply (cancel_mono (e m (A.map g a)).hom).1
  rw [Category.assoc, he g a]
  simp

end CoproductCoordinates

/-- Integral chain homology commutes with all small coproducts. The exact-colimit
argument is imported from the accepted sequential-colimit obligation. -/
local instance homology_preservesCoproducts (I : Type) (q : ℕ) :
    PreservesColimitsOfShape (Discrete I)
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q) :=
  hs304_doldkan_homology_sequential_colimits.complexHomologyPreservesColimits _ _

end

end Submission.Obl.hs304_dress_column_homology_chains
