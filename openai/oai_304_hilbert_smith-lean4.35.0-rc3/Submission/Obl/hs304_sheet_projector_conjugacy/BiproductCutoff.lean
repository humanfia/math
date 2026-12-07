import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

set_option autoImplicit false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits

/-- After an additive functor, a finite cutoff sum recovers the original
object wherever precisely one cutoff survives and that cutoff map is invertible. -/
theorem map_biproduct_desc_isIso_of_single_survivor
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {ι : Type} [Fintype ι]
    (B : ι → C) [HasBiproduct B] {A : C} (s : ∀ i, B i ⟶ A) (i : ι)
    [IsIso (F.map (s i))] (hz : ∀ j : ι, j ≠ i → IsZero (F.obj (B j))) :
    IsIso (F.map (biproduct.desc s)) := by
  classical
  have htotal : F.map (biproduct.π B i) ≫ F.map (biproduct.ι B i) =
      𝟙 (F.obj (⨁ B)) := by
    calc
      _ = ∑ j : ι, F.map (biproduct.π B j) ≫ F.map (biproduct.ι B j) := by
        symm
        apply Finset.sum_eq_single i
        · intro j hj hji
          rw [show F.map (biproduct.ι B j) = 0 from (hz j hji).eq_of_src _ _, comp_zero]
        · intro h
          exact (h (Finset.mem_univ i)).elim
      _ = F.map (∑ j : ι, biproduct.π B j ≫ biproduct.ι B j) := by
        simp only [CategoryTheory.Functor.map_sum, CategoryTheory.Functor.map_comp]
      _ = _ := (congrArg F.map (biproduct.total (f := B))).trans (F.map_id _)
  let e : F.obj (B i) ≅ F.obj (⨁ B) := {
    hom := F.map (biproduct.ι B i)
    inv := F.map (biproduct.π B i)
    hom_inv_id := by
      rw [← CategoryTheory.Functor.map_comp, biproduct.ι_π_self,
        CategoryTheory.Functor.map_id]
    inv_hom_id := htotal }
  haveI : IsIso (F.map (biproduct.ι B i)) := e.isIso_hom
  haveI : IsIso (F.map (biproduct.ι B i) ≫ F.map (biproduct.desc s)) := by
    rw [← CategoryTheory.Functor.map_comp, biproduct.ι_desc]
    infer_instance
  exact IsIso.of_isIso_comp_left (F.map (biproduct.ι B i)) _

/-- Composing an invertible cutoff map with a source retraction is split
epimorphic after the functor, with the actual section retained. -/
noncomputable def mapCutoffRetractionSplitEpi {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {A A₀ B : C} (s : B ⟶ A₀) [IsIso (F.map s)]
    (i : A ⟶ A₀) (p : A₀ ⟶ A) (hp : i ≫ p = 𝟙 A) :
    SplitEpi (F.map (s ≫ p)) where
  section_ := F.map i ≫ inv (F.map s)
  id := by
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]
    rw [← CategoryTheory.Functor.map_comp, hp, CategoryTheory.Functor.map_id]

end Submission.Obl.hs304_sheet_projector_conjugacy
