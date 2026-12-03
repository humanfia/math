import Submission.Lib.HS304SheafWitt.Forms
import Mathlib.CategoryTheory.Functor.FullyFaithful

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_test_witt_localization

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

variable {C B : Type*} [Category* C] [Category* B]
    [Preadditive C] [Preadditive B] [HasShift C ℤ] [HasShift B ℤ]
    {D : Duality C} {E : Duality B}

/-- Pull a form back along an isomorphism of its underlying object. -/
def transportNativeForm (A : E.Form) {X : B} (e : X ≅ A.obj) : E.Form where
  obj := X
  pairing := e ≪≫ A.pairing ≪≫ E.functor.mapIso e.op
  symmetric := by
    change e.hom ≫ A.pairing.hom ≫ E.map e.hom =
      (E.eta X).hom ≫ E.map (e.hom ≫ A.pairing.hom ≫ E.map e.hom)
    have hn : e.hom ≫ (E.eta A.obj).hom =
        (E.eta X).hom ≫ E.map (E.map e.hom) :=
      E.bidual.hom.naturality e.hom
    calc
      _ = e.hom ≫ ((E.eta A.obj).hom ≫ E.map A.pairing.hom) ≫ E.map e.hom := by
        rw [← A.symmetric]
      _ = (e.hom ≫ (E.eta A.obj).hom) ≫ E.map A.pairing.hom ≫ E.map e.hom := by
        simp only [Category.assoc]
      _ = _ := by rw [hn, E.map_comp, E.map_comp]; simp only [Category.assoc]

/-- A full faithful duality functor lifts a form on an object in its image. -/
def liftNativeForm (F : DualityFunctor D E) [F.functor.Full] [F.functor.Faithful]
    (X : C) (A : E.Form) (e : F.functor.obj X ≅ A.obj) : D.Form :=
  let P := transportNativeForm A e
  let b : X ≅ D.obj X := F.functor.preimageIso (P.pairing ≪≫ (F.compare X).symm)
  { obj := X
    pairing := b
    symmetric := by
      have hb : F.functor.map b.hom ≫ (F.compare X).hom = P.pairing.hom := by
        change F.functor.map (F.functor.preimage (P.pairing ≪≫ (F.compare X).symm).hom) ≫
          (F.compare X).hom = P.pairing.hom
        rw [F.functor.map_preimage]
        change (P.pairing.hom ≫ (F.compare X).inv) ≫ (F.compare X).hom = P.pairing.hom
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      apply F.functor.map_injective
      apply (cancel_mono (F.compare X).hom).mp
      rw [hb]
      calc
        _ = (E.eta (F.functor.obj X)).hom ≫ E.map P.pairing.hom := by
          exact P.symmetric
        _ = (E.eta (F.functor.obj X)).hom ≫
            E.map (F.functor.map b.hom ≫ (F.compare X).hom) := by rw [hb]
        _ = (F.functor.map (D.eta X).hom ≫ (F.compare (D.obj X)).hom) ≫
            E.map (F.functor.map b.hom) := by
          rw [E.map_comp, F.coherent]
          simp only [Category.assoc]
        _ = F.functor.map ((D.eta X).hom ≫ D.map b.hom) ≫ (F.compare X).hom := by
          simp only [F.functor.map_comp, Category.assoc]
          rw [F.naturality b.hom] }

/-- The lift recovers the original actual form, up to the chosen isometry. -/
def liftNativeForm_isometry (F : DualityFunctor D E) [F.functor.Full] [F.functor.Faithful]
    (X : C) (A : E.Form) (e : F.functor.obj X ≅ A.obj) :
    (F.mapForm (liftNativeForm F X A e)).Isometry A where
  iso := e
  preserves := by
    change e.hom ≫ A.pairing.hom ≫ E.map e.hom =
      F.functor.map (liftNativeForm F X A e).pairing.hom ≫ (F.compare X).hom
    change e.hom ≫ A.pairing.hom ≫ E.map e.hom =
      F.functor.map (F.functor.preimage
        ((transportNativeForm A e).pairing ≪≫ (F.compare X).symm).hom) ≫ (F.compare X).hom
    rw [F.functor.map_preimage]
    change e.hom ≫ A.pairing.hom ≫ E.map e.hom =
      ((e.hom ≫ A.pairing.hom ≫ E.map e.hom) ≫ (F.compare X).inv) ≫ (F.compare X).hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

section Witt

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasBinaryBiproducts C]
    [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
    [Pretriangulated B] [HasBinaryBiproducts B]

theorem nativeWittClass_isometry {A A' : E.Form} (e : A.Isometry A') :
    wittClass E A = wittClass E A' := by
  apply sub_eq_zero.mp
  change QuotientAddGroup.mk' (wittRelations E) (FreeAbelianGroup.of A) -
    QuotientAddGroup.mk' (wittRelations E) (FreeAbelianGroup.of A') = 0
  rw [← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure (WittRelation.isometry A A' e))

/-- A homomorphism into the literal native Witt presentation is surjective
as soon as its image contains all actual form classes. -/
theorem nativeWitt_surjective_of_classes {G : Type*} [AddCommGroup G]
    (q : G →+ WittGroup E) (h : ∀ A : E.Form, wittClass E A ∈ q.range) :
    Function.Surjective q := by
  intro x
  change x ∈ q.range
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (wittRelations E) x
  induction z using FreeAbelianGroup.induction_on with
  | zero => simpa only [map_zero] using q.range.zero_mem
  | of A => exact h A
  | neg A ih => simpa only [map_neg] using q.range.neg_mem ih
  | add z w hz hw => simpa only [map_add] using q.range.add_mem hz hw

/-- Full, faithful and essentially surjective duality functors give
surjective native Witt homomorphisms on their specified form classes. -/
theorem nativeWitt_surjective_of_equivalence (F : DualityFunctor D E)
    [F.functor.Full] [F.functor.Faithful] [F.functor.EssSurj]
    (q : WittGroup D →+ WittGroup E)
    (hq : ∀ A : D.Form, q (wittClass D A) = wittClass E (F.mapForm A)) :
    Function.Surjective q := by
  apply nativeWitt_surjective_of_classes q
  intro A
  obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := F.functor) A.obj
  refine ⟨wittClass D (liftNativeForm F X A e), ?_⟩
  rw [hq]
  exact nativeWittClass_isometry (liftNativeForm_isometry F X A e)

end Witt

end
end Submission.Obl.hs304_test_witt_localization
