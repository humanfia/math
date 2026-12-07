import Mathlib

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace Submission.Obl.dsol_gen_free_resolution

local instance : HasColimitsOfSize.{0, 0} LightCondAb :=
  Sheaf.instHasColimitsOfSize

local instance {J : Type} [SmallCategory J] (F : J ⥤ LightCondAb) : HasColimit F := by
  let : HasColimitsOfShape J LightCondAb := HasColimitsOfSize.has_colimits_of_shape J
  exact HasColimitsOfShape.has_colimit F

/-- An actual small coproduct of free light profinite objects. -/
def FreeCoproduct (M : LightCondAb) : Prop :=
  ∃ (J : Type) (S : J → LightProfinite.{0})
    (ι : ∀ j, (LightCondensed.free ℤ).obj (S j).toCondensed ⟶ M),
    Nonempty (IsColimit (Cofan.mk M ι))

/-- Free representables corepresent sections. -/
def freeYonedaEquiv (S : LightProfinite.{0}) (M : LightCondAb) :
    ((LightCondensed.free ℤ).obj S.toCondensed ⟶ M) ≃ M.obj.obj (op S) :=
  ((LightCondensed.freeForgetAdjunction ℤ).homEquiv _ _).trans
    (coherentTopology LightProfinite).yonedaEquiv

lemma freeYonedaEquiv_comp (S : LightProfinite.{0}) {M N : LightCondAb}
    (f : (LightCondensed.free ℤ).obj S.toCondensed ⟶ M) (g : M ⟶ N) :
    freeYonedaEquiv S N (f ≫ g) = g.hom.app (op S) (freeYonedaEquiv S M f) := rfl

/-- A set of representatives for the essentially small site. -/
abbrev TestObject := SmallModel.{0} LightProfinite.{0}

def testObject (S : TestObject) : LightProfinite.{0} :=
  (equivSmallModel LightProfinite).inverse.obj S

/-- The free cover is indexed by a small site object and one of its sections. -/
abbrev CoverIndex (M : LightCondAb) := Σ S : TestObject, M.obj.obj (op (testObject S))

def coverFamily (M : LightCondAb) (j : CoverIndex M) : LightCondAb :=
  (LightCondensed.free ℤ).obj (testObject j.1).toCondensed

def freeCover (M : LightCondAb) : LightCondAb := ∐ coverFamily M

def freeCoverπ (M : LightCondAb) : freeCover M ⟶ M :=
  Limits.Sigma.desc (fun j : CoverIndex M ↦ (freeYonedaEquiv (testObject j.1) M).symm j.2)

lemma freeCoverπ_epi (M : LightCondAb) : Epi (freeCoverπ M) where
  left_cancellation {N} f g h := by
    apply (LightCondensed.equivSmall (ModuleCat ℤ)).functor.map_injective
    apply Sheaf.hom_ext
    ext S x
    change M.obj.obj (op (testObject S.unop)) at x
    change f.hom.app (op (testObject S.unop)) x = g.hom.app (op (testObject S.unop)) x
    have h' := congrArg (fun k ↦ Sigma.ι (coverFamily M) ⟨S.unop, x⟩ ≫ k) h
    change (Sigma.ι (coverFamily M) ⟨S.unop, x⟩ ≫ freeCoverπ M) ≫ f =
      (Sigma.ι (coverFamily M) ⟨S.unop, x⟩ ≫ freeCoverπ M) ≫ g at h'
    have hj (j : CoverIndex M) : Sigma.ι (coverFamily M) j ≫ freeCoverπ M =
        (freeYonedaEquiv (testObject j.1) M).symm j.2 :=
      Limits.Sigma.ι_comp_desc _ _
    rw [hj] at h'
    have h'' := congrArg (freeYonedaEquiv (testObject S.unop) N) h'
    simpa only [freeYonedaEquiv_comp, Equiv.apply_symm_apply] using h''

lemma freeCover_freeCoproduct (M : LightCondAb) : FreeCoproduct (freeCover M) :=
  ⟨CoverIndex M, fun j ↦ testObject j.1, Sigma.ι (coverFamily M),
    ⟨coproductIsCoproduct _⟩⟩

lemma FreeCoproduct.of_iso {M N : LightCondAb} (hM : FreeCoproduct M) (e : M ≅ N) :
    FreeCoproduct N := by
  obtain ⟨J, S, ι, ⟨hι⟩⟩ := hM
  refine ⟨J, S, fun j ↦ ι j ≫ e.hom, ⟨?_⟩⟩
  exact IsColimit.ofIsoColimit hι (Cocone.ext e)

lemma freeCoproduct_of_isZero {M : LightCondAb} (hM : IsZero M) : FreeCoproduct M := by
  refine ⟨PEmpty, PEmpty.elim, fun j ↦ j.elim, ⟨?_⟩⟩
  exact Cofan.IsColimit.mk _ (fun s ↦ hM.isInitial.to s.pt)
    (fun s j ↦ j.elim) (fun s m h ↦ hM.eq_of_src _ _)

end Submission.Obl.dsol_gen_free_resolution
