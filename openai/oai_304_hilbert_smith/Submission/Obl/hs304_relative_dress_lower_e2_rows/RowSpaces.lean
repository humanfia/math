/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/RowSpaces.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Mathlib

/-!
The spaces of maps with constant projection used in the horizontal rows of
the Dress construction. Evaluation is a homotopy equivalence whenever the
source contracts to the evaluation point.
-/

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open ContinuousMap

universe u v w

variable {A : Type u} {E : Type v} {B : Type w}
  [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace B]

/-- Maps out of `A` whose projection under `p` is constant. -/
abbrev RowSpace (p : C(E, B)) (a₀ : A) :=
  {f : C(A, E) // ∀ a, p (f a) = p (f a₀)}

/-- Evaluation on a horizontal row space. -/
def rowEval (p : C(E, B)) (a₀ : A) : C(RowSpace p a₀, E) where
  toFun f := f.val a₀
  continuous_toFun := (continuous_eval_const a₀).comp continuous_subtype_val

/-- Constant maps embed the total space into each horizontal row space. -/
def rowConst (p : C(E, B)) (a₀ : A) : C(E, RowSpace p a₀) where
  toFun e := ⟨ContinuousMap.const A e, fun _ => rfl⟩
  continuous_toFun := ContinuousMap.continuous_const'.subtype_mk _

@[simp]
theorem rowEval_const (p : C(E, B)) (a₀ : A) (e : E) :
    rowEval p a₀ (rowConst p a₀ e) = e := rfl

/-- Restricting a map along a contraction gives the horizontal row homotopy. -/
def rowContraction [LocallyCompactSpace A] (p : C(E, B)) (a₀ : A)
    (h : (ContinuousMap.id A).Homotopy (ContinuousMap.const A a₀)) :
    (ContinuousMap.id (RowSpace p a₀)).Homotopy ((rowConst p a₀).comp (rowEval p a₀)) where
  toFun tf :=
    ⟨tf.2.val.comp (h.curry tf.1), fun a =>
      (tf.2.property (h (tf.1, a))).trans (tf.2.property (h (tf.1, a₀))).symm⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_subtype_val.comp continuous_fst.snd).eval
      (h.continuous.comp (continuous_fst.fst.prodMk continuous_snd))
  map_zero_left f := by
    apply Subtype.ext
    ext a
    simp
  map_one_left f := by
    apply Subtype.ext
    ext a
    simp [rowConst, rowEval]

/-- Horizontal row evaluation is a homotopy equivalence, with constant maps
as its specified inverse. -/
def rowHomotopyEquiv [LocallyCompactSpace A] (p : C(E, B)) (a₀ : A)
    (h : (ContinuousMap.id A).Homotopy (ContinuousMap.const A a₀)) :
    RowSpace p a₀ ≃ₕ E where
  toFun := rowEval p a₀
  invFun := rowConst p a₀
  left_inv := ⟨(rowContraction p a₀ h).symm⟩
  right_inv := by
    convert Homotopic.refl (ContinuousMap.id E)
    ext
    rfl

/-- Projection of horizontal row spaces is postcomposition with `p`. -/
def rowProjection (p : C(E, B)) (a₀ : A) :
    C(RowSpace p a₀, RowSpace (ContinuousMap.id B) a₀) where
  toFun f := ⟨p.comp f.val, f.property⟩
  continuous_toFun := ((ContinuousMap.continuous_postcomp p).comp
    continuous_subtype_val).subtype_mk _

/-- Row evaluation identifies the actual row map with the original `p`. -/
theorem rowProjection_eval (p : C(E, B)) (a₀ : A) :
    (rowEval (ContinuousMap.id B) a₀).comp (rowProjection p a₀) =
      p.comp (rowEval p a₀) := rfl

/-- For the identity projection, a constant-projection map is literally
constant, so evaluation is a homeomorphism. -/
def rowIdentityHomeomorph (a₀ : A) : RowSpace (ContinuousMap.id B) a₀ ≃ₜ B where
  toFun := rowEval (ContinuousMap.id B) a₀
  invFun := rowConst (ContinuousMap.id B) a₀
  left_inv f := by
    apply Subtype.ext
    ext a
    exact (f.property a).symm
  right_inv _ := rfl
  continuous_toFun := (rowEval (ContinuousMap.id B) a₀).continuous
  continuous_invFun := (rowConst (ContinuousMap.id B) a₀).continuous

end Submission.Obl.hs304_relative_dress_lower_e2_rows
