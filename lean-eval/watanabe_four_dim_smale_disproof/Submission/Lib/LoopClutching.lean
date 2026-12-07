-- Adapted from: here:o014
import Mathlib

/-! # The signed homology map for a family of based loops

In the Mayer–Vietoris sequence of a space clutched by loop multiplication,
the two maps out of the overlap are projection and translation by the clutching family.
-/

namespace Submission.Lib.LoopClutching

noncomputable section

/-- The underlying group of integral singular homology. -/
abbrev H (X : Type) [TopologicalSpace X] (j : ℕ) : Type :=
  ((TopCat.toSSet.obj (TopCat.of X)).homology (ModuleCat.of ℤ ℤ) j : ModuleCat ℤ)

variable {T B : Type} [TopologicalSpace T] [TopologicalSpace B] {y : B}

/-- Left translation on the loop space by a family of loops parametrized by T. -/
def action (τ : C(T, Path y y)) : C(T × Path y y, Path y y) :=
  ⟨fun z ↦ (τ z.1).trans z.2, (τ.continuous.comp continuous_fst).path_trans continuous_snd⟩

/-- Projection on the first homology summand of the cover and negated loop action
on the second. -/
def overlap (τ : C(T, Path y y)) (j : ℕ) :
    H (T × Path y y) j →+ H (Path y y) j × H (Path y y) j :=
  let induced (f : C(T × Path y y, Path y y)) :=
    (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) j).hom.toAddMonoidHom
  (induced ContinuousMap.snd).prod (-(induced (action τ)))

end
end Submission.Lib.LoopClutching
