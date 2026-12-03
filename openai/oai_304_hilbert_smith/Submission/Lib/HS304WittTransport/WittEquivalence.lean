-- Adapted from: here:o028
-- Original transport development by o028 session x0121; the existing inverse,
-- reflection, class-representation and form APIs are imported from accepted libraries.
import Submission.Lib.HS304PointMiddle.InverseDualityFunctor
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt
import Submission.Lib.HS304FiniteCoefficientForms.LagrangianReflection
import Submission.Lib.HS304SignatureAlgebra.WittIsometry
import Submission.Lib.HS304WittKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304WittTransport

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304SignatureAlgebra

noncomputable section

variable {C B : Type*} [Category* C] [Category* B]
  [Preadditive C] [Preadditive B] [HasShift C ℤ] [HasShift B ℤ]
  [HasZeroObject C] [HasZeroObject B]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated C] [Pretriangulated B]
  [HasBinaryBiproducts C] [HasBinaryBiproducts B]
  {D : Duality C} {E : Duality B}
  (F : ExactDualityFunctor D E) [F.functor.IsEquivalence]

local instance : (categoricalFunctor F.toDualityFunctor).functor.IsEquivalence := by
  change F.functor.IsEquivalence
  infer_instance

/-- The accepted inverse duality functor lifts the actual target pairing. -/
def inverseNativeForm (A : E.Form) : D.Form :=
  nativeForm ((Submission.Lib.HS304PointMiddle.inverseDualityFunctor
    (categoricalFunctor F.toDualityFunctor)).mapForm (categoricalForm A))

/-- The accepted counit comparison is an isometry of the original native forms. -/
def inverseNativeFormIsometry (A : E.Form) :
    (F.mapForm (inverseNativeForm F A)).Isometry A := by
  let e := Submission.Lib.HS304PointMiddle.inverseDualityCounitFormIsometry
    (categoricalFunctor F.toDualityFunctor) (categoricalForm A)
  exact ⟨e.iso, e.preserves⟩

/-- Essential surjectivity supplies the lagrangian object needed by the accepted reflection API. -/
theorem inverseImage_neutral (A : D.Form) (h : (F.mapForm A).IsNeutral) :
    A.IsNeutral := by
  obtain ⟨L⟩ := h
  exact Submission.Lib.HS304FiniteCoefficientForms.neutral_of_lagrangian_isomorphic_to_image
    F A L (F.functor.objPreimage L.obj) (F.functor.objObjPreimageIso L.obj)

/-- An actual duality equivalence is onto on the actual integral Witt quotient. -/
theorem nativeWittMap_surjective_of_equivalence :
    Function.Surjective (nativeMapWittGroup F) := by
  intro x
  obtain ⟨A, rfl⟩ := Submission.Lib.HS304WittKernel.wittClass_surjective E x
  refine ⟨wittClass D (inverseNativeForm F A), ?_⟩
  rw [nativeMapWittGroup_class]
  exact nativeWittClass_isometry E (inverseNativeFormIsometry F A)

/-- Stable neutrality in the target, together with actual reflection of lagrangians,
gives injectivity without choosing any shift structure on the inverse functor. -/
theorem nativeWittMap_injective_of_stable
    (hstable : ∀ A : E.Form, wittClass E A = 0 →
      ∃ N Q : E.Form, N.IsNeutral ∧ Q.IsNeutral ∧ A.IsOrthogonalSum N Q) :
    Function.Injective (nativeMapWittGroup F) := by
  have hzero : ∀ x : WittGroup D, nativeMapWittGroup F x = 0 → x = 0 := by
    intro x hx
    obtain ⟨A, rfl⟩ := Submission.Lib.HS304WittKernel.wittClass_surjective D x
    rw [nativeMapWittGroup_class] at hx
    obtain ⟨N, Q, ⟨LN⟩, ⟨LQ⟩, horth⟩ := hstable (F.mapForm A) hx
    let N₀ := inverseNativeForm F N
    let Q₀ := inverseNativeForm F Q
    let eN : (F.mapForm N₀).Isometry N := inverseNativeFormIsometry F N
    let eQ : (F.mapForm Q₀).Isometry Q := inverseNativeFormIsometry F Q
    have hN : N₀.IsNeutral := inverseImage_neutral F N₀
      ⟨lagrangianOfIsometry (isometrySymm eN) LN⟩
    have hQ : Q₀.IsNeutral := inverseImage_neutral F Q₀
      ⟨lagrangianOfIsometry (isometrySymm eQ) LQ⟩
    let e := isometryTrans eQ (isometryTrans (isometryOfIsOrthogonalSum horth)
      (isometrySymm (isometryOrthSum (isometryRefl (F.mapForm A)) eN)))
    have ht : (F.mapForm A).IsOrthogonalSum (F.mapForm N₀) (F.mapForm Q₀) :=
      ⟨e.iso, e.preserves⟩
    have hs : A.IsOrthogonalSum N₀ Q₀ :=
      nativeReflectOrthogonal F.toDualityFunctor F.additive ht
    have he := nativeWittClass_orthogonal D hs
    rw [nativeWittClass_neutral D hN, nativeWittClass_neutral D hQ, add_zero] at he
    exact he.symm
  intro x y hxy
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hxy, sub_self]

/-- The equivalence uses the prescribed integral Witt class map. -/
def nativeWittEquivOfStable
    (hstable : ∀ A : E.Form, wittClass E A = 0 →
      ∃ N Q : E.Form, N.IsNeutral ∧ Q.IsNeutral ∧ A.IsOrthogonalSum N Q) :
    WittGroup D ≃+ WittGroup E :=
  AddEquiv.ofBijective (nativeMapWittGroup F)
    ⟨nativeWittMap_injective_of_stable F hstable,
      nativeWittMap_surjective_of_equivalence F⟩

@[simp] theorem nativeWittEquivOfStable_class
    (hstable : ∀ A : E.Form, wittClass E A = 0 →
      ∃ N Q : E.Form, N.IsNeutral ∧ Q.IsNeutral ∧ A.IsOrthogonalSum N Q)
    (A : D.Form) :
    nativeWittEquivOfStable F hstable (wittClass D A) = wittClass E (F.mapForm A) := rfl

end
end Submission.Lib.HS304WittTransport
