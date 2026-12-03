import Submission.Obl.hs304_semialgebraic_finite_signature.FiniteDiagrams
import Submission.Obl.hs304_semialgebraic_finite_signature.Stalks

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_semialgebraic_finite_signature

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance middleTestsDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance middleTestsTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

variable {j : ℕ} {T : Geometry j}

/-- Extend a middle signature arbitrarily to forms outside its domain. -/
def partialMiddleSignature
    {H : TestCategory (TestSpace.sphere (2 * j + 3)).top ⥤ ModuleCat.{0} ℝ}
    {P : ObjectProperty (TestCategory (TestSpace.sphere (2 * j + 3)).top)}
    (M : MiddleDualityData (T.duality (TestSpace.sphere (2 * j + 3))) H P) :
    SemialgebraicForm T → ℤ := by
  classical
  exact fun A => if hA : P A.val.obj then M.signature A.val hA else 0

theorem partialMiddleSignature_of_mem
    {H : TestCategory (TestSpace.sphere (2 * j + 3)).top ⥤ ModuleCat.{0} ℝ}
    {P : ObjectProperty (TestCategory (TestSpace.sphere (2 * j + 3)).top)}
    (M : MiddleDualityData (T.duality (TestSpace.sphere (2 * j + 3))) H P)
    (A : SemialgebraicForm T) (hA : P A.val.obj) :
    partialMiddleSignature M A = M.signature A.val hA := by
  classical
  simp only [partialMiddleSignature, dite_eq_left hA]

theorem partialMiddleSignature_laws
    {H : TestCategory (TestSpace.sphere (2 * j + 3)).top ⥤ ModuleCat.{0} ℝ}
    [H.IsHomological]
    {P : ObjectProperty (TestCategory (TestSpace.sphere (2 * j + 3)).top)}
    (M : MiddleDualityData (T.duality (TestSpace.sphere (2 * j + 3))) H P)
    (O : Finset (TestCategory (TestSpace.sphere (2 * j + 3)).top))
    (hO : ∀ A ∈ O, P A) : SignatureLawsOn O (partialMiddleSignature M) where
  isometry A B hA hB e := by
    rw [partialMiddleSignature_of_mem M A (hO _ hA),
      partialMiddleSignature_of_mem M B (hO _ hB)]
    exact M.signature_isometry A.val B.val (hO _ hA) (hO _ hB) e
  orthogonal A B E hA hB hE e := by
    rw [partialMiddleSignature_of_mem M E (hO _ hE),
      partialMiddleSignature_of_mem M A (hO _ hA),
      partialMiddleSignature_of_mem M B (hO _ hB)]
    exact M.signature_orthogonal A.val B.val E.val (hO _ hA) (hO _ hB) (hO _ hE) e
  opposite A B hA hB e := by
    rw [partialMiddleSignature_of_mem M A (hO _ hA),
      partialMiddleSignature_of_mem M B (hO _ hB)]
    exact M.signature_opposite A.val B.val (hO _ hA) (hO _ hB) e
  neutral A L _ hA hL := by
    rw [partialMiddleSignature_of_mem M A (hO _ hA)]
    exact M.signature_neutral A.val (hO _ hA) L (hO _ hL)

/-- The remaining geometric existence statement is about the actual
degree-zero stalk functor on the original category. The collection may
depend on the finite list, and no numerical signature is assumed. -/
def FiniteStalkDuality (T : Geometry j) : Prop :=
  ∀ O : Finset (TestCategory (TestSpace.sphere (2 * j + 3)).top),
    (∀ A ∈ O, IsSemialgebraicObject T A) →
    ∃ (x : (TestSpace.sphere (2 * j + 3)).top)
      (P : ObjectProperty (TestCategory (TestSpace.sphere (2 * j + 3)).top)),
      (∀ A ∈ O, P A) ∧
      Nonempty (MiddleDualityData (T.duality (TestSpace.sphere (2 * j + 3)))
        (middleStalkFunctor (TestSpace.sphere (2 * j + 3)).top x) P)

theorem finiteObjectSignatures_of_finiteStalkDuality
    (h : SemialgebraicDuality T) (hgeom : FiniteStalkDuality T) :
    FiniteObjectSignatures T h := by
  intro O hu hO
  obtain ⟨x, P, hP, ⟨M⟩⟩ := hgeom O hO
  let := middleStalkFunctor_homological (TestSpace.sphere (2 * j + 3)).top x
  refine ⟨partialMiddleSignature M, ?_, partialMiddleSignature_laws M O hP⟩
  rw [partialMiddleSignature_of_mem M (semialgebraicUnitForm T h) (hP _ hu)]
  exact M.signature_line T.orientation (hP _ hu) (orientation_middle_finrank T x)

theorem finiteSignatureTests_of_finiteStalkDuality
    (h : SemialgebraicDuality T) (hgeom : FiniteStalkDuality T) :
    FiniteSignatureTests T h :=
  finiteSignatureTests_of_finiteObjectSignatures h
    (finiteObjectSignatures_of_finiteStalkDuality h hgeom)

end

end Submission.Obl.hs304_semialgebraic_finite_signature
