import Submission.Obl.hs304_test_witt_localization.ContractibleWitt

set_option autoImplicit false

namespace Submission.Obl.hs304_test_witt_localization

open CategoryTheory CategoryTheory.Limits Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance assemblyDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance assemblyTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

/-- The fixed exactness input, with exactly the original quotient data. -/
def QuotientWittExactness {j : ℕ} (T : Geometry j) : Prop :=
  ∀ (X U : TestSpace) (i : C(U.top, X.top)), IsOpenEmbedding i →
  ∀ [_hX : (testObjects X.top).IsTriangulated]
    (C : Type 1) [Category.{1} C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasBinaryBiproducts C]
    (D : Duality C), D.IsExact →
  ∀ (F : ExactDualityFunctor (T.duality X) D),
    F.functor.IsLocalization (openSupport X U i).trW →
  ∀ q : WittGroup (T.duality X) →+ WittGroup D,
    (∀ A : (T.duality X).Form,
      q (wittClass _ A) = wittClass D (F.toDualityFunctor.mapForm A)) →
    Function.Exact (T.wittPush U X i) q

/-- The fixed contractible-open surjectivity input. -/
def QuotientWittSurjectivity {j : ℕ} (T : Geometry j) : Prop :=
  ∀ (X U : TestSpace) (i : C(U.top, X.top)), IsOpenEmbedding i →
  ∀ [_hX : (testObjects X.top).IsTriangulated]
    (C : Type 1) [Category.{1} C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasBinaryBiproducts C]
    (D : Duality C), D.IsExact →
  ∀ (F : ExactDualityFunctor (T.duality X) D),
    F.functor.IsLocalization (openSupport X U i).trW →
  ∀ q : WittGroup (T.duality X) →+ WittGroup D,
    (∀ A : (T.duality X).Form,
      q (wittClass _ A) = wittClass D (F.toDualityFunctor.mapForm A)) →
    Nonempty U.top → ContractibleSpace U.top → Function.Surjective q

/-- Assembly of the two frozen Witt inputs. The point premise and the given
fixed-degree homotopy invariance supply the remaining injectivity.
The assembly follows this obligation's split glue by x0647, commit ed2100c. -/
theorem openWittLocalization_of_quotient_data {j : ℕ} (T : Geometry j)
    (hpoint : Subsingleton (testWittGroup T TestSpace.point))
    (hexact : QuotientWittExactness T) (hsurj : QuotientWittSurjectivity T) :
    OpenWittLocalization T := by
  intro X U i hi C instCat instAdd instShift instZero instShiftAdd instTri instBiprods
    D hD F hF q hq
  have hex := hexact X U i hi C D hD F hF q hq
  refine ⟨hex, ?_⟩
  intro hnonempty hcontractible
  have := hcontractible
  exact ⟨localization_injective_of_exact T hpoint X U i q hex,
    hsurj X U i hi C D hD F hF q hq hnonempty hcontractible⟩

end
end Submission.Obl.hs304_test_witt_localization
