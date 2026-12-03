import Submission.Obl.hs304_local_verdier_theory_exists.MirrorFunctorNativeShift
import Submission.Obl.hs304_local_verdier_theory_exists.RestrictedComparisonShift
import Submission.Obl.hs304_local_verdier_theory_exists.NormalizedCoefficientExact
import Submission.Obl.hs304_local_verdier_theory_exists.QuotientOperationShift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
    [HasDerivedCategory C] [HasDerivedCategory B]
    (P : ObjectProperty C) (Q : ObjectProperty B)
    [HasZeroObject P.FullSubcategory] [HasBinaryBiproducts P.FullSubcategory]
    [HasZeroObject Q.FullSubcategory] [HasBinaryBiproducts Q.FullSubcategory]
    (D : Biduality P.FullSubcategory) (E : Biduality Q.FullSubcategory)
    [D.functor.Additive] [E.functor.Additive]
    (F : BidualityFunctor D E) [F.functor.Additive] (j : ℕ)
    (hD : ∀ K : (boundedCoefficientModels P).FullSubcategory,
      boundedCoefficientModels P ((oddNormalizedHomotopyBiduality D j).obj K.obj))
    (hE : ∀ K : (boundedCoefficientModels Q).FullSubcategory,
      boundedCoefficientModels Q ((oddNormalizedHomotopyBiduality E j).obj K.obj))
    (hF : ∀ K : (boundedCoefficientModels P).FullSubcategory,
      boundedCoefficientModels Q ((F.functor.mapHomotopyCategory (.up ℤ)).obj K.obj))

local instance normalizedComparisonModelsStableP :
    (boundedCoefficientModels P).IsStableUnderShift ℤ := boundedCoefficientModels_shiftStable P
local instance normalizedComparisonModelsStableQ :
    (boundedCoefficientModels Q).IsStableUnderShift ℤ := boundedCoefficientModels_shiftStable Q

/-- Normalized comparison packets use the same covariance as the ordinary
bounded model operation. -/
abbrev normalizedCoefficientModelsFunctorCommShift :
    ((oddNormalizedHomotopyBidualityFunctor F j).restrict
      (boundedCoefficientModels P) (boundedCoefficientModels Q) hD hE hF).functor.CommShift ℤ :=
  boundedCoefficientOperationCommShift P Q F.functor hF

/-- The specified signed native pairing comparison restricts to bounded
cohomology with exactly the normalized weak-duality shift data. -/
theorem normalizedCoefficientModelsFunctor_comparison_commShift :
    letI : (restrictedBiduality (oddNormalizedHomotopyBiduality D j)
        (boundedCoefficientModels P) hD).functor.CommShift ℤ :=
      normalizedCoefficientModelsCommShift P D j hD
    letI : (restrictedBiduality (oddNormalizedHomotopyBiduality E j)
        (boundedCoefficientModels Q) hE).functor.CommShift ℤ :=
      normalizedCoefficientModelsCommShift Q E j hE
    letI := normalizedCoefficientModelsFunctorCommShift P Q D E F j hD hE hF
    NatTrans.CommShift ((oddNormalizedHomotopyBidualityFunctor F j).restrict
      (boundedCoefficientModels P) (boundedCoefficientModels Q) hD hE hF).comparison.hom ℤ := by
  letI : (oddNormalizedHomotopyBiduality D j).functor.CommShift ℤ :=
    oddNormalizedNativeHomotopyCommShift D j
  letI : (oddNormalizedHomotopyBiduality E j).functor.CommShift ℤ :=
    oddNormalizedNativeHomotopyCommShift E j
  letI : (oddNormalizedHomotopyBidualityFunctor F j).functor.CommShift ℤ :=
    mirrorHomotopyBidualityFunctorCommShift F (2 * j + 3 : ℤ) ⟨j + 1, by omega⟩
  letI : NatTrans.CommShift (oddNormalizedHomotopyBidualityFunctor F j).comparison.hom ℤ :=
    oddNormalizedHomotopyBidualityFunctor_comparison_native_commShift F j
  exact restrictedComparison_commShift (boundedCoefficientModels P)
    (boundedCoefficientModels Q) hD hE (oddNormalizedHomotopyBidualityFunctor F j) hF

end
end Submission.Obl.hs304_local_verdier_theory_exists
