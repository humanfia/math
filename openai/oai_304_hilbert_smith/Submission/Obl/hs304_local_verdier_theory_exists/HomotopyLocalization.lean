import Mathlib.Algebra.Homology.HomotopyCategory.Plus

/-! The native quotient on all integer cochain complexes is a localization. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C]

/-- The unbounded analogue of Mathlib's localization of the bounded-below
homotopy quotient. The proof uses the actual mapping cylinder. -/
theorem homotopyQuotient_isLocalization :
    (HomotopyCategory.quotient C (.up ℤ)).IsLocalization
      (homotopyEquivalences C (.up ℤ)) := by
  apply Functor.isLocalization_of_essSurj_of_full_of_exists_cylinders
    (HomotopyCategory.quotient C (.up ℤ)) (homotopyEquivalences C (.up ℤ))
  · intro K L f hf
    simpa [← HomotopyCategory.inverseImage_quotient_isomorphisms] using hf
  · intro K L f₀ f₁ hf
    have h := HomotopyCategory.homotopyOfEq f₀ f₁ hf
    exact ⟨K.precylinder, { h := cylinder.desc _ _ h },
      ⟨cylinder.homotopyEquiv _ (fun n ↦ ⟨n - 1, by simp⟩), rfl⟩⟩

end Submission.Obl.hs304_local_verdier_theory_exists
