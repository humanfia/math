import Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar
import Submission.Obl.hs304_rational_additive_bar_natural_formality.ExteriorLine

open CategoryTheory

noncomputable section

namespace Submission.Obl.hs304_rational_additive_bar_natural_formality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The shared rank-one bar comparison, on the native nerve chains. -/
def rationalLineComparison : rationalNerveChains ℚ ⟶ rationalExteriorLine :=
  (Bar.nerveBarChainIso ℚ (Multiplicative ℚ)).hom ≫
    Bar.exteriorBarProjection (R := ℚ) (V := ℚ)

lemma rationalLineComparison_quasiIso : QuasiIso rationalLineComparison := by
  let : QuasiIso (Bar.exteriorBarProjection (R := ℚ) (V := ℚ)) :=
    Bar.rational_exteriorBarProjection_quasiIso
  dsimp [rationalLineComparison]
  infer_instance

/-- Rational additive-nerve homology has the exterior binomial dimensions in
every finite-dimensional vector space. -/
theorem rationalNerveHomology_finite_rank (V : Type) [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (q : ℕ) :
    Module.Finite ℚ ((rationalNerveChains V).homology q) ∧
      Module.finrank ℚ ((rationalNerveChains V).homology q) = (Module.finrank ℚ V).choose q := by
  let : QuasiIso rationalLineComparison := rationalLineComparison_quasiIso
  exact finiteDimensionalHomology_of_exterior_line_formality rationalLineComparison V q

end Submission.Obl.hs304_rational_additive_bar_natural_formality
