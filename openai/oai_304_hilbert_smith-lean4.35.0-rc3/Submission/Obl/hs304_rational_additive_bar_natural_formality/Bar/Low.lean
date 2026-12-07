/-
Adapted from the shared own-tree o102 code of session x0358,
commit f3a8aa1b7332383147a07afa1b8d3d02b00a5783, file Submission/Lib/HS304RationalBar/Low.lean.
The author's original attribution comments are retained below.
This adaptation uses the published source while the shared-library intake is full.
-/
/-
Adapted from: here:o102
Developed on the o102 desk by session x0358; the source is the corresponding
helper under Submission/Obl/hs304_odd_rational_doldkan_high_homology/.
-/
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Group.Equiv.TypeTags

open CategoryTheory

noncomputable section

namespace Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar

/-- The additive abelianization of an abelian group, in the conventions used by
the group-homology API. -/
def additiveAbelianizationEquiv (V : Type) [AddCommGroup V] :
    Additive (Abelianization (Multiplicative V)) ≃+ V :=
  (Abelianization.equivOfComm (H := Multiplicative V)).symm.toAdditive.trans
    (AddEquiv.additiveMultiplicative V)

/-- The first rational homology of the discrete additive group of a rational
vector space is that vector space itself. -/
def rationalAdditiveH1Equiv (V : Type) [AddCommGroup V] [Module ℚ V] :
    groupHomology (Rep.trivial ℚ (Multiplicative V) ℚ) 1 ≃ₗ[ℚ] V := by
  let e : groupHomology (Rep.trivial ℚ (Multiplicative V) ℚ) 1 ≃+ V :=
    (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℚ (Multiplicative V) ℚ)).trans
      ((TensorProduct.congr (additiveAbelianizationEquiv V).toIntLinearEquiv
        (LinearEquiv.refl ℤ ℚ)).toAddEquiv.trans
        ((TensorProduct.comm ℤ V ℚ).toAddEquiv.trans
          (IsLocalization.moduleLid (nonZeroDivisors ℤ) ℚ V).toAddEquiv))
  exact { e with map_smul' := map_rat_smul e.toAddMonoidHom }

/-- The first-homology equivalence sends a singleton bar chain to its expected
linear coordinate. -/
lemma rationalAdditiveH1Equiv_single (V : Type) [AddCommGroup V] [Module ℚ V]
    (v : V) (a : ℚ) :
    rationalAdditiveH1Equiv V
      (groupHomology.H1π (Rep.trivial ℚ (Multiplicative V) ℚ)
        ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial ℚ (Multiplicative V) ℚ)).inv
          (Finsupp.single (Multiplicative.ofAdd v) a))) = a • v := by
  change IsLocalization.moduleLid (nonZeroDivisors ℤ) ℚ V
    (TensorProduct.comm ℤ V ℚ
      (TensorProduct.congr (additiveAbelianizationEquiv V).toIntLinearEquiv
        (LinearEquiv.refl ℤ ℚ)
        (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℚ (Multiplicative V) ℚ)
          (groupHomology.H1π (Rep.trivial ℚ (Multiplicative V) ℚ)
            ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial ℚ (Multiplicative V) ℚ)).inv
              (Finsupp.single (Multiplicative.ofAdd v) a)))))) = a • v
  erw [groupHomology.H1AddEquivOfIsTrivial_single]
  simp [additiveAbelianizationEquiv, IsLocalization.moduleLid,
    TensorProduct.equivOfCompatibleSMul]

end Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar
