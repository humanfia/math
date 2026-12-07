import Submission.Obl.hs304_doldkan_bar_delooping_comparison.BarSES
import Submission.Obl.hs304_doldkan_bar_delooping_comparison.DeloopingTransport

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace Submission.Obl.hs304_doldkan_bar_delooping_comparison

/-- The concrete diagonal bar model has the shifted normalized homology. -/
def concreteBarMooreSuccEquiv (A : SimplicialObject (ModuleCat.{0} ℚ)) (k : ℕ) :
    ((normalizedMooreComplex (ModuleCat ℚ)).obj (D A)).homology (k + 1) ≃ₗ[ℚ]
      ((normalizedMooreComplex (ModuleCat ℚ)).obj A).homology k := by
  let eA := DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := A)
  let eD := DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := D A)
  exact (eD.toHomologyIso (k + 1)).toLinearEquiv.trans
    ((deltaIso A k).toLinearEquiv.trans (eA.toHomologyIso k).toLinearEquiv.symm)

lemma concreteBarMooreZero_subsingleton (A : SimplicialObject (ModuleCat.{0} ℚ)) :
    Subsingleton (((normalizedMooreComplex (ModuleCat ℚ)).obj (D A)).homology 0) :=
  ModuleCat.subsingleton_of_isZero ((isZero_homology_D_zero A).of_iso
    ((DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := D A)).toHomologyIso 0))

/-- The free rational homology comparison with the concrete diagonal bar. -/
def concreteBarComparison (n q : ℕ) :
    SSet.homology (C := ModuleCat.{0} ℚ)
      (rationalModel (n + 1) ⋙ forget (ModuleCat ℚ)) (ModuleCat.of ℚ ℚ) q ≃ₗ[ℚ]
    SSet.homology (C := ModuleCat.{0} ℚ)
      (D (rationalModel n) ⋙ forget (ModuleCat ℚ)) (ModuleCat.of ℚ ℚ) q :=
  rationalDeloopingComparison n q (D (rationalModel n))
    (concreteBarMooreZero_subsingleton (rationalModel n))
    (fun k => ⟨concreteBarMooreSuccEquiv (rationalModel n) k⟩) (Iso.refl _)

end Submission.Obl.hs304_doldkan_bar_delooping_comparison
