import Submission.Obl.hs304_doldkan_bar_delooping_comparison.DoldKanHomology
import Submission.Obl.hs304_doldkan_bar_delooping_comparison.HomotopyTransport

noncomputable section

open CategoryTheory AlgebraicTopology

namespace Submission.Obl.hs304_doldkan_bar_delooping_comparison

/-- A simplicial rational bar model with shifted normalized homology gives
the required free rational homology comparison with the next Dold--Kan model. -/
def rationalDeloopingComparison (n q : ℕ)
    (B : SimplicialObject (ModuleCat.{0} ℚ))
    (h₀ : Subsingleton (((normalizedMooreComplex (ModuleCat ℚ)).obj B).homology 0))
    (h : ∀ k : ℕ, Nonempty
      (((normalizedMooreComplex (ModuleCat ℚ)).obj B).homology (k + 1) ≃ₗ[ℚ]
        ((normalizedMooreComplex (ModuleCat ℚ)).obj (rationalModel n)).homology k))
    {Y : SSet.{0}} (e : B ⋙ forget (ModuleCat ℚ) ≅ Y) :
    SSet.homology (C := ModuleCat.{0} ℚ) (rationalModel (n + 1) ⋙ forget (ModuleCat ℚ))
      (ModuleCat.of ℚ ℚ) q ≃ₗ[ℚ]
    SSet.homology (C := ModuleCat.{0} ℚ) Y (ModuleCat.of ℚ ℚ) q :=
  (freeHomologyEquivOfMooreHomology (rationalModel (n + 1)) B
    (fun k => ⟨rationalModelDeloopingMooreEquiv n B h₀ h k⟩) q).trans
      (((SSet.homologyFunctor (C := ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) q).mapIso e).toLinearEquiv)

end Submission.Obl.hs304_doldkan_bar_delooping_comparison
