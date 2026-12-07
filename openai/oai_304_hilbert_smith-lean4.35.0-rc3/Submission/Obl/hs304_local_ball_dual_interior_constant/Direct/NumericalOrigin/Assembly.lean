-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/Assembly.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/Assembly.lean.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.Homeomorphism
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.DegreeZero

set_option autoImplicit false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance assemblyDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance assemblyAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X

/-- The positive-degree calculation on ordinary Euclidean space supplies all degrees
in the literal full-open model, including dimension zero. -/
theorem originCostalk_result_of_positive
    (hzero : ∀ (n : ℕ), 0 < n → ∀ (r : ℤ), 0 < r → r ≠ (n : ℤ) →
      Subsingleton (pointCostalkHom (TopCat.of (EuclideanSpace ℝ (Fin n))) 0 r))
    (hline : ∀ (n : ℕ), 0 < n →
      Nonempty (pointCostalkHom (TopCat.of (EuclideanSpace ℝ (Fin n))) 0 (n : ℤ) ≃ₗ[ℝ] ℝ))
    (n : ℕ) :
    (∀ r : ℤ, r ≠ (n : ℤ) → Subsingleton (originCostalk n r)) ∧
      Nonempty (originCostalk n (n : ℤ) ≃ₗ[ℝ] ℝ) := by
  by_cases hn : n = 0
  · subst n
    exact ⟨originCostalk_zeroDim_vanishing, ⟨originCostalk_zeroDim_line⟩⟩
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    constructor
    · intro r hr
      by_cases hneg : r < 0
      · exact originCostalk_negative n r hneg
      · by_cases heq : r = 0
        · subst r
          exact originCostalk_degreeZero n hn'
        · have hpos : 0 < r := by omega
          have := hzero n hn' r hpos hr
          exact (euclideanCostalkFullEquiv n r).toEquiv.subsingleton
    · obtain ⟨e⟩ := hline n hn'
      exact ⟨(euclideanCostalkFullEquiv n (n : ℤ)).trans e⟩

/-- It is enough to compute supported cohomology in the coordinate vector space. -/
theorem originCostalk_result_of_coordinate
    (hzero : ∀ (n : ℕ), 0 < n → ∀ (r : ℤ), 0 < r → r ≠ (n : ℤ) →
      Subsingleton (pointCostalkHom (TopCat.of (Fin n → ℝ)) 0 r))
    (hline : ∀ (n : ℕ), 0 < n →
      Nonempty (pointCostalkHom (TopCat.of (Fin n → ℝ)) 0 (n : ℤ) ≃ₗ[ℝ] ℝ))
    (n : ℕ) :
    (∀ r : ℤ, r ≠ (n : ℤ) → Subsingleton (originCostalk n r)) ∧
      Nonempty (originCostalk n (n : ℤ) ≃ₗ[ℝ] ℝ) := by
  apply originCostalk_result_of_positive (n := n)
  · intro m hm r hr hne
    exact @Equiv.subsingleton _ _ (pointCostalkHomeomorphEquiv
      (X := TopCat.of (EuclideanSpace ℝ (Fin m))) (Y := TopCat.of (Fin m → ℝ))
      (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph 0 r).toEquiv (hzero m hm r hr hne)
  · intro m hm
    obtain ⟨e⟩ := hline m hm
    exact ⟨(pointCostalkHomeomorphEquiv
      (X := TopCat.of (EuclideanSpace ℝ (Fin m))) (Y := TopCat.of (Fin m → ℝ))
      (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph 0 (m : ℤ)).trans e⟩

end
end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin
