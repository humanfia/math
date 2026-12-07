import Mathlib
import Submission.Obl.hs304_odd_em_rational_homology_concentration.LowDegree
import Submission.Obl.hs304_odd_em_integral_doldkan_homology_model
import Submission.Obl.hs304_odd_doldkan_integral_rational_homology_equiv
import Submission.Obl.hs304_odd_rational_doldkan_high_homology

/-!
# Rational homology concentration for an odd weak integral EM space

Coherent simplex contraction handles the degrees below the homotopy
generator. Above it, compare with the integral Dold--Kan model, pass to
its rationalization, and apply the rational simplicial calculation.
-/

theorem Submission.hs304_odd_em_rational_homology_concentration :
    ∀ (j : ℕ) (Y : TopCat.{0}), SimplyConnectedSpace Y →
      (∀ y : Y, Nonempty (HomotopyGroup.Pi (2 * j + 3) Y y ≃* Multiplicative ℤ)) →
      (∀ (m : ℕ) (y : Y), m + 2 ≠ 2 * j + 3 →
        Subsingleton (HomotopyGroup.Pi (m + 2) Y y)) →
      ∀ q : ℕ, q ≠ 0 → q ≠ 2 * j + 3 →
        Subsingleton ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
          (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).obj Y)) := by
  intro j Y hconn hcyclic hvan q hq hqn
  let : SimplyConnectedSpace Y := hconn
  by_cases hlow : q < 2 * j + 3
  · exact Submission.Obl.hs304_odd_em_rational_homology_concentration.oddEM_lowDegree
      j Y hvan q (by omega) hlow
  · have hhigh : 2 * j + 3 < q := by omega
    obtain ⟨integralModel⟩ :=
      Submission.hs304_odd_em_integral_doldkan_homology_model j Y hconn hcyclic hvan q
    obtain ⟨rationalModel⟩ :=
      Submission.hs304_odd_doldkan_integral_rational_homology_equiv j q
    let := Submission.hs304_odd_rational_doldkan_high_homology j q hhigh
    exact (integralModel.trans rationalModel).injective.subsingleton
