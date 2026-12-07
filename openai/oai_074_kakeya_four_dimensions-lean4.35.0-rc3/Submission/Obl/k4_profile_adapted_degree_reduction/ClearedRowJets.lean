import Submission.Obl.k4_profile_adapted_degree_reduction.PencilWronskian
import Submission.Lib.K4PotentialPlaneMenus.TopDegreeJets

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine

open MvPolynomial Set
open Submission.Lib.K4CubicTests Submission.Lib.K4PotentialPlaneMenus

noncomputable section

local notation "Dd" => polynomialDirectionalDerivative

theorem clearedRow_degree {q : ℕ} (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ)
    (hb : b.totalDegree ≤ q) (hg : g.totalDegree ≤ q) (d : Fin 3 → ℝ) :
    (clearedRow a b g d).totalDegree ≤ 3*q := by
  have hdb := TopDegreeJets.directional_degree_drop b (hb.trans (Nat.le_succ q)) d
  have hdg := TopDegreeJets.directional_degree_drop g (hg.trans (Nat.le_succ q)) d
  have hddg := TopDegreeJets.directional_degree_drop (Dd d g) (hdg.trans (Nat.le_succ q)) d
  have hmul {P Q : MvPolynomial (Fin 3) ℝ} {u v : ℕ}
      (hP : P.totalDegree ≤ u) (hQ : Q.totalDegree ≤ v) :
      (P*Q).totalDegree ≤ u+v := (totalDegree_mul _ _).trans (Nat.add_le_add hP hQ)
  have hb2 : (b^2).totalDegree ≤ 2*q := (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 hb)
  have hdb2 : ((Dd d b)^2).totalDegree ≤ 2*q :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 hdb)
  have hdg2 : ((Dd d g)^2).totalDegree ≤ 2*q :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 hdg)
  have hnum : (2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 0 := by
    simpa only [map_ofNat] using
      (le_of_eq (totalDegree_C (2 : ℝ)) : (C (2 : ℝ) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 0)
  have h1 : (-(b^2*Dd d (Dd d g))).totalDegree ≤ 3*q := by
    simpa only [totalDegree_neg] using (hmul hb2 hddg).trans (by omega)
  have h2 : (2*g*(Dd d b)^2).totalDegree ≤ 3*q :=
    (hmul (hmul hnum hg) hdb2).trans (by omega)
  have h3 : (2*b*Dd d b*Dd d g).totalDegree ≤ 3*q :=
    (hmul (hmul (hmul hnum hb) hdb) hdg).trans (by omega)
  have h4 : (C (2*a)*(2*g*Dd d (Dd d g)-(Dd d g)^2)).totalDegree ≤ 3*q := by
    have hh : (2*g*Dd d (Dd d g)-(Dd d g)^2).totalDegree ≤ 2*q :=
      (totalDegree_sub _ _).trans (max_le ((hmul (hmul hnum hg) hddg).trans (by omega)) hdg2)
    exact (hmul (le_of_eq (totalDegree_C (2*a))) hh).trans (by omega)
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le
      ((totalDegree_sub _ _).trans (max_le h1 h2)) h3)) h4)

/-- Every original whole-line residual supplies both a cleared row and its
directional derivative, with constants depending only on polynomial degree. -/
theorem exists_clearedRow_first_jet_bound (q : ℕ) :
    ∃ Cm Cj : ℝ, 0 < Cm ∧ 0 < Cj ∧
    ∀ (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ), b.totalDegree ≤ 1 →
      b.totalDegree ≤ q → g.totalDegree ≤ q →
    ∀ (z₀ d : Fin 3 → ℝ) (x₀ x₁ κ₀ ε w U a₀ : ℝ),
      (lineRestrR g z₀ d+
        Polynomial.C a*(Polynomial.C x₀+Polynomial.X*Polynomial.C x₁)^2+
        lineRestrR b z₀ d*(Polynomial.C x₀+Polynomial.X*Polynomial.C x₁)).natDegree ≤ q →
      0 ≤ ε → |κ₀| ≤ w → |a| ≤ a₀ →
      (∀ t ∈ Icc (0 : ℝ) 1,
        |eval (fun i => z₀ i+t*d i) g+a*(x₀+t*x₁)^2+
          eval (fun i => z₀ i+t*d i) b*(x₀+t*x₁)-κ₀| ≤ ε) →
      (∀ t ∈ Icc (0 : ℝ) 1,
        |eval (fun i => z₀ i+t*d i) b+2*a*(x₀+t*x₁)| ≤ U) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        |eval (fun i => z₀ i+t*d i) (clearedRow a b g d)| ≤ rowBound Cm U a₀ ε w ∧
        |eval (fun i => z₀ i+t*d i) (Dd d (clearedRow a b g d))| ≤
          Cj*rowBound Cm U a₀ ε w := by
  obtain ⟨Cm, hCm, hRow⟩ := exists_clearedRow_bound q
  obtain ⟨Cj, hCj, hJet⟩ :=
    Submission.Lib.K4ScalarCoreTools.Simulation.Switching.exists_uniform_polynomial_derivative_constant (3*q)
  refine ⟨Cm, Cj, hCm, hCj, ?_⟩
  intro a b g hb hbq hg z₀ d x₀ x₁ κ₀ ε w U a₀ hdeg hε hκ ha hfit hu t ht
  have hrow := hRow a b g hb z₀ d x₀ x₁ κ₀ ε w U a₀ hdeg hε hκ ha hfit hu
  refine ⟨hrow t ht, ?_⟩
  have hbound : 0 ≤ rowBound Cm U a₀ ε w := (abs_nonneg _).trans (hrow 0 ⟨le_rfl, zero_le_one⟩)
  have hj := hJet (lineRestrR (clearedRow a b g d) z₀ d)
    ((natDegree_lineRestrR_le _ _ _).trans (clearedRow_degree a b g hbq hg d))
    (rowBound Cm U a₀ ε w) hbound
    (fun s hs => by simpa only [eval_lineRestrR] using hrow s hs) t ht
  rw [derivative_lineRestrR, eval_lineRestrR] at hj
  exact hj

end
end ConicEngine
end Submission.Obl.k4_profile_adapted_degree_reduction
