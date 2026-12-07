/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/HomogeneousTimeSliceNorming.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.AllOrderJets
import Submission.Lib.K4ScalarActualSwitching.LongRowFits

namespace Submission.Lib.K4PotentialPlaneMenus.HomogeneousTimeSliceNorming

open MvPolynomial Set
open Submission.Lib.K4ChartLifting

noncomputable section

theorem radial_homogeneous_line {σ : Type*} [Fintype σ] (H : MvPolynomial σ ℝ)
    (k : ℕ) (hH : H.IsHomogeneous k) (v : σ → ℝ) :
    lineRestrR H 0 v = Polynomial.C (eval v H) * Polynomial.X ^ k := by
  ext n
  rw [PencilQuadraticNorming.radial_row_coefficient,
    homogeneousComponent_of_mem hH, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn : n = k <;> simp [hn]

theorem homogeneous_eval_scale {σ : Type*} [Fintype σ] (H : MvPolynomial σ ℝ)
    (k : ℕ) (hH : H.IsHomogeneous k) (v : σ → ℝ) (t : ℝ) :
    eval (fun i => t * v i) H = t ^ k * eval v H := by
  have hh := congrArg (fun p : Polynomial ℝ => p.eval t) (radial_homogeneous_line H k hH v)
  simpa only [eval_lineRestrR, Pi.zero_apply, zero_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm] using hh

/-- A homogeneous form is quantitatively determined by its time-one slice.
The bound is uniform over all orders up to the fixed degree q. -/
theorem homogeneous_coefficients_from_time_one (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), k ≤ q → ∀ (H : MvPolynomial (Fin 3) ℝ),
      H.IsHomogeneous k → ∀ E : ℝ, 0 ≤ E →
      (∀ v ∈ Icc (0 : Fin 2 → ℝ) 1, |eval ![1, v 0, v 1] H| ≤ E) →
      ∀ m : Fin 3 →₀ ℕ, |H.coeff m| ≤ C * E := by
  obtain ⟨C2, hC2, hcoef2⟩ :=
    Submission.Lib.K4PolynomialRemezThree.exists_coefficient_bound_on_unit_cube 2 q
  obtain ⟨C3, hC3, hcoef3⟩ :=
    Submission.Lib.K4PolynomialRemezThree.exists_coefficient_bound_on_unit_cube 3 q
  let R := (32 * ((q : ℝ) + 1)) ^ q
  let A := ((q : ℝ) + 1) ^ 2 * (2 : ℝ) ^ q * C2
  refine ⟨C3 * R * A, by dsimp only [R, A]; positivity, ?_⟩
  intro k hk H hH E hE hfit m
  let S := bind₁ PotentialThirdJets.timeOneSubstitution H
  have hSdeg : S.totalDegree ≤ q :=
    (totalDegree_bind₁_le_of_le_one _ (by intro i; fin_cases i <;> simp [PotentialThirdJets.timeOneSubstitution]) H).trans
      (hH.totalDegree_le.trans hk)
  have hSeval (v : Fin 2 → ℝ) : eval v S = eval ![1, v 0, v 1] H := by
    rw [eval_bind₁']
    apply congrArg (fun z : Fin 3 → ℝ => eval z H)
    funext i
    fin_cases i <;> simp [PotentialThirdJets.timeOneSubstitution]
  have hScoeff := hcoef2 S hSdeg E hE (by intro v hv; rw [hSeval]; exact hfit v hv)
  have hSbox (v : Fin 2 → ℝ) (hv : ∀ i, |v i| ≤ 2) : |eval ![1, v 0, v 1] H| ≤ A * E := by
    rw [← hSeval]
    have hh := PlaneTailTransport.abs_eval_le_of_coefficient_bound q S hSdeg (C2 * E) 2
      (by positivity) (by norm_num) hScoeff v hv
    exact hh.trans_eq (by dsimp only [A]; ring)
  have hslab (t y z : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1)
      (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
      |eval ![t, y, z] H| ≤ A * E := by
    have ht0 : 0 < t := by linarith [ht.1]
    have hdiv (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) : |w / t| ≤ 2 := by
      rw [abs_of_nonneg (div_nonneg hw.1 ht0.le)]
      exact (div_le_iff₀ ht0).mpr (by linarith [hw.2, ht.1])
    have hbound := hSbox ![y / t, z / t] (by intro i; fin_cases i; exact hdiv y hy; exact hdiv z hz)
    have hscale := homogeneous_eval_scale H k hH ![1, y / t, z / t] t
    have he : (fun i : Fin 3 => t * (![1, y / t, z / t] : Fin 3 → ℝ) i) = ![t, y, z] := by
      funext i
      fin_cases i <;> simp <;> field_simp
    rw [he] at hscale
    rw [hscale, abs_mul, abs_pow]
    exact (mul_le_mul (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
      hbound (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (by ring)
  have hbox (x : Fin 3 → ℝ) (hx : x ∈ Icc (0 : Fin 3 → ℝ) 1) : |eval x H| ≤ R * A * E := by
    let p := lineRestrR H ![0, x 1, x 2] ![1, 0, 0]
    have hp : p.natDegree ≤ q := (natDegree_lineRestrR_le _ _ _).trans (hH.totalDegree_le.trans hk)
    have hpval (t : ℝ) : p.eval t = eval ![t, x 1, x 2] H := by
      rw [eval_lineRestrR]
      apply congrArg (fun z : Fin 3 → ℝ => eval z H)
      funext i
      fin_cases i <;> simp
    have hh := Submission.Lib.K4ScalarActualSwitching.polynomial_remez_signed_interval p q hp
      (Icc (1 / 2 : ℝ) 1) (η := 1 / 2) (E := A * E)
      (by norm_num) (by norm_num) (by dsimp only [A]; positivity)
      (by intro t ht; exact ⟨by linarith [ht.1], ht.2⟩)
      (by rw [Real.volume_Icc]; norm_num)
      (by intro t ht; rw [hpval]; exact hslab t (x 1) (x 2) ht ⟨hx.1 1, hx.2 1⟩ ⟨hx.1 2, hx.2 2⟩)
      (x 0) ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (hx.1 0), hx.2 0⟩
    rw [hpval] at hh
    have he : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> simp
    rw [he]
    have hR : (16 * ((q : ℝ) + 1) / (1 / 2)) ^ q = R := by
      dsimp only [R]
      congr 1
      ring
    rw [hR] at hh
    exact hh.trans_eq (by ring)
  have hh := hcoef3 H (hH.totalDegree_le.trans hk) (R * A * E)
    (by dsimp only [R, A]; positivity) hbox m
  exact hh.trans_eq (by ring)

end

end Submission.Lib.K4PotentialPlaneMenus.HomogeneousTimeSliceNorming
