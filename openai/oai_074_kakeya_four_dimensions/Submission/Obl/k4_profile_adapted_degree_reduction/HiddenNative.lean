import Submission.Obl.k4_profile_adapted_degree_reduction.NativeAtlas
import Submission.Obl.k4_profile_adapted_degree_reduction.ClearedRowJets
import Submission.Obl.k4_physical_parent_potential_candidates.Analytic.AffineTransport

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine
namespace HiddenNative

open MvPolynomial Set
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open Submission.Obl.k4_stable_native_signal_oscillation
open Submission.Obl.k4_quadratic_atlas_normalization

noncomputable section

set_option maxHeartbeats 1000000

local notation "AT" => Submission.Obl.k4_physical_parent_potential_candidates.Analytic.transportPolynomial
local notation "AM" => Submission.Obl.k4_physical_parent_potential_candidates.Analytic.coordinateMap

/-- Scale only the hidden coordinate of a graph point. -/
def scaleLast (s : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0,x 1,x 2,s*x 3]

theorem coordinateMap_scaleLast (s : ℝ) (x : Fin 4 → ℝ) :
    AM 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) s x = scaleLast s x := by
  ext i
  fin_cases i <;> simp [Submission.Obl.k4_physical_parent_potential_candidates.Analytic.coordinateMap,
    scaleLast, Fin.sum_univ_three]

theorem scaleLast_comp (s t : ℝ) (x : Fin 4 → ℝ) :
    scaleLast s (scaleLast t x) = scaleLast (s*t) x := by
  ext i
  fin_cases i <;> simp [scaleLast, mul_assoc]

theorem scaleLast_one (x : Fin 4 → ℝ) : scaleLast 1 x = x := by
  ext i
  fin_cases i <;> simp [scaleLast]

/-- The hidden coordinate is measured in units `delta/B`. Both hidden
derivatives of this polynomial have the chart's subpower size. -/
def test (Fr : Frame) (delta B : ℝ) (R : Po) : Po :=
  AT 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) (delta/B) (Fr.normTest delta R)

def point (Fr : Frame) (delta B : ℝ) (l : Ln) (t : ℝ) : Fin 4 → ℝ :=
  scaleLast (B/delta) (graphPoint (Fr.normTraj l) t)

theorem test_degree (Fr : Frame) (delta B : ℝ) (R : Po) :
    (test Fr delta B R).totalDegree ≤ R.totalDegree :=
  (Submission.Obl.k4_physical_parent_potential_candidates.Analytic.totalDegree_transportPolynomial_le
    0 1 (delta/B) _).trans (Fr.totalDegree_normTest_le delta R)

theorem undo_point (Fr : Frame) {delta B : ℝ} (hdelta : delta ≠ 0) (hB : B ≠ 0)
    (l : Ln) (t : ℝ) :
    AM 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) (delta/B) (point Fr delta B l t) =
      graphPoint (Fr.normTraj l) t := by
  rw [coordinateMap_scaleLast, point, scaleLast_comp]
  have hh : (delta/B)*(B/delta) = 1 := by field_simp
  rw [hh, scaleLast_one]

theorem eval_test (Fr : Frame) (hq : Fr.q ≠ 0) (hD : IsUnit Fr.D.det)
    {delta B : ℝ} (hdelta : delta ≠ 0) (hB : B ≠ 0)
    (R : Po) (l : Ln) (t : ℝ) :
    eval (point Fr delta B l t) (test Fr delta B R) =
      delta⁻¹*eval (graphPoint l (Fr.t₀+Fr.q*t)) R := by
  rw [test, Submission.Obl.k4_physical_parent_potential_candidates.Analytic.eval_transportPolynomial,
    undo_point Fr hdelta hB, Fr.eval_normTest hq, Fr.denormTraj_normTraj hq hD]

theorem eval_test_hidden (Fr : Frame) (hq : Fr.q ≠ 0) (hD : IsUnit Fr.D.det)
    {delta B : ℝ} (hdelta : delta ≠ 0) (hB : B ≠ 0)
    (R : Po) (l : Ln) (t : ℝ) :
    eval (point Fr delta B l t) (pderiv (3 : Fin 4) (test Fr delta B R)) =
      B⁻¹*eval (graphPoint l (Fr.t₀+Fr.q*t)) (pderiv (3 : Fin 4) R) := by
  rw [test, Submission.Obl.k4_physical_parent_potential_candidates.Analytic.pderiv_transportPolynomial,
    map_mul, eval_C,
    Submission.Obl.k4_physical_parent_potential_candidates.Analytic.eval_transportPolynomial,
    undo_point Fr hdelta hB, Fr.pderiv_normTest, Fr.eval_normTest hq,
    Fr.denormTraj_normTraj hq hD]
  field_simp

theorem eval_test_hidden_twice (Fr : Frame) (hq : Fr.q ≠ 0) (hD : IsUnit Fr.D.det)
    {delta B : ℝ} (hdelta : delta ≠ 0) (hB : B ≠ 0)
    (R : Po) (l : Ln) (t : ℝ) :
    eval (point Fr delta B l t) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (test Fr delta B R))) =
      delta/B^2*eval (graphPoint l (Fr.t₀+Fr.q*t)) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) R)) := by
  rw [test, Submission.Obl.k4_physical_parent_potential_candidates.Analytic.pderiv_twice_transportPolynomial,
    map_mul, eval_C,
    Submission.Obl.k4_physical_parent_potential_candidates.Analytic.eval_transportPolynomial,
    undo_point Fr hdelta hB, Fr.pderiv_normTest, Fr.pderiv_normTest, Fr.eval_normTest hq,
    Fr.denormTraj_normTraj hq hD]
  field_simp

/-- Hidden-quadratic coefficients, using the accepted exact decomposition. -/
def quadA (Q : Po) : ℝ := curvature Q (3 : Fin 4)/2
def quadB (Q : Po) : MvPolynomial (Fin 3) ℝ := restrictBase (pderiv (3 : Fin 4) Q)
def quadC (Q : Po) : MvPolynomial (Fin 3) ℝ := restrictBase Q

theorem quadB_degree (Q : Po) (hQ : Q.totalDegree ≤ 2) : (quadB Q).totalDegree ≤ 1 :=
  (totalDegree_restrictBase _).trans
    ((Submission.Obl.k4_quadratic_slope_volume.totalDegree_pderiv_le Q _).trans (by omega))

theorem quadC_degree (Q : Po) (hQ : Q.totalDegree ≤ 2) : (quadC Q).totalDegree ≤ 2 :=
  (totalDegree_restrictBase _).trans hQ

theorem eval_quad (Q : Po) (hQ : Q.totalDegree ≤ 2) (z : Fin 3 → ℝ) (x : ℝ) :
    eval (Fin.snoc z x) Q = quadA Q*x^2+eval z (quadB Q)*x+eval z (quadC Q) := by
  rw [eval_snoc_quadratic Q hQ z x]
  have hlast : (Fin.last 3 : Fin 4) = 3 := by decide
  rw [hlast]
  dsimp only [quadA, quadB, quadC]
  ring

theorem eval_quad_hidden (Q : Po) (hQ : Q.totalDegree ≤ 2) (z : Fin 3 → ℝ) (x : ℝ) :
    eval (Fin.snoc z x) (pderiv (3 : Fin 4) Q) = eval z (quadB Q)+2*quadA Q*x := by
  have hh := quadratic_coordinate_derivative Q hQ (Fin.snoc z 0) (Fin.last 3) x
  simp only [Fin.snoc_last, zero_add, update_snoc_hidden] at hh
  have hlast : (Fin.last 3 : Fin 4) = 3 := by decide
  rw [hlast] at hh
  rw [hh]
  dsimp only [quadB, quadA]
  rw [eval_restrictBase]
  ring

theorem eval_quad_hidden_twice (Q : Po) (hQ : Q.totalDegree ≤ 2) (v : Fin 4 → ℝ) :
    eval v (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) Q)) = 2*quadA Q := by
  rw [second_pderiv_eq_curvature Q hQ, eval_C]
  dsimp only [quadA]
  ring

def base (Fr : Frame) (delta B : ℝ) (R : Po) (P : MvPolynomial (Fin 3) ℝ) (c : ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  quadC (test Fr delta B R)-delta⁻¹ • NormalizedPotentialTests.normPotential Fr P-C (c/delta)

theorem point_snoc (Fr : Frame) (delta B : ℝ) (l : Ln) (t : ℝ) :
    point Fr delta B l t = Fin.snoc (TrajectoryPlaneTemplates.nativeBase Fr l t)
      ((B/delta)*((Fr.normTraj l).2 2+t*(Fr.normTraj l).2 5)) := by
  ext i
  induction i using Fin.lastCases with
  | last =>
      rw [Fin.snoc_last]
      simp [point, scaleLast, graphPoint, Fin.last]
  | cast i =>
      rw [Fin.snoc_castSucc]
      fin_cases i <;> rfl

theorem eval_base_equation (Fr : Frame) (hq : Fr.q ≠ 0) (hD : IsUnit Fr.D.det)
    {delta B : ℝ} (hdelta : delta ≠ 0) (hB : B ≠ 0)
    (R : Po) (hR : R.totalDegree ≤ 2) (P : MvPolynomial (Fin 3) ℝ)
    (c : ℝ) (l : Ln) (t : ℝ) :
    let z := TrajectoryPlaneTemplates.nativeBase Fr l t
    let x := (B/delta)*((Fr.normTraj l).2 2+t*(Fr.normTraj l).2 5)
    quadA (test Fr delta B R)*x^2+eval z (quadB (test Fr delta B R))*x+
      eval z (base Fr delta B R P c) =
      delta⁻¹*(eval (graphPoint l (Fr.t₀+Fr.q*t)) R-
        eval (fun i : Fin 3 => graphPoint l (Fr.t₀+Fr.q*t) i.castSucc) P-c) := by
  intro z x
  have hQ : (test Fr delta B R).totalDegree ≤ 2 := (test_degree Fr delta B R).trans hR
  have hh := eval_quad (test Fr delta B R) hQ z x
  have hp : Fin.snoc z x = point Fr delta B l t := (point_snoc Fr delta B l t).symm
  rw [hp, eval_test Fr hq hD hdelta hB] at hh
  have hP := NormalizedPotentialTests.eval_normPotential Fr hq hD P l t
  change eval z (NormalizedPotentialTests.normPotential Fr P) =
    eval (fun i : Fin 3 => graphPoint l (Fr.t₀+Fr.q*t) i.castSucc) P at hP
  simp only [base, map_sub, MvPolynomial.smul_eval, eval_C, div_eq_mul_inv]
  rw [hP]
  linear_combination -hh

theorem base_degree (Fr : Frame) (delta B : ℝ) (R : Po) (hR : R.totalDegree ≤ 2)
    (P : MvPolynomial (Fin 3) ℝ) {q : ℕ} (hP : P.totalDegree ≤ q) (hq : 2 ≤ q)
    (c : ℝ) : (base Fr delta B R P c).totalDegree ≤ q := by
  have hQ : (test Fr delta B R).totalDegree ≤ 2 := (test_degree Fr delta B R).trans hR
  refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
  exact (totalDegree_sub _ _).trans (max_le ((quadC_degree _ hQ).trans hq)
    ((totalDegree_smul_le _ _).trans ((NormalizedPotentialTests.normPotential_degree Fr P).trans hP)))

theorem residual_line_degree {q : ℕ} (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ)
    (hb : b.totalDegree ≤ 1) (hg : g.totalDegree ≤ q)
    (z₀ d : Fin 3 → ℝ) (x₀ x₁ : ℝ) :
    (lineRestrR g z₀ d+Polynomial.C a*(Polynomial.C x₀+Polynomial.X*Polynomial.C x₁)^2+
      lineRestrR b z₀ d*(Polynomial.C x₀+Polynomial.X*Polynomial.C x₁)).natDegree ≤ q+2 := by
  have hx : (Polynomial.C x₀+Polynomial.X*Polynomial.C x₁).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp)))
  have hx2 : ((Polynomial.C x₀+Polynomial.X*Polynomial.C x₁)^2).natDegree ≤ 2 :=
    Polynomial.natDegree_pow_le.trans (by omega)
  have h1 := (natDegree_lineRestrR_le g z₀ d).trans hg
  have h2 := (Polynomial.natDegree_C_mul_le a _).trans hx2
  have h3 := Polynomial.natDegree_mul_le (p := lineRestrR b z₀ d)
    (q := Polynomial.C x₀+Polynomial.X*Polynomial.C x₁)
  have hb' := (natDegree_lineRestrR_le b z₀ d).trans hb
  exact (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))

/-- The constants for normalized actual row jets, fixed by degree alone. -/
def rowCm (q : ℕ) : ℝ := Classical.choose (exists_clearedRow_first_jet_bound (q+2))
def rowCj (q : ℕ) : ℝ :=
  Classical.choose (Classical.choose_spec (exists_clearedRow_first_jet_bound (q+2)))

theorem rowCm_pos (q : ℕ) : 0 < rowCm q :=
  (Classical.choose_spec (Classical.choose_spec (exists_clearedRow_first_jet_bound (q+2)))).1
theorem rowCj_pos (q : ℕ) : 0 < rowCj q :=
  (Classical.choose_spec (Classical.choose_spec (exists_clearedRow_first_jet_bound (q+2)))).2.1

end
end HiddenNative
end ConicEngine
end Submission.Obl.k4_profile_adapted_degree_reduction
