/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/PencilPlaneNorming.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.SeparatedInterpolation
import Submission.Lib.K4ScalarActualSwitching.LongRowFits

namespace Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory

noncomputable section

private lemma vertical_restriction_eval (P : MvPolynomial (Fin 2) ℝ) (s y : ℝ) :
    (lineRestrR P ![s, 0] ![0, 1]).eval y = MvPolynomial.eval ![s, y] P := by
  rw [eval_lineRestrR]
  apply congrArg (fun x : Fin 2 → ℝ => MvPolynomial.eval x P)
  funext i
  fin_cases i <;> simp

private lemma horizontal_restriction_eval (P : MvPolynomial (Fin 2) ℝ) (s y : ℝ) :
    (lineRestrR P ![0, y] ![1, 0]).eval s = MvPolynomial.eval ![s, y] P := by
  rw [eval_lineRestrR]
  apply congrArg (fun x : Fin 2 → ℝ => MvPolynomial.eval x P)
  funext i
  fin_cases i <;> simp

/-- A fixed number of separated lines through a point norm a polynomial
on the whole two-dimensional plane. This is the quantitative pencil-to-
plane step; its constant depends only on the polynomial degree. -/
theorem polynomial_plane_bound_of_pencil (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : MvPolynomial (Fin 2) ℝ), P.totalDegree ≤ q →
      ∀ (v : Fin (q + 1) → ℝ) (K E : ℝ), 1 ≤ K → 0 ≤ E →
      (∀ i, |v i| ≤ K) →
      (∀ i j, i ≠ j → K⁻¹ ≤ |v i - v j|) →
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, |MvPolynomial.eval ![t, t * v i] P| ≤ E) →
      ∀ t y : ℝ, |t| ≤ 1 → |y| ≤ 1 →
        |MvPolynomial.eval ![t, y] P| ≤ C * K ^ (2 * q) * E := by
  let R := (32 * ((q : ℝ) + 1)) ^ q
  let C := R * ((q : ℝ) + 1) * (6 : ℝ) ^ q
  refine ⟨C, by dsimp only [C, R]; positivity, ?_⟩
  intro P hP v K E hK hE hv hsep hfit t y ht hy
  have hK0 : 0 < K := by linarith
  let H := ((q : ℝ) + 1) * E * (2 * K * (1 + 2 * K)) ^ q
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hsector (s : ℝ) (hs : s ∈ Icc (1 / 2 : ℝ) 1) :
      |MvPolynomial.eval ![s, y] P| ≤ H := by
    let p := lineRestrR P ![s, 0] ![0, 1]
    have hp : p.natDegree ≤ q := (natDegree_lineRestrR_le P _ _).trans hP
    have hs0 : 0 < s := by linarith [hs.1]
    have hnodes (i : Fin (q + 1)) : |s * v i| ≤ 2 * K := by
      rw [abs_mul, abs_of_pos hs0]
      exact (mul_le_mul hs.2 (hv i) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans
        (by linarith)
    have hsepnodes (i j : Fin (q + 1)) (hij : i ≠ j) :
        (2 * K)⁻¹ ≤ |s * v i - s * v j| := by
      rw [← mul_sub, abs_mul, abs_of_pos hs0]
      calc
        _ = (1 / 2 : ℝ) * K⁻¹ := by field_simp <;> ring
        _ ≤ _ := mul_le_mul hs.1 (hsep i j hij) (by positivity) hs0.le
    have hsample (i : Fin (q + 1)) : |p.eval (s * v i)| ≤ E := by
      simpa only [p, vertical_restriction_eval] using
        hfit i s ⟨by linarith [hs.1], hs.2⟩
    have hb := polynomial_bound_of_separated_values q p hp
      (fun i => s * v i) (2 * K) E (by linarith) hE hnodes hsepnodes hsample y
    have hpval : p.eval y = MvPolynomial.eval ![s, y] P := by
      exact vertical_restriction_eval P s y
    rw [hpval] at hb
    apply hb.trans
    dsimp only [H]
    gcongr
  let p := lineRestrR P ![0, y] ![1, 0]
  have hp : p.natDegree ≤ q := (natDegree_lineRestrR_le P _ _).trans hP
  have hpval (s : ℝ) : p.eval s = MvPolynomial.eval ![s, y] P := by
    exact horizontal_restriction_eval P s y
  have hb := Submission.Lib.K4ScalarActualSwitching.polynomial_remez_signed_interval
    p q hp (Icc (1 / 2 : ℝ) 1) (η := 1 / 2) (E := H) (by norm_num) (by norm_num) hH
    (by intro s hs; exact ⟨by linarith [hs.1], hs.2⟩)
    (by rw [Real.volume_Icc]; norm_num)
    (by intro s hs; rw [hpval]; exact hsector s hs) t (abs_le.mp ht)
  rw [hpval] at hb
  have hbase : 2 * K * (1 + 2 * K) ≤ 6 * K ^ 2 := by nlinarith
  have hpower : (2 * K * (1 + 2 * K)) ^ q ≤ (6 * K ^ 2) ^ q :=
    pow_le_pow_left₀ (by positivity) hbase q
  have hR : (16 * ((q : ℝ) + 1) / (1 / 2)) ^ q = R := by
    dsimp only [R]
    congr 1
    ring
  rw [hR] at hb
  apply hb.trans
  dsimp only [H, C]
  calc
    _ ≤ R * (((q : ℝ) + 1) * E * (6 * K ^ 2) ^ q) := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

end

end Submission.Lib.K4PotentialPlaneMenus
