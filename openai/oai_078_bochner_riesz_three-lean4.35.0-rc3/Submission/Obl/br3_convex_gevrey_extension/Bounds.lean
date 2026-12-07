import Submission.Obl.br3_convex_gevrey_extension.Geometry
import LeanPool.NavierStokesAndEuler.Euler.GevreyComposition
/-!
The scalar cutoff has factorial-square derivative bounds. Composition with the
squared norm preserves these bounds on a fixed ball, and the product rule gives
the same bound for the gradient. Outside the ball the gradient is the identity.
A fixed enlargement of the constant absorbs the shift from gradient to Hessian.
-/

noncomputable section
open scoped ContDiff
namespace Submission.Obl.br3_convex_gevrey_extension
open Set Filter
open Submission.Obl.br3_unit_shell_of_oscillatory

lemma identity_jet (n : ℕ) (q : Plane) :
    ‖iteratedFDeriv ℝ n (id : Plane → Plane) q‖ ≤ max ‖q‖ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv]
    rw [show fderiv ℝ (id : Plane → Plane) = (fun _ => ContinuousLinearMap.id ℝ Plane) from funext fun _ => fderiv_id]
    cases n with
    | zero => simp
    | succ n => simp [iteratedFDeriv_succ_const, le_max_iff]

lemma quadratic_jet (n : ℕ) (hn : 0 < n) (q : Plane) :
    ‖iteratedFDeriv ℝ n (fun p : Plane => ‖p‖ ^ 2) q‖ ≤ 2 * (‖q‖ + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← norm_iteratedFDeriv_fderiv, fderiv_norm_sq]
  rw [← FunLike.coe_smul]
  change ‖iteratedFDeriv ℝ k (⇑((2 : ℕ) • (innerSL ℝ (E := Plane)))) q‖ ≤ _
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (norm_nsmul_le (n := 2) (a := innerSL ℝ q)).trans (by simp)
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv]
    rw [show fderiv ℝ (⇑((2 : ℕ) • (innerSL ℝ (E := Plane)))) = (fun _ => (2 : ℕ) • (innerSL ℝ (E := Plane))) from funext fun _ => ContinuousLinearMap.fderiv _]
    cases k with
    | zero =>
      simp only [norm_iteratedFDeriv_zero]
      have hn := norm_nsmul_le (n := 2) (a := innerSL ℝ (E := Plane))
      have hi := norm_innerSL_le (𝕜 := ℝ) (E := Plane)
      norm_num at hn
      nlinarith [norm_nonneg q]
    | succ k => simp [iteratedFDeriv_succ_const]; positivity


lemma coefficient_contDiff (R : ℝ) :
    ContDiff ℝ ∞ (fun p : Plane => 2 * radialSlope R (‖p‖ ^ 2)) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  have hs : ContDiffAt ℝ ∞ (fun p : Plane => radialSlope R (‖p‖ ^ 2)) q :=
    (slope_contDiffAt R (by linarith [sq_nonneg ‖q‖])).comp q
      (contDiff_norm_sq ℝ).contDiffAt
  exact contDiffAt_const.mul hs

lemma coefficient_jet (R B : ℝ) (hB : 1 ≤ B) {q : Plane} (hq : ‖q‖ ≤ B) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun p : Plane => 2 * radialSlope R (‖p‖ ^ 2)) q‖ ≤
      (4 * cutoffSize) * (2 * (B + 1) * 16 + 2) ^ n * (n.factorial : ℝ) ^ 2 := by
  have hsm : ContDiffAt ℝ n (fun u : ℝ => 2 * radialSlope R u) (‖q‖ ^ 2) :=
    contDiffAt_const.mul ((slope_contDiffAt R (by linarith [sq_nonneg ‖q‖])).of_le (by simp))
  have h := EulerGevreyComposition.norm_iteratedFDeriv_comp_gevrey_at
    (fun p : Plane => ‖p‖ ^ 2) (fun u : ℝ => 2 * radialSlope R u) n q
    (contDiff_norm_sq ℝ).contDiffAt hsm
    (4 * cutoffSize) (2 * (B + 1)) 1 16
    (by linarith [cutoffSize_one_le]) (by linarith) (by norm_num) (by norm_num)
    (fun j hj => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
        iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h := mul_le_mul_of_nonneg_left (radialSlope_majorant R j (sq_nonneg ‖q‖))
        (by norm_num : (0 : ℝ) ≤ 2)
      convert! h using 1
      simp [EulerGevrey.majorant]
      ring)
    (fun j hj hjn => by
      have hjf : (1 : ℝ) ≤ (j.factorial : ℝ) ^ 2 := by
        have h : (1 : ℝ) ≤ j.factorial := by exact_mod_cast j.factorial_pos
        nlinarith
      simpa only [one_pow, mul_one] using (quadratic_jet j hj q).trans
        (le_trans (by linarith : 2 * (‖q‖ + 1) ≤ 2 * (B + 1))
          (le_mul_of_one_le_right (by linarith : 0 ≤ 2 * (B + 1)) hjf)))
  simpa only [Function.comp_def, one_mul] using! h

lemma field_jet_on_ball (R B : ℝ) (hB : 1 ≤ B) {q : Plane} (hq : ‖q‖ ≤ B) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (field R) q‖ ≤
      12 * cutoffSize * B * EulerGevrey.majorant (2 * (B + 1) * 16 + 2) 0 n := by
  let D : ℝ := 2 * (B + 1) * 16 + 2
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hcs : 0 ≤ 4 * cutoffSize := by linarith [cutoffSize_one_le]
  have hc (k : ℕ) :
      ‖iteratedFDeriv ℝ k (fun p : Plane => 2 * radialSlope R (‖p‖ ^ 2)) q‖ ≤
        (4 * cutoffSize) * EulerGevrey.majorant D 0 k := by
    simpa [D, EulerGevrey.majorant, mul_assoc] using coefficient_jet R B hB hq k
  have hi (k : ℕ) : ‖iteratedFDeriv ℝ k (id : Plane → Plane) q‖ ≤
      B * EulerGevrey.majorant D 0 k := by
    have hf : (1 : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by
      have h : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
      nlinarith
    have hm : 1 ≤ EulerGevrey.majorant D 0 k := by
      simpa [EulerGevrey.majorant] using one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ hD) hf
    exact (identity_jet k q).trans ((max_le hq hB).trans
      (le_mul_of_one_le_right (by linarith : 0 ≤ B) hm))
  have hp := EulerGevrey.sequence_product_majorant D (4 * cutoffSize) B
    (by linarith) hcs (by linarith) 0 0
    (fun k => ‖iteratedFDeriv ℝ k (fun p : Plane => 2 * radialSlope R (‖p‖ ^ 2)) q‖)
    (fun k => ‖iteratedFDeriv ℝ k (id : Plane → Plane) q‖)
    (fun k => by simpa only [abs_norm] using hc k)
    (fun k => by simpa only [abs_norm] using hi k) n
  have h := norm_iteratedFDeriv_smul_le (coefficient_contDiff R)
    (contDiff_id : ContDiff ℝ ∞ (id : Plane → Plane)) q (n := n) (by simp)
  exact h.trans ((le_abs_self _).trans (by
    simpa only [Nat.zero_add, D, show (3 : ℝ) * (4 * cutoffSize) * B = 12 * cutoffSize * B by ring]
      using hp))

lemma identity_positive_jet (n : ℕ) (q : Plane) :
    ‖iteratedFDeriv ℝ (n + 1) (id : Plane → Plane) q‖ ≤ 1 := by
  rw [← norm_iteratedFDeriv_fderiv]
  rw [show fderiv ℝ (id : Plane → Plane) = (fun _ => ContinuousLinearMap.id ℝ Plane)
    from funext fun _ => fderiv_id]
  cases n with
  | zero => simp
  | succ n => simp [iteratedFDeriv_succ_const]

lemma field_positive_jet_bound (R : ℝ) (n : ℕ) (q : Plane) :
    ‖iteratedFDeriv ℝ (n + 1) (field R) q‖ ≤
      12 * cutoffSize * (R ^ 2 + 3) *
        EulerGevrey.majorant (2 * (R ^ 2 + 3 + 1) * 16 + 2) 0 (n + 1) := by
  have hB : 1 ≤ R ^ 2 + 3 := by nlinarith [sq_nonneg R]
  by_cases hq : ‖q‖ ≤ R ^ 2 + 3
  · exact field_jet_on_ball R (R ^ 2 + 3) hB hq (n + 1)
  · have hqT : R ^ 2 + 2 < ‖q‖ ^ 2 := by
      have hqB : R ^ 2 + 3 < ‖q‖ := lt_of_not_ge hq
      nlinarith [sq_nonneg R]
    rw [((field_eq_id_eventually R hqT).iteratedFDeriv ℝ (n + 1)).self_of_nhds]
    have hK : 1 ≤ 12 * cutoffSize * (R ^ 2 + 3) := by
      nlinarith [cutoffSize_one_le]
    have hD : 1 ≤ 2 * (R ^ 2 + 3 + 1) * 16 + 2 := by nlinarith [sq_nonneg R]
    have hf : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) ^ 2 := by
      have h : (1 : ℝ) ≤ (n + 1).factorial := by exact_mod_cast (n + 1).factorial_pos
      nlinarith
    have hm : 1 ≤ EulerGevrey.majorant (2 * (R ^ 2 + 3 + 1) * 16 + 2) 0 (n + 1) := by
      simpa [EulerGevrey.majorant] using
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) hf
    exact (identity_positive_jet n q).trans (one_le_mul_of_one_le_of_one_le hK hm)

lemma shifted_factorial_bound (j : ℕ) :
    ((j + 1).factorial : ℝ) ^ 2 ≤ 4 ^ (j + 1) * (j.factorial : ℝ) ^ 3 := by
  have hj : (j + 1 : ℝ) ≤ 2 ^ (j + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := j + 1)).le
  have hf : (1 : ℝ) ≤ j.factorial := by exact_mod_cast j.factorial_pos
  have hpow : (j.factorial : ℝ) ^ 2 ≤ (j.factorial : ℝ) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (j.factorial : ℝ)) (sub_nonneg.mpr hf)]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
  calc
    (j + 1 : ℝ) ^ 2 * (j.factorial : ℝ) ^ 2 ≤
        (2 ^ (j + 1) : ℝ) ^ 2 * (j.factorial : ℝ) ^ 3 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hj 2) hpow (sq_nonneg _) (by positivity)
    _ = 4 ^ (j + 1) * (j.factorial : ℝ) ^ 3 := by
      rw [← pow_mul, Nat.mul_comm (j + 1) 2, pow_mul]
      norm_num

lemma field_hessian_gevrey (R : ℝ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (j : ℕ) (q : Plane),
    ‖iteratedFDeriv ℝ j (fderiv ℝ (field R)) q‖ ≤
      A ^ (j + 1) * (j.factorial : ℝ) ^ 3 := by
  let K : ℝ := 12 * cutoffSize * (R ^ 2 + 3)
  let D : ℝ := 2 * (R ^ 2 + 3 + 1) * 16 + 2
  have hK : 1 ≤ K := by dsimp [K]; nlinarith [cutoffSize_one_le, sq_nonneg R]
  have hD : 1 ≤ D := by dsimp [D]; nlinarith [sq_nonneg R]
  refine ⟨4 * D * K, by nlinarith, fun j q => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  have h := field_positive_jet_bound R j q
  change ‖iteratedFDeriv ℝ (j + 1) (field R) q‖ ≤
    K * EulerGevrey.majorant D 0 (j + 1) at h
  calc
    _ ≤ K * EulerGevrey.majorant D 0 (j + 1) := h
    _ = K * D ^ (j + 1) * ((j + 1).factorial : ℝ) ^ 2 := by
      simp [EulerGevrey.majorant, mul_assoc]
    _ ≤ K * D ^ (j + 1) * (4 ^ (j + 1) * (j.factorial : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (shifted_factorial_bound j) (by positivity)
    _ ≤ K ^ (j + 1) * D ^ (j + 1) * (4 ^ (j + 1) * (j.factorial : ℝ) ^ 3) := by
      gcongr
      exact le_self_pow₀ hK (Nat.succ_ne_zero j)
    _ = (4 * D * K) ^ (j + 1) * (j.factorial : ℝ) ^ 3 := by
      simp only [mul_pow]
      ring

end Submission.Obl.br3_convex_gevrey_extension
