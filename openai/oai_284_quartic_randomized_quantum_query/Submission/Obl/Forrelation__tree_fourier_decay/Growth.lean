import Submission.Obl.Forrelation__tree_fourier_decay.Fourier
import Submission.Obl.Forrelation__tree_fourier_decay.Weights

namespace Submission.Obl.Forrelation__tree_fourier_decay

variable {n : ℕ}

theorem dual_energy {q ell : ℕ} (hq : 0 < q) (hell : 0 < ell) {D : ℝ} (hD : 0 < D)
    (f : (Fin n → Bool) → ℝ) :
    energy q (momentWeight q D) (dualCoeff f ell) =
      ((2 * q : ℝ) ^ 2 * D) ^ (ell - 1) * (n.choose ell : ℝ) ^ (q : ℝ)⁻¹ := by
  have hK := momentWeight_pos hq hD
  rw [energy, dual_potential f hell hq,
    Real.mul_rpow (pow_nonneg hK.le _) (Nat.cast_nonneg _)]
  have he : momentWeight q D ^ (ell - 1) =
      (((2 * q : ℝ) ^ 2 * D) ^ (ell - 1)) ^ q := by
    simp only [momentWeight, ← pow_mul]
    rw [Nat.mul_comm q (ell - 1)]
  rw [he, Real.pow_rpow_inv_natCast (by positivity) (Nat.ne_of_gt hq)]

/-- A weak fixed-level Fourier bound with a free even-moment parameter. -/
theorem tree_level_sq {q D ell : ℕ} (hq : 0 < q) (hD : 0 < D) (hell : 0 < ell)
    (T : QueryComplexity.DecisionTree n) (hT : T.depth ≤ D) :
    level (fun a => if T.eval a then 1 else 0) ell ^ 2 ≤
      3 * (D : ℝ) * ((2 * q : ℝ) ^ 2 * D) ^ (ell - 1) *
        (n.choose ell : ℝ) ^ (q : ℝ)⁻¹ := by
  have h := pairing_sq_le_moment hq hD T hT
    (dualCoeff (fun a => if T.eval a then 1 else 0) ell)
  rw [dual_pairing, dualCoeff_empty _ hell, zero_pow (by decide : 2 ≠ 0), zero_add,
    dual_energy hq hell (Nat.cast_pos.mpr hD)] at h
  simpa only [mul_assoc] using h

theorem choose_root_le {q ell : ℕ} (hq : 0 < q) {A : ℝ} (hA : 0 ≤ A)
    (hn : (n : ℝ) ≤ A ^ q) :
    (n.choose ell : ℝ) ^ (q : ℝ)⁻¹ ≤ A ^ ell := by
  have hc : (n.choose ell : ℝ) ≤ (n : ℝ) ^ ell := by
    exact_mod_cast Nat.choose_le_pow n ell
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg n) hn ell
  have he : (A ^ q) ^ ell = (A ^ ell) ^ q := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm q ell]
  rw [he] at hp
  have h := Real.rpow_le_rpow (Nat.cast_nonneg (n.choose ell)) (hc.trans hp)
    (by positivity : 0 ≤ (q : ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast (pow_nonneg hA ell) (Nat.ne_of_gt hq)] at h

/-- When the dimension is exponential in q, the moment parameter costs q^(ell-1). -/
theorem tree_level_sq_bounded_dimension {q D ell : ℕ}
    (hq : 0 < q) (hD : 0 < D) (hell : 0 < ell) {A : ℝ} (hA : 0 ≤ A)
    (hn : (n : ℝ) ≤ A ^ q) (T : QueryComplexity.DecisionTree n) (hT : T.depth ≤ D) :
    level (fun a => if T.eval a then 1 else 0) ell ^ 2 ≤
      (4 * A) ^ ell * (q : ℝ) ^ (2 * (ell - 1)) * (D : ℝ) ^ ell := by
  have hd : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hm := mul_le_mul_of_nonneg_left (choose_root_le hq hA hn (ell := ell))
    (show 0 ≤ 3 * (D : ℝ) * ((2 * q : ℝ) ^ 2 * D) ^ (ell - 1) by positivity)
  refine (tree_level_sq hq hD hell T hT).trans (hm.trans ?_)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hell)
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  calc
    3 * (D : ℝ) * ((2 * q : ℝ) ^ 2 * D) ^ e * A ^ (e + 1) ≤
        4 * (D : ℝ) * ((2 * q : ℝ) ^ 2 * D) ^ e * A ^ (e + 1) := by
      have hnon : 0 ≤ (D : ℝ) * ((2 * q : ℝ) ^ 2 * D) ^ e * A ^ (e + 1) := by positivity
      nlinarith
    _ = (4 * A) ^ (e + 1) * (q : ℝ) ^ (2 * e) * (D : ℝ) ^ (e + 1) := by
      norm_num [mul_pow, pow_mul, pow_succ]
      ring_nf
      rw [show (2 : ℝ) ^ (e * 2) = (4 : ℝ) ^ e by
        rw [Nat.mul_comm e 2, pow_mul]; norm_num]

theorem level_eq_zero_of_depth_zero {ell : ℕ} (hell : 0 < ell)
    (T : QueryComplexity.DecisionTree n) (hT : T.depth = 0) :
    level (fun a => if T.eval a then 1 else 0) ell = 0 := by
  rw [← dual_pairing T ell]
  cases T with
  | leaf b => rw [pairing_leaf, dualCoeff_empty _ hell]; cases b <;> rfl
  | node i T₀ T₁ => simp [QueryComplexity.DecisionTree.depth] at hT

end Submission.Obl.Forrelation__tree_fourier_decay
