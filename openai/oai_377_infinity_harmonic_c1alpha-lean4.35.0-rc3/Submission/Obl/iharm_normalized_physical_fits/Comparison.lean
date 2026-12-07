import Submission.Lib.IHarmRescaling
import Submission.Obl.iharm_normalized_physical_fits.Geometry

namespace Submission.Obl.iharm_normalized_physical_fits

open Submission.Lib.IHarmRescaling

open Submission.Lib.IHarmRescaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The comparison hypothesis, in a form suitable for chaining cylinder fits. -/
def CylComparison (a b C : ℝ) : Prop :=
  ∀ (U : E → ℝ) (z w N N' : E) (c c' H H' η : ℝ),
    0 < η → η < 1 → 0 < H → ‖N‖ = 1 → ‖N'‖ = 1 →
    a ≤ c → c ≤ b → a ≤ c' → c' ≤ b →
    CylFit U z H η N c → CylFit U w H' η N' c' →
    (w = z ∧ H ≤ H' ∧ H' ≤ 2 * H ∨
      H' = H ∧ |inner ℝ N (w - z)| ≤ H / 4 ∧
        ‖w - z - inner ℝ N (w - z) • N‖ ≤ Real.sqrt η * H / 4) →
    ‖c • N - c' • N'‖ + ‖N - N'‖ ≤ C * Real.sqrt η ∧ |c - c'| ≤ C * η

lemma cylComparison_mono {a b C D : ℝ} (hcmp : CylComparison (E := E) a b C)
    (hCD : C ≤ D) : CylComparison (E := E) a b D := by
  intro U z w N N' c c' H H' η hη hη1 hH hN hN' hac hcb hac' hc'b hf hf' hgeom
  have h := hcmp U z w N N' c c' H H' η hη hη1 hH hN hN'
    hac hcb hac' hc'b hf hf' hgeom
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hCD (Real.sqrt_nonneg _)),
    h.2.trans (mul_le_mul_of_nonneg_right hCD hη.le)⟩

/-- Chaining the comparisons through successive doublings costs only the number of steps. -/
lemma cylComparison_dyadic {a b C η r : ℝ} {U : E → ℝ} {z : E}
    (hcmp : CylComparison (E := E) a b C) (hη : 0 < η) (hη1 : η < 1) (hr : 0 < r)
    (N : ℕ → E) (c : ℕ → ℝ) (k : ℕ)
    (hN : ∀ j ≤ k, ‖N j‖ = 1)
    (hc : ∀ j ≤ k, a ≤ c j ∧ c j ≤ b)
    (hfit : ∀ j ≤ k, CylFit U z ((2 : ℝ) ^ j * r) η (N j) (c j)) :
    ‖N k - N 0‖ ≤ k * (C * Real.sqrt η) ∧ |c k - c 0| ≤ k * (C * η) := by
  have hstep : ∀ j < k,
      ‖N j - N (j + 1)‖ ≤ C * Real.sqrt η ∧ |c j - c (j + 1)| ≤ C * η := by
    intro j hj
    have hj0 : j ≤ k := hj.le
    have hj1 : j + 1 ≤ k := hj
    have hrad : (2 : ℝ) ^ j * r ≤ 2 ^ (j + 1) * r ∧
        (2 : ℝ) ^ (j + 1) * r ≤ 2 * (2 ^ j * r) := by
      rw [pow_succ]
      constructor <;> nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
    have h := hcmp U z z (N j) (N (j + 1)) (c j) (c (j + 1))
      (2 ^ j * r) (2 ^ (j + 1) * r) η hη hη1
      (mul_pos (pow_pos (by norm_num) _) hr) (hN j hj0) (hN _ hj1)
      (hc j hj0).1 (hc j hj0).2 (hc _ hj1).1 (hc _ hj1).2
      (hfit j hj0) (hfit _ hj1) (Or.inl ⟨rfl, hrad⟩)
    exact ⟨le_trans (le_add_of_nonneg_left (norm_nonneg _)) h.1, h.2⟩
  constructor
  · have h := dist_le_range_sum_of_dist_le (f := N) k (d := fun _ => C * Real.sqrt η)
      (fun {j} hj => by simpa only [dist_eq_norm] using (hstep j hj).1)
    simpa [dist_eq_norm, norm_sub_rev] using h
  · have h := dist_le_range_sum_of_dist_le (f := c) k (d := fun _ => C * η)
      (fun {j} hj => by simpa only [Real.dist_eq] using (hstep j hj).2)
    simpa [Real.dist_eq, abs_sub_comm] using h

end Submission.Obl.iharm_normalized_physical_fits
