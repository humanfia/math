import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.GradientAlgebra
import Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain.TraceBounds

open Finset

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
namespace GradPoint

variable {n : ℕ}

def sc (Rc : Fin n → Fin n → ℝ) : ℝ := ∑ i, Rc i i

def nn (Rc : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, Rc i j ^ 2

def gg (s : Fin n → ℝ) : ℝ := ∑ k, s k ^ 2

def dd (A : Fin n → Fin n → Fin n → ℝ) : ℝ := ∑ k, ∑ i, ∑ j, A k i j ^ 2

def dN (Rc : Fin n → Fin n → ℝ) (A : Fin n → Fin n → Fin n → ℝ) (k : Fin n) : ℝ :=
  2 * ∑ i, ∑ j, Rc i j * A k i j

noncomputable def Bt (A : Fin n → Fin n → Fin n → ℝ) (s : Fin n → ℝ)
    (k i j : Fin n) : ℝ := A k i j - s k / n * (if i = j then 1 else 0)

noncomputable def Rt (Rc : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  Rc i j - sc Rc / n * (if i = j then 1 else 0)

lemma sq_sc_le (Rc : Fin n → Fin n → ℝ) : sc Rc ^ 2 ≤ n * nn Rc := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun i => Rc i i)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  have hdiag : (∑ i, Rc i i ^ 2) ≤ nn Rc :=
    sum_le_sum fun i _ => single_le_sum (fun j _ => sq_nonneg _) (mem_univ i)
  exact h.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg n))

lemma nn_le_sq_sc (Rc : Fin n → Fin n → ℝ) (hRc : Matrix.PosSemidef Rc) :
    nn Rc ≤ sc Rc ^ 2 := by
  simpa only [nn, sc, pow_two,
    Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain.normSq] using
    Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain.normSq_le_trace_sq Rc hRc

lemma sc_nonneg (Rc : Fin n → Fin n → ℝ) (hRc : Matrix.PosSemidef Rc) : 0 ≤ sc Rc :=
  sum_nonneg fun i _ => hRc.diag_nonneg

lemma dd_decomp (hn : 0 < n) (A : Fin n → Fin n → Fin n → ℝ) (s : Fin n → ℝ)
    (htrace : ∀ k, ∑ i, A k i i = s k) :
    dd A = dd (Bt A s) + gg s / n :=
  ricci_derivative_norm_decomposition hn A (Bt A s) s (fun _ _ _ => rfl) htrace

lemma hh_nonneg (hn : 0 < n) (A : Fin n → Fin n → Fin n → ℝ) (s : Fin n → ℝ)
    (htrace : ∀ k, ∑ i, A k i i = s k) : 0 ≤ dd A - gg s / n := by
  rw [dd_decomp hn A s htrace]
  have : 0 ≤ dd (Bt A s) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma gg_le_hh (hn : 3 ≤ n) (A : Fin n → Fin n → Fin n → ℝ) (s : Fin n → ℝ)
    (htrace : ∀ k, ∑ i, A k i i = s k) (hdiv : ∀ k, ∑ i, A i i k = s k / 2) :
    gg s ≤ (36 * n : ℝ) * (dd A - gg s / n) := by
  have hD := tracefree_derivative_divergence hn A (Bt A s) s (fun _ _ _ => rfl) hdiv
  have h := tracefree_bianchi_gradient_bound hn (Bt A s) s hD
  rw [dd_decomp (by omega : 0 < n) A s htrace]
  simpa only [add_sub_cancel_right, gg, dd] using h

lemma gg_nonneg (s : Fin n → ℝ) : 0 ≤ gg s := sum_nonneg fun _ _ => sq_nonneg _
lemma dd_nonneg (A : Fin n → Fin n → Fin n → ℝ) : 0 ≤ dd A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma gg_le_dd (A : Fin n → Fin n → Fin n → ℝ) (s : Fin n → ℝ)
    (htrace : ∀ k, ∑ i, A k i i = s k) : gg s ≤ n * dd A := by
  calc
    _ ≤ ∑ k, (n : ℝ) * nn (A k) := by
      apply sum_le_sum
      intro k _
      rw [← htrace k]
      exact sq_sc_le (A k)
    _ = _ := by simp only [← mul_sum, nn, dd]

lemma rt_sq (hn : 0 < n) (Rc : Fin n → Fin n → ℝ) :
    nn (Rt Rc) = nn Rc - sc Rc ^ 2 / n := by
  have h := ricci_derivative_norm_decomposition hn
    (fun _ i j => Rc i j) (fun _ i j => Rt Rc i j) (fun _ => sc Rc)
    (fun _ _ _ => rfl) (fun _ => rfl)
  change (∑ _ : Fin n, nn Rc) = (∑ _ : Fin n, nn (Rt Rc)) + (∑ _ : Fin n, sc Rc ^ 2) / n at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 := ne_of_gt hnR
  field_simp at h ⊢
  nlinarith

lemma rt_bt (hn : 0 < n) (Rc : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Fin n → ℝ) (s : Fin n → ℝ)
    (htrace : ∀ k, ∑ i, A k i i = s k) (k : Fin n) :
    (∑ i, ∑ j, Rt Rc i j * Bt A s k i j) =
      (∑ i, ∑ j, Rc i j * A k i j) - sc Rc * s k / n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hexp (i j : Fin n) : Rt Rc i j * Bt A s k i j =
      Rc i j * A k i j - (s k / n) * Rc i j * (if i = j then 1 else 0) -
        (sc Rc / n) * A k i j * (if i = j then 1 else 0) +
          (sc Rc / n) * (s k / n) * (if i = j then 1 else 0) := by
    dsimp [Rt, Bt]
    split_ifs <;> ring
  simp only [hexp, sum_add_distrib, sum_sub_distrib, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  rw [htrace]
  change _ = _
  simp only [sc]
  field_simp
  ring

lemma mixed_bound (hn : 0 < n) (Rc : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Fin n → ℝ) (s : Fin n → ℝ)
    (htrace : ∀ k, ∑ i, A k i i = s k) :
    (2 * ∑ k, s k * (dN Rc A k - 2 / n * sc Rc * s k)) ^ 2 ≤
      16 * gg s * (nn Rc - sc Rc ^ 2 / n) * (dd A - gg s / n) := by
  have h := scalar_tensor_mixed_bound
    (fun z : Fin n × Fin n => Rt Rc z.1 z.2)
    (fun k (z : Fin n × Fin n) => Bt A s k z.1 z.2) s
  simp only [Fintype.sum_prod_type] at h
  have hd : ∀ k, dN Rc A k - 2 / n * sc Rc * s k =
      2 * ∑ i, ∑ j, Rt Rc i j * Bt A s k i j := by
    intro k
    rw [rt_bt hn Rc A s htrace]
    dsimp [dN]
    ring
  simp_rw [hd]
  have hleft : 2 * ∑ k, s k * (2 * ∑ i, ∑ j, Rt Rc i j * Bt A s k i j) =
      4 * ∑ k, s k * ∑ i, ∑ j, Rt Rc i j * Bt A s k i j := by
    simp only [mul_left_comm _ (2 : ℝ), ← mul_sum]
    ring
  rw [hleft]
  change _ ≤ 16 * gg s * nn (Rt Rc) * dd (Bt A s) at h
  rw [rt_sq hn Rc] at h
  rw [dd_decomp hn A s htrace, add_sub_cancel_right]
  exact h

lemma cross_bound (Rc : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Fin n → ℝ) (s : Fin n → ℝ) :
    (4 * ∑ k, s k * dN Rc A k) ^ 2 ≤ 64 * gg s * nn Rc * dd A := by
  have h := scalar_tensor_mixed_bound (fun z : Fin n × Fin n => Rc z.1 z.2)
    (fun k (z : Fin n × Fin n) => A k z.1 z.2) s
  simp only [Fintype.sum_prod_type] at h
  have hleft : 4 * ∑ k, s k * dN Rc A k =
      2 * (4 * ∑ k, s k * ∑ i, ∑ j, Rc i j * A k i j) := by
    simp only [dN, mul_left_comm _ (2 : ℝ), ← mul_sum]
  rw [hleft]
  dsimp [gg, nn, dd]
  nlinarith only [h]

lemma gradient_reaction (hn : 3 ≤ n) (Rc : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Fin n → ℝ) (s : Fin n → ℝ)
    (hpsd : Matrix.PosSemidef Rc) (htrace : ∀ k, ∑ i, A k i i = s k)
    (hdiv : ∀ k, ∑ i, A i i k = s k / 2) :
    4 * ∑ k, s k * dN Rc A k ≤ (296 * n : ℝ) * sc Rc * (dd A - gg s / n) := by
  exact scalar_gradient_evolution_bound (by omega : 1 ≤ n)
    (sc_nonneg Rc hpsd) (dd_nonneg A) (hh_nonneg (by omega) A s htrace)
    (nn_le_sq_sc Rc hpsd) (gg_nonneg s) (gg_le_dd A s htrace)
    (by ring) (gg_le_hh hn A s htrace hdiv) (cross_bound Rc A s) le_rfl

end GradPoint
end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
