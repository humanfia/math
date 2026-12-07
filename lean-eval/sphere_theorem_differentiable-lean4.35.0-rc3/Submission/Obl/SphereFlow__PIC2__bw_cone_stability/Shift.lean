import Submission.Obl.SphereFlow__PIC2__bw_cone_stability.Basic

open scoped BigOperators Topology

namespace Submission.Obl.SphereFlow__PIC2__bw_cone_stability

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step (Tensor Alg round scal alg_round scal_smul)
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
open Submission.Obl.SphereFlow__PIC2__bw_deform_algebra
open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin (PIC test IsFrame Frame)
open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder (form dot)

noncomputable section

variable {n : ℕ}

lemma test_add_round (R : Tensor n) (c : ℝ) {e : Frame n} (he : IsFrame e) (x y : ℝ) :
    test (R + c • round n) e x y = test R e x y + c * (1 + x^2 + y^2 + x^2*y^2) := by
  change test (R + c • SphereFlow__PIC2__shifted_pinching_remainder.round n) e x y = _
  unfold IsFrame at he
  simp only [test, SphereFlow__PIC2__shifted_pinching_remainder.form_add,
    SphereFlow__PIC2__shifted_pinching_remainder.form_smul,
    SphereFlow__PIC2__shifted_pinching_remainder.form_round, he]
  norm_num
  ring

lemma gap_add_round (hn : (n : ℝ) ≠ 0) (p c : ℝ) (R : Tensor n) (v : Fin n → ℝ) :
    gap p (R + c • round n) v = gap p R v +
      c * ((n : ℝ) - 1) * (1 - p) * (∑ i, v i * v i) := by
  have hr : (∑ i, ∑ j, ric (R + c • round n) i j * v i * v j) =
      (∑ i, ∑ j, ric R i j * v i * v j) + c * ((n : ℝ) - 1) * (∑ i, v i * v i) := by
    simp only [ric_add, ric_smul, ric_round, add_mul, Finset.sum_add_distrib]
    simp [mul_ite, ite_mul, ← Finset.mul_sum, mul_assoc]
  unfold gap
  rw [hr, scal_add, scal_smul, scal_round]
  field_simp
  ring

/-- Pull the additional round tensor back using the deformation at the new parameter. -/
def shift (a b : ℝ → ℝ) (h : ℝ) (z : ℝ × Tensor n) : Tensor n :=
  inverse (a (z.1 + h)) (b (z.1 + h)) (deformation (a z.1) (b z.1) z.2 + round n)

lemma shift_zero (hn : 4 ≤ n) (a b : ℝ → ℝ) {s : ℝ}
    (ha : 0 ≤ a s) (hb : 0 ≤ b s) (S : Tensor n) :
    shift a b 0 (s, S) = S + (1 + 2 * ((n : ℝ) - 1) * a s)⁻¹ • round n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  obtain ⟨hk, hu⟩ := denom_pos hn ha hb
  have hd : deformation (a s) (b s)
      (S + (1 + 2 * ((n : ℝ) - 1) * a s)⁻¹ • round n) =
      deformation (a s) (b s) S + round n := by
    rw [deformation_add, deformation_smul, deformation_round hn0, smul_smul,
      inv_mul_cancel₀ hk.ne', one_smul]
  simp only [shift, add_zero]
  rw [← hd, inverse_deformation _ _ hn0 hu.ne' hk.ne']

lemma shift_alg (a b : ℝ → ℝ) (h s : ℝ) {S : Tensor n} (hS : Alg S) :
    Alg (shift a b h (s, S)) :=
  alg_inverse _ _ ((alg_deformation _ _ hS).add alg_round)

lemma continuousAt_shift (hn : 4 ≤ n) {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    {s : ℝ} (has : 0 ≤ a s) (hbs : 0 ≤ b s) (S : Tensor n) :
    ContinuousAt (fun q : ℝ × (ℝ × Tensor n) => shift a b q.1 q.2) (0, (s, S)) := by
  obtain ⟨hk, hu⟩ := denom_pos hn has hbs
  have hkn := continuous_kn (n := n)
  have hscal := continuous_scal (n := n)
  have hA : 1 + 2 * ((n : ℝ) - 1) * a (s + 0) ≠ 0 := by simpa using hk.ne'
  have hB : 1 + ((n : ℝ) - 2) * b (s + 0) ≠ 0 := by simpa using hu.ne'
  unfold shift inverse deformation
  fun_prop (disch := assumption)

lemma shift_zero_pic_positive (hn : 4 ≤ n) (a b : ℝ → ℝ) {s : ℝ}
    (ha : 0 ≤ a s) (hb : 0 ≤ b s) {S : Tensor n} (hS : PIC S)
    {e : Frame n} (he : IsFrame e) {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) : 0 < test (shift a b 0 (s, S)) e x y := by
  rw [shift_zero hn a b ha hb, test_add_round S _ he]
  have hc := inv_pos.mpr (denom_pos hn ha hb).1
  have htest := hS.2 e he x y hx hy
  have hround : 0 < 1 + x^2 + y^2 + x^2*y^2 := by positivity
  exact add_pos_of_nonneg_of_pos htest (mul_pos hc hround)

lemma shift_zero_gap_positive (hn : 4 ≤ n) (a b : ℝ → ℝ) {s p : ℝ}
    (ha : 0 ≤ a s) (hb : 0 ≤ b s) (hp : p < 1) {S : Tensor n} (hS : Pinch p S)
    {v : Fin n → ℝ} (hv : (∑ i, v i * v i) = 1) :
    0 < gap p (shift a b 0 (s, S)) v := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  rw [shift_zero hn a b ha hb, gap_add_round hn0, hv, mul_one]
  have hc := inv_pos.mpr (denom_pos hn ha hb).1
  have hgap : 0 ≤ gap p S v := sub_nonneg.mpr (hS v)
  apply add_pos_of_nonneg_of_pos hgap
  exact mul_pos (mul_pos hc (by linarith)) (sub_pos.mpr hp)

end
end Submission.Obl.SphereFlow__PIC2__bw_cone_stability
