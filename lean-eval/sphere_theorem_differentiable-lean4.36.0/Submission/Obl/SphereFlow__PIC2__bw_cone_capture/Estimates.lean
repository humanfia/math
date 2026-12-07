import Submission.Obl.SphereFlow__PIC2__bw_cone_capture.Basic
import Submission.Obl.SphereFlow__PIC2__bw_cone_capture.Parameters

namespace Submission.Obl.SphereFlow__PIC2__bw_cone_capture

open scoped BigOperators
open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
open Submission.Obl.SphereFlow__PIC2__bw_deform_algebra
open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder
  (Vec form form_apply form_add form_smul form_round dot dot_apply dot_self_nonneg)
open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin
  (Frame IsFrame PIC test test_sub_round round_test_le_four)
open Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds
  (qf qf_le_trace trace_nonneg)

variable {n : ℕ}

lemma mul_lower_bound {t M : ℝ} (x : ℝ) (ht : 0 ≤ t) (hM : t ≤ M) :
    -|x| * M ≤ x * t := by
  calc
    -|x| * M = -(|x| * M) := by ring
    _ ≤ -(|x| * t) := neg_le_neg (mul_le_mul_of_nonneg_left hM (abs_nonneg x))
    _ ≤ x * t := by simpa only [abs_mul, abs_of_nonneg ht] using neg_abs_le (x * t)

lemma perturbed_pic {μ M a b : ℝ} {R : Tensor n}
    (hμ : 0 < μ) (hpic : PIC (R - μ • round n))
    (hR : ∀ v, 0 ≤ qf (ric R) v) (hs : 0 ≤ scal R) (hM : scal R ≤ M)
    (hsmall : (8 * |b| + 4 * |2 * (a - b) / (n : ℝ)|) * M ≤ μ) :
    PIC (deformation a b R) := by
  have halg : Alg R := by
    have h : Alg (R - μ • round n) := hpic.1
    simpa only [sub_add_cancel] using h.add (alg_round.smul μ)
  refine ⟨alg_deformation a b halg, ?_⟩
  intro e he x y hx hy
  have hm := hpic.2 e he x y hx hy
  have heq : test (R - μ • round n) e x y =
      test R e x y - μ * (1 + x^2 + y^2 + x^2*y^2) := test_sub_round R μ he x y
  rw [heq] at hm
  have hw0 : 0 ≤ 1 + x^2 + y^2 + x^2*y^2 := by positivity
  have hw1 : 1 ≤ 1 + x^2 + y^2 + x^2*y^2 := by
    nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  have hw4 := round_test_le_four hx hy
  have ht : μ ≤ test R e x y := by nlinarith
  obtain ⟨hk0, hk8⟩ := test_kn_bounds R hR he hx hy
  have hbk := mul_lower_bound b hk0 hk8
  have hgw := mul_lower_bound (2 * (a - b) / (n : ℝ))
    (mul_nonneg hs hw0) (mul_le_mul_of_nonneg_left hw4 hs)
  have hsc := mul_le_mul_of_nonneg_left hM
    (show 0 ≤ 8 * |b| + 4 * |2 * (a - b) / (n : ℝ)| by positivity)
  rw [test_deformation a b R he]
  nlinarith

lemma perturbed_ricci (hn : (n : ℝ) ≠ 0) {μ M a b p : ℝ} {R : Tensor n}
    (hR : ∀ v, μ * dot v v ≤ qf (ric R) v) (hs : 0 ≤ scal R) (hM : scal R ≤ M)
    (hsmall : Good n μ M a b p) (v : Vec n) :
    p * scal (deformation a b R) / (n : ℝ) * dot v v ≤
      qf (ric (deformation a b R)) v := by
  let r := 1 + ((n : ℝ) - 2) * b
  let c := b + 2 * ((n : ℝ) - 1) * (a - b) / (n : ℝ) -
    p * (1 + 2 * ((n : ℝ) - 1) * a) / (n : ℝ)
  have hr : 0 ≤ r := hsmall.1
  have hc : |c| * M ≤ r * μ := hsmall.2.2
  have hc' : 0 ≤ r * μ + c * scal R := by
    have h := mul_lower_bound c hs hM
    linarith
  have h1 := mul_nonneg hc' (dot_self_nonneg v)
  have h2 := mul_le_mul_of_nonneg_left (hR v) hr
  rw [qf_deformation, scal_deformation hn]
  dsimp [r, c] at h1 h2
  simp only [div_eq_mul_inv] at h1 ⊢
  nlinarith only [h1, h2]

lemma perturbation (hn : 0 < n) {μ M a b p : ℝ} {R : Tensor n}
    (hμ : 0 < μ) (hpic : PIC (R - μ • round n))
    (hR : ∀ v, μ * dot v v ≤ qf (ric R) v) (hM : scal R ≤ M)
    (hsmall : Good n μ M a b p) :
    PIC (deformation a b R) ∧ ∀ v : Vec n,
      p * scal (deformation a b R) / (n : ℝ) * dot v v ≤
        qf (ric (deformation a b R)) v := by
  have hR0 : ∀ v, 0 ≤ qf (ric R) v := fun v =>
    (mul_nonneg hμ.le (dot_self_nonneg v)).trans (hR v)
  have hs : 0 ≤ scal R := trace_nonneg (ric R) hR0 hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  exact ⟨perturbed_pic hμ hpic hR0 hs hM hsmall.2.1,
    perturbed_ricci hn0 hR hs hM hsmall⟩

end Submission.Obl.SphereFlow__PIC2__bw_cone_capture
