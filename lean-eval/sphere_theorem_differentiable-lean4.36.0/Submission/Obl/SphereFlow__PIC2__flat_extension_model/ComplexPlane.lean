import Submission.Obl.SphereFlow__PIC2__flat_extension_model.Takagi
import Submission.Obl.SphereFlow__PIC2__flat_extension_model.Normalize

namespace Submission.Obl.SphereFlow__PIC2__flat_extension_model

open Finset
open scoped ComplexConjugate

abbrev CVec (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev RVec (n : ℕ) := EuclideanSpace ℝ (Fin n)

def realVec {n : ℕ} (z : CVec n) : RVec n := WithLp.toLp 2 (fun i => (z i).re)
def imagVec {n : ℕ} (z : CVec n) : RVec n := WithLp.toLp 2 (fun i => (z i).im)

noncomputable def complexDot (n : ℕ) : CVec n →ₗ[ℂ] CVec n →ₗ[ℂ] ℂ where
  toFun x := {
    toFun := fun y => ∑ i, x i * y i
    map_add' := by intros; simp [mul_add, sum_add_distrib]
    map_smul' := by intros; simp [mul_left_comm, Finset.mul_sum] }
  map_add' := by intros; ext; simp [add_mul, sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_assoc, Finset.mul_sum]

@[simp] theorem complexDot_apply {n : ℕ} (x y : CVec n) :
    complexDot n x y = ∑ i, x i * y i := rfl

theorem complexDot_symm {n : ℕ} (x y : CVec n) : complexDot n x y = complexDot n y x := by
  simp [mul_comm]

theorem complexDot_re {n : ℕ} (x y : CVec n) :
    (complexDot n x y).re = inner ℝ (realVec x) (realVec y) -
      inner ℝ (imagVec x) (imagVec y) := by
  simp [complexDot_apply, realVec, imagVec, PiLp.inner_apply, Complex.mul_re,
    sum_sub_distrib, mul_comm]

theorem complexDot_im {n : ℕ} (x y : CVec n) :
    (complexDot n x y).im = inner ℝ (realVec x) (imagVec y) +
      inner ℝ (imagVec x) (realVec y) := by
  simp [complexDot_apply, realVec, imagVec, PiLp.inner_apply, Complex.mul_im,
    sum_add_distrib, mul_comm]

theorem complexInner_re {n : ℕ} (x y : CVec n) :
    (inner ℂ x y).re = inner ℝ (realVec x) (realVec y) +
      inner ℝ (imagVec x) (imagVec y) := by
  simp [realVec, imagVec, PiLp.inner_apply, Complex.mul_re, sum_add_distrib, mul_comm]

theorem complexInner_im {n : ℕ} (x y : CVec n) :
    (inner ℂ x y).im = inner ℝ (realVec x) (imagVec y) -
      inner ℝ (imagVec x) (realVec y) := by
  simp [realVec, imagVec, PiLp.inner_apply, Complex.mul_im, sum_add_distrib, sum_neg_distrib, mul_comm]
  ring

def realFrame {n : ℕ} (u v : CVec n) : Fin 4 → RVec n :=
  ![realVec u, imagVec u, realVec v, imagVec v]

theorem realFrame_orthogonal {n : ℕ} (u v : CVec n)
    (hH : inner ℂ u v = 0) (hB : complexDot n u v = 0)
    (hU : (complexDot n u u).im = 0) (hV : (complexDot n v v).im = 0) :
    ∀ i j, i ≠ j → inner ℝ (realFrame u v i) (realFrame u v j) = 0 := by
  have hr := congrArg Complex.re hH
  have hi := congrArg Complex.im hH
  have hbr := congrArg Complex.re hB
  have hbi := congrArg Complex.im hB
  rw [complexInner_re] at hr
  rw [complexInner_im] at hi
  rw [complexDot_re] at hbr
  rw [complexDot_im] at hbi hU hV
  simp only [Complex.zero_re, Complex.zero_im] at hr hi hbr hbi
  have h01 : inner ℝ (realVec u) (imagVec u) = 0 := by
    have hc := real_inner_comm (imagVec u) (realVec u)
    linarith
  have h23 : inner ℝ (realVec v) (imagVec v) = 0 := by
    have hc := real_inner_comm (imagVec v) (realVec v)
    linarith
  have h02 : inner ℝ (realVec u) (realVec v) = 0 := by linarith
  have h13 : inner ℝ (imagVec u) (imagVec v) = 0 := by linarith
  have h03 : inner ℝ (realVec u) (imagVec v) = 0 := by linarith
  have h12 : inner ℝ (imagVec u) (realVec v) = 0 := by linarith
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [realFrame, real_inner_comm]

theorem norm_imagVec_le_realVec {n : ℕ} (u : CVec n)
    (h : 0 ≤ (complexDot n u u).re) : ‖imagVec u‖ ≤ ‖realVec u‖ := by
  rw [complexDot_re, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (imagVec u), norm_nonneg (realVec u)]

set_option maxHeartbeats 1000000 in
theorem complex_pair_normal_form {n : ℕ} (z w : CVec n) :
    ∃ (u v : CVec n) (a b c d : ℂ),
      a • u + b • v = z ∧ c • u + d • v = w ∧
      (∀ i j, i ≠ j → inner ℝ (realFrame u v i) (realFrame u v j) = 0) ∧
      ‖imagVec u‖ ≤ ‖realVec u‖ ∧ ‖imagVec v‖ ≤ ‖realVec v‖ := by
  let U := Submodule.span ℂ (Set.range (![z,w] : Fin 2 → CVec n))
  have hdim : Module.finrank ℂ U ≤ 2 := by
    simpa only [Set.finrank, Fintype.card_fin] using
      (finrank_range_le_card (R := ℂ) (![z,w] : Fin 2 → CVec n))
  let B : U →ₗ[ℂ] U →ₗ[ℂ] ℂ := (complexDot n).compl₁₂ U.subtype U.subtype
  obtain ⟨u,v,hspan,huv,hB,hU,hV,hUp,hVp⟩ :=
    exists_takagi_pair_nonneg (E := U) (by simpa using hdim) B (fun x y => complexDot_symm (n := n) (x : CVec n) (y : CVec n))
  have hz : z ∈ U := Submodule.subset_span ⟨0, by simp⟩
  have hw : w ∈ U := Submodule.subset_span ⟨1, by simp⟩
  obtain ⟨a,b,hz'⟩ := hspan ⟨z,hz⟩
  obtain ⟨c,d,hw'⟩ := hspan ⟨w,hw⟩
  refine ⟨(u : CVec n), (v : CVec n), a, b, c, d,
    congrArg (fun t : U => (t : CVec n)) hz',
    congrArg (fun t : U => (t : CVec n)) hw', ?_,
    norm_imagVec_le_realVec (n := n) (u : CVec n) hUp,
    norm_imagVec_le_realVec (n := n) (v : CVec n) hVp⟩
  exact realFrame_orthogonal (n := n) (u : CVec n) (v : CVec n) huv hB hU hV

end Submission.Obl.SphereFlow__PIC2__flat_extension_model
