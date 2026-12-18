import Mathlib
import Submission.Lib.CliffordRotations.RotationEnergy

/-! # Polynomial moments

Use every ordered monomial through degree n. Redundancy of these
coordinates makes their kernel invariant under orthogonal maps.
-/

open CliffordGaussianReturn MeasureTheory Set Filter
open Submission.Lib.CliffordProfile Submission.Lib.CliffordRound
open Submission.Lib.CliffordSobolev Submission.Lib.CliffordRotations
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Clifford__roundProjection

variable {k n : ℕ}

/-- The coordinates of the tensor powers from order zero through order n. -/
abbrev Mon (k n : ℕ) := Σ m : Fin (n+1), Fin m.val → Index k
abbrev Coeffs (k n : ℕ) := E (Mon k n)

def tensor (n : ℕ) (p : Pt k) : Coeffs k n := fun i => ∏ j, p (i.2 j)

def realize (k n : ℕ) : Coeffs k n →ₗ[ℝ] Fn k where
  toFun w p := dot (tensor n p) w
  map_add' w z := funext fun p => dot_add_right (tensor n p) w z
  map_smul' c w := funext fun p => dot_right (tensor n p) w c

theorem tensor_diff (i : Mon k n) :
    ContDiff ℝ ∞ (fun p : Pt k => tensor n p i) := by
  unfold tensor
  fun_prop

theorem tensor_kernel (p q : Pt k) (n : ℕ) :
    dot (tensor n p) (tensor n q) = ∑ m : Fin (n+1), dot p q ^ m.val := by
  rw [dot_def, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := Fintype.prod_sum (fun _ : Fin m.val => fun j : Index k => p j * q j)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib,
    tensor, dot_def] using h.symm

open MvPolynomial in
theorem realize_poly (w : Coeffs k n) :
    ∃ P : MvPolynomial (Index k) ℝ, P.totalDegree ≤ n ∧ realize k n w = polynomial P := by
  let P := ∑ i : Mon k n, (∏ j, MvPolynomial.X (i.2 j)) * C (w i)
  refine ⟨P, (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_), ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, add_zero]
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using Nat.le_of_lt_succ i.1.isLt
  · funext p
    change dot (tensor n p) w = eval p P
    simp [P, dot_def, tensor]

theorem realize_diff (w : Coeffs k n) : ContDiff ℝ ∞ (realize k n w) := by
  obtain ⟨P, -, he⟩ := realize_poly w
  rw [he]
  exact polynomial_diff P

theorem realize_trace (w : Coeffs k n) : PolynomialTrace n (realize k n w) := by
  obtain ⟨P, h, he⟩ := realize_poly w
  exact ⟨P, h, fun p _ => congrFun he p⟩

open MvPolynomial in
theorem monomial_form (s : Index k →₀ ℕ) (a : ℝ) :
    monomial s a ≠ 0 →
    ∃ (d : ℕ) (_ : d ≤ (monomial s a).totalDegree) (i : Fin d → Index k) (c : ℝ),
      ∀ p : Pt k, eval p (monomial s a) = c * ∏ j, p (i j) := by
  refine induction_on_monomial (motive := fun P : MvPolynomial (Index k) ℝ => P ≠ 0 →
    ∃ (d : ℕ) (_ : d ≤ P.totalDegree) (i : Fin d → Index k) (c : ℝ),
      ∀ p : Pt k, eval p P = c * ∏ j, p (i j)) ?_ ?_ s a
  · intro b _
    exact ⟨0, Nat.zero_le _, Fin.elim0, b, fun p => by simp⟩
  · intro P j ih hne
    obtain ⟨d, hd, i, c, he⟩ := ih (left_ne_zero_of_mul hne)
    refine ⟨d+1, ?_, Fin.cons j i, c, fun p => ?_⟩
    · rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
        totalDegree_X]
      exact Nat.succ_le_succ hd
    · rw [map_mul, eval_X, he, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring

open MvPolynomial in
theorem realize_surj (P : MvPolynomial (Index k) ℝ) (hP : P.totalDegree ≤ n) :
    ∃ w : Coeffs k n, realize k n w = polynomial P := by
  classical
  have h (s : Index k →₀ ℕ) (hs : s ∈ P.support) :
      ∃ w : Coeffs k n, realize k n w = polynomial (monomial s (P.coeff s)) := by
    have hn : monomial s (P.coeff s) ≠ 0 := by simp [mem_support_iff.mp hs]
    obtain ⟨d, hd, i, c, hi⟩ := monomial_form s _ hn
    have hdn := hd.trans ((totalDegree_monomial_le _ _).trans ((le_totalDegree hs).trans hP))
    let I : Mon k n := ⟨⟨d, Nat.lt_succ_of_le hdn⟩, i⟩
    refine ⟨c • axis I, ?_⟩
    funext p
    change dot (tensor n p) (c • axis I) = eval p _
    rw [dot_right, dot_of_axis, hi]
    rfl
  choose! w hw using h
  refine ⟨∑ s ∈ P.support, w s, ?_⟩
  rw [map_sum]
  funext p
  rw [Finset.sum_apply, polynomial]
  conv_rhs => rw [P.as_sum, map_sum]
  exact Finset.sum_congr rfl fun s hs => congrFun (hw s hs) p

def moments (n : ℕ) (f : Fn k) : Coeffs k n :=
  fun i => avg ((fun p => tensor n p i) * f)

theorem moments_pair {f : Fn k} (hf : Smooth f) (w : Coeffs k n) :
    dot w (moments n f) = avg (realize k n w * f) := by
  let F : Mon k n → Fn k := fun i => w i • ((fun p => tensor n p i) * f)
  have hF : ∀ i, Angular.smooth (F i) := fun i x hx =>
    (contDiffAt_const (c := w i)).smul ((tensor_diff i).contDiffAt.mul (hf x hx))
  have he : realize k n w * f = ∑ i, F i := by
    funext p
    rw [Pi.mul_apply, Finset.sum_apply]
    change dot (tensor n p) w * f p = _
    rw [dot_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp [F]; ring
  rw [he]
  change dot w (moments n f) = mean _
  rw [mean_sum hF, dot_def]
  exact Finset.sum_congr rfl fun i _ => (mean_scale _ _).symm

theorem orthogonal_of_moments {f : Fn k} (hf : Smooth f) (h : moments n f = 0) :
    Orthogonal n f := by
  rintro g ⟨P,hP,he⟩
  obtain ⟨w, hw⟩ := realize_surj P hP
  calc
    avg (g * f) = avg (realize k n w * f) := by
      rw [hw]
      exact mean_congr fun p hp => congrArg (· * f p) (he p hp)
    _ = 0 := by rw [← moments_pair hf, h]; simp [dot_def]

end Submission.Obl.Clifford__roundProjection
