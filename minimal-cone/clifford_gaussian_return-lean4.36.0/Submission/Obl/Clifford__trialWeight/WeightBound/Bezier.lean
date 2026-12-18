-- Adapted from o046 x0120 14384ee, WeightBound/Bezier.lean
import Submission.Lib.CliffordTrialChart

/-! ## Bernstein polynomials on the complex triangle

At node (k,i) we have taken i left steps, k-i right steps, and an
unspecified number of bottom steps. The control net is indexed by k and i.
Bounds on adjacent differences propagate without differentiating the
polynomial or using any powers of the reciprocal of the first coordinate.
-/
open Real Set Filter Metric Submission.Lib.CliffordEllipse.Ellipse
open Submission.Lib.CliffordJetTransport (band gauge_band)
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialWeight.Bezier

abbrev Net := ℕ → ℕ → ℝ

def node (C : Net) (z : Space) : ℕ → ℕ → ℕ → ℂ
  | 0, k, i => C k i
  | d+1, k, i => bottom z * node C z d k i + left z * node C z d (k+1) (i+1) +
      right z * node C z d (k+1) i

def surface (N : ℕ) (C : Net) (z : Space) := node C z N 0 0

variable {N d k i : ℕ} {C : Net} {m M B : ℝ} {z : Space}

structure Bounds (N : ℕ) (C : Net) (m M B : ℝ) : Prop where
  lower : ∀ k ≤ N, ∀ i ≤ k, m ≤ C k i
  upper : ∀ k ≤ N, ∀ i ≤ k, |C k i| ≤ M
  adjacent : ∀ k < N, ∀ i ≤ k,
    |C (k+1) (i+1)-C k i| ≤ B ∧ |C (k+1) i-C k i| ≤ B

theorem smooth_node (C : Net) (d k i : ℕ) : ContDiff ℂ ∞ (fun z => node C z d k i) := by
  induction d generalizing k i with
  | zero => simp only [node]; exact contDiff_const
  | succ d ih =>
    simp only [node,bottom,left,right]
    fun_prop

theorem smooth (N : ℕ) (C : Net) : ContDiff ℂ ∞ (surface N C) := smooth_node C N 0 0

theorem level {x y w : ℂ} {b : ℝ} (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) (hw : ‖w‖ ≤ b) :
    ‖bottom z * x + left z * y + right z * w‖ ≤ gauge z * b := by
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  unfold Submission.Lib.CliffordEllipse.Ellipse.gauge
  rw [norm_mul,norm_mul,norm_mul,add_mul,add_mul]
  gcongr

theorem norm_node (h : Bounds N C m M B) (hk : k + d ≤ N) (hi : i ≤ k) (z : Space) :
    ‖node C z d k i‖ ≤ gauge z ^ d * M := by
  induction d generalizing k i with
  | zero =>
    rw [node,Complex.norm_real,Real.norm_eq_abs,pow_zero,one_mul]
    exact h.upper _ hk _ hi
  | succ d ih =>
    rw [node,pow_succ',mul_assoc]
    exact level (ih (by omega) hi) (ih (by omega) (by omega)) (ih (by omega) (by omega))

theorem norm_le (h : Bounds N C m M B) (z : Space) : ‖surface N C z‖ ≤ gauge z ^ N * M :=
  norm_node h (by omega) (by omega) z

theorem differences (h : Bounds N C m M B) (hk : k+d < N) (hi : i ≤ k) (z : Space) :
    ‖node C z d (k+1) (i+1)-node C z d k i‖ ≤ gauge z ^ d * B ∧
    ‖node C z d (k+1) i-node C z d k i‖ ≤ gauge z ^ d * B := by
  induction d generalizing k i with
  | zero =>
    simp only [node,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,pow_zero,one_mul]
    exact h.adjacent k hk i hi
  | succ d ih =>
    have h₀ := ih (k := k) (i := i) (by omega) hi
    have h₁ := ih (k := k+1) (i := i+1) (by omega) (by omega)
    have h₂ := ih (k := k+1) (i := i) (by omega) (by omega)
    rw [pow_succ',mul_assoc]
    constructor
    · convert level (z := z) h₀.1 h₁.1 h₂.1 using 2
      simp only [node]
      ring
    · convert level (z := z) h₀.2 h₁.2 h₂.2 using 2
      simp only [node]
      ring

theorem lower_node (h : Bounds N C m M B) (hk : k+d ≤ N) (hi : i ≤ k)
    {s y : ℝ} (hs : s ≤ 1) (hy : |y| ≤ s) : m ≤ (node C (s,y) d k i).re := by
  induction d generalizing k i with
  | zero => exact h.lower _ hk _ hi
  | succ d ih =>
    have h₀ := ih (k := k) (i := i) (by omega) hi
    have h₁ := ih (k := k+1) (i := i+1) (by omega) (by omega)
    have h₂ := ih (k := k+1) (i := i) (by omega) (by omega)
    rw [node,show bottom (s,y) = ((1-s:ℝ):ℂ) by simp [bottom],
      show left (s,y) = (((s+y)/2:ℝ):ℂ) by simp [left],
      show right (s,y) = (((s-y)/2:ℝ):ℂ) by simp [right]]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    obtain ⟨ha,hb⟩ := abs_le.mp hy
    linarith only [mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 1-s by linarith),
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (s+y)/2 by linarith),
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (s-y)/2 by linarith)]

theorem change (h : Bounds N C m M B) (hk : k+d ≤ N) (hi : i ≤ k)
    {s y δ : ℝ} (hs : s ≤ 1) (hy : |y| ≤ s) (hu : ‖left z-left (s,y)‖ ≤ δ)
    (hv : ‖right z-right (s,y)‖ ≤ δ) (hδ : 0 ≤ δ) (hB : 0 ≤ B) :
    ‖node C z d k i - node C (s,y) d k i‖ ≤ d * gauge z ^ d * (2*δ*B) := by
  induction d generalizing k i with
  | zero => simp [node]
  | succ d ih =>
    let q : Space := (s,y)
    have e : gauge q = 1 := real_gauge hy hs
    have h₀ := ih (k := k) (i := i) (by omega) hi
    have h₁ := ih (k := k+1) (i := i+1) (by omega) (by omega)
    have h₂ := ih (k := k+1) (i := i) (by omega) (by omega)
    have hx := differences (d := d) h (by omega : k+d<N) hi q
    rw [e,one_pow,one_mul] at hx
    have hz := level (z := z) h₀ h₁ h₂
    have hd := norm_add_le _ _ |>.trans
      (add_le_add ((norm_mul_le _ _).trans (mul_le_mul hu hx.1 (norm_nonneg _) hδ))
        ((norm_mul_le _ _).trans (mul_le_mul hv hx.2 (norm_nonneg _) hδ)))
    refine le_trans ?_ (show gauge z * (d * gauge z ^ d * (2*δ*B)) + (δ*B+δ*B)
        ≤ ((d+1:ℕ):ℝ) * gauge z ^ (d+1) * (2*δ*B) by
      have ht := mul_le_mul_of_nonneg_right (one_le_pow₀ (gauge_one z) (n := d+1))
        (show 0 ≤ 2*δ*B by positivity)
      push_cast
      linear_combination ht)
    refine le_trans ?_ ((norm_add_le _ _).trans (add_le_add hz hd))
    apply le_of_eq
    congr 1
    simp only [q,node,bottom,left,right]
    ring

end Submission.Obl.Clifford__trialWeight.Bezier
