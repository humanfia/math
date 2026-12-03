import LeanPool.NavierStokesAndEuler.Euler.Foundations.SpatialCutoffs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section

namespace Submission.Obl.br3_unit_shell_of_oscillatory

open Set Filter MeasureTheory
open scoped Topology ContDiff

/-- A monotone Gevrey transition, recentered in the squared radius. -/
def radialTransition (R u : ℝ) : ℝ :=
  EulerGevreyCutoff.transition (u - (R ^ 2 + 1))

lemma radialTransition_contDiff (R : ℝ) : ContDiff ℝ ∞ (radialTransition R) :=
  EulerGevreyCutoff.transition_contDiff.comp (contDiff_id.sub contDiff_const)

lemma radialTransition_zero {R u : ℝ} (hu : u ≤ R ^ 2) : radialTransition R u = 0 :=
  EulerGevreyCutoff.transition_zero_of_le _ (by linarith)

lemma radialTransition_one {R u : ℝ} (hu : R ^ 2 + 2 ≤ u) : radialTransition R u = 1 :=
  EulerGevreyCutoff.transition_one_of_ge _ (by linarith)

lemma radialTransition_mem_Icc (R u : ℝ) : radialTransition R u ∈ Icc (0 : ℝ) 1 :=
  EulerGevreyCutoff.transition_mem_unitInterval _

lemma radialTransition_monotone (R : ℝ) : Monotone (radialTransition R) :=
  fun _ _ h => EulerGevreyCutoff.transition_monotone (sub_le_sub_right h _)

lemma radialTransition_deriv_nonneg (R u : ℝ) : 0 ≤ deriv (radialTransition R) u :=
  (radialTransition_monotone R).deriv_nonneg

lemma radialTransition_gevrey (R : ℝ) (n : ℕ) (u : ℝ) :
    |iteratedDeriv n (radialTransition R) u| ≤
      (1 + 3 / EulerGevreyCutoff.bumpMass) * 16 ^ n * (n.factorial : ℝ) ^ 2 := by
  change |iteratedDeriv n (fun t => EulerGevreyCutoff.transition (t - (R ^ 2 + 1))) u| ≤ _
  rw [iteratedDeriv_comp_sub_const]
  exact EulerGevreyCutoff.transition_gevrey_bound n (u - (R ^ 2 + 1))

/-- The inverse square root appearing in the Hessian of the distance phase. -/
def inverseRoot (u : ℝ) : ℝ := (1 + u) ^ (-(1 / 2 : ℝ))

lemma inverseRoot_contDiffOn : ContDiffOn ℝ ∞ inverseRoot (Ioi (-1)) := by
  exact (contDiffOn_const.add contDiffOn_id).rpow_const_of_ne (fun u hu => by
    change 1 + u ≠ 0
    simp only [mem_Ioi] at hu
    linarith)

lemma inverseRoot_eq_sqrt {u : ℝ} (hu : -1 < u) :
    inverseRoot u = (Real.sqrt (1 + u))⁻¹ := by
  rw [inverseRoot, Real.rpow_neg (by linarith : 0 ≤ 1 + u), Real.sqrt_eq_rpow]

lemma inverseRoot_pos {u : ℝ} (hu : -1 < u) : 0 < inverseRoot u :=
  Real.rpow_pos_of_pos (by linarith) _

lemma inverseRoot_le_one {u : ℝ} (hu : 0 ≤ u) : inverseRoot u ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)

/-- The derivative of the scalar radial primitive. -/
def radialSlope (R u : ℝ) : ℝ :=
  ((1 - radialTransition R u) * inverseRoot u + radialTransition R u) / 2

lemma radialSlope_contDiffOn (R : ℝ) :
    ContDiffOn ℝ ∞ (radialSlope R) (Ioi (-1)) :=
  (((contDiffOn_const.sub (radialTransition_contDiff R).contDiffOn).mul
    inverseRoot_contDiffOn).add (radialTransition_contDiff R).contDiffOn).div_const 2

lemma radialSlope_continuousOn (R : ℝ) :
    ContinuousOn (radialSlope R) (Ioi (-1)) := (radialSlope_contDiffOn R).continuousOn

lemma radialSlope_eq_sqrt {R u : ℝ} (hu : -1 < u) (hR : u ≤ R ^ 2) :
    radialSlope R u = 1 / (2 * Real.sqrt (1 + u)) := by
  simp [radialSlope, radialTransition_zero hR, inverseRoot_eq_sqrt hu, div_eq_mul_inv]

lemma radialSlope_eq_half {R u : ℝ} (hu : R ^ 2 + 2 ≤ u) :
    radialSlope R u = 1 / 2 := by
  simp [radialSlope, radialTransition_one hu]

lemma radialSlope_pos (R : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 < radialSlope R u := by
  have ht := radialTransition_mem_Icc R u
  have hi := inverseRoot_pos (show -1 < u by linarith)
  by_cases ht1 : radialTransition R u = 1
  · simp [radialSlope, ht1]
  · have : 0 < 1 - radialTransition R u := sub_pos.2 (lt_of_le_of_ne ht.2 ht1)
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos this hi) ht.1) (by norm_num)

lemma radialSlope_le_half (R : ℝ) {u : ℝ} (hu : 0 ≤ u) : radialSlope R u ≤ 1 / 2 := by
  have ht := radialTransition_mem_Icc R u
  have h := mul_le_mul_of_nonneg_left (inverseRoot_le_one hu) (sub_nonneg.mpr ht.2)
  unfold radialSlope
  linarith

/-- The scalar primitive agrees with `sqrt (1 + u)` before the transition. -/
def radialPrimitive (R u : ℝ) : ℝ := 1 + ∫ t in (0 : ℝ)..u, radialSlope R t

lemma radialPrimitive_hasDerivAt (R : ℝ) {u : ℝ} (hu : -1 < u) :
    HasDerivAt (radialPrimitive R) (radialSlope R u) u := by
  have hI : uIcc (0 : ℝ) u ⊆ Ioi (-1) := by
    intro t ht
    change -1 < t
    exact lt_of_lt_of_le (lt_min (by norm_num : (-1 : ℝ) < 0) hu) ht.1
  have hc := radialSlope_continuousOn R
  have hi : IntervalIntegrable (radialSlope R) volume 0 u :=
    (hc.mono hI).intervalIntegrable
  have hcu : ContinuousAt (radialSlope R) u := hc.continuousAt (Ioi_mem_nhds hu)
  exact (intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc u hu) hcu).const_add 1

lemma radialPrimitive_deriv {R u : ℝ} (hu : -1 < u) :
    deriv (radialPrimitive R) u = radialSlope R u :=
  (radialPrimitive_hasDerivAt R hu).deriv

lemma radialPrimitive_contDiffOn (R : ℝ) :
    ContDiffOn ℝ ∞ (radialPrimitive R) (Ioi (-1)) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun u hu => (radialPrimitive_hasDerivAt R hu).differentiableAt.differentiableWithinAt, ?_⟩
  exact (radialSlope_contDiffOn R).congr (fun u hu => radialPrimitive_deriv hu)

lemma radialPrimitive_eq_sqrt (R : ℝ) {u : ℝ} (hu : 0 ≤ u) (huR : u ≤ R ^ 2) :
    radialPrimitive R u = Real.sqrt (1 + u) := by
  have hc : ContinuousOn (radialSlope R) (uIcc 0 u) :=
    (radialSlope_continuousOn R).mono (by
      rw [uIcc_of_le hu]
      intro t ht
      exact show -1 < t from by linarith [ht.1])
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => Real.sqrt (1 + t)) (f' := radialSlope R)
    (a := 0) (b := u) (fun t ht => by
      rw [uIcc_of_le hu] at ht
      rw [radialSlope_eq_sqrt (by linarith [ht.1]) (ht.2.trans huR)]
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_sqrt (show 1 + t ≠ 0 by linarith [ht.1])).comp t
          ((hasDerivAt_id t).const_add 1))
    hc.intervalIntegrable
  simpa [radialPrimitive] using congrArg (fun t : ℝ => 1 + t) hi

lemma half_descPochhammer_bound (n : ℕ) :
    |(descPochhammer ℝ n).eval (-(1 / 2 : ℝ))| ≤ (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast, abs_mul, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have ha : |-(1 / 2 : ℝ) - n| ≤ n + 1 := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    nlinarith [abs_nonneg ((descPochhammer ℝ n).eval (-(1 / 2 : ℝ)))]

lemma inverseRoot_iteratedDeriv_bound (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |iteratedDeriv n inverseRoot u| ≤ (n.factorial : ℝ) := by
  have he : inverseRoot = (fun t : ℝ => (t + 1) ^ (-(1 / 2 : ℝ))) := by
    funext t
    simp [inverseRoot, add_comm]
  rw [he, iteratedDeriv_comp_add_const n (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) 1,
    iteratedDeriv_eq_iterate]
  dsimp only
  rw [Real.iter_deriv_rpow_const, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ u + 1) _)]
  have hb : (u + 1) ^ (-(1 / 2 : ℝ) - n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  exact (mul_le_mul (half_descPochhammer_bound n) hb
    (Real.rpow_nonneg (by linarith) _) (by positivity)).trans_eq (mul_one _)

/-- Fixed constant in the cutoff bounds. -/
def cutoffSize : ℝ := 1 + 3 / EulerGevreyCutoff.bumpMass

lemma cutoffSize_one_le : 1 ≤ cutoffSize := by
  dsimp [cutoffSize]
  have h := div_nonneg (by norm_num : (0 : ℝ) ≤ 3) EulerGevreyCutoff.bumpMass_pos.le
  linarith

lemma transition_majorant (R : ℝ) (n : ℕ) (u : ℝ) :
    |iteratedDeriv n (radialTransition R) u| ≤ cutoffSize * EulerGevrey.majorant 16 0 n := by
  simpa [cutoffSize, EulerGevrey.majorant, mul_assoc] using radialTransition_gevrey R n u

lemma complement_transition_majorant (R : ℝ) (n : ℕ) (u : ℝ) :
    |iteratedDeriv n (fun t => 1 - radialTransition R t) u| ≤
      cutoffSize * EulerGevrey.majorant 16 0 n := by
  cases n with
  | zero =>
    have ht := radialTransition_mem_Icc R u
    simpa [EulerGevrey.majorant, abs_of_nonneg (sub_nonneg.mpr ht.2)] using
      (show 1 - radialTransition R u ≤ cutoffSize by linarith [cutoffSize_one_le, ht.1])
  | succ n =>
    simpa only [iteratedDeriv_const_sub (Nat.succ_pos n), iteratedDeriv_neg, abs_neg] using
      transition_majorant R (n + 1) u

lemma inverseRoot_majorant (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |iteratedDeriv n inverseRoot u| ≤ EulerGevrey.majorant 16 0 n := by
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  have hp : (1 : ℝ) ≤ 16 ^ n := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (n.factorial : ℝ) := inverseRoot_iteratedDeriv_bound n hu
    _ ≤ (n.factorial : ℝ) ^ 2 := by nlinarith
    _ ≤ 16 ^ n * (n.factorial : ℝ) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hp
    _ = EulerGevrey.majorant 16 0 n := by simp [EulerGevrey.majorant]

lemma radialSlope_majorant (R : ℝ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |iteratedDeriv n (radialSlope R) u| ≤ 2 * cutoffSize * EulerGevrey.majorant 16 0 n := by
  have hcs : 0 ≤ cutoffSize := le_trans zero_le_one cutoffSize_one_le
  have hf : ContDiffAt ℝ n (fun t => 1 - radialTransition R t) u :=
    (contDiff_const.sub (radialTransition_contDiff R)).contDiffAt.of_le (by simp)
  have hg : ContDiffAt ℝ n inverseRoot u :=
    ((inverseRoot_contDiffOn u (show -1 < u by linarith)).contDiffAt
      (Ioi_mem_nhds (show -1 < u by linarith))).of_le (by simp)
  have ht : ContDiffAt ℝ n (radialTransition R) u :=
    (radialTransition_contDiff R).contDiffAt.of_le (by simp)
  have hp := EulerGevrey.sequence_product_majorant 16 cutoffSize 1
    (by norm_num) hcs (by norm_num) 0 0
    (fun k => iteratedDeriv k (fun t => 1 - radialTransition R t) u)
    (fun k => iteratedDeriv k inverseRoot u)
    (fun k => complement_transition_majorant R k u)
    (fun k => by simpa using inverseRoot_majorant k hu) n
  have hprod : |iteratedDeriv n ((fun t => 1 - radialTransition R t) * inverseRoot) u| ≤
      3 * cutoffSize * EulerGevrey.majorant 16 0 n := by
    rw [iteratedDeriv_mul hf hg]
    simpa using hp
  change |iteratedDeriv n (fun t =>
    (((fun t => 1 - radialTransition R t) * inverseRoot) t + radialTransition R t) / 2) u| ≤ _
  rw [iteratedDeriv_div_const,
    show (fun t => ((fun t => 1 - radialTransition R t) * inverseRoot) t + radialTransition R t) =
      ((fun t => 1 - radialTransition R t) * inverseRoot) + radialTransition R from rfl,
    iteratedDeriv_add (f := (fun t => 1 - radialTransition R t) * inverseRoot) (hf.mul hg) ht,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hadd := abs_add_le
    (iteratedDeriv n ((fun t => 1 - radialTransition R t) * inverseRoot) u)
    (iteratedDeriv n (radialTransition R) u)
  have htran := transition_majorant R n u
  linarith

end Submission.Obl.br3_unit_shell_of_oscillatory
