import Mathlib
import LeanPool.NavierStokesAndEuler.Euler.Foundations.SpatialCutoffs
import LeanPool.NavierStokesAndEuler.Euler.GevreyComposition

-- Adapted from session x0228, o061 (br3_endpoint_moment_of_finite_synthesis_estimates) branch
-- x0228, commit 1fe91dc, Submission/Obl/br3_endpoint_moment_of_finite_synthesis_estimates/
-- SquaredWindow.lean (this LOT tree). Namespace renamed for o083; it uses the pinned
-- lean-pool modules LeanPool.NavierStokesAndEuler.Euler.{Foundations.SpatialCutoffs,
-- GevreyComposition} by import.

/-!
An explicit squared partition of unity. The one-dimensional window uses
sine and cosine of a flat Gevrey transition. Adjacent windows have the
same transition angle, so their squared values sum to one. Tensoring the
construction gives the planar window needed for the root Fourier frame.
-/

namespace Submission.Obl.br3_intermediate_packet_decomposition.SquaredWindow

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

open Set Finset
open scoped BigOperators ContDiff

noncomputable def transitionAngle (a t : ℝ) : ℝ :=
  (Real.pi / 2) * EulerGevreyCutoff.transition (2 * t + a)

noncomputable def window1 (t : ℝ) : ℝ :=
  Real.sin (transitionAngle 1 t) * Real.cos (transitionAngle (-1) t)

theorem transitionAngle_contDiff (a : ℝ) : ContDiff ℝ ∞ (transitionAngle a) :=
  contDiff_const.mul (EulerGevreyCutoff.transition_contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))

theorem window1_contDiff : ContDiff ℝ ∞ window1 :=
  (transitionAngle_contDiff 1).sin.mul (transitionAngle_contDiff (-1)).cos

theorem transitionAngle_mem (a t : ℝ) : transitionAngle a t ∈ Icc 0 (Real.pi / 2) := by
  obtain ⟨h0, h1⟩ := EulerGevreyCutoff.transition_mem_unitInterval (2 * t + a)
  constructor
  · exact mul_nonneg (by positivity) h0
  · dsimp [transitionAngle]
    nlinarith [Real.pi_pos]

theorem window1_mem (t : ℝ) : window1 t ∈ Icc (0 : ℝ) 1 := by
  have hs : 0 ≤ Real.sin (transitionAngle 1 t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (transitionAngle_mem 1 t).1
      ((transitionAngle_mem 1 t).2.trans (by linarith [Real.pi_pos]))
  have hc : 0 ≤ Real.cos (transitionAngle (-1) t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(transitionAngle_mem (-1) t).1, Real.pi_pos],
      (transitionAngle_mem (-1) t).2⟩
  exact ⟨mul_nonneg hs hc, ((mul_le_mul_of_nonneg_right (Real.sin_le_one _) hc).trans
    (by simpa only [one_mul] using Real.cos_le_one (transitionAngle (-1) t)))⟩

theorem window1_zero_of_le {t : ℝ} (ht : t ≤ -1) : window1 t = 0 := by
  have h := EulerGevreyCutoff.transition_zero_of_le (2 * t + 1) (by linarith)
  simp only [window1, transitionAngle, h, mul_zero, Real.sin_zero, zero_mul]

theorem window1_zero_of_ge {t : ℝ} (ht : 1 ≤ t) : window1 t = 0 := by
  have h := EulerGevreyCutoff.transition_one_of_ge (2 * t + -1) (by linarith)
  simp only [window1, transitionAngle, h, mul_one, Real.cos_pi_div_two, mul_zero]

theorem abs_lt_one_of_window1_ne_zero {t : ℝ} (ht : window1 t ≠ 0) : |t| < 1 := by
  apply abs_lt.mpr
  constructor
  · by_contra h
    exact ht (window1_zero_of_le (by linarith))
  · by_contra h
    exact ht (window1_zero_of_ge (by linarith))

theorem window1_adjacent_sq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    window1 t ^ 2 + window1 (t - 1) ^ 2 = 1 := by
  have ht := EulerGevreyCutoff.transition_one_of_ge (2 * t + 1) (by linarith)
  have ht' := EulerGevreyCutoff.transition_zero_of_le (2 * (t - 1) + -1) (by linarith)
  have heq : 2 * (t - 1) + 1 = 2 * t + -1 := by ring
  simp only [window1, transitionAngle, ht, ht', heq, mul_one, Real.sin_pi_div_two,
    one_mul, mul_zero, Real.cos_zero]
  nlinarith [Real.sin_sq_add_cos_sq ((Real.pi / 2) * EulerGevreyCutoff.transition (2 * t + -1))]

noncomputable def adjacentIntegers (t : ℝ) : Finset ℤ := {⌊t⌋, ⌊t⌋ + 1}

theorem window1_zero_off_adjacent (t : ℝ) {j : ℤ} (hj : j ∉ adjacentIntegers t) :
    window1 (t - (j : ℝ)) = 0 := by
  have hne : j ≠ ⌊t⌋ ∧ j ≠ ⌊t⌋ + 1 := by simpa [adjacentIntegers] using hj
  by_cases hlt : j < ⌊t⌋
  · have hj' : (j : ℝ) ≤ (⌊t⌋ : ℝ) - 1 := by exact_mod_cast (show j ≤ ⌊t⌋ - 1 by omega)
    exact window1_zero_of_ge (by linarith [Int.floor_le t])
  · have hj' : (⌊t⌋ : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast (show ⌊t⌋ + 2 ≤ j by omega)
    exact window1_zero_of_le (by linarith [Int.lt_floor_add_one t])

theorem sum_window1_adjacent_sq (t : ℝ) :
    ∑ j ∈ adjacentIntegers t, window1 (t - (j : ℝ)) ^ 2 = 1 := by
  have h0 : 0 ≤ t - (⌊t⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le t)
  have h1 : t - (⌊t⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one t]
  have hne : ⌊t⌋ ≠ ⌊t⌋ + 1 := by omega
  simpa only [adjacentIntegers, sum_pair hne, Int.cast_add, Int.cast_one,
    show t - ((⌊t⌋ : ℝ) + 1) = t - (⌊t⌋ : ℝ) - 1 by ring] using
    window1_adjacent_sq h0 h1

theorem tsum_window1_sq (t : ℝ) : ∑' j : ℤ, window1 (t - (j : ℝ)) ^ 2 = 1 := by
  rw [tsum_eq_sum (s := adjacentIntegers t)
    (fun j hj => by rw [window1_zero_off_adjacent t hj, zero_pow (by decide)])]
  exact sum_window1_adjacent_sq t

noncomputable def window2 (v : Plane) : ℝ := window1 (v 0) * window1 (v 1)

noncomputable def latticePoint (z : Fin 2 → ℤ) : Plane := WithLp.toLp 2 (fun i => (z i : ℝ))

theorem window2_contDiff : ContDiff ℝ ∞ window2 :=
  (window1_contDiff.comp (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).contDiff).mul
    (window1_contDiff.comp (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).contDiff)

theorem window2_mem (v : Plane) : window2 v ∈ Icc (0 : ℝ) 1 := by
  exact ⟨mul_nonneg (window1_mem _).1 (window1_mem _).1,
    ((mul_le_mul_of_nonneg_right (window1_mem (v 0)).2 (window1_mem (v 1)).1).trans
      (by simpa only [one_mul] using (window1_mem (v 1)).2))⟩

theorem window2_support (v : Plane) (hv : window2 v ≠ 0) : ‖v‖ ≤ 2 := by
  have h0 := abs_lt_one_of_window1_ne_zero (left_ne_zero_of_mul hv)
  have h1 := abs_lt_one_of_window1_ne_zero (right_ne_zero_of_mul hv)
  have hn : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith [sq_abs (v 0), sq_abs (v 1), (sq_lt_one_iff_abs_lt_one (v 0)).mpr h0,
    (sq_lt_one_iff_abs_lt_one (v 1)).mpr h1, norm_nonneg v]

theorem hasSum_window2_sq (v : Plane) :
    HasSum (fun z : Fin 2 → ℤ => window2 (v - latticePoint z) ^ 2) 1 := by
  classical
  have hpair : HasSum (fun z : ℤ × ℤ =>
      window1 (v 0 - (z.1 : ℝ)) ^ 2 * window1 (v 1 - (z.2 : ℝ)) ^ 2) 1 := by
    let s := adjacentIntegers (v 0) ×ˢ adjacentIntegers (v 1)
    have hz : ∀ z : ℤ × ℤ, z ∉ s →
        window1 (v 0 - (z.1 : ℝ)) ^ 2 * window1 (v 1 - (z.2 : ℝ)) ^ 2 = 0 := by
      intro z hz
      have hor : z.1 ∉ adjacentIntegers (v 0) ∨ z.2 ∉ adjacentIntegers (v 1) := by
        simpa only [s, mem_product, not_and_or] using hz
      rcases hor with h | h
      · rw [window1_zero_off_adjacent _ h]
        simp
      · rw [window1_zero_off_adjacent _ h]
        simp
    have hsum : (∑ z ∈ s,
        window1 (v 0 - (z.1 : ℝ)) ^ 2 * window1 (v 1 - (z.2 : ℝ)) ^ 2) = 1 := by
      calc
        _ = (∑ j ∈ adjacentIntegers (v 0), window1 (v 0 - (j : ℝ)) ^ 2) *
            (∑ j ∈ adjacentIntegers (v 1), window1 (v 1 - (j : ℝ)) ^ 2) := by
          rw [sum_mul_sum, sum_product]
        _ = 1 := by rw [sum_window1_adjacent_sq, sum_window1_adjacent_sq, mul_one]
    simpa only [hsum] using hasSum_sum_of_ne_finset_zero hz
  have h := (finTwoArrowEquiv ℤ).hasSum_iff.mpr hpair
  convert h using 1
  funext z
  simp [window2, latticePoint, mul_pow, finTwoArrowEquiv]

noncomputable def transitionSize : ℝ := 1 + 3 / EulerGevreyCutoff.bumpMass

noncomputable def angleSize : ℝ := (Real.pi / 2) * transitionSize

noncomputable def windowRadius : ℝ := 32 * (angleSize + 2)

theorem transitionSize_pos : 0 < transitionSize := by
  have h := EulerGevreyCutoff.bumpMass_pos
  unfold transitionSize
  positivity

theorem angleSize_nonneg : 0 ≤ angleSize :=
  mul_nonneg (by positivity) transitionSize_pos.le

theorem windowRadius_nonneg : 0 ≤ windowRadius := by
  have h := angleSize_nonneg
  unfold windowRadius
  positivity

theorem transitionAngle_gevrey (a : ℝ) (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (transitionAngle a) t‖ ≤
      angleSize * 32 ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  have hL : ‖((2 : ℝ) • (ContinuousLinearMap.id ℝ ℝ))‖ ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ)) (by norm_num : (0 : ℝ) ≤ 2)
  have hT := EulerGevreyFunctions.affine_composition_bound
    EulerGevreyCutoff.transition EulerGevreyCutoff.transition_contDiff
    ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) a 16 transitionSize 2
    (by norm_num) transitionSize_pos.le (by norm_num) hL
    (fun k x => by
      simpa only [EulerGevrey.majorant, add_zero, transitionSize, mul_assoc] using
        EulerGevreyCutoff.transition_gevrey_bound k x) n t
  have hT' : ‖iteratedFDeriv ℝ n
      (fun x : ℝ => EulerGevreyCutoff.transition (2 * x + a)) t‖ ≤
      transitionSize * 32 ^ n * (Nat.factorial n : ℝ) ^ 2 := by
    simpa only [EulerGevrey.majorant, add_zero,
      show (16 : ℝ) * 2 = 32 by norm_num, mul_assoc, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul] using hT
  change ‖iteratedFDeriv ℝ n
    (fun x : ℝ => (Real.pi / 2) • EulerGevreyCutoff.transition (2 * x + a)) t‖ ≤ _
  have hsm : ContDiff ℝ ∞
      (fun x : ℝ => EulerGevreyCutoff.transition (2 * x + a)) :=
    EulerGevreyCutoff.transition_contDiff.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const)
  rw [iteratedFDeriv_const_smul_apply' (a := Real.pi / 2)
    (hsm.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul,
    Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (Real.pi / 2) * (transitionSize * 32 ^ n * (Nat.factorial n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hT' (by positivity)
    _ = _ := by unfold angleSize; ring

theorem sinAngle_gevrey (a : ℝ) (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (fun x => Real.sin (transitionAngle a x)) t‖ ≤
      EulerGevrey.majorant windowRadius 0 n := by
  have hsin (k : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ k Real.sin x‖ ≤
      1 * 1 ^ k * (Nat.factorial k : ℝ) ^ 2 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    simpa only [one_pow, one_mul] using (Real.abs_iteratedDeriv_sin_le_one k x).trans
      (one_le_pow₀ (by exact_mod_cast k.factorial_pos) : (1 : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2)
  have h := EulerGevreyComposition.norm_iteratedFDeriv_comp_gevrey
    (transitionAngle a) Real.sin (transitionAngle_contDiff a) Real.contDiff_sin
    1 angleSize 32 1 (by norm_num) angleSize_nonneg (by norm_num) (by norm_num) hsin
    (fun k _ x => transitionAngle_gevrey a k x) n t
  simpa [Function.comp_def, EulerGevrey.majorant, windowRadius] using h

theorem cosAngle_gevrey (a : ℝ) (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (fun x => Real.cos (transitionAngle a x)) t‖ ≤
      EulerGevrey.majorant windowRadius 0 n := by
  have hcos (k : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ k Real.cos x‖ ≤
      1 * 1 ^ k * (Nat.factorial k : ℝ) ^ 2 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    simpa only [one_pow, one_mul] using (Real.abs_iteratedDeriv_cos_le_one k x).trans
      (one_le_pow₀ (by exact_mod_cast k.factorial_pos) : (1 : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2)
  have h := EulerGevreyComposition.norm_iteratedFDeriv_comp_gevrey
    (transitionAngle a) Real.cos (transitionAngle_contDiff a) Real.contDiff_cos
    1 angleSize 32 1 (by norm_num) angleSize_nonneg (by norm_num) (by norm_num) hcos
    (fun k _ x => transitionAngle_gevrey a k x) n t
  simpa [Function.comp_def, EulerGevrey.majorant, windowRadius] using h

theorem window1_gevrey (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n window1 t‖ ≤ 3 * EulerGevrey.majorant windowRadius 0 n := by
  change ‖iteratedFDeriv ℝ n (fun x => Real.sin (transitionAngle 1 x) *
    Real.cos (transitionAngle (-1) x)) t‖ ≤ _
  simpa only [mul_one] using EulerGevreyFunctions.product_bound
    (fun x => Real.sin (transitionAngle 1 x)) (fun x => Real.cos (transitionAngle (-1) x))
    (transitionAngle_contDiff 1).sin (transitionAngle_contDiff (-1)).cos
    windowRadius 1 1 windowRadius_nonneg (by norm_num) (by norm_num)
    (fun k x => by simpa only [one_mul] using sinAngle_gevrey 1 k x)
    (fun k x => by simpa only [one_mul] using cosAngle_gevrey (-1) k x) n t

theorem window2_gevrey (n : ℕ) (v : Plane) :
    ‖iteratedFDeriv ℝ n window2 v‖ ≤ 27 * EulerGevrey.majorant windowRadius 0 n := by
  have hp (i : Fin 2) : ‖(EuclideanSpace.proj i : Plane →L[ℝ] ℝ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa using PiLp.norm_apply_le (p := (2 : ENNReal)) x i
  have hb (i : Fin 2) (k : ℕ) (x : Plane) :
      ‖iteratedFDeriv ℝ k (fun y : Plane => window1 (y i)) x‖ ≤
        3 * EulerGevrey.majorant windowRadius 0 k := by
    have h := EulerGevreyFunctions.linear_composition_bound window1 window1_contDiff
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) windowRadius 3 1 windowRadius_nonneg
      (by norm_num) (by norm_num) (hp i)
      (fun k t => by simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        Real.norm_eq_abs] using window1_gevrey k t) k x
    simpa only [mul_one, Function.comp_def, PiLp.proj_apply] using h
  have h := EulerGevreyFunctions.product_bound
    (fun y : Plane => window1 (y 0)) (fun y : Plane => window1 (y 1))
    (window1_contDiff.comp (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).contDiff)
    (window1_contDiff.comp (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).contDiff)
    windowRadius 3 3 windowRadius_nonneg (by norm_num) (by norm_num) (hb 0) (hb 1) n v
  norm_num only [show (3 : ℝ) * 3 * 3 = 27 by norm_num] at h
  exact h

/-- The full real planar squared partition, with the exact Gevrey order
and support radius used by the finite-frame construction. -/
theorem exists_gevrey_square_partition :
    ∃ (χ : Plane → ℝ) (C : ℝ), 1 ≤ C ∧ ContDiff ℝ ∞ χ ∧
      (∀ v, 0 ≤ χ v ∧ χ v ≤ 1) ∧ (∀ v, χ v ≠ 0 → ‖v‖ ≤ 2) ∧
      (∀ k v, ‖iteratedFDeriv ℝ k χ v‖ ≤
        C ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) ∧
      ∀ v : Plane, HasSum (fun z : Fin 2 → ℤ =>
        χ (v - WithLp.toLp 2 (fun j => (z j : ℝ))) ^ 2) 1 := by
  let C := 27 + windowRadius
  have hC27 : 27 ≤ C := by dsimp [C]; linarith [windowRadius_nonneg]
  have hCr : windowRadius ≤ C := by dsimp [C]; linarith
  refine ⟨window2, C, by linarith, window2_contDiff, window2_mem, window2_support, ?_,
    hasSum_window2_sq⟩
  intro k v
  have hf1 : 1 ≤ (Nat.factorial k : ℝ) := by exact_mod_cast k.factorial_pos
  calc
    _ ≤ 27 * windowRadius ^ k * (Nat.factorial k : ℝ) ^ 2 := by
      simpa only [EulerGevrey.majorant, add_zero, mul_assoc] using window2_gevrey k v
    _ ≤ C * C ^ k * (Nat.factorial k : ℝ) ^ 3 := by
      have hR := windowRadius_nonneg
      have hfac := pow_le_pow_right₀ hf1 (by norm_num : (2 : ℕ) ≤ 3)
      gcongr
    _ = C ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3 := by ring

end Submission.Obl.br3_intermediate_packet_decomposition.SquaredWindow
