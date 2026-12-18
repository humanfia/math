import Mathlib
import Submission.Lib.CliffordEven

/-! # Quantitative bounds for the Seeley reflection of `CliffordEven`

`Submission.Lib.CliffordEven.Seeley.reflect` extends a function across the
plane `z.1 = 0` of `ℝ × ℝ × ℝ`. Here we record that it is linear, that it
vanishes where the function vanishes on the whole positive fibre, and that
every derivative of the reflection at a point is bounded by a constant times
the supremum of the derivative of the same order on the positive fibre
through that point.
-/

open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordEven.Seeley

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Clifford__stripCompactness

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Space → F}

/-- Total absolute mass of the coefficients with moment index `m`. -/
def mass (m : ℕ) : ℝ := ∑' i, |coeff m i|

theorem mass_hasSum (m : ℕ) : HasSum (fun i => |coeff m i|) (mass m) := by
  have h := coeff_summable m 1
  simp only [mul_one] at h
  exact h.hasSum

theorem one_le_mass (m : ℕ) : 1 ≤ mass m := by
  have h : HasSum (fun i => coeff m i) 1 := moments m
  have h1 : ‖∑' i, coeff m i‖ ≤ mass m :=
    tsum_of_norm_bounded (mass_hasSum m) (fun i => by rw [Real.norm_eq_abs])
  rw [h.tsum_eq] at h1
  simpa using h1

theorem flip_snd (i : Index) (z : Space) : (flip i z).2 = z.2 := by
  rw [flip_apply]

theorem reflect_of_pos (m : ℕ) (f : Space → F) {z : Space} (hz : 0 ≤ z.1) :
    reflect m f z = f z := pos_eq m f hz

/-- The reflection vanishes at a point if the function vanishes on the positive fibre. -/
theorem reflect_eq_zero (m : ℕ) {z : Space} (h0 : ∀ w ∈ pos, w.2 = z.2 → f w = 0) :
    reflect m f z = 0 := by
  by_cases hz : 0 ≤ z.1
  · rw [reflect_of_pos m f hz]
    exact h0 z hz rfl
  · have hn : z ∈ neg := (not_le.mp hz).le
    rw [neg_eq m f hn]
    have ht : ∀ i, term m f i z = 0 := fun i => by
      rw [term, h0 _ (flip_pos i hn) (flip_snd i z), smul_zero]
    simp only [ht, tsum_zero]

theorem Ready.sub' (hf : Ready f) (hg : Ready g) : Ready (f - g) :=
  ⟨hf.smooth.sub hg.smooth, fun z hz => by
    simp [hf.vanish z hz, hg.vanish z hz]⟩

variable [CompleteSpace F]

theorem reflect_sub (hf : Ready f) (hg : Ready g) (m : ℕ) (z : Space) :
    reflect m (f - g) z = reflect m f z - reflect m g z := by
  by_cases hz : 0 ≤ z.1
  · rw [reflect_of_pos m _ hz, reflect_of_pos m _ hz, reflect_of_pos m _ hz]
    rfl
  · have hn : z ∈ neg := (not_le.mp hz).le
    have h1 := (hf.series m hn).sub (hg.series m hn)
    have h2 := (Ready.sub' hf hg).series m hn
    have he : (fun i => term m (f - g) i z) = fun i => term m f i z - term m g i z := by
      funext i
      simp only [term, Pi.sub_apply, smul_sub]
    rw [he] at h2
    exact h2.unique h1

/-- Order zero: the reflection is bounded by the mass times the supremum on the fibre. -/
theorem reflect_norm_le (h : Ready f) (m : ℕ) (z : Space) {B : ℝ}
    (hB : ∀ w ∈ pos, w.2 = z.2 → ‖f w‖ ≤ B) : ‖reflect m f z‖ ≤ mass m * B := by
  by_cases hz : 0 ≤ z.1
  · rw [reflect_of_pos m f hz]
    have hb := hB z hz rfl
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hb
    calc ‖f z‖ ≤ B := hb
      _ = 1 * B := (one_mul B).symm
      _ ≤ mass m * B := mul_le_mul_of_nonneg_right (one_le_mass m) hB0
  · have hn : z ∈ neg := (not_le.mp hz).le
    have hs := h.series m hn
    rw [← hs.tsum_eq]
    refine tsum_of_norm_bounded ((mass_hasSum m).mul_right B) (fun i => ?_)
    rw [term, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB _ (flip_pos i hn) (flip_snd i z)) (abs_nonneg _)

theorem normal_norm_le : ‖normal‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => ?_)
  change ‖((z.1, 0) : Space)‖ ≤ 1 * ‖z‖
  rw [one_mul, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  exact norm_fst_le z

theorem parallel_norm_le : ‖parallel‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => ?_)
  change ‖((0, z.2) : Space)‖ ≤ 1 * ‖z‖
  rw [one_mul, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  exact norm_snd_le z

omit [CompleteSpace F] in
/-- Derivatives within the half-space of a tangential or normal part. -/
theorem part_iteratedFDerivWithin_le (h : Ready f) (P : Space →L[ℝ] Space) (hP : ‖P‖ ≤ 1)
    (n : ℕ) {w : Space} (hw : w ∈ pos) :
    ‖iteratedFDerivWithin ℝ n (part P f) pos w‖ ≤ ‖iteratedFDerivWithin ℝ (n+1) f pos w‖ := by
  let L : (Space →L[ℝ] F) →L[ℝ] (Space →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ Space Space F).flip P
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun T => ?_)
    change ‖T.comp P‖ ≤ 1 * ‖T‖
    rw [one_mul]
    calc ‖T.comp P‖ ≤ ‖T‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le T P
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = ‖T‖ := mul_one _
  have he : part P f = L ∘ D f := rfl
  rw [he]
  have hd : ContDiffWithinAt ℝ ∞ (D f) pos w := h.diff.smooth w hw
  calc ‖iteratedFDerivWithin ℝ n (L ∘ D f) pos w‖
      ≤ ‖L‖ * ‖iteratedFDerivWithin ℝ n (D f) pos w‖ :=
        L.norm_iteratedFDerivWithin_comp_left hd positive_unique hw
          (by exact_mod_cast le_top)
    _ ≤ 1 * ‖iteratedFDerivWithin ℝ n (D f) pos w‖ :=
        mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = ‖iteratedFDerivWithin ℝ (n+1) f pos w‖ := by
        rw [one_mul, D, norm_iteratedFDerivWithin_fderivWithin positive_unique hw]

/-- Constants of the derivative bounds. -/
def K : ℕ → ℕ → ℝ
  | 0, m => mass m
  | n+1, m => K n (m+1) + K n m

theorem K_nonneg : ∀ n m, 0 ≤ K n m
  | 0, m => zero_le_one.trans (one_le_mass m)
  | n+1, m => add_nonneg (K_nonneg n (m+1)) (K_nonneg n m)

theorem reflect_iteratedFDeriv_le (n : ℕ) :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      {g : Space → V}, Ready g → ∀ (m : ℕ) (z : Space) (B : ℝ),
      (∀ w ∈ pos, w.2 = z.2 → ‖iteratedFDerivWithin ℝ n g pos w‖ ≤ B) →
      ‖iteratedFDeriv ℝ n (reflect m g) z‖ ≤ K n m * B := by
  induction n with
  | zero =>
    intro V _ _ _ g h m z B hB
    rw [norm_iteratedFDeriv_zero]
    exact reflect_norm_le h m z (fun w hw hz => by
      simpa [norm_iteratedFDerivWithin_zero] using hB w hw hz)
  | succ n ih =>
    intro V _ _ _ g h m z B hB
    have hd : fderiv ℝ (reflect m g) = differential m g :=
      funext fun z => (h.reflect_deriv m z).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    have h1 : ContDiff ℝ ∞ (reflect (m+1) (part normal g)) := (h.part normal).reflect_smooth (m+1)
    have h2 : ContDiff ℝ ∞ (reflect m (part parallel g)) := (h.part parallel).reflect_smooth m
    have hsum : differential m g =
        fun z => reflect (m+1) (part normal g) z + reflect m (part parallel g) z := rfl
    rw [hsum, fun_iteratedFDeriv_add_apply (h1.contDiffAt.of_le (by exact_mod_cast le_top))
      (h2.contDiffAt.of_le (by exact_mod_cast le_top))]
    have b1 := ih (h.part normal) (m+1) z B (fun w hw hz =>
      (part_iteratedFDerivWithin_le h normal normal_norm_le n hw).trans (hB w hw hz))
    have b2 := ih (h.part parallel) m z B (fun w hw hz =>
      (part_iteratedFDerivWithin_le h parallel parallel_norm_le n hw).trans (hB w hw hz))
    calc ‖iteratedFDeriv ℝ n (reflect (m+1) (part normal g)) z +
          iteratedFDeriv ℝ n (reflect m (part parallel g)) z‖
        ≤ K n (m+1) * B + K n m * B := (norm_add_le _ _).trans (add_le_add b1 b2)
      _ = K (n+1) m * B := by rw [K]; ring

/-- For a globally smooth function the bound may be read with ordinary derivatives. -/
theorem reflect_iteratedFDeriv_le' (hs : ContDiff ℝ ∞ f) (hv : ∀ z : Space, 2 < z.1 → f z = 0)
    (n m : ℕ) (z : Space) (B : ℝ)
    (hB : ∀ w : Space, 0 ≤ w.1 → w.2 = z.2 → ‖iteratedFDeriv ℝ n f w‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (reflect m f) z‖ ≤ K n m * B := by
  refine reflect_iteratedFDeriv_le n ⟨hs.contDiffOn, hv⟩ m z B (fun w hw hz => ?_)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv positive_unique
    (hs.contDiffAt.of_le (by exact_mod_cast le_top)) hw]
  exact hB w hw hz

end Submission.Obl.Clifford__stripCompactness
