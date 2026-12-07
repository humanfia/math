import Submission.Lib.IHarmRegularityTail

set_option autoImplicit false

namespace Submission.Obl.iharm_cylinder_comparison

open Submission.Lib.IHarmRegularityTail

section Normalize

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quantitative continuity of the direction of a nonzero vector. -/
theorem norm_normalize_sub_le {P Q : E} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ‖‖P‖⁻¹ • P - ‖Q‖⁻¹ • Q‖ ≤ 2 * ‖P - Q‖ / ‖P‖ := by
  have hPpos : 0 < ‖P‖ := norm_pos_iff.mpr hP
  change ‖NormedSpace.normalize P - NormedSpace.normalize Q‖ ≤ _
  have heq : ‖P‖ • (NormedSpace.normalize P - NormedSpace.normalize Q) =
      (P - Q) + (‖Q‖ - ‖P‖) • NormedSpace.normalize Q := by
    rw [smul_sub, sub_smul, NormedSpace.norm_smul_normalize, NormedSpace.norm_smul_normalize]
    abel
  have habs : |‖Q‖ - ‖P‖| ≤ ‖P - Q‖ := by
    simpa only [norm_sub_rev] using abs_norm_sub_norm_le Q P
  have hmul : ‖P‖ * ‖NormedSpace.normalize P - NormedSpace.normalize Q‖ ≤ 2 * ‖P - Q‖ := by
    calc
      _ = ‖‖P‖ • (NormedSpace.normalize P - NormedSpace.normalize Q)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg P)]
      _ = ‖(P - Q) + (‖Q‖ - ‖P‖) • NormedSpace.normalize Q‖ := by rw [heq]
      _ ≤ ‖P - Q‖ + ‖(‖Q‖ - ‖P‖) • NormedSpace.normalize Q‖ := norm_add_le _ _
      _ = ‖P - Q‖ + |‖Q‖ - ‖P‖| := by
        rw [norm_smul, Real.norm_eq_abs, NormedSpace.norm_normalize hQ, mul_one]
      _ ≤ ‖P - Q‖ + ‖P - Q‖ := add_le_add le_rfl habs
      _ = 2 * ‖P - Q‖ := by ring
  exact (le_div_iff₀ hPpos).2 (by simpa only [mul_comm] using hmul)

end Normalize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A physical cylinder fit with a nonzero slope. -/
def CylinderFit (u : E → ℝ) (z : E) (r l : ℝ) (P : E) : Prop :=
  P ≠ 0 ∧ ∀ Z : E, |inner ℝ (Z - z) (‖P‖⁻¹ • P)| ≤ r →
    ‖(Z - z) - (inner ℝ (Z - z) (‖P‖⁻¹ • P)) • (‖P‖⁻¹ • P)‖ ≤ Real.sqrt l * r →
    |u Z - u z - inner ℝ P (Z - z)| ≤ l * r

/-- The first vector estimate in Lemma 3.5 for concentric cylinders of
comparable radii, with the explicit constant `3`. -/
theorem cylinder_fit_slopes_close {u : E → ℝ} {z P Q : E} {H H' l : ℝ}
    (hH : 0 < H) (hl : 0 < l) (hl1 : l ≤ 1) (hHH' : H ≤ H') (hH'H : H' ≤ 2 * H)
    (hP : CylinderFit u z H l P) (hQ : CylinderFit u z H' l Q) :
    ‖P - Q‖ ≤ 3 * Real.sqrt l := by
  have hH' : 0 < H' := hH.trans_le hHH'
  have hsqrt : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  have hρ : 0 < Real.sqrt l * H := mul_pos hsqrt hH
  have hballP := affine_bound_of_cylinder_fit hP.1 hl.le hl1 hH.le hP.2
  have hballQ := affine_bound_of_cylinder_fit hQ.1 hl.le hl1 hH'.le hQ.2
  have hcomp := norm_sub_le_of_affine_bounds
    (P := InnerProductSpace.toDual ℝ E P) (Q := InnerProductSpace.toDual ℝ E Q) hρ
    (fun h hh => by simpa only [InnerProductSpace.toDual_apply_apply] using hballP h hh)
    (fun h hh => by
      simpa only [InnerProductSpace.toDual_apply_apply] using hballQ h
        (hh.trans (mul_le_mul_of_nonneg_left hHH' hsqrt.le)))
  simp only [← map_sub, LinearIsometryEquiv.norm_map] at hcomp
  have hnum : l * H + l * H' ≤ 3 * l * H := by
    have h := mul_le_mul_of_nonneg_left hH'H hl.le
    linarith only [h]
  calc
    ‖P - Q‖ ≤ (l * H + l * H') / (Real.sqrt l * H) := hcomp
    _ ≤ (3 * l * H) / (Real.sqrt l * H) := div_le_div_of_nonneg_right hnum hρ.le
    _ = 3 * Real.sqrt l := by
      have heq : 3 * l * H = (3 * Real.sqrt l) * (Real.sqrt l * H) := by
        calc
          3 * l * H = 3 * (Real.sqrt l ^ 2) * H := by rw [Real.sq_sqrt hl.le]
          _ = _ := by ring
      rw [heq, mul_div_cancel_right₀ _ hρ.ne']

/-- Direction control follows with a constant depending only on the lower
bound for the fitted slope. -/
theorem cylinder_fit_directions_close {u : E → ℝ} {z P Q : E} {H H' l c : ℝ}
    (hH : 0 < H) (hl : 0 < l) (hl1 : l ≤ 1) (hHH' : H ≤ H') (hH'H : H' ≤ 2 * H)
    (hc : 0 < c) (hcP : c ≤ ‖P‖)
    (hP : CylinderFit u z H l P) (hQ : CylinderFit u z H' l Q) :
    ‖‖P‖⁻¹ • P - ‖Q‖⁻¹ • Q‖ ≤ (6 / c) * Real.sqrt l := by
  have hv := cylinder_fit_slopes_close hH hl hl1 hHH' hH'H hP hQ
  calc
    ‖‖P‖⁻¹ • P - ‖Q‖⁻¹ • Q‖ ≤ 2 * ‖P - Q‖ / ‖P‖ := norm_normalize_sub_le hP.1 hQ.1
    _ ≤ 2 * ‖P - Q‖ / c := div_le_div_of_nonneg_left (by positivity) hc hcP
    _ ≤ 2 * (3 * Real.sqrt l) / c := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (by norm_num)) hc.le
    _ = _ := by ring

/-- An axial increment in one cylinder stays in the other cylinder when the
directions are sufficiently close. -/
theorem axial_increment_in_cylinder {N N' : E} {H H' l d : ℝ}
    (hN : ‖N‖ = 1) (hN' : ‖N'‖ = 1) (hH : 0 ≤ H) (hHH' : H ≤ H')
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hl : 0 ≤ l)
    (hclose : d * ‖N - N'‖ ≤ Real.sqrt l) :
    |inner ℝ ((d * H) • N) N'| ≤ H' ∧
      ‖(d * H) • N - (inner ℝ ((d * H) • N) N') • N'‖ ≤ Real.sqrt l * H' := by
  have hdh : 0 ≤ d * H := mul_nonneg hd hH
  have hnorm : ‖(d * H) • N‖ = d * H := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdh, hN, mul_one]
  have hperp : ‖N - (inner ℝ N N') • N'‖ ≤ ‖N - N'‖ := by
    have heq : N - (inner ℝ N N') • N' =
        (N - N') - (inner ℝ (N - N') N') • N' := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hN', one_pow, sub_smul, one_smul]
      abel
    rw [heq]
    exact norm_orthogonal_component_le hN' (N - N')
  refine ⟨?_, ?_⟩
  · calc
      |inner ℝ ((d * H) • N) N'| ≤ ‖(d * H) • N‖ * ‖N'‖ := abs_real_inner_le_norm _ _
      _ = d * H := by rw [hnorm, hN', mul_one]
      _ ≤ H := (mul_le_mul_of_nonneg_right hd1 hH).trans_eq (one_mul H)
      _ ≤ H' := hHH'
  · have heq : (d * H) • N - (inner ℝ ((d * H) • N) N') • N' =
        (d * H) • (N - (inner ℝ N N') • N') := by
      rw [real_inner_smul_left, smul_sub, smul_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hdh]
    calc
      (d * H) * ‖N - (inner ℝ N N') • N'‖ ≤ (d * H) * ‖N - N'‖ :=
        mul_le_mul_of_nonneg_left hperp hdh
      _ = H * (d * ‖N - N'‖) := by ring
      _ ≤ H * Real.sqrt l := mul_le_mul_of_nonneg_left hclose hH
      _ ≤ Real.sqrt l * H' := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hHH' (Real.sqrt_nonneg l)

/-- Evaluation on a shared axial segment gives the sharper longitudinal
error, which is quadratic in the cylinder eccentricity. -/
theorem cylinder_fit_longitudinal_close {u : E → ℝ} {z P Q : E} {H H' l d : ℝ}
    (hH : 0 < H) (hl : 0 < l) (hHH' : H ≤ H') (hH'H : H' ≤ 2 * H)
    (hd : 0 < d) (hd1 : d ≤ 1)
    (hP : CylinderFit u z H l P) (hQ : CylinderFit u z H' l Q)
    (hclose : d * ‖‖P‖⁻¹ • P - ‖Q‖⁻¹ • Q‖ ≤ Real.sqrt l) :
    |inner ℝ (P - Q) (‖P‖⁻¹ • P)| ≤ (3 / d) * l := by
  let N := ‖P‖⁻¹ • P
  let N' := ‖Q‖⁻¹ • Q
  have hN : ‖N‖ = 1 := NormedSpace.norm_normalize hP.1
  have hN' : ‖N'‖ = 1 := NormedSpace.norm_normalize hQ.1
  obtain ⟨haxP, htrP⟩ := axial_increment_in_cylinder hN hN hH.le le_rfl hd.le hd1 hl.le
    (by simpa only [sub_self, norm_zero, mul_zero] using Real.sqrt_nonneg l)
  obtain ⟨haxQ, htrQ⟩ := axial_increment_in_cylinder hN hN' hH.le hHH' hd.le hd1 hl.le hclose
  have hp := hP.2 (z + (d * H) • N) (by simpa only [add_sub_cancel_left] using haxP)
    (by simpa only [add_sub_cancel_left] using htrP)
  have hq := hQ.2 (z + (d * H) • N) (by simpa only [add_sub_cancel_left] using haxQ)
    (by simpa only [add_sub_cancel_left] using htrQ)
  simp only [add_sub_cancel_left] at hp hq
  have habs : |inner ℝ (P - Q) ((d * H) • N)| ≤ l * H + l * H' := by
    have heq : inner ℝ (P - Q) ((d * H) • N) =
        (u (z + (d * H) • N) - u z - inner ℝ Q ((d * H) • N)) -
        (u (z + (d * H) • N) - u z - inner ℝ P ((d * H) • N)) := by
      rw [inner_sub_left]
      ring
    rw [heq]
    exact (abs_sub _ _).trans ((add_le_add hq hp).trans_eq (add_comm _ _))
  have hnum : l * H + l * H' ≤ 3 * l * H := by
    have h := mul_le_mul_of_nonneg_left hH'H hl.le
    linarith only [h]
  have hmul : (d * H) * |inner ℝ (P - Q) N| ≤ 3 * l * H := by
    simpa only [inner_smul_right, abs_mul, abs_of_pos (mul_pos hd hH)] using habs.trans hnum
  apply (mul_le_mul_iff_right₀ (mul_pos hd hH)).mp
  calc
    (d * H) * |inner ℝ (P - Q) N| ≤ 3 * l * H := hmul
    _ = (d * H) * ((3 / d) * l) := by field_simp

/-- A longitudinal slope error and the squared angular error control the
difference of the slope magnitudes. -/
theorem norm_difference_le_longitudinal_add_angle {P Q : E} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    |‖P‖ - ‖Q‖| ≤ |inner ℝ (P - Q) (‖P‖⁻¹ • P)| +
      ‖Q‖ / 2 * ‖‖P‖⁻¹ • P - ‖Q‖⁻¹ • Q‖ ^ 2 := by
  let N := NormedSpace.normalize P
  let N' := NormedSpace.normalize Q
  have hN : ‖N‖ = 1 := NormedSpace.norm_normalize hP
  have hN' : ‖N'‖ = 1 := NormedSpace.norm_normalize hQ
  have hangle : 1 - inner ℝ N' N = ‖N - N'‖ ^ 2 / 2 := by
    have h := norm_sub_sq_real N N'
    rw [hN, hN'] at h
    rw [real_inner_comm N' N] at h
    linarith only [h]
  have hPN : inner ℝ P N = ‖P‖ := by
    dsimp [N, NormedSpace.normalize]
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hQN : inner ℝ Q N = ‖Q‖ * inner ℝ N' N := by
    rw [← real_inner_smul_left, NormedSpace.norm_smul_normalize]
  have hid : ‖P‖ - ‖Q‖ = inner ℝ (P - Q) N - ‖Q‖ * (1 - inner ℝ N' N) := by
    rw [inner_sub_left, hPN, hQN]
    ring
  change |‖P‖ - ‖Q‖| ≤ |inner ℝ (P - Q) N| + ‖Q‖ / 2 * ‖N - N'‖ ^ 2
  rw [hid]
  calc
    |inner ℝ (P - Q) N - ‖Q‖ * (1 - inner ℝ N' N)| ≤
        |inner ℝ (P - Q) N| + |‖Q‖ * (1 - inner ℝ N' N)| := abs_sub _ _
    _ = _ := by
      rw [hangle, abs_of_nonneg (mul_nonneg (norm_nonneg Q) (by positivity))]
      ring

/-- The quadratic magnitude estimate in Lemma 3.5 for concentric cylinders.
The constant depends only on the lower and upper slope bounds. -/
theorem cylinder_fit_norms_close {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : E → ℝ) (z P Q : E) (H H' l : ℝ),
      0 < H → 0 < l → l ≤ 1 → H ≤ H' → H' ≤ 2 * H →
      c ≤ ‖P‖ → ‖Q‖ ≤ C → CylinderFit u z H l P → CylinderFit u z H' l Q →
      |‖P‖ - ‖Q‖| ≤ K * l := by
  let d := min (1 : ℝ) (c / 6)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdc : d ≤ c / 6 := min_le_right _ _
  let K := 3 / d + C / 2 * (6 / c) ^ 2
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro u z P Q H H' l hH hl hl1 hHH' hH'H hcP hQC hP hQ
  have hdir := cylinder_fit_directions_close hH hl hl1 hHH' hH'H hc hcP hP hQ
  have hcoef : d * (6 / c) ≤ 1 := by
    have h : d * 6 / c ≤ 1 := (div_le_one hc).2 (by linarith only [hdc])
    simpa only [mul_div_assoc] using h
  have hclose : d * ‖‖P‖⁻¹ • P - ‖Q‖⁻¹ • Q‖ ≤ Real.sqrt l := by
    calc
      d * ‖‖P‖⁻¹ • P - ‖Q‖⁻¹ • Q‖ ≤ d * ((6 / c) * Real.sqrt l) :=
        mul_le_mul_of_nonneg_left hdir hd.le
      _ = (d * (6 / c)) * Real.sqrt l := by ring
      _ ≤ 1 * Real.sqrt l := mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg l)
      _ = Real.sqrt l := one_mul _
  have hlong := cylinder_fit_longitudinal_close hH hl hHH' hH'H hd hd1 hP hQ hclose
  have hangle := norm_difference_le_longitudinal_add_angle hP.1 hQ.1
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hdir 2
  have hmul := mul_le_mul hQC hsq (sq_nonneg _) hC
  calc
    |‖P‖ - ‖Q‖| ≤ |inner ℝ (P - Q) (‖P‖⁻¹ • P)| +
        ‖Q‖ / 2 * ‖‖P‖⁻¹ • P - ‖Q‖⁻¹ • Q‖ ^ 2 := hangle
    _ ≤ (3 / d) * l + C / 2 * ((6 / c) * Real.sqrt l) ^ 2 :=
      add_le_add hlong (by linarith only [hmul])
    _ = K * l := by
      dsimp [K]
      rw [mul_pow, Real.sq_sqrt hl.le]
      ring

theorem sqrt_eight_mul_le (l : ℝ) (hl : 0 ≤ l) : Real.sqrt (8 * l) ≤ 3 * Real.sqrt l := by
  have h8 : Real.sqrt (8 : ℝ) ≤ 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : 0 ≤ (8 : ℝ)), Real.sqrt_nonneg (8 : ℝ)]
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (8 : ℝ))]
  exact mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg l)

/-- Restrict a fit to any smaller cylinder while allowing its error to grow. -/
theorem CylinderFit.restrict {u : E → ℝ} {z P : E} {r r' l l' : ℝ}
    (hfit : CylinderFit u z r l P) (hr : r' ≤ r)
    (htrans : Real.sqrt l' * r' ≤ Real.sqrt l * r) (herr : l * r ≤ l' * r') :
    CylinderFit u z r' l' P := by
  refine ⟨hfit.1, ?_⟩
  intro Z ha ht
  exact (hfit.2 Z (ha.trans hr) (ht.trans htrans)).trans herr

/-- A fit restricts to the cylinder of radius `H/4` and parameter `8*l`. -/
theorem CylinderFit.quarter {u : E → ℝ} {z P : E} {H l : ℝ}
    (hfit : CylinderFit u z H l P) (hH : 0 ≤ H) (hl : 0 ≤ l) :
    CylinderFit u z (H / 4) (8 * l) P := by
  apply hfit.restrict (by linarith only [hH])
  · have h := mul_le_mul_of_nonneg_right (sqrt_eight_mul_le l hl) (show 0 ≤ H / 4 by positivity)
    have hn := mul_nonneg (Real.sqrt_nonneg l) hH
    linarith only [h, hn]
  · have hn := mul_nonneg hl hH
    nlinarith only [hn]

/-- Recentering a fit a quarter-radius from its axis and ends gives a fit on
a smaller cylinder with the same slope. -/
theorem CylinderFit.recenter_quarter {u : E → ℝ} {z z' P : E} {H l : ℝ}
    (hfit : CylinderFit u z H l P) (hH : 0 ≤ H) (hl : 0 ≤ l)
    (haxis : |inner ℝ (z' - z) (‖P‖⁻¹ • P)| ≤ H / 4)
    (htrans : ‖(z' - z) - (inner ℝ (z' - z) (‖P‖⁻¹ • P)) • (‖P‖⁻¹ • P)‖ ≤
      Real.sqrt l * H / 4) :
    CylinderFit u z' (H / 4) (8 * l) P := by
  let N := ‖P‖⁻¹ • P
  have hcenter : |u z' - u z - inner ℝ P (z' - z)| ≤ l * H :=
    hfit.2 z' (haxis.trans (by linarith only [hH]))
      (htrans.trans (by have h := mul_nonneg (Real.sqrt_nonneg l) hH; linarith only [h]))
  refine ⟨hfit.1, ?_⟩
  intro Z haxZ htrZ
  have hadd : Z - z = (Z - z') + (z' - z) := by abel
  have hax : |inner ℝ (Z - z) N| ≤ H := by
    rw [hadd, inner_add_left]
    have h := (abs_add_le (inner ℝ (Z - z') N) (inner ℝ (z' - z) N)).trans
      (add_le_add haxZ haxis)
    linarith only [h, hH]
  have hperpadd : (Z - z) - (inner ℝ (Z - z) N) • N =
      ((Z - z') - (inner ℝ (Z - z') N) • N) +
        ((z' - z) - (inner ℝ (z' - z) N) • N) := by
    rw [hadd, inner_add_left, add_smul]
    abel
  have htr : ‖(Z - z) - (inner ℝ (Z - z) N) • N‖ ≤ Real.sqrt l * H := by
    rw [hperpadd]
    have h := (norm_add_le _ _).trans (add_le_add htrZ htrans)
    have hs := mul_le_mul_of_nonneg_right (sqrt_eight_mul_le l hl)
      (show 0 ≤ H / 4 by positivity)
    linarith only [h, hs]
  have hpoint := hfit.2 Z hax htr
  have hid : u Z - u z' - inner ℝ P (Z - z') =
      (u Z - u z - inner ℝ P (Z - z)) - (u z' - u z - inner ℝ P (z' - z)) := by
    simp only [inner_sub_right]
    ring
  rw [hid]
  calc
    _ ≤ |u Z - u z - inner ℝ P (Z - z)| + |u z' - u z - inner ℝ P (z' - z)| := abs_sub _ _
    _ ≤ l * H + l * H := add_le_add hpoint hcenter
    _ = (8 * l) * (H / 4) := by ring

/-- Lemma 3.5 for equal-radius cylinders with the quarter-radius overlap
margins. Recentring reduces this case to the concentric comparison. -/
theorem displaced_cylinder_comparison {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u : E → ℝ) (z z' P Q : E) (H l : ℝ),
      0 < H → 0 < l → l ≤ 1 → c ≤ ‖P‖ → ‖P‖ ≤ C → ‖Q‖ ≤ C →
      CylinderFit u z H l P → CylinderFit u z' H l Q →
      |inner ℝ (z' - z) (‖P‖⁻¹ • P)| ≤ H / 4 →
      ‖(z' - z) - (inner ℝ (z' - z) (‖P‖⁻¹ • P)) • (‖P‖⁻¹ • P)‖ ≤ Real.sqrt l * H / 4 →
      (‖P - Q‖ + ‖‖P‖⁻¹ • P - ‖Q‖⁻¹ • Q‖ ≤ K * Real.sqrt l) ∧
        |‖P‖ - ‖Q‖| ≤ K * l := by
  obtain ⟨K₀, hK₀, hnorms⟩ := cylinder_fit_norms_close (E := E) hc hC
  let A := max (9 : ℝ) (6 * C)
  let B := max (18 / c) 6
  let D := max (8 * K₀) (16 * C)
  let K := 1 + A + B + D
  have hA : 0 ≤ A := le_trans (by norm_num : 0 ≤ (9 : ℝ)) (le_max_left _ _)
  have hB : 0 ≤ B := le_trans (by norm_num : 0 ≤ (6 : ℝ)) (le_max_right _ _)
  have hD : 0 ≤ D := (mul_nonneg (by norm_num) hK₀).trans (le_max_left _ _)
  have hK : 0 < K := by dsimp [K]; linarith only [hA, hB, hD]
  refine ⟨K, hK, ?_⟩
  intro u z z' P Q H l hH hl hl1 hcP hPC hQC hP hQ haxis htrans
  have hsqrt : 0 ≤ Real.sqrt l := Real.sqrt_nonneg l
  have hPK : ‖P - Q‖ ≤ 2 * C := by
    exact (norm_sub_le P Q).trans (by linarith only [hPC, hQC])
  have hNK : ‖‖P‖⁻¹ • P - ‖Q‖⁻¹ • Q‖ ≤ 2 := by
    have hp : ‖‖P‖⁻¹ • P‖ = 1 := NormedSpace.norm_normalize hP.1
    have hq : ‖‖Q‖⁻¹ • Q‖ = 1 := NormedSpace.norm_normalize hQ.1
    simpa only [hp, hq, one_add_one_eq_two] using norm_sub_le (‖P‖⁻¹ • P) (‖Q‖⁻¹ • Q)
  by_cases hsmall : 8 * l ≤ 1
  · have hP' := hP.recenter_quarter hH.le hl.le haxis htrans
    have hQ' := hQ.quarter hH.le hl.le
    have hquarter : 0 < H / 4 := by positivity
    have hnew : 0 < 8 * l := by positivity
    have hradii : H / 4 ≤ 2 * (H / 4) := by linarith only [hquarter]
    have hv := cylinder_fit_slopes_close hquarter hnew hsmall le_rfl hradii hP' hQ'
    have hn := cylinder_fit_directions_close hquarter hnew hsmall le_rfl hradii hc hcP hP' hQ'
    have hm := hnorms u z' P Q (H / 4) (H / 4) (8 * l)
      hquarter hnew hsmall le_rfl hradii hcP hQC hP' hQ'
    have hv' : ‖P - Q‖ ≤ 9 * Real.sqrt l := by
      exact hv.trans ((mul_le_mul_of_nonneg_left (sqrt_eight_mul_le l hl.le) (by norm_num)).trans_eq (by ring))
    have hn' : ‖‖P‖⁻¹ • P - ‖Q‖⁻¹ • Q‖ ≤ (18 / c) * Real.sqrt l := by
      exact hn.trans ((mul_le_mul_of_nonneg_left (sqrt_eight_mul_le l hl.le) (by positivity)).trans_eq (by ring))
    constructor
    · have ha := le_max_left (9 : ℝ) (6 * C)
      have hb := le_max_left (18 / c) 6
      have hcoef : 9 + 18 / c ≤ K := by
        dsimp [K, A, B, D]
        linarith only [ha, hb, hD]
      calc
        ‖P - Q‖ + ‖‖P‖⁻¹ • P - ‖Q‖⁻¹ • Q‖ ≤ (9 + 18 / c) * Real.sqrt l := by
          linarith only [hv', hn']
        _ ≤ K * Real.sqrt l := mul_le_mul_of_nonneg_right hcoef hsqrt
    · have hd := le_max_left (8 * K₀) (16 * C)
      have hcoef : 8 * K₀ ≤ K := by dsimp [K, D] at *; linarith only [hd, hA, hB]
      calc
        |‖P‖ - ‖Q‖| ≤ (8 * K₀) * l := by simpa only [mul_assoc, mul_comm, mul_left_comm] using hm
        _ ≤ K * l := mul_le_mul_of_nonneg_right hcoef hl.le
  · have hlarge : 1 < 8 * l := lt_of_not_ge hsmall
    have hsqrtlower : 1 / 3 ≤ Real.sqrt l := by
      nlinarith only [hlarge, Real.sq_sqrt hl.le, Real.sqrt_nonneg l]
    constructor
    · have ha := le_max_right (9 : ℝ) (6 * C)
      have hb := le_max_right (18 / c) (6 : ℝ)
      have hcoef : 6 * C + 6 ≤ K := by dsimp [K, A, B] at *; linarith only [ha, hb, hD]
      calc
        ‖P - Q‖ + ‖‖P‖⁻¹ • P - ‖Q‖⁻¹ • Q‖ ≤ 2 * C + 2 := add_le_add hPK hNK
        _ = (6 * C + 6) * (1 / 3) := by ring
        _ ≤ (6 * C + 6) * Real.sqrt l := mul_le_mul_of_nonneg_left hsqrtlower (by positivity)
        _ ≤ K * Real.sqrt l := mul_le_mul_of_nonneg_right hcoef hsqrt
    · have hnorm : |‖P‖ - ‖Q‖| ≤ 2 * C :=
        (abs_norm_sub_norm_le P Q).trans hPK
      have hprod := mul_le_mul_of_nonneg_left hlarge.le (show 0 ≤ 2 * C by positivity)
      have hd := le_max_right (8 * K₀) (16 * C)
      have hcoef : 16 * C ≤ K := by dsimp [K, D] at *; linarith only [hd, hA, hB]
      calc
        |‖P‖ - ‖Q‖| ≤ 2 * C := hnorm
        _ ≤ (16 * C) * l := by linarith only [hprod]
        _ ≤ K * l := mul_le_mul_of_nonneg_right hcoef hl.le

/-- Both cases of Lemma 3.5, with a single constant depending only on the
slope bounds. -/
theorem cylinder_comparison {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      (∀ (u : E → ℝ) (z P Q : E) (H H' l : ℝ),
        0 < H → 0 < l → l ≤ 1 → H ≤ H' → H' ≤ 2 * H →
        c ≤ ‖P‖ → ‖Q‖ ≤ C → CylinderFit u z H l P → CylinderFit u z H' l Q →
        (‖P - Q‖ + ‖‖P‖⁻¹ • P - ‖Q‖⁻¹ • Q‖ ≤ K * Real.sqrt l) ∧
          |‖P‖ - ‖Q‖| ≤ K * l) ∧
      (∀ (u : E → ℝ) (z z' P Q : E) (H l : ℝ),
        0 < H → 0 < l → l ≤ 1 → c ≤ ‖P‖ → ‖P‖ ≤ C → ‖Q‖ ≤ C →
        CylinderFit u z H l P → CylinderFit u z' H l Q →
        |inner ℝ (z' - z) (‖P‖⁻¹ • P)| ≤ H / 4 →
        ‖(z' - z) - (inner ℝ (z' - z) (‖P‖⁻¹ • P)) • (‖P‖⁻¹ • P)‖ ≤ Real.sqrt l * H / 4 →
        (‖P - Q‖ + ‖‖P‖⁻¹ • P - ‖Q‖⁻¹ • Q‖ ≤ K * Real.sqrt l) ∧
          |‖P‖ - ‖Q‖| ≤ K * l) := by
  obtain ⟨K₁, hK₁, hmagn⟩ := cylinder_fit_norms_close (E := E) hc hC
  obtain ⟨K₂, hK₂, hdispl⟩ := displaced_cylinder_comparison (E := E) hc hC
  let K := K₂ + K₁ + 3 + 6 / c
  have hfrac : 0 < 6 / c := by positivity
  have hK : 0 < K := by dsimp [K]; linarith only [hK₁, hK₂, hfrac]
  have hK₁K : K₁ ≤ K := by dsimp [K]; linarith only [hK₂, hfrac]
  have hK₂K : K₂ ≤ K := by dsimp [K]; linarith only [hK₁, hfrac]
  have hcoef : 3 + 6 / c ≤ K := by dsimp [K]; linarith only [hK₁, hK₂]
  refine ⟨K, hK, ?_, ?_⟩
  · intro u z P Q H H' l hH hl hl1 hHH' hH'H hcP hQC hP hQ
    have hv := cylinder_fit_slopes_close hH hl hl1 hHH' hH'H hP hQ
    have hn := cylinder_fit_directions_close hH hl hl1 hHH' hH'H hc hcP hP hQ
    have hm := hmagn u z P Q H H' l hH hl hl1 hHH' hH'H hcP hQC hP hQ
    constructor
    · calc
        ‖P - Q‖ + ‖‖P‖⁻¹ • P - ‖Q‖⁻¹ • Q‖ ≤ (3 + 6 / c) * Real.sqrt l := by
          linarith only [hv, hn]
        _ ≤ K * Real.sqrt l := mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg l)
    · exact hm.trans (mul_le_mul_of_nonneg_right hK₁K hl.le)
  · intro u z z' P Q H l hH hl hl1 hcP hPC hQC hP hQ ha ht
    obtain ⟨hv, hm⟩ := hdispl u z z' P Q H l hH hl hl1 hcP hPC hQC hP hQ ha ht
    exact ⟨hv.trans (mul_le_mul_of_nonneg_right hK₂K (Real.sqrt_nonneg l)),
      hm.trans (mul_le_mul_of_nonneg_right hK₂K hl.le)⟩

/-- Convert the split's unit-axis and positive-magnitude spelling of a fit
to the nonzero-slope spelling used by the geometric lemmas. -/
theorem CylinderFit.of_unit_axis {u : E → ℝ} {z N : E} {c r l : ℝ}
    (hN : ‖N‖ = 1) (hc : 0 < c)
    (hfit : ∀ Z : E, |inner ℝ N (Z - z)| ≤ r →
      ‖(Z - z) - (inner ℝ N (Z - z)) • N‖ ≤ Real.sqrt l * r →
      |u Z - u z - c * inner ℝ N (Z - z)| ≤ l * r) :
    CylinderFit u z r l (c • N) := by
  have hnorm : ‖c • N‖ = c := by simp [norm_smul, hN, abs_of_pos hc]
  have hdir : ‖c • N‖⁻¹ • (c • N) = N := by
    rw [hnorm, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  refine ⟨norm_ne_zero_iff.mp (by rw [hnorm]; exact hc.ne'), ?_⟩
  intro Z ha ht
  rw [hdir, real_inner_comm N (Z - z)] at ha ht
  simpa only [real_inner_smul_left] using hfit Z ha ht

/-- Lemma 3.5 in the frozen split's unit-axis coordinates. -/
theorem cylinder_comparison_unit :
    ∀ (n : ℕ) (a b : ℝ), 0 < a → ∃ C : ℝ,
      ∀ (U : EuclideanSpace ℝ (Fin n) → ℝ)
        (z w N N' : EuclideanSpace ℝ (Fin n)) (c c' H H' l : ℝ),
      0 < l → l < 1 → 0 < H → ‖N‖ = 1 → ‖N'‖ = 1 →
      a ≤ c → c ≤ b → a ≤ c' → c' ≤ b →
      (∀ Z : EuclideanSpace ℝ (Fin n), |inner ℝ N (Z - z)| ≤ H →
        ‖Z - z - inner ℝ N (Z - z) • N‖ ≤ Real.sqrt l * H →
        |U Z - U z - c * inner ℝ N (Z - z)| ≤ l * H) →
      (∀ Z : EuclideanSpace ℝ (Fin n), |inner ℝ N' (Z - w)| ≤ H' →
        ‖Z - w - inner ℝ N' (Z - w) • N'‖ ≤ Real.sqrt l * H' →
        |U Z - U w - c' * inner ℝ N' (Z - w)| ≤ l * H') →
      (w = z ∧ H ≤ H' ∧ H' ≤ 2 * H ∨ H' = H ∧
        |inner ℝ N (w - z)| ≤ H / 4 ∧
        ‖w - z - inner ℝ N (w - z) • N‖ ≤ Real.sqrt l * H / 4) →
      ‖c • N - c' • N'‖ + ‖N - N'‖ ≤ C * Real.sqrt l ∧ |c - c'| ≤ C * l := by
  intro n a b ha
  obtain ⟨C, _, hcon, hdis⟩ := cylinder_comparison
    (E := EuclideanSpace ℝ (Fin n)) ha (le_max_right b 0)
  refine ⟨C, ?_⟩
  intro U z w N N' c c' H H' l hl hl1 hH hN hN' hac hcb hac' hc'b hfit hfit' hcase
  have hc : 0 < c := ha.trans_le hac
  have hc' : 0 < c' := ha.trans_le hac'
  have hp : ‖c • N‖ = c := by simp [norm_smul, hN, abs_of_pos hc]
  have hq : ‖c' • N'‖ = c' := by simp [norm_smul, hN', abs_of_pos hc']
  have hnp : ‖c • N‖⁻¹ • (c • N) = N := by
    rw [hp, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hnq : ‖c' • N'‖⁻¹ • (c' • N') = N' := by
    rw [hq, smul_smul, inv_mul_cancel₀ hc'.ne', one_smul]
  have hP := CylinderFit.of_unit_axis hN hc hfit
  have hQ := CylinderFit.of_unit_axis hN' hc' hfit'
  have haP : a ≤ ‖c • N‖ := by simpa only [hp] using hac
  have hPb : ‖c • N‖ ≤ max b 0 := by rw [hp]; exact hcb.trans (le_max_left b 0)
  have hQb : ‖c' • N'‖ ≤ max b 0 := by rw [hq]; exact hc'b.trans (le_max_left b 0)
  rcases hcase with ⟨hw, hHH', hH'H⟩ | ⟨hH', haxis, htrans⟩
  · subst w
    have hh := hcon U z (c • N) (c' • N') H H' l
      hH hl hl1.le hHH' hH'H haP hQb hP hQ
    rw [hnp, hnq, hp, hq] at hh
    exact hh
  · subst H'
    have haxis' : |inner ℝ (w - z) (‖c • N‖⁻¹ • (c • N))| ≤ H / 4 := by
      simpa only [hnp, real_inner_comm (w - z) N] using haxis
    have htrans' : ‖(w - z) - inner ℝ (w - z) (‖c • N‖⁻¹ • (c • N)) •
        (‖c • N‖⁻¹ • (c • N))‖ ≤ Real.sqrt l * H / 4 := by
      simpa only [hnp, real_inner_comm (w - z) N] using htrans
    have hh := hdis U z w (c • N) (c' • N') H l
      hH hl hl1.le haP hPb hQb hP hQ haxis' htrans'
    rw [hnp, hnq, hp, hq] at hh
    exact hh

end Submission.Obl.iharm_cylinder_comparison
