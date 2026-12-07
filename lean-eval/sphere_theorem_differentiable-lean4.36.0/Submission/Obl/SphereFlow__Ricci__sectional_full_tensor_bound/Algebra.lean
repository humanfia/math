import Submission.Obl.SphereFlow__quarter_pinched_pic2

namespace Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hfirst : ∀ a b c d, R a b c d = -R b a c d)
  (hlast : ∀ a b c d, R a b c d = -R a b d c)

include hfirst hlast

/-- Orthogonal projection and normalization convert sectional bounds into a bound on
all sectional numerators. This also covers the absence of orthonormal two-frames. -/
lemma sectional_numerator_bound (K : ℝ) (hK : 0 ≤ K)
    (hsec : ∀ a b : V, inner ℝ a a = 1 → inner ℝ b b = 1 →
      inner ℝ a b = 0 → |R a b b a| ≤ K) (a b : V) :
    |R a b b a| ≤ K * ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  have hzero₁ (u v w : V) : R u u v w = 0 := by
    have := hfirst u u v w
    linarith
  have hzero₂ (u v w : V) : R u v w w = 0 := by
    have := hlast u v w w
    linarith
  by_cases ha : a = 0
  · simp [ha]
  have haa : inner ℝ a a ≠ 0 := ne_of_gt (real_inner_self_pos.mpr ha)
  let b' := b - (inner ℝ a b / inner ℝ a a) • a
  have hab' : inner ℝ a b' = 0 := by
    dsimp only [b']
    rw [inner_sub_right, real_inner_smul_right]
    field_simp
    ring
  have hred : R a b' b' a = R a b b a := by
    simp [b', map_sub, map_smul, hzero₁, hzero₂]
  have hnorm : ‖b'‖ ^ 2 ≤ ‖b‖ ^ 2 := by
    have hid : inner ℝ b' b' = inner ℝ b b -
        (inner ℝ a b / inner ℝ a a) ^ 2 * inner ℝ a a := by
      dsimp only [b']
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_comm b a]
      field_simp
      ring
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hid]
    exact sub_le_self _ (mul_nonneg (sq_nonneg _) real_inner_self_nonneg)
  rw [← hred]
  by_cases hb' : b' = 0
  · simp only [hb', map_zero, LinearMap.zero_apply, abs_zero]
    positivity
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnb : ‖b'‖ ≠ 0 := norm_ne_zero_iff.mpr hb'
  have hu : inner ℝ (‖a‖⁻¹ • a) (‖a‖⁻¹ • a) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp [norm_smul, hna]
  have hv : inner ℝ (‖b'‖⁻¹ • b') (‖b'‖⁻¹ • b') = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp [norm_smul, hnb]
  have huv : inner ℝ (‖a‖⁻¹ • a) (‖b'‖⁻¹ • b') = 0 := by
    simp [inner_smul_left, inner_smul_right, hab']
  have h := hsec _ _ hu hv huv
  have hid : R a b' b' a = (‖a‖ ^ 2 * ‖b'‖ ^ 2) *
      R (‖a‖⁻¹ • a) (‖b'‖⁻¹ • b') (‖b'‖⁻¹ • b') (‖a‖⁻¹ • a) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
  calc
    |R a b' b' a| = (‖a‖ ^ 2 * ‖b'‖ ^ 2) *
        |R (‖a‖⁻¹ • a) (‖b'‖⁻¹ • b') (‖b'‖⁻¹ • b') (‖a‖⁻¹ • a)| := by
      rw [hid, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    _ ≤ (‖a‖ ^ 2 * ‖b'‖ ^ 2) * K :=
      mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ ≤ K * ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hnorm (mul_nonneg hK (sq_nonneg ‖a‖))]

/-- Berger polarization bounds arbitrary components on four unit vectors. -/
lemma unit_curvature_bound
    (hcyc : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (K : ℝ) (hK : 0 ≤ K)
    (hsec : ∀ a b : V, inner ℝ a a = 1 → inner ℝ b b = 1 →
      inner ℝ a b = 0 → |R a b b a| ≤ K)
    (a b c d : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) : |R a b c d| ≤ 8 * K := by
  have hs (u v : V) (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) :
      |R u v v u| ≤ 16 * K := by
    have hu2 : ‖u‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg u]
    have hv2 : ‖v‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg v]
    calc
      _ ≤ K * ‖u‖ ^ 2 * ‖v‖ ^ 2 := sectional_numerator_bound R hfirst hlast K hK hsec u v
      _ ≤ K * 4 * 4 := mul_le_mul (mul_le_mul_of_nonneg_left hu2 hK) hv2
        (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hadd (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖u + v‖ ≤ 2 := by
    simpa only [hu, hv, one_add_one_eq_two] using norm_add_le u v
  have hsub (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖u - v‖ ≤ 2 := by
    simpa only [hu, hv, one_add_one_eq_two] using norm_sub_le u v
  have h1 := hs (a + d) (b + c) (hadd a d ha hd) (hadd b c hb hc)
  have h2 := hs (a - d) (b - c) (hsub a d ha hd) (hsub b c hb hc)
  have h3 := hs (a + d) (b - c) (hadd a d ha hd) (hsub b c hb hc)
  have h4 := hs (a - d) (b + c) (hsub a d ha hd) (hadd b c hb hc)
  have h5 := hs (a + c) (b + d) (hadd a c ha hc) (hadd b d hb hd)
  have h6 := hs (a - c) (b - d) (hsub a c ha hc) (hsub b d hb hd)
  have h7 := hs (a + c) (b - d) (hadd a c ha hc) (hsub b d hb hd)
  have h8 := hs (a - c) (b + d) (hsub a c ha hc) (hadd b d hb hd)
  have hid := Submission.Obl.SphereFlow__quarter_pinched_pic2.berger_identity
    R hfirst hlast hcyc a b c d
  simp only [abs_le] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  constructor <;> linarith

/-- A uniform bound on orthonormal sectional values controls the full curvature form. -/
lemma full_curvature_bound
    (hcyc : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (K : ℝ) (hK : 0 ≤ K)
    (hsec : ∀ a b : V, inner ℝ a a = 1 → inner ℝ b b = 1 →
      inner ℝ a b = 0 → |R a b b a| ≤ K) (a b c d : V) :
    |R a b c d| ≤ (8 * K) * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases hc : c = 0
  · simp [hc]
  by_cases hd : d = 0
  · simp [hd]
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hnc : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hnd : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have h := unit_curvature_bound R hfirst hlast hcyc K hK hsec
    (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) (‖c‖⁻¹ • c) (‖d‖⁻¹ • d)
    (by simp [norm_smul, hna]) (by simp [norm_smul, hnb])
    (by simp [norm_smul, hnc]) (by simp [norm_smul, hnd])
  have hid : R a b c d = (‖a‖ * ‖b‖ * ‖c‖ * ‖d‖) *
      R (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) (‖c‖⁻¹ • c) (‖d‖⁻¹ • d) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
  calc
    _ = (‖a‖ * ‖b‖ * ‖c‖ * ‖d‖) *
        |R (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) (‖c‖⁻¹ • c) (‖d‖⁻¹ • d)| := by
      rw [hid, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (‖a‖ * ‖b‖ * ‖c‖ * ‖d‖) * (8 * K) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end Algebra

end Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound
