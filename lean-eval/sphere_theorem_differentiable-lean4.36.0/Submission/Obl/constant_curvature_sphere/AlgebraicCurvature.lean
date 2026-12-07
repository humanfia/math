import Mathlib

namespace Submission.Obl.constant_curvature_sphere

/-- The pair symmetry follows algebraically from the two skew symmetries and Bianchi. -/
theorem curvature_pair_symmetry {A : Type*} (R : A → A → A → A → ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (a b c d : A) : R a b c d = R c d a b := by
  have h₁ := hbianchi a b c d
  have h₂ := hbianchi a b d c
  have h₃ := hbianchi c d a b
  have h₄ := hbianchi c d b a
  rw [hlast a b d c] at h₂
  rw [hlast d a c b, hfirst a c d b, hlast c a d b] at h₃
  rw [hlast c d b a, hfirst d b c a, hlast b d c a, hlast b c d a] at h₄
  linarith

section Vanishing

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hfirst : ∀ a b c d, R a b c d = -R b a c d)
  (hlast : ∀ a b c d, R a b c d = -R a b d c)
  (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)

include hfirst hlast hbianchi

/-- An algebraic curvature tensor is determined by its sectional quadratic values. -/
theorem curvature_eq_zero_of_sectional_zero
    (hsection : ∀ a b, R a b b a = 0) : R = 0 := by
  have hp := curvature_pair_symmetry (fun a b c d ↦ R a b c d) hfirst hlast hbianchi
  have hdiag (a b c : V) : R a b b c = 0 := by
    have h := hsection (a + c) b
    simp only [map_add, LinearMap.add_apply] at h
    rw [hsection a b, hsection c b, hp c b b a, hfirst b a c b, hlast a b c b] at h
    linarith
  have hmiddle (a b c d : V) : R a b c d = -R a c b d := by
    have h := hdiag a (b + c) d
    simp only [map_add, LinearMap.add_apply] at h
    rw [hdiag a b d, hdiag a c d] at h
    linarith
  ext a b c d
  have h := hbianchi a b c d
  rw [hmiddle b c a d, hfirst b a c d, hfirst c a b d, hmiddle a c b d] at h
  simp only [LinearMap.zero_apply]
  linarith

end Vanishing

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hfirst : ∀ a b c d, R a b c d = -R b a c d)
  (hlast : ∀ a b c d, R a b c d = -R a b d c)
  (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)

include hfirst hlast hbianchi

/-- Values on orthonormal two-frames determine an algebraic curvature tensor. -/
theorem curvature_eq_zero_of_orthonormal_zero
    (hsection : ∀ a b : V, inner ℝ a a = 1 → inner ℝ b b = 1 →
      inner ℝ a b = 0 → R a b b a = 0) : R = 0 := by
  have hzero₁ (a b c : V) : R a a b c = 0 := by
    have := hfirst a a b c
    linarith
  have hzero₂ (a b c : V) : R a b c c = 0 := by
    have := hlast a b c c
    linarith
  apply curvature_eq_zero_of_sectional_zero R hfirst hlast hbianchi
  intro a b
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
  rw [← hred]
  by_cases hb' : b' = 0
  · simp [hb']
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnb : ‖b'‖ ≠ 0 := norm_ne_zero_iff.mpr hb'
  let u := ‖a‖⁻¹ • a
  let v := ‖b'‖⁻¹ • b'
  have hu : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp [u, norm_smul, hna]
  have hv : inner ℝ v v = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp [v, norm_smul, hnb]
  have huv : inner ℝ u v = 0 := by
    simp [u, v, inner_smul_left, inner_smul_right, hab']
  have h := hsection u v hu hv huv
  simp only [u, v, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  rcases mul_eq_zero.mp h with h | h
  · exact False.elim ((inv_ne_zero hna) h)
  rcases mul_eq_zero.mp h with h | h
  · exact False.elim ((inv_ne_zero hnb) h)
  rcases mul_eq_zero.mp h with h | h
  · exact False.elim ((inv_ne_zero hnb) h)
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hna)

omit hfirst hlast hbianchi in
/-- The algebraic curvature tensor of a unit sphere. -/
noncomputable def roundCurvatureForm : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ := by
  let T (a b : V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun c d ↦ inner ℝ b c * inner ℝ a d - inner ℝ a c * inner ℝ b d)
      (fun c c' d ↦ by simp only [inner_add_right]; ring)
      (fun t c d ↦ by simp only [real_inner_smul_right, smul_eq_mul]; ring)
      (fun c d d' ↦ by simp only [inner_add_right]; ring)
      (fun t c d ↦ by simp only [real_inner_smul_right, smul_eq_mul]; ring)
  refine LinearMap.mk₂ ℝ T ?_ ?_ ?_ ?_
  · intro a a' b
    ext c d
    simp only [T, LinearMap.mk₂_apply, LinearMap.add_apply, inner_add_left]
    ring
  · intro t a b
    ext c d
    simp only [T, LinearMap.mk₂_apply, LinearMap.smul_apply, real_inner_smul_left, smul_eq_mul]
    ring
  · intro a b b'
    ext c d
    simp only [T, LinearMap.mk₂_apply, LinearMap.add_apply, inner_add_left]
    ring
  · intro t a b
    ext c d
    simp only [T, LinearMap.mk₂_apply, LinearMap.smul_apply, real_inner_smul_left, smul_eq_mul]
    ring

omit hfirst hlast hbianchi in
theorem roundCurvatureForm_apply (a b c d : V) :
    roundCurvatureForm a b c d = inner ℝ b c * inner ℝ a d - inner ℝ a c * inner ℝ b d := rfl

set_option maxSynthPendingDepth 4 in
/-- An algebraic curvature tensor with sectional curvature one is the spherical tensor. -/
theorem curvature_eq_round_of_orthonormal_one
    (hsection : ∀ a b : V, inner ℝ a a = 1 → inner ℝ b b = 1 →
      inner ℝ a b = 0 → R a b b a = 1) : R = roundCurvatureForm := by
  have hs₁ (a b c d : V) : roundCurvatureForm a b c d = -roundCurvatureForm b a c d := by
    simp only [roundCurvatureForm_apply]
    ring
  have hs₂ (a b c d : V) : roundCurvatureForm a b c d = -roundCurvatureForm a b d c := by
    simp only [roundCurvatureForm_apply]
    ring
  have hb (a b c d : V) : roundCurvatureForm a b c d + roundCurvatureForm b c a d +
      roundCurvatureForm c a b d = 0 := by
    simp only [roundCurvatureForm_apply]
    rw [real_inner_comm a c, real_inner_comm a b, real_inner_comm b c]
    ring
  suffices hD : (R - roundCurvatureForm (V := V) :
      V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) = 0 by
    ext a b c d
    have h := congrArg (fun S : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ ↦ S a b c d) hD
    simpa only [LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero] using h
  apply curvature_eq_zero_of_orthonormal_zero (V := V) (R - roundCurvatureForm)
  · intro a b c d
    simp only [LinearMap.sub_apply]
    rw [hfirst a b c d, hs₁ a b c d]
    ring
  · intro a b c d
    simp only [LinearMap.sub_apply]
    rw [hlast a b c d, hs₂ a b c d]
    ring
  · intro a b c d
    simp only [LinearMap.sub_apply]
    linarith [hbianchi a b c d, hb a b c d]
  · intro a b ha hb hab
    simp only [LinearMap.sub_apply, roundCurvatureForm_apply, hsection a b ha hb hab,
      ha, hb, hab]
    ring

end InnerProduct

end Submission.Obl.constant_curvature_sphere
