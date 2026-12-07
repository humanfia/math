import Mathlib

/-!
# Solving a two-dimensional orthogonal frame system

A vector `z` in a two-dimensional real inner product space whose squared norm and inner
products with two orthogonal nonzero vectors `u`, `v` satisfy the two equations of a
tangent-length computation is determined; this file solves for it.
-/

namespace Submission.Lib.OrthogonalSolve

lemma solve {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)]
    (u v z : V) (c : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (huv : inner ℝ u v = 0) (hc : c ≠ 0)
    (hz1 : ‖z‖ ^ 2 = 2 * c * inner ℝ z u) (hz2 : ‖z‖ ^ 2 = 2 * inner ℝ z v) (hz0 : z ≠ 0) :
    z = (2 * c * ‖v‖ ^ 2 / (‖v‖ ^ 2 + c ^ 2 * ‖u‖ ^ 2)) • u
      + (2 * c ^ 2 * ‖u‖ ^ 2 / (‖v‖ ^ 2 + c ^ 2 * ‖u‖ ^ 2)) • v := by
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  have huu : inner ℝ u u = ‖u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_num
  have hvv : inner ℝ v v = ‖v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_num
  have hu2 : (‖u‖ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hv2 : (‖v‖ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    constructor
    · have h := congrArg (fun w => inner ℝ u w) hst
      simp only [inner_zero_right, inner_add_right, real_inner_smul_right, huv, huu, mul_zero]
        at h
      have h' : s * ‖u‖ ^ 2 = 0 := by simpa using h
      simpa using (mul_eq_zero.mp h').resolve_right hu2
    · have h := congrArg (fun w => inner ℝ v w) hst
      simp only [inner_zero_right, inner_add_right, real_inner_smul_right, hvu, hvv, mul_zero]
        at h
      have h' : t * ‖v‖ ^ 2 = 0 := by simpa using h
      simpa using (mul_eq_zero.mp h').resolve_right hv2
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ V := by
    rw [Fintype.card_fin, Fact.out (p := Module.finrank ℝ V = 2)]
  let b : Module.Basis (Fin 2) ℝ V := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb0 : b 0 = u := by simp [b]
  have hb1 : b 1 = v := by simp [b]
  obtain ⟨α, β, hz⟩ : ∃ α β : ℝ, z = α • u + β • v := by
    refine ⟨b.repr z 0, b.repr z 1, ?_⟩
    conv_lhs => rw [← b.sum_repr z]
    rw [Fin.sum_univ_two]
    simp [hb0, hb1]
  have hzu : inner ℝ z u = α * ‖u‖ ^ 2 := by
    rw [hz]
    simp only [inner_add_left, real_inner_smul_left, huu, hvu, mul_zero, add_zero, mul_zero]
  have hzv : inner ℝ z v = β * ‖v‖ ^ 2 := by
    rw [hz]
    simp only [inner_add_left, real_inner_smul_left, huv, hvv, mul_zero, zero_add]
  have hnorm : ‖z‖ ^ 2 = α ^ 2 * ‖u‖ ^ 2 + β ^ 2 * ‖v‖ ^ 2 := by
    rw [hz]
    have h1 : ‖α • u‖ ^ 2 = α ^ 2 * ‖u‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h2 : ‖β • v‖ ^ 2 = β ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h3 : inner ℝ (α • u) (β • v) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, huv, mul_zero, mul_zero]
    rw [norm_add_sq (𝕜 := ℝ), h1, h2, h3]
    simp
  have hrel : β * ‖v‖ ^ 2 = c * α * ‖u‖ ^ 2 := by
    have h1 := hz1
    have h2 := hz2
    rw [hzu] at h1
    rw [hzv] at h2
    linarith
  have hquad : α ^ 2 * ‖u‖ ^ 2 + β ^ 2 * ‖v‖ ^ 2 = 2 * β * ‖v‖ ^ 2 := by
    rw [← hnorm, hz2, hzv]
    ring
  have hα0 : α ≠ 0 := by
    intro h0
    have hβ0 : β = 0 := by
      have h : β * ‖v‖ ^ 2 = 0 := by
        rw [hrel, h0]
        ring
      exact (mul_eq_zero.mp h).resolve_right hv2
    have hz0' : z = 0 := by rw [hz, h0, hβ0, zero_smul, zero_smul, add_zero]
    exact hz0 hz0'
  have hkey : α * (‖v‖ ^ 2 + c ^ 2 * ‖u‖ ^ 2) = 2 * c * ‖v‖ ^ 2 := by
    have hmul : (α ^ 2 * ‖u‖ ^ 2 + β ^ 2 * ‖v‖ ^ 2) * ‖v‖ ^ 2
        = (2 * β * ‖v‖ ^ 2) * ‖v‖ ^ 2 := by rw [hquad]
    have hsq : (β * ‖v‖ ^ 2) ^ 2 = (c * α * ‖u‖ ^ 2) ^ 2 := by rw [hrel]
    have hmain : α * ‖u‖ ^ 2 * (α * (‖v‖ ^ 2 + c ^ 2 * ‖u‖ ^ 2))
        = α * ‖u‖ ^ 2 * (2 * c * ‖v‖ ^ 2) := by
      nlinarith [hmul, hrel, hsq]
    exact mul_left_cancel₀ (mul_ne_zero hα0 hu2) hmain
  have hα : α = 2 * c * ‖v‖ ^ 2 / (‖v‖ ^ 2 + c ^ 2 * ‖u‖ ^ 2) := by
    rw [eq_div_iff (by positivity : ‖v‖ ^ 2 + c ^ 2 * ‖u‖ ^ 2 ≠ 0)]
    linarith [hkey]
  have hβ : β = 2 * c ^ 2 * ‖u‖ ^ 2 / (‖v‖ ^ 2 + c ^ 2 * ‖u‖ ^ 2) := by
    have h2 : β = c * α * ‖u‖ ^ 2 / ‖v‖ ^ 2 := by
      rw [eq_div_iff hv2]
      linarith [hrel]
    rw [h2, hα, eq_div_iff (by positivity : ‖v‖ ^ 2 + c ^ 2 * ‖u‖ ^ 2 ≠ 0)]
    field_simp
  rw [hz, hα, hβ]


end Submission.Lib.OrthogonalSolve
