import Submission.Obl.Root.NQ3

/-!
# Pairwise distinctness of `0, K, L` and non-collinearity

The points `0`, `K`, `L` are pairwise distinct, hence (from the circumcentre
equations) not collinear with each other: the determinant `δ ≠ 0`.
-/

namespace Submission.Obl.Root

open Complex
open scoped ComplexConjugate

set_option maxHeartbeats 1600000

/-- Expanding a squared distance equality into a dot-product relation. -/
lemma two_dot_of_sq_eq (o1 o2 k1 k2 : ℝ)
    (h : o1 ^ 2 + o2 ^ 2 = (o1 - k1) ^ 2 + (o2 - k2) ^ 2) :
    2 * (o1 * k1 + o2 * k2) = k1 ^ 2 + k2 ^ 2 := by
  nlinarith [h]

/-- If two vectors in `ℝ²` have zero determinant and the second is nonzero, the first
is a real multiple of the second. -/
lemma real_dependent_of_det_zero (k1 k2 l1 l2 : ℝ)
    (h : k1 * l2 - k2 * l1 = 0) (hL : l1 ^ 2 + l2 ^ 2 ≠ 0) :
    ∃ lam : ℝ, k1 = lam * l1 ∧ k2 = lam * l2 := by
  rcases eq_or_ne l1 0 with h1 | h1
  · have h2 : l2 ≠ 0 := by
      intro h2; apply hL; rw [h1, h2]; ring
    have hz : k1 * l2 = 0 := by
      rw [h1, mul_zero, sub_zero] at h
      exact h
    have hk1 : k1 = 0 := (mul_eq_zero.mp hz).resolve_right h2
    refine ⟨k2 / l2, by rw [hk1, h1, mul_zero], ?_⟩
    field_simp
  · refine ⟨k1 / l1, by field_simp, ?_⟩
    have hk : k2 * l1 = k1 * l2 := by linarith [h]
    field_simp
    linarith [hk]

/-- If `K = λ L`, `L ≠ 0` and `O` is equidistant from `0, K, L`, then `λ = 0` or `λ = 1`. -/
lemma lam_eq_zero_or_one (o1 o2 k1 k2 l1 l2 lam : ℝ)
    (hL : l1 ^ 2 + l2 ^ 2 ≠ 0)
    (hk1 : k1 = lam * l1) (hk2 : k2 = lam * l2)
    (hO1 : 2 * (o1 * k1 + o2 * k2) = k1 ^ 2 + k2 ^ 2)
    (hO2 : 2 * (o1 * l1 + o2 * l2) = l1 ^ 2 + l2 ^ 2) :
    lam = 0 ∨ lam = 1 := by
  rw [hk1, hk2] at hO1
  have hkey : lam * (l1 ^ 2 + l2 ^ 2) = lam ^ 2 * (l1 ^ 2 + l2 ^ 2) := by
    calc lam * (l1 ^ 2 + l2 ^ 2)
        = lam * (2 * (o1 * l1 + o2 * l2)) := by rw [hO2]
      _ = 2 * (o1 * (lam * l1) + o2 * (lam * l2)) := by ring
      _ = lam ^ 2 * (l1 ^ 2 + l2 ^ 2) := by nlinarith [hO1]
  have h1 : (lam - lam ^ 2) * (l1 ^ 2 + l2 ^ 2) = 0 := by linarith [hkey]
  have h2 : lam - lam ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_right hL
  rcases mul_eq_zero.mp (by linarith [h2] : lam * (1 - lam) = 0) with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (by linarith)

/-- `K ≠ 0`. -/
lemma K_ne_zero (τ K L : ℂ) (α β γ α' β' γ' : ℝ)
    (hτ : τ.im ≠ 0) (hβ' : 0 < β') (hγ' : 0 < γ')
    (hLrep : L = α' • (1:ℂ) + β' • (τ/2) + γ' • τ)
    (hKang : InsideAngleC L 1 0 K) : K ≠ 0 := by
  obtain ⟨s, t, hs, ht, hKang'⟩ := hKang
  intro hK0
  have h := hKang'
  rw [hK0] at h
  simp only [Complex.real_smul] at h
  have him := congrArg Complex.im h
  have hzero : (0 : ℝ) = s * (L - 1).im := by
    simpa [Complex.mul_im, Complex.sub_im] using him
  have hL1 : (L - 1).im = 0 := (mul_eq_zero.mp hzero.symm).resolve_left hs.ne'
  rw [L_sub_one_im hLrep] at hL1
  exact (mul_ne_zero (by linarith) hτ) hL1

/-- `L ≠ 0`. -/
lemma L_ne_zero (τ K L : ℂ) (α β γ α' β' γ' : ℝ)
    (hτ : τ.im ≠ 0) (hα : 0 < α) (hβ : 0 < β) (hsum : α + β + γ = 1)
    (hKrep : K = α • (1:ℂ) + β • (1/2:ℂ) + γ • τ)
    (hLang : InsideAngleC 0 τ K L) : L ≠ 0 := by
  obtain ⟨s', t', hs', ht', hLang'⟩ := hLang
  intro hL0
  have h := hLang'
  rw [hL0] at h
  simp only [Complex.real_smul] at h
  have h2 : (0 : ℂ) - τ = -τ := by ring
  rw [h2] at h
  rw [show (s' : ℂ) * (-τ) = -(s' : ℂ) * τ by ring] at h
  -- `h : -τ = -(s') * τ + t' * (K - τ)`, hence `t' (K - τ) = (s' - 1) τ`
  have hstep : (t' : ℂ) * (K - τ) = ((s' - 1 : ℝ) : ℂ) * τ := by
    calc (t' : ℂ) * (K - τ) = (-(s' : ℂ) * τ + (t' : ℂ) * (K - τ)) + (s' : ℂ) * τ := by ring
      _ = -τ + (s' : ℂ) * τ := by rw [← h]
      _ = ((s' - 1 : ℝ) : ℂ) * τ := by push_cast; ring
  have ht'ne : (t' : ℂ) ≠ 0 := by exact_mod_cast ht'.ne'
  have hKsub : (K - τ) = ((s' - 1) / t') • τ := by
    rw [Complex.real_smul,
      show (((s' - 1) / t' : ℝ) : ℂ) * τ = (((s' - 1 : ℝ) : ℂ) * τ) / (t' : ℂ) by
        push_cast; ring]
    rw [eq_div_iff ht'ne, mul_comm]
    exact hstep
  have hlam : K = (((s' - 1) / t' + 1 : ℝ) : ℂ) * τ := by
    calc K = (K - τ) + τ := by ring
      _ = ((s' - 1) / t') • τ + τ := by rw [hKsub]
      _ = (((s' - 1) / t' + 1 : ℝ)) • τ := by rw [add_smul, one_smul]
      _ = (((s' - 1) / t' + 1 : ℝ) : ℂ) * τ := by rw [Complex.real_smul]
  have heq : ((α + β / 2 : ℝ) : ℂ)
      = ((((s' - 1) / t' + 1) - γ : ℝ) : ℂ) * τ := by
    have h1 : K = ((α + β / 2 : ℝ) : ℂ) + (γ : ℂ) * τ := K_rep hKrep
    calc ((α + β / 2 : ℝ) : ℂ)
        = (((α + β / 2 : ℝ) : ℂ) + (γ : ℂ) * τ) - (γ : ℂ) * τ := by ring
      _ = ((((s' - 1) / t' + 1 : ℝ)) : ℂ) * τ - (γ : ℂ) * τ := by rw [← h1, hlam]
      _ = ((((s' - 1) / t' + 1) - γ : ℝ) : ℂ) * τ := by push_cast; ring
  have him : ((((s' - 1) / t' + 1) - γ) * τ.im) = 0 := by
    have := congrArg Complex.im heq
    simpa [Complex.mul_im] using this
  have hzero : (((s' - 1) / t' + 1) - γ) = 0 := (mul_eq_zero.mp him).resolve_right hτ
  have hreal : α + β / 2 = 0 := by
    rw [hzero] at heq
    have := congrArg Complex.re heq
    simpa [Complex.mul_re] using this
  linarith

/-- `K ≠ L`. -/
lemma K_ne_L (τ K L : ℂ) (α' β' γ' : ℝ)
    (hτ : τ.im ≠ 0) (hβ' : 0 < β') (hγ' : 0 < γ')
    (hLrep : L = α' • (1:ℂ) + β' • (τ/2) + γ' • τ) (hLneτ : L ≠ τ)
    (h3 : angle3 L τ K = angle3 1 (1/2) K) : K ≠ L := by
  intro hKL
  have h3' : InnerProductGeometry.angle (L - τ) (K - τ)
      = InnerProductGeometry.angle ((1/2 : ℂ)) (K - 1/2) := by
    have h := h3
    simp only [angle3] at h
    have h1 : (1 : ℂ) - 1/2 = 1/2 := by ring
    rw [h1] at h
    exact h
  rw [hKL] at h3'
  have hzero : InnerProductGeometry.angle ((1/2 : ℂ)) (L - 1/2) = 0 := by
    rw [← h3']
    exact InnerProductGeometry.angle_self (sub_ne_zero.mpr hLneτ)
  obtain ⟨-, c, hc, hcL⟩ := InnerProductGeometry.angle_eq_zero_iff.mp hzero
  have him : (L - 1/2).im = 0 := by
    rw [hcL]
    have hc2 : ((1/2 : ℂ)) = ((1/2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc2, Complex.real_smul]
    simp
  have hval : (L - 1/2).im = (β' / 2 + γ') * τ.im := by
    have hKhalf : L - 1/2 = (L - 1) + ((1/2 : ℝ) : ℂ) := by push_cast; ring
    rw [hKhalf, Complex.add_im, L_sub_one_im hLrep]
    simp
  rw [hval] at him
  exact (mul_ne_zero (by linarith) hτ) him

end Submission.Obl.Root
