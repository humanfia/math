import Mathlib

/-!
Adapted from this LOT tree, parent o004, session x0004:
Submission/Obl/iharm_c1alpha_of_liouville/Midpoint.lean (x0004 tip 9272423ada9edd3b6d9c2b996e57c4524980ccca;
first offered at commit 35143a8).
The source is the local midpoint-affinity helper offered in x0004's 2026-10-20T10:22Z post.
-/

set_option autoImplicit false

namespace Submission.Obl.iharm_flatness_modulus.LocalMidpoint

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dyadic_smul_mem_ball {R : ℝ} {x : E} (hx : ‖x‖ < R) (n : ℕ) :
    ‖(1 / 2 : ℝ) ^ n • x‖ < R := by
  have hp : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc
    ‖(1 / 2 : ℝ) ^ n • x‖ = (1 / 2 : ℝ) ^ n * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    _ < R := by simpa using hx

theorem map_dyadic_smul_of_midpoint {u : E → ℝ} {R : ℝ} (hR : 0 < R) (hzero : u 0 = 0)
    (hmid : ∀ x y : E, ‖x‖ < R → ‖y‖ < R →
      u ((1 / 2 : ℝ) • (x + y)) = (u x + u y) / 2)
    {x : E} (hx : ‖x‖ < R) (n : ℕ) :
    u ((1 / 2 : ℝ) ^ n • x) = (1 / 2 : ℝ) ^ n * u x := by
  induction n with
  | zero => simp
  | succ n hn =>
    have h := hmid ((1 / 2 : ℝ) ^ n • x) 0 (dyadic_smul_mem_ball hx n) (by simpa using hR)
    simp only [add_zero, hzero] at h
    calc
      u ((1 / 2 : ℝ) ^ (n + 1) • x) = u ((1 / 2 : ℝ) • ((1 / 2 : ℝ) ^ n • x)) := by
        rw [pow_succ, smul_smul, mul_comm]
      _ = u ((1 / 2 : ℝ) ^ n • x) / 2 := h
      _ = (1 / 2 : ℝ) ^ (n + 1) * u x := by rw [hn, pow_succ]; ring

theorem exists_small_dyadic {R : ℝ} (hR : 0 < R) (x : E) :
    ∃ n : ℕ, ‖(1 / 2 : ℝ) ^ n • x‖ < R := by
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n • x) atTop (𝓝 (0 : E)) := by
    simpa only [zero_smul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).smul_const x
  have hn : Tendsto (fun n : ℕ => ‖(1 / 2 : ℝ) ^ n • x‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using ht.norm
  exact (hn.eventually (gt_mem_nhds hR)).exists

theorem scaled_midpoint_value_eq {u : E → ℝ} {R : ℝ} (hR : 0 < R) (hzero : u 0 = 0)
    (hmid : ∀ x y : E, ‖x‖ < R → ‖y‖ < R →
      u ((1 / 2 : ℝ) • (x + y)) = (u x + u y) / 2)
    (x : E) {n m : ℕ} (hx : ‖(1 / 2 : ℝ) ^ n • x‖ < R) (hnm : n ≤ m) :
    ((1 / 2 : ℝ) ^ m)⁻¹ * u ((1 / 2 : ℝ) ^ m • x) =
      ((1 / 2 : ℝ) ^ n)⁻¹ * u ((1 / 2 : ℝ) ^ n • x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have h := map_dyadic_smul_of_midpoint hR hzero hmid hx k
  have heq : (1 / 2 : ℝ) ^ (n + k) • x =
      (1 / 2 : ℝ) ^ k • ((1 / 2 : ℝ) ^ n • x) := by
    rw [pow_add, smul_smul, mul_comm]
  rw [heq, h, pow_add]
  field_simp

/-- A continuous function preserving midpoints on a ball and vanishing at its
center is the restriction of a continuous linear map. -/
theorem exists_linearMap_of_midpoint_on_ball {u : E → ℝ} {R : ℝ}
    (hR : 0 < R) (hzero : u 0 = 0) (hc : ContinuousAt u 0)
    (hmid : ∀ x y : E, ‖x‖ < R → ‖y‖ < R →
      u ((1 / 2 : ℝ) • (x + y)) = (u x + u y) / 2) :
    ∃ L : E →L[ℝ] ℝ, ∀ x : E, ‖x‖ < R → u x = L x := by
  classical
  choose N hN using exists_small_dyadic hR (E := E)
  let F : E → ℝ := fun x => ((1 / 2 : ℝ) ^ N x)⁻¹ * u ((1 / 2 : ℝ) ^ N x • x)
  have hrepr : ∀ x : E, ∀ n : ℕ, ‖(1 / 2 : ℝ) ^ n • x‖ < R →
      F x = ((1 / 2 : ℝ) ^ n)⁻¹ * u ((1 / 2 : ℝ) ^ n • x) := by
    intro x n hx
    by_cases hn : N x ≤ n
    · exact (scaled_midpoint_value_eq hR hzero hmid x (hN x) hn).symm
    · exact scaled_midpoint_value_eq hR hzero hmid x hx (Nat.le_of_lt (Nat.lt_of_not_ge hn))
  have hFball : ∀ x : E, ‖x‖ < R → F x = u x := by
    intro x hx
    simpa only [pow_zero, one_smul, inv_one, one_mul] using hrepr x 0 (by simpa using hx)
  have hFzero : F 0 = 0 := by rw [hFball 0 (by simpa using hR), hzero]
  have hFhalf : ∀ x y : E, F ((1 / 2 : ℝ) • (x + y)) = (F x + F y) / 2 := by
    intro x y
    obtain ⟨n, hn⟩ := exists_small_dyadic hR (x, y)
    have hnpair : max ‖(1 / 2 : ℝ) ^ n • x‖ ‖(1 / 2 : ℝ) ^ n • y‖ < R := by
      simpa only [Prod.smul_mk, Prod.norm_def] using hn
    have hx := (le_max_left _ _).trans_lt hnpair
    have hy := (le_max_right _ _).trans_lt hnpair
    have heq : (1 / 2 : ℝ) ^ n • ((1 / 2 : ℝ) • (x + y)) =
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) ^ n • x + (1 / 2 : ℝ) ^ n • y) := by
      rw [← smul_add, smul_comm]
    have hnorm : ‖(1 / 2 : ℝ) ^ n • ((1 / 2 : ℝ) • (x + y))‖ < R := by
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
      have hsum := norm_add_le ((1 / 2 : ℝ) ^ n • x) ((1 / 2 : ℝ) ^ n • y)
      linarith only [hx, hy, hsum]
    rw [hrepr _ n hnorm, hrepr x n hx, hrepr y n hy, heq, hmid _ _ hx hy]
    ring
  have hFmid : ∀ x y : E, F (midpoint ℝ x y) = midpoint ℝ (F x) (F y) := by
    intro x y
    simpa [midpoint_eq_smul_add, invOf_eq_inv, div_eq_mul_inv, smul_eq_mul, mul_comm] using hFhalf x y
  let A : E →+ ℝ := AddMonoidHom.ofMapMidpoint ℝ ℝ F hFzero hFmid
  have hEq : F =ᶠ[𝓝 (0 : E)] u := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hR] with x hx
    exact hFball x (by simpa using hx)
  have hFc : ContinuousAt F 0 := hc.congr_of_eventuallyEq hEq
  have hAc : Continuous A := continuous_of_continuousAt_zero A hFc
  let L : E →L[ℝ] ℝ := A.toRealLinearMap hAc
  refine ⟨L, ?_⟩
  intro x hx
  exact (hFball x hx).symm

/-- Local midpoint affinity gives an affine map on the whole ball. -/
theorem exists_affineMap_of_midpoint_on_ball {u : E → ℝ} {R : ℝ}
    (hR : 0 < R) (hc : ContinuousAt u 0)
    (hmid : ∀ x y : E, ‖x‖ < R → ‖y‖ < R →
      u ((1 / 2 : ℝ) • (x + y)) = (u x + u y) / 2) :
    ∃ L : E →L[ℝ] ℝ, ∀ x : E, ‖x‖ < R → u x = u 0 + L x := by
  let v : E → ℝ := fun x => u x - u 0
  have hzero : v 0 = 0 := by simp [v]
  have hvc : ContinuousAt v 0 := hc.sub continuousAt_const
  have hvmid : ∀ x y : E, ‖x‖ < R → ‖y‖ < R →
      v ((1 / 2 : ℝ) • (x + y)) = (v x + v y) / 2 := by
    intro x y hx hy
    dsimp [v]
    rw [hmid x y hx hy]
    ring
  obtain ⟨L, hL⟩ := exists_linearMap_of_midpoint_on_ball hR hzero hvc hvmid
  refine ⟨L, ?_⟩
  intro x hx
  have h := hL x hx
  dsimp [v] at h
  linarith only [h]

/-- Inner-product form of local midpoint affinity, as used in Lemma 3.2. -/
theorem exists_inner_of_midpoint_on_ball {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {u : F → ℝ} {R : ℝ}
    (hR : 0 < R) (hc : ContinuousAt u 0)
    (hmid : ∀ x y : F, ‖x‖ < R → ‖y‖ < R →
      u ((1 / 2 : ℝ) • (x + y)) = (u x + u y) / 2) :
    ∃ p : F, ∀ x : F, ‖x‖ < R → u x = inner ℝ p x + u 0 := by
  obtain ⟨L, hL⟩ := exists_affineMap_of_midpoint_on_ball hR hc hmid
  refine ⟨(InnerProductSpace.toDual ℝ F).symm L, ?_⟩
  intro x hx
  rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  exact (hL x hx).trans (add_comm _ _)

/-- The closed-ball version needed when a blow-up limit is taken uniformly
on a closed ball. The boundary follows from the midpoint with the center. -/
theorem exists_inner_of_midpoint_on_closedBall {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {u : F → ℝ} {R : ℝ}
    (hR : 0 < R) (hc : ContinuousAt u 0)
    (hmid : ∀ x y : F, ‖x‖ ≤ R → ‖y‖ ≤ R →
      u ((1 / 2 : ℝ) • (x + y)) = (u x + u y) / 2) :
    ∃ p : F, ∀ x : F, ‖x‖ ≤ R → u x = inner ℝ p x + u 0 := by
  obtain ⟨p, hp⟩ := exists_inner_of_midpoint_on_ball hR hc
    (fun x y hx hy => hmid x y hx.le hy.le)
  refine ⟨p, ?_⟩
  intro x hx
  have hxhalf : ‖(1 / 2 : ℝ) • x‖ < R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
    linarith only [hx, hR]
  have hhalf := hp ((1 / 2 : ℝ) • x) hxhalf
  rw [inner_smul_right] at hhalf
  have hm := hmid x 0 hx (by simpa using hR.le)
  simp only [add_zero] at hm
  linarith only [hhalf, hm]

end Submission.Obl.iharm_flatness_modulus.LocalMidpoint
