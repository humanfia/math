import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.parabolic_characteristic_component_properties.Immediate
import Submission.Obl.normalized_fatou_coordinates_five.Poly

/-!
# The critical orbit is attracted by an attracting fifth-return cycle

Let `f_a = Tantibar a`, `g_a = f_a^5` and `F_a = f_a^10`. If `p` is a fixed point of `g_a`
with `‖F_a'(p)‖ < 1`, the multiplier `λ = F_a'(p) = |Q'(p)|²` is real and lies in `[0,1)`.

* If `λ = 0`, `p` is itself a critical point of `F_a`, so some `f_a^j p` is the critical point.
* If `0 < λ < 1`, the Koenigs function `κ = lim (F_a^n - p)/λ^n` (a telescoping series) and its
  local inverse `K` give `ψ ξ = K (ε/2 · λ^ξ)` on a right half-plane with `F_a ∘ ψ = ψ ∘ (· + 1)`.
  As in `critical_value_return_mem`, an immediate basin component without critical points of
  `F_a` would be a bounded covering carrying such a `ψ`, which
  `no_bounded_cover_with_fatou_inverse` excludes.

In both cases a preimage of the critical point is attracted to `p`, and so the critical orbit,
along the fifth return, converges to a point of the cycle of `p`.
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.simple_parabolic_five_component_gate

open Submission.Obl.parabolic_characteristic_component_properties

/-- Quadratic remainder bound at a point for an entire function. -/
private lemma quadratic_remainder {F : ℂ → ℂ} (hF : Differentiable ℂ F) (p : ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ closedBall p 1,
      ‖F w - F p - deriv F p * (w - p)‖ ≤ K * ‖w - p‖ ^ 2 := by
  set G : ℂ → ℂ := fun w => F w - F p - deriv F p * (w - p) with hG
  have hGd : Differentiable ℂ G :=
    (hF.sub_const _).sub ((differentiable_id.sub_const p).const_mul _)
  have hGp : G p = 0 := by simp [G]
  have hG'p : deriv G p = 0 := by
    have h : HasDerivAt G (deriv F p - deriv F p * 1) p :=
      ((hF p).hasDerivAt.sub_const (F p)).sub
        (((hasDerivAt_id p).sub_const p).const_mul (deriv F p))
    rw [h.deriv]
    ring
  set H := dslope G p with hH
  have hHd : Differentiable ℂ H := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hGd.differentiableOn
  have hHp : H p = 0 := by rw [hH, dslope_same, hG'p]
  set J := dslope H p with hJ
  have hJd : Differentiable ℂ J := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hHd.differentiableOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall p 1).exists_bound_of_continuousOn
    hJd.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun w hw => ?_⟩
  have h1 : G w = (w - p) * H w := by
    have h := sub_smul_dslope G p w
    rw [hGp, sub_zero, smul_eq_mul] at h
    exact h.symm
  have h2 : H w = (w - p) * J w := by
    have h := sub_smul_dslope H p w
    rw [hHp, sub_zero, smul_eq_mul] at h
    exact h.symm
  have h3 : ‖F w - F p - deriv F p * (w - p)‖ = ‖w - p‖ ^ 2 * ‖J w‖ := by
    change ‖G w‖ = _
    rw [h1, h2, norm_mul, norm_mul]
    ring
  rw [h3, mul_comm (max C 0)]
  exact mul_le_mul_of_nonneg_left ((hC w hw).trans (le_max_left _ _)) (by positivity)

/-- Contraction near an attracting fixed point with real multiplier `s ∈ (0,1)`. -/
private lemma contraction {F : ℂ → ℂ} {p : ℂ} {s : ℝ} (hF : Differentiable ℂ F)
    (hFp : F p = p) (hd : deriv F p = s) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (K r θ : ℝ), 0 ≤ K ∧ 0 < r ∧ r ≤ 1 ∧ s < θ ∧ θ ^ 2 < s ∧
      (∀ w ∈ closedBall p r, ‖F w - p - (s : ℂ) * (w - p)‖ ≤ K * ‖w - p‖ ^ 2) ∧
      (∀ w ∈ closedBall p r, ‖F w - p‖ ≤ θ * ‖w - p‖) := by
  obtain ⟨K, hK0, hK⟩ := quadratic_remainder hF p
  rw [hFp, hd] at hK
  have hsq : s < √s := (Real.lt_sqrt hs0.le).mpr (by nlinarith)
  obtain ⟨θ, hθ1, hθ2⟩ := exists_between hsq
  have hθ0 : 0 ≤ θ := hs0.le.trans hθ1.le
  have hθsq : θ ^ 2 < s := (Real.lt_sqrt hθ0).mp hθ2
  set r := min 1 ((θ - s) / (K + 1)) with hr
  have hr0 : 0 < r := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hKr : K * r ≤ θ - s := by
    have h1 : r ≤ (θ - s) / (K + 1) := min_le_right _ _
    have h2 : K * r ≤ K * ((θ - s) / (K + 1)) := mul_le_mul_of_nonneg_left h1 hK0
    have h3 : K * ((θ - s) / (K + 1)) ≤ θ - s := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hK' : ∀ w ∈ closedBall p r, ‖F w - p - (s : ℂ) * (w - p)‖ ≤ K * ‖w - p‖ ^ 2 :=
    fun w hw => hK w (closedBall_subset_closedBall hr1 hw)
  refine ⟨K, r, θ, hK0, hr0, hr1, hθ1, hθsq, hK', fun w hw => ?_⟩
  have hwr : ‖w - p‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hw
  have h1 := hK' w hw
  have h2 : ‖F w - p‖ ≤ ‖F w - p - (s : ℂ) * (w - p)‖ + ‖(s : ℂ) * (w - p)‖ := by
    have := norm_add_le (F w - p - (s : ℂ) * (w - p)) ((s : ℂ) * (w - p))
    rwa [sub_add_cancel] at this
  have h3 : ‖(s : ℂ) * (w - p)‖ = s * ‖w - p‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  have h4 : K * ‖w - p‖ ^ 2 ≤ (θ - s) * ‖w - p‖ := by
    have h5 : K * ‖w - p‖ ≤ K * r := mul_le_mul_of_nonneg_left hwr hK0
    have h6 : 0 ≤ ‖w - p‖ := norm_nonneg _
    nlinarith
  linarith

/-- Iterates stay in the ball and contract geometrically. -/
private lemma iterate_contraction {F : ℂ → ℂ} {p : ℂ} {r θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hc : ∀ w ∈ closedBall p r, ‖F w - p‖ ≤ θ * ‖w - p‖) {w : ℂ} (hw : w ∈ closedBall p r)
    (n : ℕ) : ‖F^[n] w - p‖ ≤ θ ^ n * ‖w - p‖ ∧ F^[n] w ∈ closedBall p r := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h1 := hc _ ih.2
      have hle : ‖F (F^[n] w) - p‖ ≤ θ ^ (n + 1) * ‖w - p‖ := by
        calc ‖F (F^[n] w) - p‖ ≤ θ * ‖F^[n] w - p‖ := h1
          _ ≤ θ * (θ ^ n * ‖w - p‖) := mul_le_mul_of_nonneg_left ih.1 hθ0
          _ = θ ^ (n + 1) * ‖w - p‖ := by ring
      refine ⟨hle, ?_⟩
      rw [mem_closedBall, dist_eq_norm]
      have h2 : ‖F^[n] w - p‖ ≤ r := by
        have := ih.2
        rwa [mem_closedBall, dist_eq_norm] at this
      have h3 : θ * ‖F^[n] w - p‖ ≤ ‖F^[n] w - p‖ := by
        have := norm_nonneg (F^[n] w - p)
        nlinarith
      linarith

/-- The increments of the Koenigs approximants `(F^n w - p) / l^n`. -/
private noncomputable def kTerm (F : ℂ → ℂ) (p l : ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  (F^[n + 1] w - p - l * (F^[n] w - p)) / l ^ (n + 1)

/-- The Koenigs function, as a telescoping series. -/
private noncomputable def kFun (F : ℂ → ℂ) (p l : ℂ) (w : ℂ) : ℂ :=
  (w - p) + ∑' n, kTerm F p l n w

/-- Koenigs linearization at an attracting fixed point with real multiplier `s ∈ (0,1)`. -/
private lemma koenigs {F : ℂ → ℂ} {p : ℂ} {s : ℝ} (hF : Differentiable ℂ F)
    (hFp : F p = p) (hd : deriv F p = s) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ r : ℝ, 0 < r ∧ MapsTo F (ball p r) (ball p r) ∧
      (∀ w ∈ ball p r, Tendsto (fun n => F^[n] w) atTop (𝓝 p)) ∧
      ∃ κ : ℂ → ℂ, DifferentiableOn ℂ κ (ball p r) ∧ κ p = 0 ∧ deriv κ p = 1 ∧
        ∀ w ∈ ball p r, κ (F w) = (s : ℂ) * κ w := by
  obtain ⟨K, r, θ, hK0, hr0, hr1, hsθ, hθs, hK, hc⟩ := contraction hF hFp hd hs0 hs1
  have hθ0 : 0 ≤ θ := hs0.le.trans hsθ.le
  have hθ1' : θ < 1 := by nlinarith
  have hθ1 : θ ≤ 1 := hθ1'.le
  have hl0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hlnorm : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  have hiter : ∀ w ∈ ball p r, ∀ n : ℕ,
      ‖F^[n] w - p‖ ≤ θ ^ n * ‖w - p‖ ∧ F^[n] w ∈ closedBall p r :=
    fun w hw n => iterate_contraction hθ0 hθ1 hc (ball_subset_closedBall hw) n
  have hmaps : MapsTo F (ball p r) (ball p r) := by
    intro w hw
    have h := hc w (ball_subset_closedBall hw)
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have : θ * ‖w - p‖ ≤ ‖w - p‖ := by nlinarith [norm_nonneg (w - p)]
    linarith
  have htend : ∀ w ∈ ball p r, Tendsto (fun n => F^[n] w) atTop (𝓝 p) := by
    intro w hw
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hg : Tendsto (fun n : ℕ => θ ^ n * ‖w - p‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1').mul_const ‖w - p‖
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hiter w hw n).1) hg
  set u : ℕ → ℝ := fun n => K * r ^ 2 / s * (θ ^ 2 / s) ^ n with hu
  have hus : Summable u :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hs0).mpr hθs)).mul_left _
  have hterm : ∀ (n : ℕ) (w : ℂ), w ∈ ball p r → ‖kTerm F p (s : ℂ) n w‖ ≤ u n := by
    intro n w hw
    have h1 := hiter w hw n
    have h2 : ‖F^[n + 1] w - p - (s : ℂ) * (F^[n] w - p)‖ ≤ K * ‖F^[n] w - p‖ ^ 2 := by
      rw [Function.iterate_succ_apply']
      exact hK _ h1.2
    have h3 : ‖F^[n] w - p‖ ≤ θ ^ n * r := by
      have hwr : ‖w - p‖ < r := by rwa [mem_ball, dist_eq_norm] at hw
      calc ‖F^[n] w - p‖ ≤ θ ^ n * ‖w - p‖ := h1.1
        _ ≤ θ ^ n * r := mul_le_mul_of_nonneg_left hwr.le (pow_nonneg hθ0 n)
    rw [kTerm, norm_div, norm_pow, hlnorm, div_le_iff₀ (by positivity)]
    calc ‖F^[n + 1] w - p - (s : ℂ) * (F^[n] w - p)‖ ≤ K * ‖F^[n] w - p‖ ^ 2 := h2
      _ ≤ K * (θ ^ n * r) ^ 2 := by gcongr
      _ = u n * s ^ (n + 1) := by
        show K * (θ ^ n * r) ^ 2 = K * r ^ 2 / s * (θ ^ 2 / s) ^ n * s ^ (n + 1)
        have hs0' : s ≠ 0 := hs0.ne'
        rw [div_pow, pow_succ]
        field_simp
        ring
  have htermd : ∀ n : ℕ, Differentiable ℂ (kTerm F p (s : ℂ) n) := by
    intro n
    show Differentiable ℂ (fun w => (F^[n + 1] w - p - (s : ℂ) * (F^[n] w - p)) / (s : ℂ) ^ (n + 1))
    exact ((((hF.iterate (n + 1)).sub_const p).sub
      (((hF.iterate n).sub_const p).const_mul _)).div_const _)
  have hTd : DifferentiableOn ℂ (fun w => ∑' n, kTerm F p (s : ℂ) n w) (ball p r) :=
    Complex.differentiableOn_tsum_of_summable_norm hus (fun n => (htermd n).differentiableOn)
      isOpen_ball hterm
  have hκd : DifferentiableOn ℂ (kFun F p (s : ℂ)) (ball p r) :=
    ((differentiable_id.sub_const p).differentiableOn).add hTd
  have hterm_p : ∀ n : ℕ, kTerm F p (s : ℂ) n p = 0 := by
    intro n
    simp [kTerm, Function.iterate_fixed hFp]
  have hκp : kFun F p (s : ℂ) p = 0 := by
    simp [kFun, hterm_p]
  have hderiv_term : ∀ n : ℕ, deriv (kTerm F p (s : ℂ) n) p = 0 := by
    intro n
    have hI : ∀ k : ℕ, HasDerivAt (F^[k]) ((s : ℂ) ^ k) p := by
      intro k
      have h := HasDerivAt.iterate p (hF p).hasDerivAt hFp k
      rwa [hd] at h
    have h3 : HasDerivAt (kTerm F p (s : ℂ) n)
        (((s : ℂ) ^ (n + 1) - (s : ℂ) * (s : ℂ) ^ n) / (s : ℂ) ^ (n + 1)) p :=
      (((hI (n + 1)).sub_const p).sub (((hI n).sub_const p).const_mul _)).div_const _
    rw [h3.deriv]
    ring
  have hTsum := Complex.hasSum_deriv_of_summable_norm hus (fun n => (htermd n).differentiableOn)
    isOpen_ball hterm (mem_ball_self hr0)
  simp only [hderiv_term] at hTsum
  have hT0 := hTsum.unique hasSum_zero
  have hTdiff : DifferentiableAt ℂ (fun w => ∑' n, kTerm F p (s : ℂ) n w) p :=
    hTd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr0))
  have hκ' : HasDerivAt (kFun F p (s : ℂ)) (1 + 0) p := by
    have h := hTdiff.hasDerivAt
    rw [hT0] at h
    exact ((hasDerivAt_id' p).sub_const p).add h
  have hsumm : ∀ w ∈ ball p r, Summable (fun n => kTerm F p (s : ℂ) n w) := fun w hw =>
    Summable.of_norm_bounded hus (fun n => hterm n w hw)
  have hshift : ∀ (w : ℂ) (n : ℕ),
      kTerm F p (s : ℂ) n (F w) = (s : ℂ) * kTerm F p (s : ℂ) (n + 1) w := by
    intro w n
    have e1 : F^[n + 1] (F w) = F^[n + 1 + 1] w := (Function.iterate_succ_apply F (n + 1) w).symm
    have e2 : F^[n] (F w) = F^[n + 1] w := (Function.iterate_succ_apply F n w).symm
    rw [kTerm, kTerm, e1, e2]
    field_simp
    ring
  have hfun : ∀ w ∈ ball p r, kFun F p (s : ℂ) (F w) = (s : ℂ) * kFun F p (s : ℂ) w := by
    intro w hw
    have h1 : ∑' n, kTerm F p (s : ℂ) n (F w) = (s : ℂ) * ∑' n, kTerm F p (s : ℂ) (n + 1) w := by
      simp_rw [hshift w]
      exact tsum_mul_left
    have h2 := (hsumm w hw).tsum_eq_zero_add
    have h3 : kTerm F p (s : ℂ) 0 w = (F w - p - (s : ℂ) * (w - p)) / (s : ℂ) := by
      simp [kTerm]
    rw [kFun, kFun, h1, h2, h3]
    field_simp
    ring
  exact ⟨r, hr0, hmaps, htend, kFun F p (s : ℂ), hκd, hκp, by rw [hκ'.deriv]; ring, hfun⟩

/-- A local inverse of the Koenigs function conjugates `F` to multiplication by `l`. -/
private lemma local_inverse {F κ : ℂ → ℂ} {p l : ℂ} {r : ℝ}
    (hF : Continuous F) (hFp : F p = p) (hr : 0 < r)
    (hκd : DifferentiableOn ℂ κ (ball p r)) (hκp : κ p = 0) (hκ' : deriv κ p ≠ 0)
    (hκF : ∀ w ∈ ball p r, κ (F w) = l * κ w) :
    ∃ (ε : ℝ) (K : ℂ → ℂ), 0 < ε ∧ ∀ ζ ∈ ball (0 : ℂ) ε,
      DifferentiableAt ℂ K ζ ∧ deriv K ζ ≠ 0 ∧ K ζ ∈ ball p r ∧ F (K ζ) = K (l * ζ) := by
  have hA : AnalyticAt ℂ κ p := hκd.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  set K := hA.hasStrictDerivAt.localInverse κ (deriv κ p) p hκ' with hKdef
  have hKa : AnalyticAt ℂ K (κ p) := hA.analyticAt_localInverse hκ'
  have hleft : ∀ᶠ x in 𝓝 p, K (κ x) = x := hA.hasStrictDerivAt.eventually_left_inverse hκ'
  have hright : ∀ᶠ y in 𝓝 (κ p), κ (K y) = y :=
    hA.hasStrictDerivAt.eventually_right_inverse hκ'
  have hK0 : K (κ p) = p := hleft.self_of_nhds
  rw [hκp] at hKa hright hK0
  have hKt : Tendsto K (𝓝 0) (𝓝 p) := by
    have h := hKa.continuousAt.tendsto
    rwa [hK0] at h
  have hFKt : Tendsto (fun ζ => F (K ζ)) (𝓝 0) (𝓝 p) := by
    have h := (hF.tendsto p).comp hKt
    rwa [hFp] at h
  have hev : ∀ᶠ ζ in 𝓝 (0 : ℂ), AnalyticAt ℂ K ζ ∧ K ζ ∈ ball p r ∧ κ (K ζ) = ζ ∧
      K (κ (F (K ζ))) = F (K ζ) := by
    filter_upwards [hKa.eventually_analyticAt,
      hKt.eventually (isOpen_ball.mem_nhds (mem_ball_self hr)),
      hright, hFKt.eventually hleft] with ζ h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, K, hε, fun ζ hζ => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hP hζ
  have hderiv : deriv K ζ ≠ 0 := by
    have hκK : (fun η => κ (K η)) =ᶠ[𝓝 ζ] id := by
      filter_upwards [isOpen_ball.mem_nhds hζ] with η hη
      exact (hP hη).2.2.1
    have hc : HasDerivAt (fun η => κ (K η)) (deriv κ (K ζ) * deriv K ζ) ζ :=
      (hκd.differentiableAt (isOpen_ball.mem_nhds h2)).hasDerivAt.comp ζ
        h1.differentiableAt.hasDerivAt
    have hid : HasDerivAt (fun η => κ (K η)) 1 ζ := (hasDerivAt_id ζ).congr_of_eventuallyEq hκK
    have he := hc.unique hid
    intro h0
    rw [h0, mul_zero] at he
    exact zero_ne_one he
  refine ⟨h1.differentiableAt, hderiv, h2, ?_⟩
  calc F (K ζ) = K (κ (F (K ζ))) := h4.symm
    _ = K (l * κ (K ζ)) := by rw [hκF _ h2]
    _ = K (l * ζ) := by rw [h3]

/-- A Fatou-type inverse on a right half-plane, from a local linearization with real
multiplier `s ∈ (0,1)`: `ψ ξ = K (ε/2 · s^ξ)`. -/
private lemma halfPlane_inverse {F K : ℂ → ℂ} {s ε : ℝ} {V : Set ℂ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε)
    (hK : ∀ ζ ∈ ball (0 : ℂ) ε, DifferentiableAt ℂ K ζ ∧ deriv K ζ ≠ 0 ∧ K ζ ∈ V ∧
      F (K ζ) = K ((s : ℂ) * ζ)) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (rightHalfPlane 0) ∧ MapsTo ψ (rightHalfPlane 0) V ∧
      (∀ ξ ∈ rightHalfPlane 0, deriv ψ ξ ≠ 0) ∧
      (∀ ξ ∈ rightHalfPlane 0, F (ψ ξ) = ψ (ξ + 1)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log s := ⟨_, rfl⟩
  have hL0 : L < 0 := hL ▸ Real.log_neg hs0 hs1
  have hLexp : Real.exp L = s := by rw [hL, Real.exp_log hs0]
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun ξ => ((ε / 2 : ℝ) : ℂ) * Complex.exp (ξ * L) :=
    ⟨_, rfl⟩
  have hEb : ∀ ξ ∈ rightHalfPlane 0, E ξ ∈ ball (0 : ℂ) ε := by
    intro ξ hξ
    change (0 : ℝ) < ξ.re at hξ
    rw [mem_ball, dist_zero_right, hE]
    simp only [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : (ξ * (L : ℂ)).re = ξ.re * L := by simp [Complex.mul_re]
    rw [hre, abs_of_pos (by linarith : (0 : ℝ) < ε / 2)]
    have h1 : Real.exp (ξ.re * L) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hξ hL0)
    nlinarith [Real.exp_pos (ξ.re * L)]
  have hEd : ∀ ξ, HasDerivAt E (((ε / 2 : ℝ) : ℂ) * (Complex.exp (ξ * L) * L)) ξ := by
    intro ξ
    rw [hE]
    exact ((hasDerivAt_mul_const (L : ℂ)).cexp).const_mul _
  have hEs : ∀ ξ, E (ξ + 1) = (s : ℂ) * E ξ := by
    intro ξ
    rw [hE]
    simp only
    rw [add_mul, one_mul, Complex.exp_add, ← Complex.ofReal_exp, hLexp]
    ring
  refine ⟨fun ξ => K (E ξ), ?_, ?_, ?_, ?_⟩
  · intro ξ hξ
    exact ((hK _ (hEb ξ hξ)).1.comp ξ (hEd ξ).differentiableAt).differentiableWithinAt
  · intro ξ hξ
    exact (hK _ (hEb ξ hξ)).2.2.1
  · intro ξ hξ
    have h : HasDerivAt (fun ξ => K (E ξ))
        (deriv K (E ξ) * (((ε / 2 : ℝ) : ℂ) * (Complex.exp (ξ * L) * L))) ξ :=
      (hK _ (hEb ξ hξ)).1.hasDerivAt.comp ξ (hEd ξ)
    rw [h.deriv]
    refine mul_ne_zero (hK _ (hEb ξ hξ)).2.1
      (mul_ne_zero ?_ (mul_ne_zero (Complex.exp_ne_zero _) ?_))
    · exact_mod_cast (by linarith : ε / 2 ≠ 0)
    · exact_mod_cast hL0.ne
  · intro ξ hξ
    show F (K (E ξ)) = K (E (ξ + 1))
    rw [(hK _ (hEb ξ hξ)).2.2.2, hEs]

/-- Fatou-type inverse near an attracting fixed point with real multiplier `s ∈ (0,1)`. -/
private lemma attracting_inverse {F : ℂ → ℂ} {p : ℂ} {s : ℝ} (hF : Differentiable ℂ F)
    (hFp : F p = p) (hd : deriv F p = s) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (r : ℝ) (ψ : ℂ → ℂ), 0 < r ∧
      (∀ w ∈ ball p r, Tendsto (fun n => F^[n] w) atTop (𝓝 p)) ∧
      DifferentiableOn ℂ ψ (rightHalfPlane 0) ∧ MapsTo ψ (rightHalfPlane 0) (ball p r) ∧
      (∀ ξ ∈ rightHalfPlane 0, deriv ψ ξ ≠ 0) ∧
      (∀ ξ ∈ rightHalfPlane 0, F (ψ ξ) = ψ (ξ + 1)) := by
  obtain ⟨r, hr, -, htend, κ, hκd, hκp, hκ', hκF⟩ := koenigs hF hFp hd hs0 hs1
  obtain ⟨ε, K, hε, hK⟩ := local_inverse hF.continuous hFp hr hκd hκp
    (by rw [hκ']; exact one_ne_zero) hκF
  obtain ⟨ψ, h1, h2, h3, h4⟩ := halfPlane_inverse hs0 hs1 hε hK
  exact ⟨r, ψ, hr, htend, h1, h2, h3, h4⟩

/-- Closedness and finite fibres of the tenth return, from a nonzero derivative. -/
private lemma returnMap_closed_finite_of_ne {c z : ℂ} (hd : deriv (returnMap c) z ≠ 0) :
    IsClosedMap (returnMap c) ∧ ∀ y : ℂ, (returnMap c ⁻¹' {y}).Finite := by
  obtain ⟨Q, hQ⟩ := normalized_fatou_coordinates_five.exists_Q c
  let P := (Q.map (starRingEnd ℂ)).comp Q
  have he : returnMap c = P.eval := normalized_fatou_coordinates_five.iterate_ten_eq hQ
  constructor
  · rw [he]
    exact P.isClosedMap_eval
  · intro y
    have hP : P ≠ Polynomial.C y := by
      intro hh
      have hc : returnMap c = fun _ => y := by simp only [he, hh, Polynomial.eval_C]
      rw [hc, deriv_const] at hd
      exact hd rfl
    rw [he, Polynomial.preimage_eval_singleton hP]
    exact Polynomial.rootSet_finite _ _

/-- An attracting fixed point of the tenth return with multiplier in `(0,1)` attracts a
critical point of the tenth return. -/
private lemma exists_critical_in_basin {a p : ℂ} {s : ℝ}
    (hp : (Tantibar a)^[5] p = p) (hd : deriv (returnMap a) p = s)
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ w ∈ basin (returnMap a) p, deriv (returnMap a) w = 0 := by
  classical
  obtain ⟨r, ψ, hr, hbasin, hψd, hψm, hψne, hψF⟩ :=
    attracting_inverse (differentiable_returnMap a) (returnMap_fixed hp) hd hs0 hs1
  set S := interior (basin (returnMap a) p) with hS
  have hBS : ball p r ⊆ S := interior_maximal (fun w hw => hbasin w hw) isOpen_ball
  have hξ₀ : (1 : ℂ) ∈ rightHalfPlane 0 := by
    change (0 : ℝ) < (1 : ℂ).re
    simp
  have ha₀S : ψ 1 ∈ S := hBS (hψm hξ₀)
  set U := connectedComponentIn S (ψ 1) with hU
  have hψU : MapsTo ψ (rightHalfPlane 0) U := by
    have hpc : IsPreconnected (ψ '' rightHalfPlane 0) :=
      (convex_rightHalfPlane 0).isPreconnected.image ψ hψd.continuousOn
    have hsub := hpc.subset_connectedComponentIn (mem_image_of_mem ψ hξ₀)
      (by rintro _ ⟨ξ, hξ, rfl⟩; exact hBS (hψm hξ))
    exact fun ξ hξ => hsub (mem_image_of_mem ψ hξ)
  have hSm : MapsTo (returnMap a) S S :=
    mapsTo_interior_basin (isOpenMap_iterate (isOpenMap_tantibar a) 10)
  have hFU : MapsTo (returnMap a) U U := by
    apply mapsTo_component (continuous_returnMap a) hSm ha₀S
    rw [hψF 1 hξ₀]
    apply hψU
    change (0 : ℝ) < ((1 : ℂ) + 1).re
    norm_num
  by_contra hn
  push Not at hn
  have hnU : ∀ w ∈ U, deriv (returnMap a) w ≠ 0 := fun w hw =>
    hn w (interior_subset (connectedComponentIn_subset S (ψ 1) hw))
  have hd0 : deriv (returnMap a) p ≠ 0 := by
    rw [hd]
    exact_mod_cast hs0.ne'
  obtain ⟨hclosed, hfinite⟩ := returnMap_closed_finite_of_ne hd0
  have hback : returnMap a ⁻¹' S ⊆ S := fun w hw =>
    mem_interior_basin_of_iterate (continuous_returnMap a) 1 hw
  have hloc : IsLocalHomeomorphOn (returnMap a) U := by
    intro w hw
    have hA := (differentiable_returnMap a).analyticAt w
    exact ⟨_, (hA.hasStrictDerivAt.hasStrictFDerivAt_equiv
      (hnU w hw)).mem_toOpenPartialHomeomorph_source, by simp⟩
  have hcov := covering_component isOpen_interior ha₀S (continuous_returnMap a)
    hclosed hfinite hback hFU hloc
  exact no_bounded_cover_with_fatou_inverse (differentiable_returnMap a) hFU hcov hnU
    (fun w hw => norm_le_of_mem_basin (interior_subset (connectedComponentIn_subset S (ψ 1) hw)))
    hψd hψU hψF hξ₀ (hψne 1 hξ₀)

/-- If a preimage of the critical point is attracted to `p` by the tenth return, the fifth
return of the critical orbit converges to a point of the cycle of `p`. -/
private lemma tendsto_of_critical {a p w : ℂ} {j : ℕ}
    (hp : (Tantibar a)^[5] p = p)
    (hw : Tendsto (fun n : ℕ => (Tantibar a)^[10 * n] w) atTop (𝓝 p))
    (hj : (Tantibar a)^[j] w = 0) :
    ∃ j' : ℕ, j' < 5 ∧
      Tendsto (fun n : ℕ => (Tantibar a)^[5 * n] 0) atTop (𝓝 ((Tantibar a)^[j'] p)) := by
  set f := Tantibar a with hf
  have hcont : ∀ k : ℕ, Continuous (f^[k]) := fun k => (continuous_tantibar a).iterate k
  have h10 : Tendsto (fun m : ℕ => f^[10 * m] 0) atTop (𝓝 (f^[j] p)) := by
    have h := ((hcont j).tendsto p).comp hw
    refine h.congr fun m => ?_
    simp only [Function.comp_apply]
    rw [Function.Commute.iterate_iterate_self f j (10 * m) w, hj]
  have hq5 : f^[5] (f^[j] p) = f^[j] p := by
    rw [Function.Commute.iterate_iterate_self f 5 j p, hp]
  have hhalf : Tendsto (fun n : ℕ => f^[10 * (n / 2)] 0) atTop (𝓝 (f^[j] p)) :=
    h10.comp (Nat.tendsto_div_const_atTop two_ne_zero)
  have hhalf5 : Tendsto (fun n : ℕ => f^[5] (f^[10 * (n / 2)] 0)) atTop (𝓝 (f^[j] p)) := by
    have h := ((hcont 5).tendsto _).comp hhalf
    rwa [hq5] at h
  have hsplit : ∀ n : ℕ, f^[5 * n] 0 = f^[5 * (n % 2)] (f^[10 * (n / 2)] 0) := by
    intro n
    have e : 5 * n = 5 * (n % 2) + 10 * (n / 2) := by omega
    rw [e, Function.iterate_add_apply]
  have hmain : Tendsto (fun n : ℕ => f^[5 * n] 0) atTop (𝓝 (f^[j] p)) := by
    rw [tendsto_def] at hhalf hhalf5 ⊢
    intro V hV
    filter_upwards [hhalf V hV, hhalf5 V hV] with n h0 h1
    rw [Set.mem_preimage, hsplit n]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [h]
      simpa using h0
    · rw [h]
      simpa using h1
  have hjmod : f^[j] p = f^[j % 5] p := by
    have hk : ∀ k : ℕ, f^[5 * k] p = p := fun k => by
      rw [Function.iterate_mul]
      exact Function.iterate_fixed hp k
    conv_lhs => rw [← Nat.mod_add_div j 5, Function.iterate_add_apply, hk]
  refine ⟨j % 5, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [← hjmod]
  exact hmain

theorem critical_orbit_tendsto_of_attracting {a p : ℂ}
    (hp : (Tantibar a)^[5] p = p)
    (hatt : ‖deriv ((Tantibar a)^[10]) p‖ < 1) :
    ∃ j : ℕ, j < 5 ∧ Filter.Tendsto (fun n : ℕ => (Tantibar a)^[5 * n] 0) Filter.atTop
      (nhds ((Tantibar a)^[j] p)) := by
  obtain ⟨Q, hQ⟩ := normalized_fatou_coordinates_five.exists_Q a
  have hQp : Q.eval p = conj p := by
    have h := hQ p
    rw [hp] at h
    exact (Complex.conj_conj _).symm.trans (congrArg conj h.symm)
  have hd := normalized_fatou_coordinates_five.deriv_iterate_ten hQ hQp
  rw [Complex.mul_conj] at hd
  set s := Complex.normSq (Q.derivative.eval p) with hs
  have hs0 : 0 ≤ s := Complex.normSq_nonneg _
  have hs1 : s < 1 := by
    rw [hd, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0] at hatt
    exact hatt
  have hd' : deriv (returnMap a) p = s := hd
  obtain ⟨w, hwB, j, hj⟩ : ∃ w ∈ basin (returnMap a) p, ∃ j : ℕ, (Tantibar a)^[j] w = 0 := by
    rcases hs0.eq_or_lt with h0 | h0
    · have hd0 : deriv (returnMap a) p = 0 := by
        rw [hd', ← h0]
        simp
      obtain ⟨j, -, hj⟩ := critical_returnMap_hits_zero hd0
      refine ⟨p, ?_, j, hj⟩
      have hfix := returnMap_fixed hp
      show Tendsto (fun n : ℕ => (returnMap a)^[n] p) atTop (𝓝 p)
      simp only [Function.iterate_fixed hfix]
      exact tendsto_const_nhds
    · obtain ⟨w, hwB, hw0⟩ := exists_critical_in_basin hp hd' h0 hs1
      obtain ⟨j, -, hj⟩ := critical_returnMap_hits_zero hw0
      exact ⟨w, hwB, j, hj⟩
  rw [basin_returnMap] at hwB
  exact tendsto_of_critical hp hwB hj

end Submission.Obl.simple_parabolic_five_component_gate
