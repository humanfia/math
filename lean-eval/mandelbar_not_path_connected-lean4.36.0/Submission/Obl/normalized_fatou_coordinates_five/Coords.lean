import Submission.Port.RealIrreducible
import Mathlib
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

/-!
# The coordinate `u = -1 / (a (w - z))` at the parabolic point

`kap a z` sends a punctured neighbourhood of `z` to a neighbourhood of `∞`; `kapInv a z` is
its inverse. For `g = conj ∘ Q` with `Q z = conj z`, `|Q'(z)| = 1` and
`a = conj q₂ q₁² + conj q₁ q₂ ≠ 0` (half the second derivative of `g ∘ g` at `z`), the
coordinate expression `G₀ = kap ∘ g ∘ kapInv` of `g` is
`G₀ u = conj u + k + e / conj u + O(|u|⁻²)` with `Re k = 1/2`.
-/

open Polynomial Filter Topology Metric
open scoped ComplexConjugate

namespace Submission.Obl.normalized_fatou_coordinates_five

/-- The coordinate at the parabolic point. -/
noncomputable def kap (a z : ℂ) (w : ℂ) : ℂ := -1 / (a * (w - z))

/-- Its inverse. -/
noncomputable def kapInv (a z : ℂ) (u : ℂ) : ℂ := z - 1 / (a * u)

section

variable {a z : ℂ}

theorem kapInv_kap (ha : a ≠ 0) {w : ℂ} (hw : w ≠ z) : kapInv a z (kap a z w) = w := by
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr hw
  unfold kapInv kap
  field_simp
  ring

theorem kap_kapInv (ha : a ≠ 0) {u : ℂ} (hu : u ≠ 0) : kap a z (kapInv a z u) = u := by
  unfold kapInv kap
  field_simp
  ring

theorem kapInv_ne (ha : a ≠ 0) {u : ℂ} (hu : u ≠ 0) : kapInv a z u ≠ z := by
  unfold kapInv
  intro h
  have h2 : 1 / (a * u) = 0 := by linear_combination -h
  simp [ha, hu] at h2

theorem kap_self : kap a z z = 0 := by
  simp [kap]

theorem norm_kapInv_sub (u : ℂ) : ‖kapInv a z u - z‖ = 1 / (‖a‖ * ‖u‖) := by
  simp [kapInv]

theorem norm_kap (w : ℂ) : ‖kap a z w‖ = 1 / (‖a‖ * ‖w - z‖) := by
  simp [kap]

theorem differentiableAt_kap (ha : a ≠ 0) {w : ℂ} (hw : w ≠ z) :
    DifferentiableAt ℂ (kap a z) w := by
  have hwz : a * (w - z) ≠ 0 := mul_ne_zero ha (sub_ne_zero.mpr hw)
  unfold kap
  exact (differentiableAt_const _).div ((differentiableAt_id.sub_const z).const_mul a) hwz

private lemma kapInv_eq_fun (a z : ℂ) : kapInv a z = fun u => z - a⁻¹ * u⁻¹ := by
  funext u
  simp only [kapInv]; ring

theorem differentiableAt_kapInv {u : ℂ} (hu : u ≠ 0) : DifferentiableAt ℂ (kapInv a z) u := by
  rw [kapInv_eq_fun]
  exact (differentiableAt_const _).sub ((differentiableAt_inv hu).const_mul _)

theorem continuousOn_kap (ha : a ≠ 0) : ContinuousOn (kap a z) {w | w ≠ z} := by
  intro w hw
  exact (differentiableAt_kap ha hw).continuousAt.continuousWithinAt

theorem continuousOn_kapInv : ContinuousOn (kapInv a z) {u | u ≠ 0} := by
  intro u hu
  exact (differentiableAt_kapInv hu).continuousAt.continuousWithinAt

theorem tendsto_kapInv (ha : a ≠ 0) : Tendsto (kapInv a z) (cocompact ℂ) (𝓝 z) := by
  rw [kapInv_eq_fun]
  have h1 : Tendsto (fun u : ℂ => u⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have h2 := (h1.const_mul a⁻¹).const_sub z
  simpa using h2

private lemma kap_eq_fun (a z : ℂ) : kap a z = fun w => -a⁻¹ * (w - z)⁻¹ := by
  funext w
  rw [kap, neg_div, one_div, mul_inv, neg_mul]

theorem tendsto_kap (ha : a ≠ 0) : Tendsto (kap a z) (𝓝[≠] z) (cocompact ℂ) := by
  rw [kap_eq_fun, ← Metric.cobounded_eq_cocompact]
  have h1 : Tendsto (fun w : ℂ => w - z) (𝓝[≠] z) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun w : ℂ => w - z) (𝓝 z) (𝓝 (z - z)) :=
        (continuous_id.sub continuous_const).tendsto z
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact sub_ne_zero.mpr hw
  have h2 := tendsto_inv₀_nhdsNE_zero.comp h1
  have hna : -a⁻¹ ≠ 0 := by simpa using ha
  exact (tendsto_mul_left_cobounded hna).comp h2

theorem kap_injOn (ha : a ≠ 0) : Set.InjOn (kap a z) {w | w ≠ z} := by
  intro w1 hw1 w2 hw2 h
  rw [← kapInv_kap ha hw1, ← kapInv_kap ha hw2, h]

theorem kapInv_injOn (ha : a ≠ 0) : Set.InjOn (kapInv a z) {u | u ≠ 0} := by
  intro u1 hu1 u2 hu2 h
  rw [← kap_kapInv (z := z) ha hu1, ← kap_kapInv (z := z) ha hu2, h]

end

/-- `conj a = a * conj q₁` when `q₁ conj q₁ = 1` and `a = conj q₂ q₁² + conj q₁ q₂`. -/
private lemma conj_a_eq {q1 q2 a : ℂ} (hq1 : q1 * conj q1 = 1)
    (ha : a = conj q2 * q1 ^ 2 + conj q1 * q2) : conj a = a * conj q1 := by
  rw [ha]
  simp only [map_add, map_mul, map_pow, Complex.conj_conj]
  linear_combination (-(conj q2 * q1)) * hq1

/-- `Re k = 1/2` for `k = a conj q₂ / conj a ²`. -/
theorem k_re {q1 q2 a : ℂ} (hq1 : q1 * conj q1 = 1) (ha : a = conj q2 * q1 ^ 2 + conj q1 * q2)
    (ha0 : a ≠ 0) : (a * conj q2 / conj a ^ 2).re = 1 / 2 := by
  have hca := conj_a_eq hq1 ha
  have hr1 : conj q1 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq1
    exact zero_ne_one hq1
  have hsum : a * conj q2 / conj a ^ 2 + conj (a * conj q2 / conj a ^ 2) = 1 := by
    simp only [map_div₀, map_mul, map_pow, Complex.conj_conj]
    rw [hca]
    field_simp
    rw [ha]
    linear_combination (-(conj q2 * (1 + q1 * conj q1))) * hq1
  have h2 := congrArg Complex.re hsum
  rw [Complex.add_re, Complex.conj_re, Complex.one_re] at h2
  linarith

/-- The algebraic identity behind `G0_approx`: with `ca = a r₁` and `h̄ = -1 / (ca s)`,
`a (r₁ h̄ + r₂ h̄² + r₃ h̄³ + e) = -(1/s) (1 - α/s + β/s² + γ)`. -/
private lemma key_identity {a ca r1 r2 r3 s e : ℂ} (ha : a ≠ 0) (hca0 : ca ≠ 0) (hs : s ≠ 0)
    (hca : ca = a * r1) :
    a * (r1 * (-1 / (ca * s)) + r2 * (-1 / (ca * s)) ^ 2 + r3 * (-1 / (ca * s)) ^ 3 + e) =
      -(1 / s) * (1 - (a * r2 / ca ^ 2) / s + (a * r3 / ca ^ 3) / s ^ 2 + (-s * a * e)) := by
  have hr1 : r1 = ca / a := by rw [hca]; field_simp
  subst hr1
  field_simp
  ring

/-- The estimate behind `G0_approx`, for complex numbers `s, α, β, γ` with `γ = O(|s|⁻³)`. -/
private lemma alg_bound {s α β γ : ℂ} {L : ℝ} (hL : 0 ≤ L) (hs1 : 1 ≤ ‖s‖)
    (hs2 : 2 * (‖α‖ + ‖β‖ + L) ≤ ‖s‖) (hγ : ‖γ‖ ≤ L / ‖s‖ ^ 3) :
    (1 - α / s + β / s ^ 2 + γ) ≠ 0 ∧
    ‖s / (1 - α / s + β / s ^ 2 + γ) - (s + α + (α ^ 2 - β) / s)‖ ≤
      2 * (‖2 * α * β - α ^ 3‖ + ‖β * (α ^ 2 - β)‖ + L * (1 + ‖α‖ + ‖α ^ 2 - β‖)) /
        ‖s‖ ^ 2 := by
  have hsn : 0 < ‖s‖ := by linarith
  have hs0 : s ≠ 0 := norm_pos_iff.mp hsn
  have hss : ‖s‖ ≤ ‖s‖ ^ 2 := by nlinarith
  have hsss : ‖s‖ ≤ ‖s‖ ^ 3 := by nlinarith
  have hss3 : ‖s‖ ^ 2 ≤ ‖s‖ ^ 3 := by nlinarith
  have hD1 : ‖(1 - α / s + β / s ^ 2 + γ) - 1‖ ≤ 1 / 2 := by
    have e : (1 - α / s + β / s ^ 2 + γ) - 1 = -(α / s) + β / s ^ 2 + γ := by ring
    rw [e]
    calc ‖-(α / s) + β / s ^ 2 + γ‖ ≤ ‖-(α / s)‖ + ‖β / s ^ 2‖ + ‖γ‖ := norm_add₃_le
      _ = ‖α‖ / ‖s‖ + ‖β‖ / ‖s‖ ^ 2 + ‖γ‖ := by rw [norm_neg, norm_div, norm_div, norm_pow]
      _ ≤ ‖α‖ / ‖s‖ + ‖β‖ / ‖s‖ + L / ‖s‖ := by
          gcongr
          exact hγ.trans (by gcongr)
      _ = (‖α‖ + ‖β‖ + L) / ‖s‖ := by ring
      _ ≤ 1 / 2 := by rw [div_le_iff₀ hsn]; linarith
  set D := 1 - α / s + β / s ^ 2 + γ with hD
  have hDn : 1 / 2 ≤ ‖D‖ := by
    have h3 := norm_sub_norm_le (1 : ℂ) D
    rw [norm_one, norm_sub_rev] at h3
    linarith
  have hD0 : D ≠ 0 := by
    intro h
    rw [h, norm_zero] at hDn
    linarith
  refine ⟨hD0, ?_⟩
  have key : s / D - (s + α + (α ^ 2 - β) / s) =
      (-(2 * α * β - α ^ 3) / s ^ 2 - β * (α ^ 2 - β) / s ^ 3 -
        γ * (s + α + (α ^ 2 - β) / s)) / D := by
    rw [eq_div_iff hD0, sub_mul, div_mul_cancel₀ _ hD0, hD]
    field_simp
    ring
  rw [key, norm_div]
  set N := -(2 * α * β - α ^ 3) / s ^ 2 - β * (α ^ 2 - β) / s ^ 3 -
        γ * (s + α + (α ^ 2 - β) / s) with hN
  have hE : ‖s + α + (α ^ 2 - β) / s‖ ≤ ‖s‖ + ‖α‖ + ‖α ^ 2 - β‖ := by
    calc ‖s + α + (α ^ 2 - β) / s‖ ≤ ‖s‖ + ‖α‖ + ‖(α ^ 2 - β) / s‖ := norm_add₃_le
      _ = ‖s‖ + ‖α‖ + ‖α ^ 2 - β‖ / ‖s‖ := by rw [norm_div]
      _ ≤ ‖s‖ + ‖α‖ + ‖α ^ 2 - β‖ := by
          gcongr
          exact div_le_self (norm_nonneg _) hs1
  have hNb : ‖N‖ ≤
      (‖2 * α * β - α ^ 3‖ + ‖β * (α ^ 2 - β)‖ + L * (1 + ‖α‖ + ‖α ^ 2 - β‖)) / ‖s‖ ^ 2 := by
    calc ‖N‖ ≤ ‖-(2 * α * β - α ^ 3) / s ^ 2‖ + ‖β * (α ^ 2 - β) / s ^ 3‖ +
          ‖γ * (s + α + (α ^ 2 - β) / s)‖ := by
          rw [hN]
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ = ‖2 * α * β - α ^ 3‖ / ‖s‖ ^ 2 + ‖β * (α ^ 2 - β)‖ / ‖s‖ ^ 3 +
          ‖γ‖ * ‖s + α + (α ^ 2 - β) / s‖ := by
          rw [norm_div, norm_div, norm_neg, norm_pow, norm_pow, norm_mul γ]
      _ ≤ ‖2 * α * β - α ^ 3‖ / ‖s‖ ^ 2 + ‖β * (α ^ 2 - β)‖ / ‖s‖ ^ 2 +
          L / ‖s‖ ^ 3 * (‖s‖ + ‖α‖ + ‖α ^ 2 - β‖) := by
          gcongr
      _ ≤ ‖2 * α * β - α ^ 3‖ / ‖s‖ ^ 2 + ‖β * (α ^ 2 - β)‖ / ‖s‖ ^ 2 +
          L * (1 + ‖α‖ + ‖α ^ 2 - β‖) / ‖s‖ ^ 2 := by
          gcongr
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hp : 0 ≤ L * ‖s‖ ^ 2 * (‖α‖ + ‖α ^ 2 - β‖) * (‖s‖ - 1) := by
            have := norm_nonneg α
            have := norm_nonneg (α ^ 2 - β)
            have : 0 ≤ ‖s‖ - 1 := by linarith
            positivity
          nlinarith
      _ = (‖2 * α * β - α ^ 3‖ + ‖β * (α ^ 2 - β)‖ + L * (1 + ‖α‖ + ‖α ^ 2 - β‖)) / ‖s‖ ^ 2 := by
          ring
  calc ‖N‖ / ‖D‖ ≤ ‖N‖ / (1 / 2) := by gcongr
    _ = 2 * ‖N‖ := by ring
    _ ≤ 2 * ((‖2 * α * β - α ^ 3‖ + ‖β * (α ^ 2 - β)‖ + L * (1 + ‖α‖ + ‖α ^ 2 - β‖)) /
          ‖s‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- The expansion of `G₀ = kap ∘ conj ∘ Q ∘ kapInv` at `∞`. -/
theorem G0_approx {Q : ℂ[X]} {z q1 q2 q3 a : ℂ} {K : ℝ} (hq1 : q1 * conj q1 = 1)
    (ha : a = conj q2 * q1 ^ 2 + conj q1 * q2) (ha0 : a ≠ 0) (hK : 0 ≤ K)
    (hT : ∀ h : ℂ, ‖h‖ ≤ 1 →
      ‖Q.eval (z + h) - (conj z + q1 * h + q2 * h ^ 2 + q3 * h ^ 3)‖ ≤ K * ‖h‖ ^ 4) :
    ∃ R1 C : ℝ, 1 ≤ R1 ∧ 0 ≤ C ∧ ∀ u : ℂ, R1 ≤ ‖u‖ →
      conj (Q.eval (kapInv a z u)) ≠ z ∧
      ‖kap a z (conj (Q.eval (kapInv a z u))) -
          (conj u + a * conj q2 / conj a ^ 2 +
            ((a * conj q2 / conj a ^ 2) ^ 2 - a * conj q3 / conj a ^ 3) / conj u)‖ ≤
        C / ‖u‖ ^ 2 := by
  have hca := conj_a_eq hq1 ha
  have hca0 : conj a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  obtain ⟨α, hα⟩ : ∃ α, α = a * conj q2 / conj a ^ 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = a * conj q3 / conj a ^ 3 := ⟨_, rfl⟩
  rw [← hα, ← hβ]
  obtain ⟨L, hL⟩ : ∃ L, L = K / ‖a‖ ^ 3 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  refine ⟨max 1 (max (1 / ‖a‖) (2 * (‖α‖ + ‖β‖ + L))),
    2 * (‖2 * α * β - α ^ 3‖ + ‖β * (α ^ 2 - β)‖ + L * (1 + ‖α‖ + ‖α ^ 2 - β‖)),
    le_max_left _ _, by positivity, ?_⟩
  intro u hu
  have hu1 : 1 ≤ ‖u‖ := le_trans (le_max_left _ _) hu
  have hu2 : 1 / ‖a‖ ≤ ‖u‖ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have hu3 : 2 * (‖α‖ + ‖β‖ + L) ≤ ‖u‖ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
  have hun : 0 < ‖u‖ := by linarith
  have hu0 : u ≠ 0 := norm_pos_iff.mp hun
  obtain ⟨s, hs⟩ : ∃ s, s = conj u := ⟨_, rfl⟩
  rw [← hs]
  have hsn : ‖s‖ = ‖u‖ := by rw [hs, Complex.norm_conj]
  have hs0 : s ≠ 0 := by rw [hs]; exact (_root_.map_ne_zero _).mpr hu0
  obtain ⟨h, hh⟩ : ∃ h, h = -1 / (a * u) := ⟨_, rfl⟩
  have hkI : kapInv a z u = z + h := by rw [kapInv, hh]; ring
  have hhn : ‖h‖ = 1 / (‖a‖ * ‖u‖) := by rw [hh, norm_div, norm_neg, norm_one, norm_mul]
  have hh1 : ‖h‖ ≤ 1 := by
    rw [hhn, div_le_iff₀ (by positivity), one_mul]
    rw [div_le_iff₀ han] at hu2
    linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = Q.eval (z + h) - (conj z + q1 * h + q2 * h ^ 2 + q3 * h ^ 3) :=
    ⟨_, rfl⟩
  have hεb : ‖ε‖ ≤ K * ‖h‖ ^ 4 := by rw [hε]; exact hT h hh1
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = -s * a * conj ε := ⟨_, rfl⟩
  have hγb : ‖γ‖ ≤ L / ‖s‖ ^ 3 := by
    rw [hγ, norm_mul, norm_mul, norm_neg, Complex.norm_conj, hsn]
    calc ‖u‖ * ‖a‖ * ‖ε‖ ≤ ‖u‖ * ‖a‖ * (K * ‖h‖ ^ 4) := by gcongr
      _ = L / ‖u‖ ^ 3 := by
          rw [hhn, hL]
          field_simp
  obtain ⟨hD0, hbound⟩ :=
    alg_bound (α := α) (β := β) hL0 (by rw [hsn]; exact hu1) (by rw [hsn]; exact hu3) hγb
  have hch : conj h = -1 / (conj a * s) := by
    rw [hh, hs, map_div₀, map_neg, map_one, map_mul]
  have hconj : a * (conj (Q.eval (kapInv a z u)) - z) =
      -(1 / s) * (1 - α / s + β / s ^ 2 + γ) := by
    have hQ : Q.eval (z + h) = conj z + q1 * h + q2 * h ^ 2 + q3 * h ^ 3 + ε := by
      rw [hε]; ring
    rw [hkI, hQ]
    simp only [map_add, map_mul, map_pow, Complex.conj_conj]
    rw [hch, hα, hβ, hγ]
    rw [show z + conj q1 * (-1 / (conj a * s)) + conj q2 * (-1 / (conj a * s)) ^ 2 +
        conj q3 * (-1 / (conj a * s)) ^ 3 + conj ε - z =
        conj q1 * (-1 / (conj a * s)) + conj q2 * (-1 / (conj a * s)) ^ 2 +
        conj q3 * (-1 / (conj a * s)) ^ 3 + conj ε by ring]
    exact key_identity ha0 hca0 hs0 hca
  have hX0 : a * (conj (Q.eval (kapInv a z u)) - z) ≠ 0 := by
    rw [hconj]
    exact mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero hs0)) hD0
  refine ⟨?_, ?_⟩
  · intro heq
    apply hX0
    rw [heq, sub_self, mul_zero]
  · have hk : kap a z (conj (Q.eval (kapInv a z u))) = s / (1 - α / s + β / s ^ 2 + γ) := by
      rw [kap, hconj]
      field_simp
    rw [hk]
    refine hbound.trans (le_of_eq ?_)
    rw [hsn]

/-- `conj ∘ G₀` is holomorphic where it is defined. -/
theorem G0_diff {Q : ℂ[X]} {z a : ℂ} (ha0 : a ≠ 0) {u : ℂ} (hu : u ≠ 0)
    (hne : conj (Q.eval (kapInv a z u)) ≠ z) :
    DifferentiableAt ℂ (fun v => conj (kap a z (conj (Q.eval (kapInv a z v))))) u := by
  have hfun : (fun v => conj (kap a z (conj (Q.eval (kapInv a z v))))) =
      (conj ∘ kap a z ∘ conj) ∘ (fun w => Q.eval w) ∘ kapInv a z := by
    funext v
    simp only [Function.comp_apply]
  rw [hfun]
  refine DifferentiableAt.comp u ?_ ((Q.differentiableAt).comp u (differentiableAt_kapInv hu))
  rw [differentiableAt_conj_conj_iff]
  simpa only [Function.comp_apply] using differentiableAt_kap ha0 hne

end Submission.Obl.normalized_fatou_coordinates_five
