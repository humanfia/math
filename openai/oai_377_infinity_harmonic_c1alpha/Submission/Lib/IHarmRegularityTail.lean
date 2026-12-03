import Mathlib
import ChallengeDeps
import Submission.Lib.IHarmBasic

/-!
# Power-rate cylinder fits and interior C1alpha estimates

The analytic end of section 3 of the supplied paper: a common power rate for
cylinder fits of the normalized family yields uniform differentiability,
gradient bounds, and Holder gradient estimates with the oscillation factor.
Also contains reusable affine approximation and Taylor remainder lemmas.

Adapted from: here:o004
Written in session x0004 from the supplied informal paper and our own reasoning.
Normalization is imported from the gate-accepted IHarmBasic library.
-/

/-!
The last analytic step in section 3: a uniform first order Taylor estimate gives
a Holder estimate for the derivative. The evaluation points can lie outside the
set of centers.
-/

namespace Submission.Lib.IHarmRegularityTail

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two affine approximations at one center can be compared on a common ball. -/
theorem norm_sub_le_of_affine_bounds {u : E → ℝ} {x : E}
    {P Q : E →L[ℝ] ℝ} {r a b : ℝ} (hr : 0 < r)
    (ha : ∀ h, ‖h‖ ≤ r → |u (x + h) - u x - P h| ≤ a)
    (hb : ∀ h, ‖h‖ ≤ r → |u (x + h) - u x - Q h| ≤ b) :
    ‖P - Q‖ ≤ (a + b) / r := by
  have ha0 : 0 ≤ a := by simpa using ha 0 (by simpa using hr.le)
  have hb0 : 0 ≤ b := by simpa using hb 0 (by simpa using hr.le)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro e he
  have hnorm : ‖r • e‖ = r := by simp [norm_smul, abs_of_pos hr, he]
  have h₁ := ha (r • e) hnorm.le
  have h₂ := hb (r • e) hnorm.le
  have hsum : |(P - Q) (r • e)| ≤ a + b := by
    rw [sub_apply]
    calc
      |P (r • e) - Q (r • e)| =
          |(u (x + r • e) - u x - Q (r • e)) -
            (u (x + r • e) - u x - P (r • e))| := by congr 1; ring
      _ ≤ |u (x + r • e) - u x - Q (r • e)| +
          |u (x + r • e) - u x - P (r • e)| := abs_sub _ _
      _ ≤ b + a := add_le_add h₂ h₁
      _ = a + b := add_comm _ _
  have hmul : r * ‖(P - Q) e‖ ≤ a + b := by
    simpa [map_smul, smul_eq_mul, abs_mul, abs_of_pos hr] using hsum
  exact (le_div_iff₀ hr).2 (by simpa [mul_comm] using hmul)

/-- A Taylor estimate controls the difference of its linear terms at nearby centers. -/
theorem norm_sub_le_of_taylor {u : E → ℝ} {P : E → E →L[ℝ] ℝ}
    {S : Set E} {K R α : ℝ} (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hTaylor : ∀ x ∈ S, ∀ h, ‖h‖ ≤ R →
      |u (x + h) - u x - P x h| ≤ K * ‖h‖ ^ (1 + α))
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hxy : ‖x - y‖ ≤ R / 2) :
    ‖P x - P y‖ ≤ K * ((2 : ℝ) ^ (1 + α) + 2) * ‖x - y‖ ^ α := by
  by_cases hEq : x = y
  · subst y
    simp only [sub_self, norm_zero]
    positivity
  let l := ‖x - y‖
  have hl : 0 < l := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
  have hlR : 2 * l ≤ R := by dsimp [l]; linarith
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro e he
  have hn : ‖l • e‖ = l := by simp [norm_smul, abs_of_pos hl, he]
  have hyx : ‖y - x‖ = l := norm_sub_rev _ _
  have hsum : ‖y - x + l • e‖ ≤ 2 * l := by
    calc
      ‖y - x + l • e‖ ≤ ‖y - x‖ + ‖l • e‖ := norm_add_le _ _
      _ = 2 * l := by rw [hyx, hn]; ring
  have h₁ := hTaylor y hy (l • e) (by rw [hn]; linarith)
  have h₂ := hTaylor x hx (y - x) (by rw [hyx]; linarith)
  have h₃ := hTaylor x hx (y - x + l • e) (hsum.trans hlR)
  have hp : ‖y - x + l • e‖ ^ (1 + α) ≤ (2 * l) ^ (1 + α) :=
    Real.rpow_le_rpow (norm_nonneg _) hsum (by linarith)
  have hbound : |(P x - P y) (l • e)| ≤
      K * ((2 * l) ^ (1 + α) + 2 * l ^ (1 + α)) := by
    have h₂' : |u y - u x - P x (y - x)| ≤ K * l ^ (1 + α) := by
      simpa [hyx] using h₂
    have h₃' : |u (y + l • e) - u x - P x (y - x) - P x (l • e)| ≤
        K * (2 * l) ^ (1 + α) := by
      convert h₃.trans (mul_le_mul_of_nonneg_left hp hK) using 1
      congr 1
      rw [← add_assoc, add_sub_cancel, map_add]
      ring
    have h₁' : |u (y + l • e) - u y - P y (l • e)| ≤
        K * l ^ (1 + α) := by simpa [hn] using h₁
    rw [sub_apply]
    have hidentity : P x (l • e) - P y (l • e) =
        (u (y + l • e) - u y - P y (l • e)) +
        (u y - u x - P x (y - x)) -
        (u (y + l • e) - u x - P x (y - x) - P x (l • e)) := by ring
    rw [hidentity]
    calc
      _ ≤ |u (y + l • e) - u y - P y (l • e)| +
          |u y - u x - P x (y - x)| +
          |u (y + l • e) - u x - P x (y - x) - P x (l • e)| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ K * l ^ (1 + α) + K * l ^ (1 + α) + K * (2 * l) ^ (1 + α) :=
        add_le_add (add_le_add h₁' h₂') h₃'
      _ = _ := by ring
  have hmul : l * ‖(P x - P y) e‖ ≤
      K * ((2 * l) ^ (1 + α) + 2 * l ^ (1 + α)) := by
    simpa [map_smul, smul_eq_mul, abs_mul, abs_of_pos hl] using hbound
  have hpow : l ^ (1 + α) = l * l ^ α := by
    rw [Real.rpow_add hl, Real.rpow_one]
  have hpow2 : (2 * l) ^ (1 + α) = (2 : ℝ) ^ (1 + α) * l ^ (1 + α) :=
    Real.mul_rpow (by norm_num) hl.le
  have hfinal : l * ‖(P x - P y) e‖ ≤
      l * (K * ((2 : ℝ) ^ (1 + α) + 2) * ‖x - y‖ ^ α) := by
    calc
      l * ‖(P x - P y) e‖ ≤ _ := hmul
      _ = l * (K * ((2 : ℝ) ^ (1 + α) + 2) * ‖x - y‖ ^ α) := by
        rw [hpow2, hpow]
        dsimp [l]
        ring
  nlinarith

/-- A superlinear Taylor remainder identifies the Frechet derivative. -/
theorem hasFDerivAt_of_taylor {u : E → ℝ} {P : E →L[ℝ] ℝ} {x : E}
    {K R α : ℝ} (hR : 0 < R) (hα : 0 < α)
    (hTaylor : ∀ h, ‖h‖ ≤ R →
      |u (x + h) - u x - P h| ≤ K * ‖h‖ ^ (1 + α)) :
    HasFDerivAt u P x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have hn : Tendsto (fun h : E => ‖h‖) (𝓝 0) (𝓝 0) := by
    simpa using continuous_norm.tendsto (0 : E)
  have ht : Tendsto (fun h : E => K * ‖h‖ ^ α) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (hn.rpow_const_nhds_zero hα)
  have he : ∀ᶠ h : E in 𝓝 0, ‖h‖ < R := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hR] with h hh
    simpa using hh
  filter_upwards [ht.eventually (gt_mem_nhds hc), he] with h hh hnorm
  rw [Real.norm_eq_abs]
  calc
    |u (x + h) - u x - P h| ≤ K * ‖h‖ ^ (1 + α) := hTaylor h hnorm.le
    _ = (K * ‖h‖ ^ α) * ‖h‖ := by
      by_cases hzero : h = 0
      · simp [hzero, Real.zero_rpow (by linarith : 1 + α ≠ 0)]
      · rw [Real.rpow_add (norm_pos_iff.mpr hzero), Real.rpow_one]
        ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)

/-- A Taylor estimate near each center and a bound on the linear terms give a
Holder estimate between every pair of centers. -/
theorem norm_sub_le_of_taylor_and_bound {u : E → ℝ} {P : E → E →L[ℝ] ℝ}
    {S : Set E} {K L R α : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hR : 0 < R) (hα : 0 ≤ α)
    (hTaylor : ∀ x ∈ S, ∀ h, ‖h‖ ≤ R →
      |u (x + h) - u x - P x h| ≤ K * ‖h‖ ^ (1 + α))
    (hbound : ∀ x ∈ S, ‖P x‖ ≤ L) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖P x - P y‖ ≤
      max (K * ((2 : ℝ) ^ (1 + α) + 2)) (2 * L / (R / 2) ^ α) * ‖x - y‖ ^ α := by
  by_cases hxy : ‖x - y‖ ≤ R / 2
  · exact (norm_sub_le_of_taylor hK hα hTaylor hx hy hxy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  · have hrad : 0 < R / 2 := by positivity
    have hp : (R / 2) ^ α ≤ ‖x - y‖ ^ α :=
      Real.rpow_le_rpow hrad.le (le_of_not_ge hxy) hα
    have hpowpos : 0 < (R / 2) ^ α := Real.rpow_pos_of_pos hrad _
    calc
      ‖P x - P y‖ ≤ ‖P x‖ + ‖P y‖ := norm_sub_le _ _
      _ ≤ 2 * L := by linarith [hbound x hx, hbound y hy]
      _ = (2 * L / (R / 2) ^ α) * (R / 2) ^ α := by field_simp
      _ ≤ (2 * L / (R / 2) ^ α) * ‖x - y‖ ^ α :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Submission.Lib.IHarmRegularityTail

namespace Submission.Lib.IHarmRegularityTail

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The constant in the passage from affine approximation to a Taylor estimate. -/
noncomputable def affineApproxConstant (K α : ℝ) : ℝ :=
  K * (2 + 4 / (1 - (1 / 2 : ℝ) ^ α)) * (2 : ℝ) ^ α

theorem affineApproxConstant_nonneg {K α : ℝ} (hK : 0 ≤ K) (hα : 0 < α) :
    0 ≤ affineApproxConstant K α := by
  have hq : (1 / 2 : ℝ) ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  unfold affineApproxConstant
  positivity

/-- Affine approximations with an error `K r^(1+α)` at every small radius give
a derivative and a Taylor remainder, with constants independent of the center. -/
theorem exists_taylor_of_affine_approx {u : E → ℝ} {x : E} {K R α : ℝ}
    (hK : 0 ≤ K) (hR : 0 < R) (hα : 0 < α)
    (happrox : ∀ r : ℝ, 0 < r → r ≤ R → ∃ P : E →L[ℝ] ℝ,
      ∀ h : E, ‖h‖ ≤ r → |u (x + h) - u x - P h| ≤ K * r ^ (1 + α)) :
    ∃ P : E →L[ℝ] ℝ, HasFDerivAt u P x ∧
      ∀ h : E, ‖h‖ ≤ R →
        |u (x + h) - u x - P h| ≤ affineApproxConstant K α * ‖h‖ ^ (1 + α) := by
  classical
  let r : ℕ → ℝ := fun n => R * (1 / 2 : ℝ) ^ n
  let q : ℝ := (1 / 2 : ℝ) ^ α
  have hr : ∀ n, 0 < r n := fun n => mul_pos hR (pow_pos (by norm_num) n)
  have hrR : ∀ n, r n ≤ R := by
    intro n
    dsimp [r]
    have hn : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hn hR.le).trans_eq
      (mul_one R)
  have hrsucc : ∀ n, r (n + 1) = r n / 2 := by
    intro n
    dsimp [r]
    rw [pow_succ]
    ring
  have hrmono : ∀ n, r (n + 1) ≤ r n := by
    intro n
    rw [hrsucc]
    linarith [hr n]
  have hqpos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hrpow : ∀ n, (r n) ^ α = R ^ α * q ^ n := by
    intro n
    dsimp [r, q]
    rw [Real.mul_rpow hR.le (by positivity), ← Real.rpow_pow_comm (by norm_num)]
  choose P hP using fun n => happrox (r n) (hr n) (hrR n)
  have hstep : ∀ n, dist (P n) (P (n + 1)) ≤ (4 * K * R ^ α) * q ^ n := by
    intro n
    have hcomp : ‖P n - P (n + 1)‖ ≤
        (K * (r n) ^ (1 + α) + K * (r (n + 1)) ^ (1 + α)) / r (n + 1) :=
      norm_sub_le_of_affine_bounds (hr (n + 1))
        (fun h hh => hP n h (hh.trans (hrmono n))) (hP (n + 1))
    have hp : (r (n + 1)) ^ (1 + α) ≤ (r n) ^ (1 + α) :=
      Real.rpow_le_rpow (hr (n + 1)).le (hrmono n) (by linarith)
    have hnum : K * (r n) ^ (1 + α) + K * (r (n + 1)) ^ (1 + α) ≤
        2 * K * (r n) ^ (1 + α) := by
      nlinarith [mul_le_mul_of_nonneg_left hp hK]
    have hn : ‖P n - P (n + 1)‖ ≤ 4 * K * (r n) ^ α := by
      calc
        ‖P n - P (n + 1)‖ ≤
            2 * K * (r n) ^ (1 + α) / r (n + 1) :=
          hcomp.trans (div_le_div_of_nonneg_right hnum (hr (n + 1)).le)
        _ = 4 * K * (r n) ^ α := by
          rw [hrsucc, Real.rpow_add (hr n), Real.rpow_one]
          field_simp [ne_of_gt (hr n)]
          ring
    rw [dist_eq_norm]
    convert hn using 1
    rw [hrpow]
    ring
  obtain ⟨P₀, hlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q _ hq hstep)
  have htail : ∀ n, ‖P n - P₀‖ ≤ (4 * K / (1 - q)) * (r n) ^ α := by
    intro n
    have h := dist_le_of_le_geometric_of_tendsto q _ hq hstep hlim n
    rw [dist_eq_norm] at h
    convert h using 1
    rw [hrpow]
    ring
  have htaylor : ∀ h : E, ‖h‖ ≤ R →
      |u (x + h) - u x - P₀ h| ≤ affineApproxConstant K α * ‖h‖ ^ (1 + α) := by
    intro h hh
    by_cases hzero : h = 0
    · simp [hzero, Real.zero_rpow (by linarith : 1 + α ≠ 0)]
    have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hzero
    obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near_of_lt_one
      (div_pos hhpos hR) ((div_le_one hR).2 hh)
      (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
    have hlo : r (n + 1) < ‖h‖ := by
      dsimp [r]
      exact (lt_div_iff₀ hR).mp hnlo |> (by simpa [mul_comm] using ·)
    have hhi : ‖h‖ ≤ r n := by
      dsimp [r]
      exact (div_le_iff₀ hR).mp hnhi |> (by simpa [mul_comm] using ·)
    have hrad : r n ≤ 2 * ‖h‖ := by
      rw [hrsucc] at hlo
      linarith
    have hpow : (r n) ^ α ≤ (2 : ℝ) ^ α * ‖h‖ ^ α := by
      calc
        (r n) ^ α ≤ (2 * ‖h‖) ^ α := Real.rpow_le_rpow (hr n).le hrad hα.le
        _ = _ := Real.mul_rpow (by norm_num) (norm_nonneg _)
    have hcoef : 0 ≤ 2 * K + 4 * K / (1 - q) := by positivity
    have herror : |u (x + h) - u x - P₀ h| ≤
        (2 * K + 4 * K / (1 - q)) * (r n) ^ α * ‖h‖ := by
      calc
        |u (x + h) - u x - P₀ h| =
            |(u (x + h) - u x - P n h) + (P n - P₀) h| := by
          congr 1
          simp only [sub_apply]
          ring
        _ ≤ |u (x + h) - u x - P n h| + |(P n - P₀) h| := abs_add_le _ _
        _ ≤ K * (r n) ^ (1 + α) + ‖P n - P₀‖ * ‖h‖ :=
          add_le_add (hP n h hhi) ((P n - P₀).le_opNorm h)
        _ ≤ K * (r n) ^ (1 + α) +
            ((4 * K / (1 - q)) * (r n) ^ α) * ‖h‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (htail n) (norm_nonneg h))
        _ ≤ (2 * K + 4 * K / (1 - q)) * (r n) ^ α * ‖h‖ := by
          rw [Real.rpow_add (hr n), Real.rpow_one]
          nlinarith [mul_le_mul_of_nonneg_right hrad
            (mul_nonneg hK (Real.rpow_nonneg (hr n).le α))]
    calc
      |u (x + h) - u x - P₀ h| ≤ _ := herror
      _ ≤ (2 * K + 4 * K / (1 - q)) *
          ((2 : ℝ) ^ α * ‖h‖ ^ α) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hcoef) (norm_nonneg h)
      _ = affineApproxConstant K α * ‖h‖ ^ (1 + α) := by
        rw [Real.rpow_add hhpos, Real.rpow_one]
        dsimp [affineApproxConstant, q]
        ring
  exact ⟨P₀, hasFDerivAt_of_taylor hR hα htaylor, htaylor⟩

section InnerProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A uniform family of affine approximations and a local Lipschitz bound give
uniform gradient and Holder estimates. -/
theorem uniform_gradient_estimate_of_affine_approx {S : Set F} {K L R α : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hR : 0 < R) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : F → ℝ,
      (∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ R → ∃ P : F →L[ℝ] ℝ,
        ∀ h : F, ‖h‖ ≤ r → |u (x + h) - u x - P h| ≤ K * r ^ (1 + α)) →
      (∀ x ∈ S, ∀ᶠ y in 𝓝 x, |u y - u x| ≤ L * ‖y - x‖) →
      (∀ x ∈ S, DifferentiableAt ℝ u x) ∧
      (∀ x ∈ S, ‖gradient u x‖ ≤ C) ∧
      (∀ x ∈ S, ∀ y ∈ S, ‖gradient u x - gradient u y‖ ≤ C * ‖x - y‖ ^ α) := by
  let K₁ := affineApproxConstant K α
  let C₁ := max (K₁ * ((2 : ℝ) ^ (1 + α) + 2)) (2 * L / (R / 2) ^ α)
  refine ⟨max L C₁, hL.trans (le_max_left _ _), ?_⟩
  intro u happ hlip
  have hdata : ∀ x ∈ S, DifferentiableAt ℝ u x ∧
      ∀ h : F, ‖h‖ ≤ R →
        |u (x + h) - u x - fderiv ℝ u x h| ≤ K₁ * ‖h‖ ^ (1 + α) := by
    intro x hx
    obtain ⟨P, hP, ht⟩ := exists_taylor_of_affine_approx hK hR hα (happ x hx)
    exact ⟨hP.differentiableAt, by simpa only [hP.fderiv] using ht⟩
  have hbound : ∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ L := by
    intro x hx
    exact norm_fderiv_le_of_lip' ℝ hL (by simpa only [Real.norm_eq_abs] using hlip x hx)
  have hnorm : ∀ x ∈ S, ‖gradient u x‖ ≤ L := by
    intro x hx
    simpa only [gradient, LinearIsometryEquiv.norm_map] using hbound x hx
  refine ⟨fun x hx => (hdata x hx).1, fun x hx => (hnorm x hx).trans (le_max_left _ _), ?_⟩
  intro x hx y hy
  have h := norm_sub_le_of_taylor_and_bound (affineApproxConstant_nonneg hK hα)
    hL hR hα.le (fun x hx => (hdata x hx).2) hbound hx hy
  have heq : ‖gradient u x - gradient u y‖ = ‖fderiv ℝ u x - fderiv ℝ u y‖ := by
    simp only [gradient, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [heq]
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right L C₁) (by positivity))

end InnerProduct

section Bounded

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The uniform gradient estimate also follows from bounded increments; a
separate Lipschitz bound is unnecessary in the analytic tail. -/
theorem uniform_gradient_estimate_of_bounded_affine_approx {S : Set F} {K M R α : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hR : 0 < R) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : F → ℝ,
      (∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ R → ∃ P : F →L[ℝ] ℝ,
        ∀ h : F, ‖h‖ ≤ r → |u (x + h) - u x - P h| ≤ K * r ^ (1 + α)) →
      (∀ x ∈ S, ∀ h : F, ‖h‖ ≤ R → |u (x + h) - u x| ≤ M) →
      (∀ x ∈ S, DifferentiableAt ℝ u x) ∧
      (∀ x ∈ S, ‖gradient u x‖ ≤ C) ∧
      (∀ x ∈ S, ∀ y ∈ S, ‖gradient u x - gradient u y‖ ≤ C * ‖x - y‖ ^ α) := by
  let K₁ := affineApproxConstant K α
  have hK₁ : 0 ≤ K₁ := affineApproxConstant_nonneg hK hα
  let L := (K₁ * R ^ (1 + α) + M) / R
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let C₁ := max (K₁ * ((2 : ℝ) ^ (1 + α) + 2)) (2 * L / (R / 2) ^ α)
  refine ⟨max L C₁, hL.trans (le_max_left _ _), ?_⟩
  intro u happ hbdd
  have hdata : ∀ x ∈ S, DifferentiableAt ℝ u x ∧
      ∀ h : F, ‖h‖ ≤ R →
        |u (x + h) - u x - fderiv ℝ u x h| ≤ K₁ * ‖h‖ ^ (1 + α) := by
    intro x hx
    obtain ⟨P, hP, ht⟩ := exists_taylor_of_affine_approx hK hR hα (happ x hx)
    exact ⟨hP.differentiableAt, by simpa only [hP.fderiv] using ht⟩
  have hbound : ∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ L := by
    intro x hx
    have h := norm_sub_le_of_affine_bounds (P := fderiv ℝ u x) (Q := 0) hR
      (fun h hh => ((hdata x hx).2 h hh).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg h) hh (by linarith)) hK₁))
      (fun h hh => by simpa only [zero_apply, sub_zero] using hbdd x hx h hh)
    simpa only [sub_zero] using h
  have hnorm : ∀ x ∈ S, ‖gradient u x‖ ≤ L := by
    intro x hx
    simpa only [gradient, LinearIsometryEquiv.norm_map] using hbound x hx
  refine ⟨fun x hx => (hdata x hx).1, fun x hx => (hnorm x hx).trans (le_max_left _ _), ?_⟩
  intro x hx y hy
  have h := norm_sub_le_of_taylor_and_bound hK₁ hL hR hα.le
    (fun x hx => (hdata x hx).2) hbound hx hy
  have heq : ‖gradient u x - gradient u y‖ = ‖fderiv ℝ u x - fderiv ℝ u y‖ := by
    simp only [gradient, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [heq]
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right L C₁) (by positivity))

end Bounded

end Submission.Lib.IHarmRegularityTail

namespace Submission.Lib.IHarmRegularityTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Removing the component in a unit direction does not increase the norm. -/
theorem norm_orthogonal_component_le {N : E} (hN : ‖N‖ = 1) (h : E) :
    ‖h - (inner ℝ h N) • N‖ ≤ ‖h‖ := by
  have hs : ‖h - (inner ℝ h N) • N‖ ^ 2 = ‖h‖ ^ 2 - (inner ℝ h N) ^ 2 := by
    rw [norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hN, mul_one, inner_smul_right, sq_abs]
    ring
  nlinarith [sq_nonneg (inner ℝ h N), norm_nonneg (h - (inner ℝ h N) • N), norm_nonneg h]

/-- The cylinder of axial radius `r` and transverse radius `sqrt η * r`
contains the ball of the latter radius. -/
theorem ball_increment_in_cylinder {P h : E} {η r : ℝ} (hP : P ≠ 0)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hr : 0 ≤ r) (hh : ‖h‖ ≤ Real.sqrt η * r) :
    |inner ℝ h (‖P‖⁻¹ • P)| ≤ r ∧
      ‖h - (inner ℝ h (‖P‖⁻¹ • P)) • (‖P‖⁻¹ • P)‖ ≤ Real.sqrt η * r := by
  have hnorm : ‖‖P‖⁻¹ • P‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg P))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hP)
  have hsqrt : Real.sqrt η ≤ 1 := by
    exact (Real.sqrt_le_one).2 hη1
  refine ⟨?_, (norm_orthogonal_component_le hnorm h).trans hh⟩
  calc
    |inner ℝ h (‖P‖⁻¹ • P)| ≤ ‖h‖ * ‖‖P‖⁻¹ • P‖ := abs_real_inner_le_norm _ _
    _ = ‖h‖ := by rw [hnorm, mul_one]
    _ ≤ Real.sqrt η * r := hh
    _ ≤ r := (mul_le_mul_of_nonneg_right hsqrt hr).trans_eq (one_mul r)

/-- A cylinder fit restricts to an affine approximation on its inscribed ball. -/
theorem affine_bound_of_cylinder_fit {u : E → ℝ} {z P : E} {η r : ℝ}
    (hP : P ≠ 0) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hr : 0 ≤ r)
    (hfit : ∀ Z : E, |inner ℝ (Z - z) (‖P‖⁻¹ • P)| ≤ r →
      ‖(Z - z) - (inner ℝ (Z - z) (‖P‖⁻¹ • P)) • (‖P‖⁻¹ • P)‖ ≤ Real.sqrt η * r →
      |u Z - u z - inner ℝ P (Z - z)| ≤ η * r) :
    ∀ h : E, ‖h‖ ≤ Real.sqrt η * r → |u (z + h) - u z - inner ℝ P h| ≤ η * r := by
  intro h hh
  obtain ⟨ha, hb⟩ := ball_increment_in_cylinder hP hη hη1 hr hh
  simpa only [add_sub_cancel_left] using hfit (z + h) (by simpa using ha) (by simpa using hb)

end Submission.Lib.IHarmRegularityTail

namespace Submission.Lib.IHarmRegularityTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Reparameterize a power-rate approximation by its ball radius. -/
theorem ball_approx_of_power_fit {S : Set E} {A γ r₀ : ℝ}
    (hA : 0 < A) (hγ : 0 < γ) (hr₀ : 0 < r₀) :
    ∃ K R : ℝ, 0 ≤ K ∧ 0 < R ∧ ∀ u : E → ℝ,
      (∀ z ∈ S, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ P : E,
        ∀ h : E, ‖h‖ ≤ Real.sqrt (A * r ^ γ) * r →
          |u (z + h) - u z - inner ℝ P h| ≤ A * r ^ (1 + γ)) →
      ∀ z ∈ S, ∀ t : ℝ, 0 < t → t ≤ R → ∃ P : E →L[ℝ] ℝ,
        ∀ h : E, ‖h‖ ≤ t →
          |u (z + h) - u z - P h| ≤ K * t ^ (1 + γ / (2 + γ)) := by
  let a := Real.sqrt A
  let q := 1 + γ / 2
  let α := γ / (2 + γ)
  have ha : 0 < a := Real.sqrt_pos.2 hA
  have hq : 0 < q := by dsimp [q]; linarith
  have hα : 0 < α := by dsimp [α]; positivity
  have hidentity : q * (1 + α) = 1 + γ := by
    dsimp [q, α]
    field_simp [ne_of_gt (show 0 < 2 + γ by linarith)]
    ring
  let K := A / a ^ (1 + α)
  let R := a * r₀ ^ q
  refine ⟨K, R, by dsimp [K]; positivity, by dsimp [R]; positivity, ?_⟩
  intro u hfit z hz t ht htR
  let r := (t / a) ^ q⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos ht ha) _
  have hrq : r ^ q = t / a := by
    dsimp [r]
    rw [← Real.rpow_mul (div_pos ht ha).le, inv_mul_cancel₀ (ne_of_gt hq), Real.rpow_one]
  have hrr₀ : r ≤ r₀ := by
    have ht' : t / a ≤ r₀ ^ q := by
      apply (div_le_iff₀ ha).2
      simpa only [R, mul_comm] using htR
    have hp := Real.rpow_le_rpow (div_pos ht ha).le ht' (inv_pos.mpr hq).le
    simpa only [r, Real.rpow_rpow_inv hr₀.le (ne_of_gt hq)] using hp
  have hrad : Real.sqrt (A * r ^ γ) * r = t := by
    rw [Real.sqrt_mul hA.le, Real.sqrt_eq_rpow (r ^ γ), ← Real.rpow_mul hr.le]
    change a * r ^ (γ * (1 / 2 : ℝ)) * r = t
    have hq' : γ * (1 / 2 : ℝ) + 1 = q := by dsimp [q]; ring
    calc
      a * r ^ (γ * (1 / 2 : ℝ)) * r =
          a * (r ^ (γ * (1 / 2 : ℝ)) * r ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = a * r ^ q := by rw [← Real.rpow_add hr, hq']
      _ = t := by rw [hrq]; field_simp
  have herr : A * r ^ (1 + γ) = K * t ^ (1 + α) := by
    rw [← hidentity, Real.rpow_mul hr.le, hrq, Real.div_rpow ht.le ha.le]
    dsimp [K]
    ring
  obtain ⟨P, hP⟩ := hfit z hz r hr hrr₀
  refine ⟨InnerProductSpace.toDual ℝ E P, ?_⟩
  intro h hh
  have h := hP h (by rwa [hrad])
  simpa only [InnerProductSpace.toDual_apply_apply, herr] using h

/-- Uniform cylinder fits with a power rate imply uniform gradient estimates. -/
theorem uniform_gradient_estimate_of_power_cylinder_fit {S : Set E} {A γ r₀ L : ℝ}
    (hA : 0 < A) (hγ : 0 < γ) (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hsmall : A * r₀ ^ γ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E → ℝ,
      (∀ z ∈ S, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ P : E, P ≠ 0 ∧
        ∀ Z : E, |inner ℝ (Z - z) (‖P‖⁻¹ • P)| ≤ r →
          ‖(Z - z) - (inner ℝ (Z - z) (‖P‖⁻¹ • P)) • (‖P‖⁻¹ • P)‖ ≤
            Real.sqrt (A * r ^ γ) * r →
          |u Z - u z - inner ℝ P (Z - z)| ≤ (A * r ^ γ) * r) →
      (∀ z ∈ S, ∀ᶠ y in nhds z, |u y - u z| ≤ L * ‖y - z‖) →
      (∀ z ∈ S, DifferentiableAt ℝ u z) ∧
      (∀ z ∈ S, ‖gradient u z‖ ≤ C) ∧
      (∀ z ∈ S, ∀ z' ∈ S,
        ‖gradient u z - gradient u z'‖ ≤ C * ‖z - z'‖ ^ (γ / (2 + γ))) := by
  obtain ⟨K, R, hK, hR, hball⟩ := ball_approx_of_power_fit (S := S) hA hγ hr₀
  obtain ⟨C, hC, hest⟩ := uniform_gradient_estimate_of_affine_approx (S := S)
    hK hL hR (show 0 < γ / (2 + γ) by positivity)
  refine ⟨C, hC, ?_⟩
  intro u hfit hlip
  apply hest u (hball u ?_) hlip
  intro z hz r hr hrr₀
  obtain ⟨P, hP, hfitP⟩ := hfit z hz r hr hrr₀
  have hsmallr : A * r ^ γ ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr.le hrr₀ hγ.le) hA.le).trans hsmall
  refine ⟨P, ?_⟩
  have hballP := affine_bound_of_cylinder_fit hP
    (mul_nonneg hA.le (Real.rpow_nonneg hr.le _)) hsmallr hr.le hfitP
  intro h hh
  convert hballP h hh using 1
  rw [Real.rpow_add hr, Real.rpow_one]
  ring

end Submission.Lib.IHarmRegularityTail

namespace Submission.Lib.IHarmRegularityTail

open Filter
open scoped Topology

/-- Inclusion of the original coordinates in the space carrying the lift. -/
noncomputable def horizontalEmbedding (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := d) (m := 1)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin 1)))

theorem horizontalEmbedding_norm (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖horizontalEmbedding d x‖ = ‖x‖ := by
  change ‖(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).symm
    ((PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin d ⊕ Fin 1 => ℝ)).symm
      (WithLp.toLp 2 (x, (0 : EuclideanSpace ℝ (Fin 1)))))‖ = ‖x‖
  simp only [LinearIsometryEquiv.norm_map, WithLp.norm_toLp_fst]

/-- The linear lift from Lemma 2.1, used here only in the analytic tail. -/
noncomputable def linearLift {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  u (EuclideanSpace.finAddEquivProd Z).1 + (EuclideanSpace.finAddEquivProd Z).2 0

theorem linearLift_horizontal {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    linearLift u (horizontalEmbedding d x) = u x := by
  simp [linearLift, horizontalEmbedding]

/-- Ball affine approximations of the lift restrict to the original function. -/
theorem affine_approx_of_linearLift {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {K r α : ℝ}
    (hfit : ∃ P : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ,
      ∀ h, ‖h‖ ≤ r →
        |linearLift u (horizontalEmbedding d x + h) - linearLift u (horizontalEmbedding d x) - P h| ≤
          K * r ^ (1 + α)) :
    ∃ P : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      ∀ h, ‖h‖ ≤ r → |u (x + h) - u x - P h| ≤ K * r ^ (1 + α) := by
  obtain ⟨P, hP⟩ := hfit
  refine ⟨P.comp (horizontalEmbedding d), ?_⟩
  intro h hh
  have hb := hP (horizontalEmbedding d h) (by rwa [horizontalEmbedding_norm])
  simpa only [← map_add, linearLift_horizontal, ContinuousLinearMap.comp_apply] using hb

end Submission.Lib.IHarmRegularityTail

namespace Submission.Lib.IHarmRegularityTail

open Filter
open scoped Topology

/-- The last part of section 3, with the power-decay hypothesis stated without
the auxiliary supremum modulus. Constants are chosen before the function. -/
theorem regularity_of_power_decay {d : ℕ} {B γ s₀ : ℝ}
    (hB : 0 < B) (hγ : 0 < γ) (hs₀ : 0 < s₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (3 / 4),
        ∀ r : ℝ, 0 < r → r ≤ s₀ * (3 / 4 - ‖z‖) →
        ∀ η : ℝ, B * (r / (3 / 4 - ‖z‖)) ^ γ < η → η < 1 →
        ∃ P : EuclideanSpace ℝ (Fin (d + 1)), P ≠ 0 ∧
          ∀ Z, |inner ℝ (Z - z) (‖P‖⁻¹ • P)| ≤ r →
            ‖(Z - z) - (inner ℝ (Z - z) (‖P‖⁻¹ • P)) • (‖P‖⁻¹ • P)‖ ≤ Real.sqrt η * r →
            |linearLift u Z - linearLift u z - inner ℝ P (Z - z)| ≤ η * r) →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, u x - u y ≤ 1) →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), DifferentiableAt ℝ u x) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ‖gradient u x‖ ≤ C) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        ‖gradient u x - gradient u y‖ ≤ C * ‖x - y‖ ^ (γ / (2 + γ))) := by
  let A := B * (4 : ℝ) ^ γ + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let t := (1 / (2 * A)) ^ γ⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have htγ : t ^ γ = 1 / (2 * A) := by
    dsimp [t]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγ.ne', Real.rpow_one]
  let r₀ := min (s₀ / 4) t
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₀s : r₀ ≤ s₀ / 4 := min_le_left _ _
  have hr₀t : r₀ ≤ t := min_le_right _ _
  have hsmall : A * r₀ ^ γ < 1 := by
    have hp := Real.rpow_le_rpow hr₀.le hr₀t hγ.le
    have hmul := mul_le_mul_of_nonneg_left hp hA.le
    rw [htγ] at hmul
    have heq : A * (1 / (2 * A)) = 1 / 2 := by field_simp
    rw [heq] at hmul
    linarith
  let S := horizontalEmbedding d '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)
  obtain ⟨K, R, hK, hR, hball⟩ := ball_approx_of_power_fit (S := S) hA hγ hr₀
  let R' := min R (1 / 4)
  have hR' : 0 < R' := by dsimp [R']; positivity
  obtain ⟨C, hC, hest⟩ := uniform_gradient_estimate_of_bounded_affine_approx
    (S := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
    hK (show 0 ≤ (1 : ℝ) by norm_num) hR' (show 0 < γ / (2 + γ) by positivity)
  refine ⟨C, hC, ?_⟩
  intro u hfit hosc
  have hfitA : ∀ z ∈ S, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ P : EuclideanSpace ℝ (Fin (d + 1)),
        ∀ h, ‖h‖ ≤ Real.sqrt (A * r ^ γ) * r →
          |linearLift u (z + h) - linearLift u z - inner ℝ P h| ≤ A * r ^ (1 + γ) := by
    intro z hz r hr hrr₀
    obtain ⟨x, hx, rfl⟩ := hz
    have hxnorm : ‖x‖ < 1 / 2 := by simpa using hx
    have hz : horizontalEmbedding d x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (3 / 4) := by
      simpa only [Metric.mem_ball, dist_zero_right, horizontalEmbedding_norm] using
        (show ‖x‖ < 3 / 4 by linarith)
    let D := 3 / 4 - ‖horizontalEmbedding d x‖
    have hD : 1 / 4 ≤ D := by dsimp [D]; rw [horizontalEmbedding_norm]; linarith
    have hDpos : 0 < D := by linarith
    have hrdom : r ≤ s₀ * D := by
      have h := mul_le_mul_of_nonneg_left hD hs₀.le
      linarith
    have hratio : r / D ≤ 4 * r := by
      apply (div_le_iff₀ hDpos).2
      nlinarith
    have hthreshold : B * (r / D) ^ γ < A * r ^ γ := by
      have hp := Real.rpow_le_rpow (div_nonneg hr.le hDpos.le) hratio hγ.le
      rw [Real.mul_rpow (by norm_num) hr.le] at hp
      have h := mul_le_mul_of_nonneg_left hp hB.le
      have hrpow : 0 < r ^ γ := Real.rpow_pos_of_pos hr _
      dsimp [A]
      nlinarith
    have hsmallr : A * r ^ γ < 1 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hrr₀ hγ.le) hA.le).trans_lt hsmall
    obtain ⟨P, hP, hfitP⟩ := hfit (horizontalEmbedding d x) hz r hr hrdom
      (A * r ^ γ) hthreshold hsmallr
    refine ⟨P, ?_⟩
    have hballP := affine_bound_of_cylinder_fit hP (by positivity) hsmallr.le hr.le hfitP
    intro h hh
    convert hballP h hh using 1
    rw [Real.rpow_add hr, Real.rpow_one]
    ring
  apply hest u ?_ ?_
  · intro x hx r hr hrR
    apply affine_approx_of_linearLift
    exact hball (linearLift u) hfitA (horizontalEmbedding d x) ⟨x, hx, rfl⟩ r hr
      (hrR.trans (min_le_left _ _))
  · intro x hx h hh
    have hxnorm : ‖x‖ < 1 / 2 := by simpa using hx
    have hhnorm : ‖h‖ ≤ 1 / 4 := hh.trans (min_le_right _ _)
    have hx1 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simpa using (show ‖x‖ < 1 by linarith)
    have hxh : x + h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      have hnorm := norm_add_le x h
      simpa using (show ‖x + h‖ < 1 by linarith)
    apply abs_le.mpr
    constructor
    · have h := hosc x hx1 (x + h) hxh
      linarith
    · exact hosc (x + h) hxh x hx1

end Submission.Lib.IHarmRegularityTail

namespace Submission.Lib.IHarmRegularityTail

open Filter
open scoped Topology

/-- The entire analytic tail of the reduction: uniform power decay of cylinder
fits for the normalized family implies the estimate of Theorem 1.1. -/
theorem c1alpha_of_power_decay {d : ℕ} {B γ s₀ : ℝ}
    (hB : 0 < B) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hs₀ : 0 < s₀)
    (hfit : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      IsInfinityHarmonic (Metric.ball 0 1) u → u 0 = 0 →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, u x - u y ≤ 1) →
      ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (3 / 4),
        ∀ r : ℝ, 0 < r → r ≤ s₀ * (3 / 4 - ‖z‖) →
        ∀ η : ℝ, B * (r / (3 / 4 - ‖z‖)) ^ γ < η → η < 1 →
        ∃ P : EuclideanSpace ℝ (Fin (d + 1)), P ≠ 0 ∧
          ∀ Z, |inner ℝ (Z - z) (‖P‖⁻¹ • P)| ≤ r →
            ‖(Z - z) - (inner ℝ (Z - z) (‖P‖⁻¹ • P)) • (‖P‖⁻¹ • P)‖ ≤ Real.sqrt η * r →
            |linearLift u Z - linearLift u z - inner ℝ P (Z - z)| ≤ η * r) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 3 ∧ ∃ C : ℝ,
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
        IsInfinityHarmonic (Metric.ball 0 1) u → BddAbove (u '' Metric.ball 0 1) →
        BddBelow (u '' Metric.ball 0 1) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), DifferentiableAt ℝ u x) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          ‖gradient u x‖ ≤ C * (sSup (u '' Metric.ball 0 1) - sInf (u '' Metric.ball 0 1))) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            ‖gradient u x - gradient u y‖ ≤
              C * (sSup (u '' Metric.ball 0 1) - sInf (u '' Metric.ball 0 1)) * ‖x - y‖ ^ α) := by
  obtain ⟨C, hC, hest⟩ := regularity_of_power_decay (d := d) hB hγ hs₀
  refine ⟨γ / (2 + γ), by positivity, ?_, C, ?_⟩
  · apply (div_le_iff₀ (show 0 < 2 + γ by linarith)).2
    linarith
  · intro u hu ha hb
    apply Submission.Lib.IHarmBasic.infinityHarmonic_estimates_of_normalized _ C ?_ u hu ha hb
    intro v hv hv0 hosc
    exact hest v (hfit v hv hv0 hosc) hosc

end Submission.Lib.IHarmRegularityTail

namespace Submission.Lib.IHarmRegularityTail

theorem linearLift_eq_coordinates {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Z : EuclideanSpace ℝ (Fin (d + 1))) :
    linearLift u Z =
      u (WithLp.toLp 2 (fun i : Fin d => Z (Fin.castSucc i))) + Z (Fin.last d) := by
  rfl

/-- The unit-axis interface used by the split of the regularity reduction. -/
theorem holder_bridge : ∀ d : ℕ,
    (∃ B γ s₀ : ℝ, 0 < B ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < s₀ ∧
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
        IsInfinityHarmonic (Metric.ball 0 1) u → u 0 = 0 →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, u x - u y ≤ 1) →
        ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (3 / 4),
          ∀ r : ℝ, 0 < r → r ≤ s₀ * (3 / 4 - ‖z‖) →
          ∀ l : ℝ, B * (r / (3 / 4 - ‖z‖)) ^ γ < l → l < 1 →
          ∃ (N : EuclideanSpace ℝ (Fin (d + 1))) (c : ℝ), ‖N‖ = 1 ∧ 0 < c ∧
            ∀ Z : EuclideanSpace ℝ (Fin (d + 1)), |inner ℝ N (Z - z)| ≤ r →
              ‖Z - z - inner ℝ N (Z - z) • N‖ ≤ Real.sqrt l * r →
              |(u (WithLp.toLp 2 (fun i : Fin d => Z (Fin.castSucc i))) + Z (Fin.last d)) -
                (u (WithLp.toLp 2 (fun i : Fin d => z (Fin.castSucc i))) + z (Fin.last d)) -
                  c * inner ℝ N (Z - z)| ≤ l * r) →
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 3 ∧ ∃ C : ℝ,
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
        IsInfinityHarmonic (Metric.ball 0 1) u → BddAbove (u '' Metric.ball 0 1) →
        BddBelow (u '' Metric.ball 0 1) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), DifferentiableAt ℝ u x) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          ‖gradient u x‖ ≤ C * (sSup (u '' Metric.ball 0 1) - sInf (u '' Metric.ball 0 1))) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            ‖gradient u x - gradient u y‖ ≤
              C * (sSup (u '' Metric.ball 0 1) - sInf (u '' Metric.ball 0 1)) * ‖x - y‖ ^ α) := by
  rintro d ⟨B, γ, s₀, hB, hγ, hγ1, hs₀, hfit⟩
  apply c1alpha_of_power_decay hB hγ hγ1 hs₀
  intro u hu hu0 hosc z hz r hr hrs l hl hl1
  obtain ⟨N, c, hN, hc, hfitNC⟩ := hfit u hu hu0 hosc z hz r hr hrs l hl hl1
  have hnorm : ‖c • N‖ = c := by simp [norm_smul, hN, abs_of_pos hc]
  have hdir : ‖c • N‖⁻¹ • (c • N) = N := by
    rw [hnorm, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  refine ⟨c • N, norm_ne_zero_iff.mp (by rw [hnorm]; exact hc.ne'), ?_⟩
  intro Z ha hb
  rw [hdir, real_inner_comm N (Z - z)] at ha hb
  have h := hfitNC Z ha hb
  simpa only [linearLift_eq_coordinates, real_inner_smul_left] using h

end Submission.Lib.IHarmRegularityTail
