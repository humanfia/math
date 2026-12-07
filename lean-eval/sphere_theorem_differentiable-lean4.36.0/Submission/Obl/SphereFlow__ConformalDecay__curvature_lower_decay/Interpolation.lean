import Mathlib

/-!
# Quantitative interpolation for the lower curvature estimate

The hypotheses of `positive_cube_le` are the two spatial estimates needed in the
curvature argument: a lower bound for the weighted area of small balls, and a
Lipschitz bound on the function in those balls. The sets may depend on the
function, so the lemma also applies to balls for an evolving metric.
-/

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Integrability of the weighted positive part. -/
theorem integrable_posPart_mul {u ρ : X → ℝ}
    (huρ : Integrable (fun x => u x * ρ x) μ) (hρ0 : ∀ x, 0 ≤ ρ x) :
    Integrable (fun x => max (u x) 0 * ρ x) μ := by
  apply ((huρ.abs.add huρ).div_const 2).congr
  exact ae_of_all _ fun x => by
    dsimp
    rw [abs_mul, abs_of_nonneg (hρ0 x)]
    by_cases hx : 0 ≤ u x
    · rw [max_eq_left hx, abs_of_nonneg hx]; ring
    · rw [max_eq_right (le_of_not_ge hx), abs_of_neg (lt_of_not_ge hx)]; ring

/-- Mean zero and a one-sided bound control the weighted positive part. -/
theorem integral_posPart_mul_le {u ρ : X → ℝ} {a : ℝ}
    (hρ : Integrable ρ μ) (huρ : Integrable (fun x => u x * ρ x) μ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (ha : 0 ≤ a) (hu : ∀ x, -a ≤ u x)
    (hmean : ∫ x, u x * ρ x ∂μ = 0) :
    ∫ x, max (u x) 0 * ρ x ∂μ ≤ a * ∫ x, ρ x ∂μ := by
  have hi := integrable_posPart_mul huρ hρ0
  calc
    ∫ x, max (u x) 0 * ρ x ∂μ
        ≤ ∫ x, (u x + a) * ρ x ∂μ := by
      apply integral_mono hi
        (show Integrable (fun x => (u x + a) * ρ x) μ from
          (huρ.add (hρ.const_mul a)).congr (ae_of_all _ fun x => by dsimp; ring))
      intro x
      exact mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith [hu x])) (hρ0 x)
    _ = a * ∫ x, ρ x ∂μ := by
      simp_rw [add_mul]
      rw [integral_add huρ (hρ.const_mul a), integral_const_mul, hmean, zero_add]

/-- The full weighted `L¹` norm has the corresponding bound with factor two. -/
theorem integral_abs_mul_le {u ρ : X → ℝ} {a : ℝ}
    (hρ : Integrable ρ μ) (huρ : Integrable (fun x => u x * ρ x) μ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (ha : 0 ≤ a) (hu : ∀ x, -a ≤ u x)
    (hmean : ∫ x, u x * ρ x ∂μ = 0) :
    ∫ x, |u x| * ρ x ∂μ ≤ 2 * a * ∫ x, ρ x ∂μ := by
  have hi : Integrable (fun x => |u x| * ρ x) μ := by
    simpa only [abs_mul, abs_of_nonneg (hρ0 _)] using huρ.abs
  calc
    ∫ x, |u x| * ρ x ∂μ
        ≤ ∫ x, (u x + 2 * a) * ρ x ∂μ := by
      apply integral_mono hi
        (show Integrable (fun x => (u x + 2 * a) * ρ x) μ from
          (huρ.add (hρ.const_mul (2 * a))).congr (ae_of_all _ fun x => by dsimp; ring))
      intro x
      exact mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith [hu x], by linarith⟩) (hρ0 x)
    _ = 2 * a * ∫ x, ρ x ∂μ := by
      simp_rw [add_mul]
      rw [integral_add huρ (hρ.const_mul (2 * a)), integral_const_mul, hmean, zero_add]

/-- A two-dimensional ball-volume bound and a Lipschitz bound convert a weighted
positive-part integral into a pointwise cubic bound. -/
theorem positive_cube_le {u ρ : X → ℝ} {L k c η : ℝ}
    (hρ : Integrable ρ μ) (hi : Integrable (fun x => max (u x) 0 * ρ x) μ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hL : 0 ≤ L) (hk : 0 ≤ k) (_hc : 0 < c)
    (hu : ∀ x, u x ≤ k)
    (hballs : ∀ x δ, 0 < δ → δ ≤ 1 → ∃ S : Set X, MeasurableSet S ∧
      c * δ ^ 2 ≤ ∫ y in S, ρ y ∂μ ∧ ∀ y ∈ S, u x - L * δ ≤ u y)
    (hη : ∫ x, max (u x) 0 * ρ x ∂μ ≤ η) (x : X) (hx : 0 < u x) :
    c * u x ^ 3 ≤ 8 * (L + k + 1) ^ 2 * η := by
  let D : ℝ := 2 * (L + k + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hLD : 2 * L ≤ D := by dsimp [D]; linarith
  have hkD : k ≤ D := by dsimp [D]; linarith
  let δ : ℝ := u x / D
  have hδ : 0 < δ := div_pos hx hD
  have hδ1 : δ ≤ 1 := (div_le_one hD).mpr ((hu x).trans hkD)
  obtain ⟨S, hS, hvol, hnear⟩ := hballs x δ hδ hδ1
  have hδD : δ * D = u x := div_mul_cancel₀ _ hD.ne'
  have hLδ : L * δ ≤ u x / 2 := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hLD)]
  have hlow : (u x / 2) * (c * δ ^ 2) ≤ η := calc
    (u x / 2) * (c * δ ^ 2) ≤ (u x / 2) * ∫ y in S, ρ y ∂μ := by gcongr
    _ = ∫ y in S, (u x / 2) * ρ y ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ y in S, max (u y) 0 * ρ y ∂μ := by
      apply integral_mono_ae (hρ.integrableOn.const_mul _) hi.integrableOn
      filter_upwards [ae_restrict_mem hS] with y hy
      apply mul_le_mul_of_nonneg_right _ (hρ0 y)
      exact (by linarith [hnear y hy] : u x / 2 ≤ u y).trans (le_max_left _ _)
    _ ≤ ∫ y, max (u y) 0 * ρ y ∂μ :=
      setIntegral_le_integral hi (ae_of_all _ fun y => mul_nonneg (le_max_right _ _) (hρ0 y))
    _ ≤ η := hη
  have hscaled := mul_le_mul_of_nonneg_right hlow (sq_nonneg D)
  have hid : (u x / 2) * (c * δ ^ 2) * D ^ 2 = c * u x ^ 3 / 2 := by
    rw [show (u x / 2) * (c * δ ^ 2) * D ^ 2 = c * u x * (δ * D) ^ 2 / 2 by ring,
      hδD]
    ring
  rw [hid] at hscaled
  dsimp [D] at hscaled
  nlinarith

omit [MeasurableSpace X] in
/-- An exponentially decaying cubic bound gives a pointwise exponential bound. -/
theorem le_exp_of_cube_le {a r C t : ℝ}
    (hbound : 0 < a → a ^ 3 ≤ C * Real.exp (-(r * t))) :
    a ≤ max 1 C * Real.exp (-((r / 3) * t)) := by
  have hB : 1 ≤ max 1 C := le_max_left _ _
  have hCB : C ≤ max 1 C := le_max_right _ _
  have hE : 0 < Real.exp (-((r / 3) * t)) := Real.exp_pos _
  by_cases hu : 0 < a
  · have hexp : Real.exp (-((r / 3) * t)) ^ 3 = Real.exp (-(r * t)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hBC : C ≤ max 1 C ^ 3 := by nlinarith [sq_nonneg (max 1 C - 1)]
    have hp : a ^ 3 ≤ (max 1 C * Real.exp (-((r / 3) * t))) ^ 3 := by
      rw [mul_pow, hexp]
      exact (hbound hu).trans (mul_le_mul_of_nonneg_right hBC (Real.exp_pos _).le)
    exact (show Odd (3 : ℕ) by decide).pow_le_pow.mp hp
  · exact (le_of_not_gt hu).trans (mul_nonneg (by linarith) hE.le)

omit [MeasurableSpace X] in
/-- An exponentially decaying cubic bound gives exponential pointwise decay,
with no choice of a cube root required. -/
theorem decay_of_cube_bound {u : ℝ → X → ℝ} {r C : ℝ}
    (hr : 0 < r)
    (hbound : ∀ t x, 0 < u t x → u t x ^ 3 ≤ C * Real.exp (-(r * t))) :
    ∃ B q : ℝ, 0 < q ∧ ∀ t x, u t x ≤ B * Real.exp (-(q * t)) :=
  ⟨max 1 C, r / 3, by positivity, fun t x => le_exp_of_cube_le (hbound t x)⟩

/-- The complete interpolation step at one time, with explicit constants. All
remaining geometric input is in the small-set hypothesis `hballs`. -/
theorem pointwise_decay_of_weighted_bounds {u ρ : X → ℝ} {A r t L k c V : ℝ}
    (hρ : Integrable ρ μ) (huρ : Integrable (fun x => u x * ρ x) μ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hL : 0 ≤ L) (hk : 0 ≤ k) (hc : 0 < c)
    (hu : ∀ x, u x ≤ k)
    (hballs : ∀ x δ, 0 < δ → δ ≤ 1 → ∃ S : Set X, MeasurableSet S ∧
      c * δ ^ 2 ≤ ∫ y in S, ρ y ∂μ ∧ ∀ y ∈ S, u x - L * δ ≤ u y)
    (hmass : ∫ x, ρ x ∂μ = V) (hmean : ∫ x, u x * ρ x ∂μ = 0)
    (hneg : ∀ x, -(A * Real.exp (-(r * t))) ≤ u x) (x : X) :
    u x ≤ max 1 (8 * (L + k + 1) ^ 2 * (|A| * V) / c) * Real.exp (-((r / 3) * t)) := by
  apply le_exp_of_cube_le
  intro hx
  have hneg' : ∀ x, -(|A| * Real.exp (-(r * t))) ≤ u x := fun x =>
    (neg_le_neg (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le)).trans (hneg x)
  have hη := integral_posPart_mul_le hρ huρ hρ0
    (show 0 ≤ |A| * Real.exp (-(r * t)) by positivity) hneg' hmean
  rw [hmass] at hη
  have hcube := positive_cube_le hρ (integrable_posPart_mul huρ hρ0) hρ0 hL hk hc hu hballs hη x hx
  calc
    u x ^ 3 ≤ (8 * (L + k + 1) ^ 2 * (|A| * Real.exp (-(r * t)) * V)) / c := by
      apply (le_div_iff₀ hc).mpr
      simpa only [mul_comm c (u x ^ 3)] using hcube
    _ = (8 * (L + k + 1) ^ 2 * (|A| * V) / c) * Real.exp (-(r * t)) := by ring

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
