import Submission.Obl.hs304_escape_commutators.Gauge

namespace Submission.Obl.hs304_escape_commutators

open Set Filter
open scoped Topology

variable {G : Type*} [Group G]

/-- A bound on one left difference telescopes along the powers of an element. -/
theorem abs_pow_difference_le (f : G → ℝ) (a : G) {ε : ℝ}
    (hstep : ∀ z : G, |f (a * z) - f z| ≤ ε) (n : ℕ) :
    |f (a ^ n) - f 1| ≤ (n : ℝ) * ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      |f (a ^ (n + 1)) - f 1| =
          |(f (a * a ^ n) - f (a ^ n)) + (f (a ^ n) - f 1)| := by
        rw [pow_succ']
        congr 1
        ring
      _ ≤ |f (a * a ^ n) - f (a ^ n)| + |f (a ^ n) - f 1| := abs_add_le _ _
      _ ≤ ε + (n : ℝ) * ε := add_le_add (hstep _) ih
      _ = ((n + 1 : ℕ) : ℝ) * ε := by push_cast; ring

/-- Finite differences of any function nonzero at `1` and supported in `K` control
an escape gauge. No regularity of the function is needed for this direction. -/
theorem bump_controls_gauge {K : Set G} {q : G → ℝ}
    (hK : (1 : G) ∈ K) (hsymm : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    (hq0 : ∀ x : G, 0 ≤ q x) (hq : WindowCharacterization K q)
    (f : G → ℝ) {c ε : ℝ} (hc : 0 < c) (hf1 : c ≤ f 1)
    (hsupp : ∀ z : G, z ∉ K → f z = 0) (a : G)
    (hstep : ∀ z : G, |f (a * z) - f z| ≤ ε) : q a ≤ ε / c := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hstep 1)
  by_cases ha : a = 1
  · rw [ha, gauge_one hq0 hq hK]
    exact div_nonneg hε0 hc.le
  obtain ⟨e, he, hpre, hexit⟩ := exists_first_exit hK hsymm hNSS ha
  have hsum := abs_pow_difference_le f a hstep e
  have hfexit : f (a ^ e) = 0 := hsupp _ hexit
  have hce : c ≤ (e : ℝ) * ε := by
    calc
      c ≤ f 1 := hf1
      _ ≤ |f 1| := le_abs_self _
      _ ≤ (e : ℝ) * ε := by simpa only [hfexit, zero_sub, abs_neg] using hsum
  have he0 : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hqe : (e : ℝ) * q a ≤ 1 := by
    have h := (le_div_iff₀ he0).mp (gauge_first_exit_bounds hq he hpre hexit).2
    simpa only [mul_comm] using h
  apply (le_div_iff₀ hc).mpr
  calc
    q a * c = c * q a := mul_comm _ _
    _ ≤ ((e : ℝ) * ε) * q a := mul_le_mul_of_nonneg_right hce (hq0 a)
    _ = ε * ((e : ℝ) * q a) := by ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hqe hε0
    _ = ε := mul_one _

/-- The antisymmetric part of a second difference is a first commutator difference. -/
theorem commutator_difference_le_of_second_difference
    (f : G → ℝ) (q : G → ℝ) {t C : ℝ}
    (hsecond : ∀ x y z : G, q x < t → q y < t →
      |f (x * y * z) - f (x * z) - f (y * z) + f z| ≤ C * q x * q y)
    (x y : G) (hx : q x < t) (hy : q y < t) (w : G) :
    |f ((x * y * x⁻¹ * y⁻¹) * w) - f w| ≤ 2 * C * q x * q y := by
  let z := x⁻¹ * y⁻¹ * w
  have hz : y * x * z = w := by dsimp [z]; group
  have hc : x * y * z = (x * y * x⁻¹ * y⁻¹) * w := by dsimp [z]; group
  rw [← hc, ← hz]
  calc
    |f (x * y * z) - f (y * x * z)| =
        |(f (x * y * z) - f (x * z) - f (y * z) + f z) -
          (f (y * x * z) - f (y * z) - f (x * z) + f z)| := by
      congr 1
      ring
    _ ≤ |f (x * y * z) - f (x * z) - f (y * z) + f z| +
        |f (y * x * z) - f (y * z) - f (x * z) + f z| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (f (x * y * z) - f (x * z) - f (y * z) + f z)
          (-(f (y * x * z) - f (y * z) - f (x * z) + f z))
    _ ≤ C * q x * q y + C * q y * q x :=
      add_le_add (hsecond x y z hx hy) (hsecond y x z hy hx)
    _ = 2 * C * q x * q y := by ring

/-- A single compact cutoff with a quadratic second-difference bound supplies the
commutator estimate of the obligation. -/
theorem commutator_estimate_of_cutoff {K : Set G} {q : G → ℝ}
    (hK : (1 : G) ∈ K) (hsymm : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    (hq0 : ∀ x : G, 0 ≤ q x) (hq : WindowCharacterization K q)
    (f : G → ℝ) {t C c : ℝ} (ht : 0 < t) (hc : 0 < c) (hf1 : c ≤ f 1)
    (hsupp : ∀ z : G, z ∉ K → f z = 0)
    (hsecond : ∀ x y z : G, q x < t → q y < t →
      |f (x * y * z) - f (x * z) - f (y * z) + f z| ≤ C * q x * q y) :
    ∃ t D : ℝ, 0 < t ∧ 1 ≤ D ∧
      ∀ x y : G, q x < t → q y < t →
        q (x * y * x⁻¹ * y⁻¹) ≤ D * q x * q y := by
  refine ⟨t, max 1 (2 * C / c), ht, le_max_left _ _, ?_⟩
  intro x y hx hy
  have hstep := commutator_difference_le_of_second_difference f q hsecond x y hx hy
  have hbound := bump_controls_gauge hK hsymm hNSS hq0 hq f hc hf1 hsupp
    (x * y * x⁻¹ * y⁻¹) hstep
  calc
    q (x * y * x⁻¹ * y⁻¹) ≤ (2 * C * q x * q y) / c := hbound
    _ = (2 * C / c) * (q x * q y) := by ring
    _ ≤ max 1 (2 * C / c) * (q x * q y) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (hq0 x) (hq0 y))
    _ = max 1 (2 * C / c) * q x * q y := by ring

end Submission.Obl.hs304_escape_commutators
