import Mathlib

/-!
# Radial bumps of a group norm

For a group norm `l` and `ε > 0`, `radialBump l ε u = max 0 (1 - l u / ε)`. It is continuous when
`l` is, equal to `1` at `1`, invariant under inversion, between `0` and `1`, zero off the open
ball `{u | l u < ε}`, and `1/ε`-Lipschitz for translations on either side.
-/

open Set Function
open scoped Pointwise

namespace Submission.Obl.hs304_groupnorm_mixed_cutoff

variable {G : Type*} [Group G]

/-- The radial bump `u ↦ max 0 (1 - l u / ε)` of a group norm `l`. -/
noncomputable def radialBump (l : GroupNorm G) (ε : ℝ) (u : G) : ℝ :=
  max 0 (1 - l u / ε)

section Algebra

variable (l : GroupNorm G) {ε : ℝ}

lemma radialBump_nonneg (ε : ℝ) (u : G) : 0 ≤ radialBump l ε u :=
  le_max_left _ _

lemma radialBump_le_one (hε : 0 < ε) (u : G) : radialBump l ε u ≤ 1 := by
  have : 0 ≤ l u / ε := div_nonneg (apply_nonneg l u) hε.le
  exact max_le zero_le_one (by linarith)

@[simp] lemma radialBump_one (ε : ℝ) : radialBump l ε 1 = 1 := by
  simp [radialBump]

@[simp] lemma radialBump_inv (ε : ℝ) (u : G) : radialBump l ε u⁻¹ = radialBump l ε u := by
  simp [radialBump]

lemma radialBump_eq_zero (hε : 0 < ε) {u : G} (hu : ε ≤ l u) : radialBump l ε u = 0 := by
  have : 1 ≤ l u / ε := (one_le_div hε).2 hu
  exact max_eq_left (by linarith)

lemma lt_of_radialBump_ne_zero (hε : 0 < ε) {u : G} (hu : radialBump l ε u ≠ 0) : l u < ε :=
  lt_of_not_ge fun h => hu (radialBump_eq_zero l hε h)

lemma support_radialBump_subset (hε : 0 < ε) : support (radialBump l ε) ⊆ {u | l u < ε} :=
  fun _ hu => lt_of_radialBump_ne_zero l hε hu

/-- Balls of a group norm multiply into the ball of the summed radius. -/
lemma ball_mul_ball_subset (r s : ℝ) :
    {u : G | l u < r} * {u : G | l u < s} ⊆ {u : G | l u < r + s} := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact lt_of_le_of_lt (map_mul_le_add l x y) (add_lt_add hx hy)

lemma abs_radialBump_sub_le (hε : 0 < ε) (x y : G) :
    |radialBump l ε x - radialBump l ε y| ≤ |l x - l y| / ε := by
  unfold radialBump
  rw [max_comm 0, max_comm 0]
  calc |max (1 - l x / ε) 0 - max (1 - l y / ε) 0| ≤ |(1 - l x / ε) - (1 - l y / ε)| :=
        abs_max_sub_max_le_abs _ _ _
    _ = |l x - l y| / ε := by
        rw [show (1 - l x / ε) - (1 - l y / ε) = (l y - l x) / ε by ring, abs_div,
          abs_of_pos hε, abs_sub_comm]

/-- `|l (a * u) - l u| ≤ l a`. -/
lemma abs_map_mul_left_sub_le (a u : G) : |l (a * u) - l u| ≤ l a := by
  simpa using abs_sub_map_le_div l (a * u) u

/-- `|l (u * b) - l u| ≤ l b`. -/
lemma abs_map_mul_right_sub_le (u b : G) : |l (u * b) - l u| ≤ l b := by
  rw [abs_sub_le_iff]
  have h1 := map_mul_le_add l u b
  have h2 := map_mul_le_add l (u * b) b⁻¹
  simp only [mul_inv_cancel_right, map_inv_eq_map] at h2
  constructor <;> linarith

lemma abs_radialBump_mul_left_sub_le (hε : 0 < ε) (a u : G) :
    |radialBump l ε (a * u) - radialBump l ε u| ≤ l a / ε :=
  (abs_radialBump_sub_le l hε _ _).trans
    (div_le_div_of_nonneg_right (abs_map_mul_left_sub_le l a u) hε.le)

lemma abs_radialBump_mul_right_sub_le (hε : 0 < ε) (u b : G) :
    |radialBump l ε (u * b) - radialBump l ε u| ≤ l b / ε :=
  (abs_radialBump_sub_le l hε _ _).trans
    (div_le_div_of_nonneg_right (abs_map_mul_right_sub_le l u b) hε.le)

/-- On the ball `{l < ε}`, the doubled bump of radius `2 * ε` is at least `1`. -/
lemma one_le_two_mul_radialBump (hε : 0 < ε) {v : G} (hv : l v < ε) :
    1 ≤ 2 * radialBump l (2 * ε) v := by
  have h : l v / (2 * ε) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have : 1 - l v / (2 * ε) ≤ radialBump l (2 * ε) v := le_max_right _ _
  linarith

/-- A continuous majorant of the left difference of a bump, in place of the indicator function of
`B ∪ a⁻¹ * B` for the ball `B = {l < ε}`. -/
lemma abs_radialBump_mul_left_sub_le_majorant (hε : 0 < ε) (a v : G) :
    |radialBump l ε (a * v) - radialBump l ε v| ≤
      l a / ε * (2 * radialBump l (2 * ε) v + 2 * radialBump l (2 * ε) (a * v)) := by
  have hla : 0 ≤ l a / ε := div_nonneg (apply_nonneg l a) hε.le
  have h1 := radialBump_nonneg l (2 * ε) v
  have h2 := radialBump_nonneg l (2 * ε) (a * v)
  have hd := abs_radialBump_mul_left_sub_le l hε a v
  by_cases hv : l v < ε
  · have := one_le_two_mul_radialBump l hε hv
    nlinarith
  by_cases hav : l (a * v) < ε
  · have := one_le_two_mul_radialBump l hε hav
    nlinarith
  rw [radialBump_eq_zero l hε (not_lt.1 hv), radialBump_eq_zero l hε (not_lt.1 hav)]
  simp only [sub_self, abs_zero]
  positivity

end Algebra

section Topology

variable [TopologicalSpace G] (l : GroupNorm G) {ε : ℝ}

lemma continuous_radialBump (hl : Continuous (l : G → ℝ)) (ε : ℝ) :
    Continuous (radialBump l ε) :=
  continuous_const.max (continuous_const.sub (hl.div_const ε))

lemma tsupport_radialBump_subset (hl : Continuous (l : G → ℝ)) (hε : 0 < ε) :
    tsupport (radialBump l ε) ⊆ {u | l u ≤ ε} :=
  closure_minimal
    ((support_radialBump_subset l hε).trans fun u (hu : l u < ε) => show l u ≤ ε from hu.le)
    (isClosed_le hl continuous_const)

/-- The bump has compact support as soon as the closed ball `{l ≤ ε}` lies in a compact set. -/
lemma hasCompactSupport_radialBump (hl : Continuous (l : G → ℝ)) (hε : 0 < ε) {V : Set G}
    (hV : IsCompact V) (hsub : {u | l u ≤ ε} ⊆ V) : HasCompactSupport (radialBump l ε) :=
  hV.of_isClosed_subset (isClosed_tsupport _) ((tsupport_radialBump_subset l hl hε).trans hsub)

end Topology

end Submission.Obl.hs304_groupnorm_mixed_cutoff
