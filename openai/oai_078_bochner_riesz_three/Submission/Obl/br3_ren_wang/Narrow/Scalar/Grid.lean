-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Scalar/Grid.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Scalar/Grid.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Profiles
import Submission.Obl.br3_ren_wang.Narrow.OriginalProfiles

/-!
# Lipschitz extensions of one finite original profile

Own code of session x0827 (o209). For finite profiles `h, f` on `{0, …, n}` with
`FiniteOriginalProfiles s d ε (ε n) n h f`, the extensions `lipExt n 2 h` and `lipExt n 1 f`
are `2`- and `1`-Lipschitz on `ℝ`. The first equals `h j / n` at every grid point `j / n`; the
second lies within `ε` of `f j / n`. Every profile property then holds for the extensions up to
`O(1 / n + ε)`, which is what passes to a uniform limit.
-/

namespace Submission.Obl.br3_ren_wang.Narrow.Scalar

open Submission.Obl.br3_ren_wang.Narrow (FiniteOriginalProfiles)

section Floor

variable {n : ℕ}

theorem floor_grid_le {n : ℕ} {x : ℝ} (hx1 : x ≤ 1) (_hx0 : 0 ≤ x) : ⌊x * n⌋₊ ≤ n := by
  have : x * n ≤ n := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact Nat.floor_le_of_le (by simpa using this)

theorem floor_grid_close {n : ℕ} (hn : 0 < n) {x : ℝ} (hx0 : 0 ≤ x) :
    0 ≤ x - (⌊x * n⌋₊ : ℝ) / n ∧ x - (⌊x * n⌋₊ : ℝ) / n ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := Nat.floor_le (mul_nonneg hx0 hn'.le)
  have h2 := Nat.lt_floor_add_one (x * n)
  constructor
  · rw [sub_nonneg, div_le_iff₀ hn']; exact h1
  · have : x ≤ ((⌊x * n⌋₊ : ℝ) + 1) / n := by rw [le_div_iff₀ hn']; linarith
    have heq : ((⌊x * n⌋₊ : ℝ) + 1) / n = (⌊x * n⌋₊ : ℝ) / n + 1 / n := by ring
    linarith

end Floor

section Profile

variable {s d ε : ℝ} {n : ℕ} {h f : ℕ → ℝ}

theorem h_grid_lip (P : FiniteOriginalProfiles s d ε (ε * n) n h f) {i : ℕ} (hi : i ≤ n) :
    ∀ j ≤ n, h i - h j ≤ 2 * |(i : ℝ) - j| := by
  intro j hj
  rcases le_total j i with hji | hij
  · have := P.point_growth j i hji hi
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji))]
    exact this
  · have := P.point_mono i j hij hj
    have : (0 : ℝ) ≤ 2 * |(i : ℝ) - j| := by positivity
    linarith

theorem f_grid_lip (P : FiniteOriginalProfiles s d ε (ε * n) n h f) {i : ℕ} (hi : i ≤ n) :
    ∀ j ≤ n, f i - f j ≤ 1 * |(i : ℝ) - j| + ε * n := by
  intro j hj
  rcases le_total j i with hji | hij
  · have := P.pencil_growth j i hji hi
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji)), one_mul]
    exact this
  · have := P.pencil_mono i j hij hj
    have : (0 : ℝ) ≤ 1 * |(i : ℝ) - j| := by positivity
    have hε : 0 ≤ ε * n := by
      have h0 := P.point_lower 0 (Nat.zero_le n)
      have hz := P.point_zero
      simp only [Nat.cast_zero, mul_zero, zero_sub] at h0
      linarith
    linarith

theorem hExt_grid (P : FiniteOriginalProfiles s d ε (ε * n) n h f) (hn : 0 < n) {i : ℕ}
    (hi : i ≤ n) : lipExt n 2 h ((i : ℝ) / n) = h i / n :=
  lipExt_grid_eq hn h hi (h_grid_lip P hi)

theorem fExt_grid_lower (P : FiniteOriginalProfiles s d ε (ε * n) n h f) (hn : 0 < n) {i : ℕ}
    (hi : i ≤ n) : f i / n - ε ≤ lipExt n 1 f ((i : ℝ) / n) := by
  have := grid_le_lipExt hn (L := 1) (E := ε * n) f (f_grid_lip P hi)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have heq : (f i - ε * n) / n = f i / n - ε := by field_simp
  linarith

theorem fExt_grid_upper {i : ℕ} (hi : i ≤ n) : lipExt n 1 f ((i : ℝ) / n) ≤ f i / n :=
  lipExt_grid_le 1 f hi

/-- The extension of `h` is within `2 / n` of the grid value at `⌊x n⌋`. -/
theorem hExt_near (P : FiniteOriginalProfiles s d ε (ε * n) n h f) (hn : 0 < n) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |lipExt n 2 h x - h ⌊x * n⌋₊ / n| ≤ 2 / n := by
  have hi := floor_grid_le (n := n) hx1 hx0
  have hc := floor_grid_close hn hx0
  have hlip := abs_lipExt_sub_le n (by norm_num : (0 : ℝ) ≤ 2) h x ((⌊x * n⌋₊ : ℝ) / n)
  rw [hExt_grid P hn hi, abs_of_nonneg hc.1] at hlip
  calc _ ≤ 2 * (x - (⌊x * n⌋₊ : ℝ) / n) := hlip
    _ ≤ 2 * (1 / n) := by linarith [hc.2]
    _ = 2 / n := by ring

/-- The extension of `f` is within `1 / n + ε` of the grid value at `⌊x n⌋`. -/
theorem fExt_near (P : FiniteOriginalProfiles s d ε (ε * n) n h f) (hn : 0 < n) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |lipExt n 1 f x - f ⌊x * n⌋₊ / n| ≤ 1 / n + ε := by
  have hi := floor_grid_le (n := n) hx1 hx0
  have hc := floor_grid_close hn hx0
  have hlip := abs_lipExt_sub_le n (by norm_num : (0 : ℝ) ≤ 1) f x ((⌊x * n⌋₊ : ℝ) / n)
  rw [abs_of_nonneg hc.1, one_mul] at hlip
  have hlo := fExt_grid_lower P hn hi
  have hup := fExt_grid_upper (f := f) hi
  rw [abs_le] at hlip ⊢
  constructor <;> linarith [hc.2]

theorem eps_nonneg (P : FiniteOriginalProfiles s d ε (ε * n) n h f) (hn : 0 < n) : 0 ≤ ε := by
  have h1 := P.point_terminal
  have h0 := P.point_lower n le_rfl
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  nlinarith

end Profile

end Submission.Obl.br3_ren_wang.Narrow.Scalar
