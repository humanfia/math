import Submission.Obl.k4_raw_localized_native_systems.Window.ChartVelocity
import Submission.Obl.k4_raw_localized_native_systems.MinorFrameInverse

/-!
# Raw inverse earlier-frame bounds for a compatible pair

For a thin full-time chart (unit normal `n`, center `ctr + t vel`, normal
thickness `th`) and an earlier witness chart `e` whose minor normal is within
`θ` of `n` (up to sign), one common assigned line gives explicit bounds on the
inverse earlier frame applied to the full-time tangent, to the difference of
the full-time normal center speed and the earlier center speed, and to the
full-time normal:

* `‖Q⁻¹ (normalTangent n)‖ ≤ ‖longCol Q‖⁻¹ + 4 θ / minorWidth Q`,
* `‖Q⁻¹ (⟪n, vel⟫ n - u)‖ ≤ 2 κ 2^T + K (‖longCol Q‖⁻¹ + 4 θ / minorWidth Q)
   + 2 th · 4 / minorWidth Q`,
* `th ‖Q⁻¹ n‖ ≤ th · 4 / minorWidth Q`.

`raw_inverse_frame_hinv` turns these into the exact earlier-frame clause of the
raw witness certificate (the `hinv` hypothesis of `raw_support_of_family`).
-/

namespace Submission.Obl.k4_raw_localized_native_systems.Window

open MeasureTheory Set
open Submission.Obl.k4_finite_width_output_exclusion
open Pairing

noncomputable section

variable {p : Data} {k M D : ℕ} {W : Atlas p k} {κ r : ℝ} {e : Fin W.C}

theorem normalTangent_eq_tangentOfNormal (n : Plane) :
    normalTangent n = tangentOfNormal n := by
  ext i
  fin_cases i <;> simp [normalTangent, tangentOfNormal, rot90]

theorem inner_self_unit {n : Plane} (hn : ‖n‖ = 1) : inner ℝ n n = 1 := by
  rw [real_inner_self_eq_norm_sq, hn]; norm_num

/-- The normal velocity of a line in a full-time strip is within twice the
thickness of the normal center speed. -/
theorem strip_normal_speed {n ctr vel : Plane} {th : ℝ} (hn : ‖n‖ = 1) {l : Line}
    (h0 : |inner ℝ n (y l 0 - ctr - (0 : ℝ) • vel)| ≤ th)
    (h1 : |inner ℝ n (y l 1 - ctr - (1 : ℝ) • vel)| ≤ th) :
    |inner ℝ n (v l - (inner ℝ n vel) • n)| ≤ 2 * th := by
  have hv : v l = y l 1 - y l 0 := by
    ext i; fin_cases i <;> simp [v, y, x]
  have heq : inner ℝ n (v l - (inner ℝ n vel) • n) =
      inner ℝ n (y l 1 - ctr - (1 : ℝ) • vel) - inner ℝ n (y l 0 - ctr - (0 : ℝ) • vel) := by
    rw [hv]
    simp only [inner_sub_right, inner_smul_right, inner_self_unit hn, one_smul, zero_smul,
      sub_zero, mul_one]
    ring
  rw [heq]
  calc _ ≤ |inner ℝ n (y l 1 - ctr - (1 : ℝ) • vel)| +
        |inner ℝ n (y l 0 - ctr - (0 : ℝ) • vel)| := abs_sub _ _
    _ ≤ th + th := add_le_add h1 h0
    _ = 2 * th := by ring

/-- **Raw inverse earlier-frame bounds** for one compatible pair. -/
theorem raw_inverse_frame_bounds (hW : WChart p k W M D κ r e)
    {n vel ctr : Plane} {th θ K : ℝ} (hn : ‖n‖ = 1)
    (hangle : min ‖n - minorNormal (W.Q e)‖ ‖n + minorNormal (W.Q e)‖ ≤ θ)
    {l : Line} (hl : l ∈ W.A e) (hvl : ‖v l‖ ≤ K)
    (h0 : |inner ℝ n (y l 0 - ctr - (0 : ℝ) • vel)| ≤ th)
    (h1 : |inner ℝ n (y l 1 - ctr - (1 : ℝ) • vel)| ≤ th) :
    |(1 / (2 : ℝ) ^ W.T)⁻¹| + ‖Matrix.toEuclideanLin (W.Q e)⁻¹ (normalTangent n)‖ +
        ‖Matrix.toEuclideanLin (W.Q e)⁻¹ ((inner ℝ n vel) • n - W.u e)‖ ≤
      (2 : ℝ) ^ W.T + 2 * κ * (2 : ℝ) ^ W.T +
        (1 + K) * (‖longCol (W.Q e)‖⁻¹ + (4 * (minorWidth (W.Q e))⁻¹) * θ) +
        2 * th * (4 * (minorWidth (W.Q e))⁻¹) ∧
    th * ‖Matrix.toEuclideanLin (W.Q e)⁻¹ n‖ ≤ th * (4 * (minorWidth (W.Q e))⁻¹) := by
  have hQ : (W.Q e).det ≠ 0 := hW.det_ne
  have hth : 0 ≤ th := (abs_nonneg _).trans h0
  have htan := inverse_aligned_tangent hQ hangle
  have hcs := inverse_center_speed_le hQ hn hangle hvl (hW.velocity_inverse hl)
    (strip_normal_speed hn h0 h1) (β := inner ℝ n vel)
  have hninv : ‖Matrix.toEuclideanLin (W.Q e)⁻¹ n‖ ≤ 4 * (minorWidth (W.Q e))⁻¹ := by
    simpa only [hn, mul_one] using inverse_action_le_minor hQ n
  have hpow : |(1 / (2 : ℝ) ^ W.T)⁻¹| = (2 : ℝ) ^ W.T := by
    rw [one_div, inv_inv, abs_of_pos (by positivity)]
  refine ⟨?_, mul_le_mul_of_nonneg_left hninv hth⟩
  rw [hpow, normalTangent_eq_tangentOfNormal]
  have hK : 0 ≤ K := (norm_nonneg _).trans hvl
  have htan' : ‖Matrix.toEuclideanLin (W.Q e)⁻¹ (tangentOfNormal n)‖ ≤
      1 * (‖longCol (W.Q e)‖⁻¹ + (4 * (minorWidth (W.Q e))⁻¹) * θ) := by
    rw [one_mul]; exact htan
  linarith

/-- **The exact earlier-frame clause** of the raw witness certificate, from the
explicit bounds and numerical inequalities on the full-time thickness, the
earlier major-axis reciprocal and minor-width reciprocal. -/
theorem raw_inverse_frame_hinv (hW : WChart p k W M D κ r e)
    {n vel ctr : Plane} {th θ K L Minv N m s χ : ℝ} (hn : ‖n‖ = 1)
    (hangle : min ‖n - minorNormal (W.Q e)‖ ‖n + minorNormal (W.Q e)‖ ≤ θ)
    {l : Line} (hl : l ∈ W.A e) (hvl : ‖v l‖ ≤ K)
    (h0 : |inner ℝ n (y l 0 - ctr - (0 : ℝ) • vel)| ≤ th)
    (h1 : |inner ℝ n (y l 1 - ctr - (1 : ℝ) • vel)| ≤ th)
    (hL : ‖longCol (W.Q e)‖⁻¹ ≤ L) (hMinv : (minorWidth (W.Q e))⁻¹ ≤ Minv)
    (hbig : (2 : ℝ) ^ W.T + 2 * κ * (2 : ℝ) ^ W.T + (1 + K) * (L + 4 * Minv * θ) +
      8 * th * Minv ≤ N ^ (m - s + χ) / 8)
    (hsmall : 4 * th * Minv ≤ N ^ (-s + χ) / 8) :
    |(1 / (2 : ℝ) ^ W.T)⁻¹| + ‖Matrix.toEuclideanLin (W.Q e)⁻¹ (normalTangent n)‖ +
        ‖Matrix.toEuclideanLin (W.Q e)⁻¹ ((inner ℝ n vel) • n - W.u e)‖ ≤
      N ^ (m - s + χ) / 8 ∧
    th * ‖Matrix.toEuclideanLin (W.Q e)⁻¹ n‖ ≤ N ^ (-s + χ) / 8 := by
  obtain ⟨hb, hs⟩ := raw_inverse_frame_bounds hW hn hangle hl hvl h0 h1
  have hth : 0 ≤ th := (abs_nonneg _).trans h0
  have hK : 0 ≤ K := (norm_nonneg _).trans hvl
  have hθ : 0 ≤ θ := le_trans (le_min (norm_nonneg _) (norm_nonneg _)) hangle
  have hMw : 0 ≤ (minorWidth (W.Q e))⁻¹ := inv_nonneg.mpr (minorWidth_nonneg _)
  constructor
  · refine hb.trans (le_trans ?_ hbig)
    have h1' : (1 + K) * (‖longCol (W.Q e)‖⁻¹ + (4 * (minorWidth (W.Q e))⁻¹) * θ) ≤
        (1 + K) * (L + 4 * Minv * θ) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (4 * (minorWidth (W.Q e))⁻¹) * θ ≤ 4 * Minv * θ := by
        apply mul_le_mul_of_nonneg_right _ hθ; linarith
      linarith
    have h2' : 2 * th * (4 * (minorWidth (W.Q e))⁻¹) ≤ 8 * th * Minv := by
      have : th * (minorWidth (W.Q e))⁻¹ ≤ th * Minv := mul_le_mul_of_nonneg_left hMinv hth
      linarith
    linarith
  · refine hs.trans (le_trans ?_ hsmall)
    have : th * (minorWidth (W.Q e))⁻¹ ≤ th * Minv := mul_le_mul_of_nonneg_left hMinv hth
    linarith

end
end Submission.Obl.k4_raw_localized_native_systems.Window
