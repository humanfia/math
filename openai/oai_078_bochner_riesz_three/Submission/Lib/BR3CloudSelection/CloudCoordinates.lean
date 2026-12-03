-- Adapted from: here:o163
-- Own code of x0596, developed in Submission/Obl/br3_eps_regular_pin_chart/CloudCoordinates.lean.
import Submission.Lib.BR3CloudSelection.CloudLaws
import Submission.Lib.BR3Incidence

/-!
# Longitudinal laws of pin clouds and pencil fibers

A cloud inside a bounded-slope strip inherits its own spatial exponent in the
longitudinal coordinate. This is valid for every cloud before any mixing or
conditioning. The quantized chart estimate keeps both the chart scale and the
actual retained-mass cost explicit.
-/

namespace Submission.Lib.BR3CloudSelection

open Finset
open Submission.Lib.BR3Incidence (Plane plane_dist_le)

/-- Center on the line above longitudinal coordinate `z`. -/
noncomputable def lineCenter (a b z : ℝ) : Plane := WithLp.toLp 2 ![z, a * z + b]

/-- A longitudinal slice of a thin bounded-slope strip fits in a spatial ball. -/
theorem line_slice_dist_le {a b ρ R z : ℝ} {x : Plane}
    (ha : |a| ≤ 1) (hρR : ρ ≤ R)
    (hx : |x 1 - a * x 0 - b| ≤ ρ) (hz : |x 0 - z| ≤ R) :
    dist x (lineCenter a b z) ≤ 3 * R := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hz
  have hsecond : |x 1 - (a * z + b)| ≤ ρ + R := by
    calc
      _ = |(x 1 - a * x 0 - b) + a * (x 0 - z)| := by congr 1; ring
      _ ≤ |x 1 - a * x 0 - b| + |a * (x 0 - z)| := abs_add_le _ _
      _ ≤ ρ + 1 * R := by rw [abs_mul]; gcongr
      _ = ρ + R := by ring
  have hd := plane_dist_le x (lineCenter a b z)
  change dist x (lineCenter a b z) ≤ |x 0 - z| + |x 1 - (a * z + b)| at hd
  linarith

/-- The normalized ball bound on one cloud gives its own longitudinal
exponent. Radii above the original cutoff one are handled by total mass. -/
theorem line_cloud_coordinate_bound {ρ β C a b : ℝ} (hρ : 0 < ρ)
    (hβ : 0 ≤ β) (hC : 1 ≤ C) (Q : Finset Plane)
    (ha : |a| ≤ 1) (hinc : ∀ x ∈ Q, |x 1 - a * x 0 - b| ≤ ρ)
    (hnc : ∀ (z : Plane) (R : ℝ), ρ ≤ R → R ≤ 1 →
      ((Q.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ C * R ^ β * Q.card)
    (z R : ℝ) (hρR : ρ ≤ R) :
    ((Q.filter (fun x => |x 0 - z| ≤ R)).card : ℝ) ≤
      C * (3 * R) ^ β * Q.card := by
  have hR : 0 < R := hρ.trans_le hρR
  by_cases hR1 : 3 * R ≤ 1
  · have hsub : Q.filter (fun x => |x 0 - z| ≤ R) ⊆
        Q.filter (fun x => dist x (lineCenter a b z) ≤ 3 * R) := by
      intro x hx
      obtain ⟨hxQ, hxz⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxQ, line_slice_dist_le ha hρR (hinc x hxQ) hxz⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      (hnc (lineCenter a b z) (3 * R) (by linarith) hR1)
  · have hpow : 1 ≤ (3 * R) ^ β :=
      Real.one_le_rpow (le_of_not_ge hR1) hβ
    have hcoef : 1 ≤ C * (3 * R) ^ β :=
      hC.trans (le_mul_of_one_le_right (zero_le_one.trans hC) hpow)
    exact (Nat.cast_le.mpr (card_filter_le _ _)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hcoef)

/-- An approximate affine longitudinal chart preserves the exponent at every
radius above the quantization and original spatial cutoffs. -/
theorem quantized_line_cloud_bound {ρ β C a b lam c ε : ℝ}
    (hρ : 0 < ρ) (hβ : 0 ≤ β) (hC : 1 ≤ C) (hlam : 0 < lam)
    (Q : Finset Plane) (t : Plane → ℝ) (ha : |a| ≤ 1)
    (hinc : ∀ x ∈ Q, |x 1 - a * x 0 - b| ≤ ρ)
    (hnc : ∀ (z : Plane) (R : ℝ), ρ ≤ R → R ≤ 1 →
      ((Q.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ C * R ^ β * Q.card)
    (happrox : ∀ x ∈ Q, |lam * t x + c - x 0| ≤ ε)
    (z R : ℝ) (hρR : ρ ≤ lam * R) (hεR : ε ≤ lam * R) :
    ((Q.filter (fun x => |t x - z| ≤ R)).card : ℝ) ≤
      C * (6 * (lam * R)) ^ β * Q.card := by
  have hlamR : 0 < lam * R := hρ.trans_le hρR
  have hsub : Q.filter (fun x => |t x - z| ≤ R) ⊆
      Q.filter (fun x => |x 0 - (lam * z + c)| ≤ 2 * (lam * R)) := by
    intro x hx
    obtain ⟨hxQ, hxz⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxQ, ?_⟩
    calc
      _ = |-(lam * t x + c - x 0) + lam * (t x - z)| := by congr 1; ring
      _ ≤ |-(lam * t x + c - x 0)| + |lam * (t x - z)| := abs_add_le _ _
      _ = |lam * t x + c - x 0| + lam * |t x - z| := by rw [abs_neg, abs_mul, abs_of_pos hlam]
      _ ≤ ε + lam * R := add_le_add (happrox x hxQ)
        (mul_le_mul_of_nonneg_left hxz hlam.le)
      _ ≤ 2 * (lam * R) := by linarith
  calc
    _ ≤ ((Q.filter (fun x => |x 0 - (lam * z + c)| ≤ 2 * (lam * R))).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ C * (3 * (2 * (lam * R))) ^ β * Q.card :=
      line_cloud_coordinate_bound hρ hβ hC Q ha hinc hnc _ _ (by linarith)
    _ = _ := by ring_nf

/-- Actual retained and quantized cloud laws, in a common affine scale,
inherit the own spatial exponent with every mass loss charged. -/
theorem cloudPush_longitudinal_bound {L : Type*} [DecidableEq L]
    (W : Finset L) (Q S : L → Finset Plane) (w : L → ℝ)
    (t : L → Plane → ℝ) (a b c : L → ℝ)
    {ρ τ α β lam ε : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hτ : 0 ≤ τ) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hw : ∀ l ∈ W, 0 ≤ w l) (hSQ : ∀ l ∈ W, S l ⊆ Q l)
    (hM : 0 < cloudMass W S w)
    (hret : ρ ^ α * cloudMass W Q w ≤ cloudMass W S w)
    (ha : ∀ l ∈ W, |a l| ≤ 1)
    (hinc : ∀ l ∈ W, ∀ x ∈ Q l, |x 1 - a l * x 0 - b l| ≤ ρ)
    (hnc : ∀ l ∈ W, ∀ (z : Plane) (R : ℝ), ρ ≤ R → R ≤ 1 →
      (((Q l).filter (fun x => dist x z ≤ R)).card : ℝ) ≤
        ρ ^ (-τ) * R ^ β * (Q l).card)
    (happrox : ∀ l ∈ W, ∀ x ∈ Q l, |lam * t l x + c l - x 0| ≤ ε)
    (z R : ℝ) (hρR : ρ ≤ lam * R) (hεR : ε ≤ lam * R) :
    ∑ y ∈ (cloudSupport W S t).filter (fun y => |y - z| ≤ R),
      cloudPush W S w t y ≤ ρ ^ (-τ - α) * (6 * lam) ^ β * R ^ β := by
  have hC : 1 ≤ ρ ^ (-τ) := by
    rw [← Real.rpow_zero ρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  have hlamR : 0 < lam * R := hρ.trans_le hρR
  have hR : 0 < R := (mul_pos_iff_of_pos_left hlam).mp hlamR
  have h := cloudPush_event_rpow W Q S w t hw hSQ hρ
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 6 * (lam * R)) β)
    hM hret (fun y => |y - z| ≤ R) (by
      intro l hl
      exact quantized_line_cloud_bound hρ hβ hC hlam (Q l) (t l)
        (ha l hl) (hinc l hl) (hnc l hl) (happrox l hl) z R hρR hεR)
  convert h using 1
  rw [show 6 * (lam * R) = (6 * lam) * R by ring,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 6 * lam) hR.le]
  ring

end Submission.Lib.BR3CloudSelection
