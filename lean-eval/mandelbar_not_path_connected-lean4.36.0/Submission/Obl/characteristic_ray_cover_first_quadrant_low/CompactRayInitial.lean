import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.CompactRayGrid
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.SmallPotentialInitial

-- v4.36 port: noncomputable section
noncomputable section


open Submission.Obl.attachment_periodic_access_height
open Submission.Obl.localized_attachment_simple_root

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low

def compactInitialRadius (k : ℕ) (i : Fin (k + 1)) : ℚ := 2 ^ (k + 1 + i.val)

def compactDisks_0 (k : ℕ) : CompactRayRow k := fun i j =>
  ⟨3 * compactInitialRadius k i / 2 * (traceUnit j).x,
    3 * compactInitialRadius k i / 2 * (traceUnit j).y,
    compactInitialRadius k i / 2 + 2 + 3 * compactInitialRadius k i / 2000⟩

def compactEndpoints_0 (k : ℕ) : CompactRayRow k := fun i j =>
  ⟨compactInitialRadius k i * (traceUnit j).x,
    compactInitialRadius k i * (traceUnit j).y,
    2 + compactInitialRadius k i / 1000⟩

lemma exp_compactGridTime (k i : ℕ) : Real.exp (compactGridTime k i) = 2 ^ (k + 1 + i) := by
  unfold compactGridTime
  rw [show ((k : ℝ) + 1 + (i : ℝ)) = ((k + 1 + i : ℕ) : ℝ) by norm_cast,
    Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem compactBounds_0 {k : ℕ} (hk : 2 ≤ k) {c : ℂ} (hc : c ∈ Mandelbar) : CompactTraceBounds k c 0 (compactDisks_0 k) (compactEndpoints_0 k) := by
  intro i j
  have hR : (8 : ℝ) ≤ compactInitialRadius k i := by
    dsimp [compactInitialRadius]
    push_cast
    calc
      (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
      _ ≤ 2 ^ (k + 1 + i.val) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hd : (compactDisks_0 k i j).center =
      ((3 * (compactInitialRadius k i : ℝ) / 2 : ℝ) : ℂ) * (traceUnit j).center := by
    apply Complex.ext <;> simp [compactDisks_0, RationalRayDisk.center]
  have he : (compactEndpoints_0 k i j).center =
      ((compactInitialRadius k i : ℝ) : ℂ) * (traceUnit j).center := by
    apply Complex.ext <;> simp [compactEndpoints_0, RationalRayDisk.center]
  constructor
  · intro t ht
    have hut : (compactInitialRadius k i : ℝ) ≤ Real.exp t ∧ Real.exp t ≤ 2 * compactInitialRadius k i := by
      have hl := Real.exp_le_exp.mpr ht.1
      have hh := Real.exp_le_exp.mpr ht.2
      rw [exp_compactGridTime] at hl hh
      dsimp [compactInitialRadius]
      push_cast
      constructor
      · exact hl
      · convert hh using 1
        rw [show k + 1 + (i.val + 1) = (k + 1 + i.val) + 1 by omega, pow_succ]
        ring
    have h := bpt_annular_disk_of_eight hc hR hut j
    rw [hd]
    simpa only [parameterTraceCurve, pow_zero, div_one, compactDisks_0,
      Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat] using h
  · have hut : Real.exp (compactGridTime k i.val) = (compactInitialRadius k i : ℝ) := by
      rw [exp_compactGridTime]
      simp [compactInitialRadius]
    have h := bpt_radial_disk_of_eight hc hR hut j
    rw [he]
    simpa only [parameterTraceCurve, pow_zero, div_one, compactEndpoints_0,
      Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using h


end Submission.Obl.characteristic_ray_cover_first_quadrant_low
