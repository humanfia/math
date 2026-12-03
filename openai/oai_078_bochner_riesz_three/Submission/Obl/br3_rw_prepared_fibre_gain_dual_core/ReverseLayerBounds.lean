/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/ReverseLayerBounds.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, audited commit298af90d.
-- Existing source attributions are retained below.
import Mathlib

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

/-- Spend a previously chosen coefficient budget on any larger exponent
reserve, keeping the exact power on the right. -/
theorem coefficient_rpow_le {ρ C a x y : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hC : 0 ≤ C)
    (hbudget : C * ρ ^ a ≤ 1) (hreserve : a ≤ x - y) :
    C * ρ ^ x ≤ ρ ^ y := by
  have hh : C * ρ ^ (x - y) ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hreserve) hC).trans hbudget
  calc
    _ = (C * ρ ^ (x - y)) * ρ ^ y := by
      rw [mul_assoc, ← Real.rpow_add hρ, sub_add_cancel]
    _ ≤ 1 * ρ ^ y := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hρ.le y)
    _ = _ := one_mul _

/-- If a retained reverse layer has few vertices, its actual common
degree must be large relative to the original point population. -/
theorem reverse_layer_degree_lower {δ a A P m M W L r : ℝ}
    (hA : 0 < A) (hm : 0 < m) (hL : 0 < L) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hmass : δ ^ a * (P * m) ≤ (4 * A) * M * W)
    (hW : W ≤ L * m) (hcoefficient : (4 * A) * r * L ≤ δ ^ a) :
    r * P ≤ M := by
  have hfactor : 0 < (4 * A) * L * m := by positivity
  have hh : (r * P) * ((4 * A) * L * m) ≤ M * ((4 * A) * L * m) := by
    calc
      (r * P) * ((4 * A) * L * m) = ((4 * A) * r * L) * (P * m) := by ring
      _ ≤ δ ^ a * (P * m) := mul_le_mul_of_nonneg_right hcoefficient (mul_nonneg hP hm.le)
      _ ≤ (4 * A) * M * W := hmass
      _ ≤ (4 * A) * M * (L * m) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = M * ((4 * A) * L * m) := by ring
  exact le_of_mul_le_mul_right hh hfactor

/-- A reverse layer retaining enough original mass has many vertices
when all of its degrees have a sharp original-source upper bound. -/
theorem reverse_layer_card_lower {ρ δ a q t u A P m M W : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hP : 0 < P) (hm : 0 ≤ m) (hA : 0 < A)
    (hW : 0 ≤ W) (hM : 0 ≤ M)
    (hdegree : M ≤ 256 * ρ ^ (-a) * ρ ^ t * P)
    (hmass : δ ^ a * (P * m) ≤ (4 * A) * M * W)
    (hmany : ρ ^ (-q) ≤ m)
    (hcoefficient : (1024 * A) * ρ ^ (t - a) * δ ^ (-u) ≤ δ ^ a * ρ ^ (-q)) :
    δ ^ (-u) ≤ W := by
  have hKpos : 0 < (1024 * A) * ρ ^ (t - a) := by positivity
  have hpow : ρ ^ (-a) * ρ ^ t = ρ ^ (t - a) := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  have hupp : (4 * A) * M * W ≤ (1024 * A) * ρ ^ (t - a) * P * W := by
    calc
      _ ≤ (4 * A) * (256 * ρ ^ (-a) * ρ ^ t * P) * W := by gcongr
      _ = _ := by rw [← hpow]; ring
  have hmul : ((1024 * A) * ρ ^ (t - a) * δ ^ (-u)) * P ≤
      ((1024 * A) * ρ ^ (t - a) * W) * P := by
    calc
      _ ≤ (δ ^ a * ρ ^ (-q)) * P := mul_le_mul_of_nonneg_right hcoefficient hP.le
      _ = δ ^ a * (P * ρ ^ (-q)) := by ring
      _ ≤ δ ^ a * (P * m) := by gcongr
      _ ≤ (4 * A) * M * W := hmass
      _ ≤ _ := by convert hupp using 1 <;> ring
  have hmain := le_of_mul_le_mul_right hmul hP
  exact le_of_mul_le_mul_left hmain hKpos

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
