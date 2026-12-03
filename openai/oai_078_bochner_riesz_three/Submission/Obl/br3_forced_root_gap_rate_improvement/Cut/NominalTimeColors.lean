-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalTimeColors.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalTimeColors.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.TimeBoxes

/-! Exact nominal cut durations need not round the local clock. A fixed
four-color residue of the original time boxes recovers the original box
whenever two sites share a local box. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

namespace TimeBoxes

theorem same_box_close (N : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hbox : box N x = box N y) : |x - y| ≤ 1 / (2 : ℝ) ^ N := by
  obtain ⟨_, _, hxlo, hxhi⟩ := box_bounds N hx
  obtain ⟨_, _, hylo, hyhi⟩ := box_bounds N hy
  rw [← hbox] at hylo hyhi
  have hN : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  apply (le_div_iff₀ hN).mpr
  have habs : |x * (2 : ℝ) ^ N - y * (2 : ℝ) ^ N| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  simpa only [← sub_mul, abs_mul, abs_of_pos hN] using habs

/-- A distance of two box widths leaves fewer than four possible integer
index differences. A residue modulo four therefore recovers the exact box. -/
theorem box_eq_of_mod_four_of_close (N : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hclose : |x - y| ≤ 2 / (2 : ℝ) ^ N)
    (hmod : box N x % 4 = box N y % 4) : box N x = box N y := by
  obtain ⟨_, _, hxlo, hxhi⟩ := box_bounds N hx
  obtain ⟨_, _, hylo, hyhi⟩ := box_bounds N hy
  have hN : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have habs : |x * (2 : ℝ) ^ N - y * (2 : ℝ) ^ N| ≤ 2 := by
    rw [← sub_mul, abs_mul, abs_of_pos hN]
    exact (le_div_iff₀ hN).mp hclose
  have hrlo : (box N y : ℝ) - 3 ≤ (box N x : ℝ) := by
    have h := (abs_le.mp habs).1
    linarith
  have hrhi : (box N x : ℝ) ≤ (box N y : ℝ) + 3 := by
    have h := (abs_le.mp habs).2
    linarith
  have hlo : box N y - 3 ≤ box N x := by exact_mod_cast hrlo
  have hhi : box N x ≤ box N y + 3 := by exact_mod_cast hrhi
  omega

/-- Affine rescaling at the exact nominal scale preserves the upper
physical width bound. -/
theorem nominal_width_le {ε : ℝ} (hε : 0 < ε) (t r : ℝ) :
    ε ^ r / (2 : ℝ) ^ exponent ε (t - r) ≤ ε ^ t := by
  calc
    _ = ε ^ r * (1 / (2 : ℝ) ^ exponent ε (t - r)) := by ring
    _ ≤ ε ^ r * ε ^ (t - r) :=
      mul_le_mul_of_nonneg_left (width_le hε (t - r)) (Real.rpow_pos_of_pos hε r).le
    _ = ε ^ t := by rw [← Real.rpow_add hε]; congr 1; ring

/-- The physical width of a local nominal box is at most twice the old
fine-box width. Both rounding directions come from the ACCEPTED shared
time-box library. -/
theorem nominal_width_le_two_old {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ht : 0 ≤ t) (r : ℝ) :
    ε ^ r / (2 : ℝ) ^ exponent ε (t - r) ≤ 2 / (2 : ℝ) ^ exponent ε t := by
  have hcount := Submission.Lib.BR3PacketAssembly.TimeBoxes.box_count_bound hε hε1 ht
  have hproduct : (2 : ℝ) ^ exponent ε t * ε ^ t ≤ 2 := by
    calc
      _ ≤ (2 * ε ^ (-t)) * ε ^ t :=
        mul_le_mul_of_nonneg_right hcount (Real.rpow_pos_of_pos hε t).le
      _ = 2 := by rw [mul_assoc, ← Real.rpow_add hε]; simp
  have hold : ε ^ t ≤ 2 / (2 : ℝ) ^ exponent ε t := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ exponent ε t)).mpr
    simpa only [mul_comm] using hproduct
  exact (nominal_width_le hε t r).trans hold

end TimeBoxes

noncomputable def nominalLocalTime (sc Cr c : ℝ) : ℝ := (c - Cr) / sc + 1 / 2

theorem nominalLocalTime_sub {sc : ℝ} (hsc : 0 < sc) (Cr x y : ℝ) :
    x - y = sc * (nominalLocalTime sc Cr x - nominalLocalTime sc Cr y) := by
  dsimp [nominalLocalTime]
  field_simp
  ring

/-- Equal local boxes at the EXACT duration t-r and equal old-box residue
give equal original boxes. The anchor is arbitrary, so this works with a
contained nominal anchor as well as the actual dyadic midpoint. -/
theorem nominal_local_box_recovers_old {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ht : 0 ≤ t) (r Cr : ℝ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxloc : nominalLocalTime (ε ^ r) Cr x ∈ Set.Icc (0 : ℝ) 1)
    (hyloc : nominalLocalTime (ε ^ r) Cr y ∈ Set.Icc (0 : ℝ) 1)
    (hbox : TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr x) =
      TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr y))
    (hmod : TimeBoxes.box (TimeBoxes.exponent ε t) x % 4 =
      TimeBoxes.box (TimeBoxes.exponent ε t) y % 4) :
    TimeBoxes.box (TimeBoxes.exponent ε t) x = TimeBoxes.box (TimeBoxes.exponent ε t) y := by
  have hlocal := TimeBoxes.same_box_close _ hxloc hyloc hbox
  have hsc : 0 < ε ^ r := Real.rpow_pos_of_pos hε r
  apply TimeBoxes.box_eq_of_mod_four_of_close _ hx hy _ hmod
  calc
    |x - y| = ε ^ r * |nominalLocalTime (ε ^ r) Cr x - nominalLocalTime (ε ^ r) Cr y| := by
      rw [nominalLocalTime_sub hsc Cr x y, abs_mul, abs_of_pos hsc]
    _ ≤ ε ^ r * (1 / (2 : ℝ) ^ TimeBoxes.exponent ε (t - r)) :=
      mul_le_mul_of_nonneg_left hlocal hsc.le
    _ = ε ^ r / (2 : ℝ) ^ TimeBoxes.exponent ε (t - r) := by ring
    _ ≤ _ := TimeBoxes.nominal_width_le_two_old hε hε1 ht r

def nominalTimeColor (col : ℕ) (box : ℤ) : ℕ := 4 * col + (box % 4).toNat

theorem nominalTimeColor_lt {J col : ℕ} (hcol : col < J) (box : ℤ) :
    nominalTimeColor col box < 4 * J := by
  have hlo : 0 ≤ box % 4 := Int.emod_nonneg _ (by norm_num)
  have hhi : box % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  dsimp [nominalTimeColor]
  omega

theorem nominalTimeColor_eq {col col' : ℕ} {box box' : ℤ}
    (h : nominalTimeColor col box = nominalTimeColor col' box') :
    col = col' ∧ box % 4 = box' % 4 := by
  have hlo : 0 ≤ box % 4 := Int.emod_nonneg _ (by norm_num)
  have hhi : box % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  have hlo' : 0 ≤ box' % 4 := Int.emod_nonneg _ (by norm_num)
  have hhi' : box' % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  dsimp [nominalTimeColor] at h
  omega

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
