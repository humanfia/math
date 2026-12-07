-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalTimeMenu.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalTimeMenu.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalAnchorColors

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

namespace TimeBoxes

theorem old_width_le_two_nominal {ε t r : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hd : 0 ≤ t - r) :
    1 / (2 : ℝ) ^ exponent ε t ≤ 2 * (ε ^ r / (2 : ℝ) ^ exponent ε (t - r)) := by
  have h := nominal_width_le_two_old hε hε1 hd (-r)
  have harg : (t - r) - -r = t := by ring
  rw [harg] at h
  have hcancel : ε ^ r * ε ^ (-r) = 1 := by rw [← Real.rpow_add hε]; simp
  calc
    _ = (ε ^ r * ε ^ (-r)) / (2 : ℝ) ^ exponent ε t := by rw [hcancel]
    _ = ε ^ r * (ε ^ (-r) / (2 : ℝ) ^ exponent ε t) := by ring
    _ ≤ ε ^ r * (2 / (2 : ℝ) ^ exponent ε (t - r)) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hε r).le
    _ = _ := by ring

end TimeBoxes

/-- The converse box recovery also uses four residues. Thus at most four
new time labels are needed for any one original aperture time label. -/
theorem nominal_old_box_recovers_local {ε t r : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hd : 0 ≤ t - r) (Cr : ℝ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxloc : nominalLocalTime (ε ^ r) Cr x ∈ Set.Icc (0 : ℝ) 1)
    (hyloc : nominalLocalTime (ε ^ r) Cr y ∈ Set.Icc (0 : ℝ) 1)
    (hbox : TimeBoxes.box (TimeBoxes.exponent ε t) x = TimeBoxes.box (TimeBoxes.exponent ε t) y)
    (hmod : TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr x) % 4 =
      TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr y) % 4) :
    TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr x) =
      TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr y) := by
  have hsc : 0 < ε ^ r := Real.rpow_pos_of_pos hε r
  have hclose := TimeBoxes.same_box_close _ hx hy hbox
  have hwidth := TimeBoxes.old_width_le_two_nominal hε hε1 hd
  have hnear : |nominalLocalTime (ε ^ r) Cr x - nominalLocalTime (ε ^ r) Cr y| ≤
      2 / (2 : ℝ) ^ TimeBoxes.exponent ε (t - r) := by
    have hscaled : ε ^ r *
        |nominalLocalTime (ε ^ r) Cr x - nominalLocalTime (ε ^ r) Cr y| ≤
        2 * (ε ^ r / (2 : ℝ) ^ TimeBoxes.exponent ε (t - r)) := by
      calc
        _ = |x - y| := by rw [nominalLocalTime_sub hsc Cr x y, abs_mul, abs_of_pos hsc]
        _ ≤ _ := hclose.trans hwidth
    apply (mul_le_mul_iff_left₀ hsc).mp
    convert hscaled using 1 <;> ring
  exact TimeBoxes.box_eq_of_mod_four_of_close _ hxloc hyloc hnear hmod

def timeBoxResidue (k : ℤ) : Fin 4 :=
  ⟨(k % 4).toNat, by
    have hlo : 0 ≤ k % 4 := Int.emod_nonneg _ (by norm_num)
    have hhi : k % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
    omega⟩

theorem timeBoxResidue_eq {k l : ℤ} : timeBoxResidue k = timeBoxResidue l ↔ k % 4 = l % 4 := by
  constructor
  · intro h
    have hv : (k % 4).toNat = (l % 4).toNat := congrArg Fin.val h
    have hk : 0 ≤ k % 4 := Int.emod_nonneg _ (by norm_num)
    have hl : 0 ≤ l % 4 := Int.emod_nonneg _ (by norm_num)
    omega
  · intro h
    exact Fin.ext (by simpa only [timeBoxResidue, h])

def NominalTimeFeasible (ε t r Cr : ℝ) (oldbox : ℤ) (tag : Fin 4) (c : ℝ) : Prop :=
  c ∈ Set.Icc (0 : ℝ) 1 ∧ nominalLocalTime (ε ^ r) Cr c ∈ Set.Icc (0 : ℝ) 1 ∧
    TimeBoxes.box (TimeBoxes.exponent ε t) c = oldbox ∧
    timeBoxResidue (TimeBoxes.box (TimeBoxes.exponent ε (t - r))
      (nominalLocalTime (ε ^ r) Cr c)) = tag

/-- One new time label per original time label and residue, chosen from
geometric feasibility alone, BEFORE any observation family or law. -/
noncomputable def nominalNewBoxFor (ε t r Cr : ℝ) (oldbox : ℤ) (tag : Fin 4) : ℤ := by
  classical
  exact if h : ∃ c, NominalTimeFeasible ε t r Cr oldbox tag c then
    TimeBoxes.box (TimeBoxes.exponent ε (t - r))
      (nominalLocalTime (ε ^ r) Cr (Classical.choose h)) else 0

theorem nominalNewBoxFor_eq {ε t r : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 ≤ t - r)
    (Cr : ℝ) {oldbox : ℤ} {tag : Fin 4} {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hcloc : nominalLocalTime (ε ^ r) Cr c ∈ Set.Icc (0 : ℝ) 1)
    (hbox : TimeBoxes.box (TimeBoxes.exponent ε t) c = oldbox)
    (htag : timeBoxResidue (TimeBoxes.box (TimeBoxes.exponent ε (t - r))
      (nominalLocalTime (ε ^ r) Cr c)) = tag) :
    nominalNewBoxFor ε t r Cr oldbox tag =
      TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr c) := by
  classical
  have hex : ∃ q, NominalTimeFeasible ε t r Cr oldbox tag q := ⟨c, hc, hcloc, hbox, htag⟩
  rw [nominalNewBoxFor, dif_pos hex]
  have hw := Classical.choose_spec hex
  exact nominal_old_box_recovers_local hε hε1 hd Cr hw.1 hc hw.2.1 hcloc
    (hw.2.2.1.trans hbox.symm) (timeBoxResidue_eq.mp (hw.2.2.2.trans htag.symm))

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
