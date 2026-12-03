-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalAnchorColors.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalAnchorColors.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalTimeColors
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GroupedAnchors
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Rescaling

/-! The literal physical observation family after an exact nominal cut has
uniform separation at its new reference times. The precision, cut duration
and all time boxes remain exact; only a fixed palette is enlarged. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

theorem localTime_nominalLocalTime {sc : ℝ} (hsc : 0 < sc) (Cr c : ℝ) :
    localTime sc Cr (nominalLocalTime sc Cr c) = c := by
  dsimp [localTime, nominalLocalTime]
  field_simp
  ring

noncomputable def nominalBoxAnchor (ε t r Cr c : ℝ) : ℝ :=
  localTime (ε ^ r) Cr
    (TimeBoxes.center (TimeBoxes.exponent ε (t - r))
      (TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr c)))

/-- The new physical box midpoint and the old reference midpoint differ
by at most the ORIGINAL nominal time scale, uniformly over every anchor. -/
theorem nominal_anchor_shift_le {ε : ℝ} (hε : 0 < ε) (t r Cr : ℝ) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hcloc : nominalLocalTime (ε ^ r) Cr c ∈ Set.Icc (0 : ℝ) 1) :
    |nominalBoxAnchor ε t r Cr c -
      TimeBoxes.center (TimeBoxes.exponent ε t) (TimeBoxes.box (TimeBoxes.exponent ε t) c)| ≤
      ε ^ t := by
  let N := TimeBoxes.exponent ε (t - r)
  let q := nominalLocalTime (ε ^ r) Cr c
  have hsc : 0 < ε ^ r := Real.rpow_pos_of_pos hε r
  have hnew : |nominalBoxAnchor ε t r Cr c - c| ≤ (1 / 2 : ℝ) * ε ^ t := by
    have hd := TimeBoxes.dist_center_le N hcloc
    have heq : nominalBoxAnchor ε t r Cr c - c =
        ε ^ r * (TimeBoxes.center N (TimeBoxes.box N q) - q) := by
      dsimp [nominalBoxAnchor, localTime, N, q, nominalLocalTime]
      field_simp
      ring
    rw [heq, abs_mul, abs_of_pos hsc]
    calc
      _ ≤ ε ^ r * ((1 / 2 : ℝ) / (2 : ℝ) ^ N) := by
        apply mul_le_mul_of_nonneg_left _ hsc.le
        simpa only [abs_sub_comm] using hd
      _ = (1 / 2 : ℝ) * (ε ^ r / (2 : ℝ) ^ N) := by ring
      _ ≤ (1 / 2 : ℝ) * ε ^ t :=
        mul_le_mul_of_nonneg_left (TimeBoxes.nominal_width_le hε t r) (by norm_num)
  have hold : |c - TimeBoxes.center (TimeBoxes.exponent ε t)
      (TimeBoxes.box (TimeBoxes.exponent ε t) c)| ≤ (1 / 2 : ℝ) * ε ^ t := by
    calc
      _ ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ TimeBoxes.exponent ε t :=
        TimeBoxes.dist_center_le _ hc
      _ = (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ TimeBoxes.exponent ε t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (TimeBoxes.width_le hε t) (by norm_num)
  have htri := abs_sub_le (nominalBoxAnchor ε t r Cr c) c
    (TimeBoxes.center (TimeBoxes.exponent ε t) (TimeBoxes.box (TimeBoxes.exponent ε t) c))
  linarith

/-- The whole physical observation family has natural separation at its
new nominal box anchors with a palette depending ONLY on J. Neither the
number of local/original boxes nor the number of sites is a color. -/
theorem recolor_nominal_observations {n J : ℕ}
    (c : Fin n → ℝ) (W Y : Fin n → E2) (col : Fin n → Fin J)
    {ε t ρ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : 0 ≤ t) (hρ : 0 < ρ)
    (r Cr : ℝ) (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1)
    (hcloc : ∀ i, nominalLocalTime (ε ^ r) Cr (c i) ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ i j, i ≠ j → col i = col j →
      TimeBoxes.box (TimeBoxes.exponent ε t) (c i) =
        TimeBoxes.box (TimeBoxes.exponent ε t) (c j) →
      ρ ≤ ‖W i - W j‖ ∨ ε ^ t * ρ ≤
        ‖(Y i + (TimeBoxes.center (TimeBoxes.exponent ε t)
            (TimeBoxes.box (TimeBoxes.exponent ε t) (c i)) - c i) • W i) -
          (Y j + (TimeBoxes.center (TimeBoxes.exponent ε t)
            (TimeBoxes.box (TimeBoxes.exponent ε t) (c j)) - c j) • W j)‖) :
    ∃ g : Fin n → Fin (4 * (J * 104976 + 1)),
      ∀ i j, i ≠ j → g i = g j →
      TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr (c i)) =
        TimeBoxes.box (TimeBoxes.exponent ε (t - r)) (nominalLocalTime (ε ^ r) Cr (c j)) →
      ρ ≤ ‖W i - W j‖ ∨ ε ^ t * ρ ≤
        ‖(Y i + (nominalBoxAnchor ε t r Cr (c i) - c i) • W i) -
          (Y j + (nominalBoxAnchor ε t r Cr (c j) - c j) • W j)‖ := by
  classical
  let oldbox := fun i => TimeBoxes.box (TimeBoxes.exponent ε t) (c i)
  let newbox := fun i => TimeBoxes.box (TimeBoxes.exponent ε (t - r))
    (nominalLocalTime (ε ^ r) Cr (c i))
  let key := fun i => (oldbox i, newbox i)
  let oldref := fun i => Y i + (TimeBoxes.center (TimeBoxes.exponent ε t) (oldbox i) - c i) • W i
  let d : ℤ × ℤ → ℝ := fun k =>
    localTime (ε ^ r) Cr (TimeBoxes.center (TimeBoxes.exponent ε (t - r)) k.2) -
      TimeBoxes.center (TimeBoxes.exponent ε t) k.1
  have hd : ∀ k, (∃ i, key i = k) → |d k| * ρ ≤ ε ^ t * ρ := by
    intro k hk
    obtain ⟨i, rfl⟩ := hk
    exact mul_le_mul_of_nonneg_right (nominal_anchor_shift_le hε t r Cr (hc i) (hcloc i)) hρ.le
  obtain ⟨f, hf⟩ := recolor_grouped_anchor key d col W oldref hρ
    (mul_pos (Real.rpow_pos_of_pos hε t) hρ) hd
    (fun i j hij hkey hcol => hsep i j hij hcol (congrArg Prod.fst hkey))
  let g : Fin n → Fin (4 * (J * 104976 + 1)) := fun i =>
    ⟨nominalTimeColor (f i).val (oldbox i), nominalTimeColor_lt (f i).isLt (oldbox i)⟩
  refine ⟨g, ?_⟩
  intro i j hij hg hnew
  have hcolor := nominalTimeColor_eq (congrArg Fin.val hg)
  have hold : oldbox i = oldbox j :=
    nominal_local_box_recovers_old hε hε1 ht r Cr (hc i) (hc j) (hcloc i) (hcloc j)
      hnew hcolor.2
  have hkey : key i = key j := Prod.ext hold hnew
  have hff : f i = f j := Fin.ext hcolor.1
  have hh := hf i j hij hkey hff
  have heq (l : Fin n) : oldref l + d (key l) • W l =
      Y l + (nominalBoxAnchor ε t r Cr (c l) - c l) • W l := by
    dsimp [oldref, d, key, oldbox, newbox, nominalBoxAnchor]
    module
  simpa only [heq] using hh

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
