-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalGrid.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 8b0fb5a611fa38c8138231c10a10de661d992ab0, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalGrid.lean.
The packet model is the accepted o110 model via aliases.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.LocalizerGrid
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalObservations

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

/- The contained-anchor definition and four elementary clamping lemmas
below are adapted from this LOT tree, o111 session x0400, branch x0400,
commit 1f5d4b4f6b5e8d0ea64406f8d100bf0c7afcee93,
Submission/Obl/br3_critical_packet_repayment_chains/Accepted/TimeAnchor.lean.
That file attributes its earlier helper version through f1b9344.
The actual nominal grid and its physical coordinate bounds below are new. -/
namespace NominalAnchor

noncomputable def containedAnchor (s c : ℝ) : ℝ := max (s / 2) (min c (1 - s / 2))

theorem containedAnchor_mem {s : ℝ} (hs : s ≤ 1) (c : ℝ) :
    containedAnchor s c ∈ Set.Icc (s / 2) (1 - s / 2) := by
  refine ⟨le_max_left _ _, ?_⟩
  exact max_le (by linarith) (min_le_right _ _)

theorem containedAnchor_shift {s δ c : ℝ} (hs : s ≤ 1) (hδs : δ ≤ s)
    (hc : c ∈ Set.Icc (δ / 2) (1 - δ / 2)) :
    |containedAnchor s c - c| ≤ (s - δ) / 2 := by
  by_cases hlo : c ≤ s / 2
  · have hchi : c ≤ 1 - s / 2 := hlo.trans (by linarith)
    rw [containedAnchor, min_eq_left hchi, max_eq_left hlo, abs_of_nonneg (by linarith)]
    linarith [hc.1]
  · by_cases hhi : 1 - s / 2 ≤ c
    · rw [containedAnchor, min_eq_right hhi, max_eq_right (by linarith : s / 2 ≤ 1 - s / 2),
        abs_of_nonpos (by linarith)]
      linarith [hc.2]
    · have hclo : s / 2 ≤ c := (lt_of_not_ge hlo).le
      have hchi : c ≤ 1 - s / 2 := (lt_of_not_ge hhi).le
      rw [containedAnchor, min_eq_left hchi, max_eq_right hclo, sub_self, abs_zero]
      linarith

theorem time_mem_contained_interval {s δ c x : ℝ}
    (hs : s ≤ 1) (hδs : δ ≤ s) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hxc : |x - c| ≤ δ / 2) : |x - containedAnchor s c| ≤ s / 2 := by
  obtain ⟨hloX, hhiX⟩ := abs_le.mp hxc
  by_cases hlo : c ≤ s / 2
  · have hchi : c ≤ 1 - s / 2 := hlo.trans (by linarith)
    rw [containedAnchor, min_eq_left hchi, max_eq_left hlo]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith⟩
  · by_cases hhi : 1 - s / 2 ≤ c
    · rw [containedAnchor, min_eq_right hhi, max_eq_right (by linarith : s / 2 ≤ 1 - s / 2)]
      exact abs_le.mpr ⟨by linarith, by linarith [hx.2]⟩
    · have hclo : s / 2 ≤ c := (lt_of_not_ge hlo).le
      have hchi : c ≤ 1 - s / 2 := (lt_of_not_ge hhi).le
      rw [containedAnchor, min_eq_left hchi, max_eq_right hclo]
      exact hxc.trans (by linarith)

theorem normalized_time_mem {s δ c x : ℝ} (hs0 : 0 < s)
    (hs : s ≤ 1) (hδs : δ ≤ s) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hxc : |x - c| ≤ δ / 2) :
    nominalLocalTime s (containedAnchor s c) x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp (time_mem_contained_interval hs hδs hx hxc)
  have hlo' : -(1 / 2 : ℝ) ≤ (x - containedAnchor s c) / s :=
    (le_div_iff₀ hs0).mpr (by linarith)
  have hhi' : (x - containedAnchor s c) / s ≤ (1 / 2 : ℝ) :=
    (div_le_iff₀ hs0).mpr (by linarith)
  exact ⟨by dsimp [nominalLocalTime]; linarith, by dsimp [nominalLocalTime]; linarith⟩

end NominalAnchor

noncomputable def nominalGridAnchor (ε r : ℝ) (k : ℤ) : ℝ :=
  NominalAnchor.containedAnchor (ε ^ r) (TimeBoxes.center (TimeBoxes.exponent ε r) k)

noncomputable def nominalGridLocalizerLabel (ε r sv c : ℝ) (W Y : E2) : LocalizerGridLabel :=
  (TimeBoxes.box (TimeBoxes.exponent ε r) c, localizerGridIndex sv W,
    localizerGridIndex (ε ^ r * sv)
      (Y + (nominalGridAnchor ε r (TimeBoxes.box (TimeBoxes.exponent ε r) c) - c) • W))

noncomputable def nominalGridLocalizerPosition (ε r sv : ℝ) (j : LocalizerGridLabel) : E2 :=
  localizerGridOrigin (ε ^ r * sv) j.2.2

/-- Every occupied nominal grid center has an actual contained time
interval, and every assigned site has local time in[0,1], velocity norm<=2
and position norm<=3. The SAME anchor is used for the whole coarse box. -/
theorem nominalGridLocalizer_site_bounds {ε r sv c : ℝ}
    (he : 0 < ε) (he1 : ε ≤ 1) (hr : 0 ≤ r) (hsv : 0 < sv)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (W Y : E2) :
    let j := nominalGridLocalizerLabel ε r sv c W Y
    let Cr := nominalGridAnchor ε r j.1
    Cr ∈ Set.Icc (ε ^ r / 2) (1 - ε ^ r / 2) ∧
    nominalLocalTime (ε ^ r) Cr c ∈ Set.Icc (0 : ℝ) 1 ∧
    ‖nominalLocalVelocity sv (gridLocalizerVelocity sv j) W‖ ≤ 2 ∧
    ‖nominalLocalPosition sv (ε ^ r) Cr (gridLocalizerVelocity sv j)
      (nominalGridLocalizerPosition ε r sv j) c Y‖ ≤ 3 := by
  let j := nominalGridLocalizerLabel ε r sv c W Y
  let Cr := nominalGridAnchor ε r j.1
  have hsc : 0 < ε ^ r := Real.rpow_pos_of_pos he r
  have hsc1 : ε ^ r ≤ 1 := Real.rpow_le_one he.le he1 hr
  have hwidth : gridTimeScale (TimeBoxes.exponent ε r) ≤ ε ^ r := TimeBoxes.width_le he r
  have htime : |c - TimeBoxes.center (TimeBoxes.exponent ε r) (TimeBoxes.box (TimeBoxes.exponent ε r) c)| ≤
      gridTimeScale (TimeBoxes.exponent ε r) / 2 := by
    simpa only [gridTimeScale, div_div, one_mul, div_mul_eq_mul_div, mul_comm] using
      TimeBoxes.dist_center_le (TimeBoxes.exponent ε r) hc
  have hanchor : Cr ∈ Set.Icc (ε ^ r / 2) (1 - ε ^ r / 2) :=
    NominalAnchor.containedAnchor_mem hsc1 _
  have hlocal : nominalLocalTime (ε ^ r) Cr c ∈ Set.Icc (0 : ℝ) 1 :=
    NominalAnchor.normalized_time_mem hsc hsc1 hwidth hc htime
  have hdist : |c - Cr| ≤ ε ^ r / 2 :=
    NominalAnchor.time_mem_contained_interval hsc1 hwidth hc htime
  have hV : ‖W - gridLocalizerVelocity sv j‖ ≤ 2 * sv := localizerGridOrigin_close hsv W
  have hX : ‖Y + (Cr - c) • W - nominalGridLocalizerPosition ε r sv j‖ ≤ 2 * (ε ^ r * sv) :=
    localizerGridOrigin_close (mul_pos hsc hsv) _
  have heq : Y - nominalGridLocalizerPosition ε r sv j - (c - Cr) • gridLocalizerVelocity sv j =
      (Y + (Cr - c) • W - nominalGridLocalizerPosition ε r sv j) +
        (c - Cr) • (W - gridLocalizerVelocity sv j) := by module
  have hres : ‖Y - nominalGridLocalizerPosition ε r sv j - (c - Cr) • gridLocalizerVelocity sv j‖ ≤
      3 * (ε ^ r * sv) := by
    rw [heq]
    calc
      _ ≤ ‖Y + (Cr - c) • W - nominalGridLocalizerPosition ε r sv j‖ +
          ‖(c - Cr) • (W - gridLocalizerVelocity sv j)‖ := norm_add_le _ _
      _ ≤ 2 * (ε ^ r * sv) + (ε ^ r / 2) * (2 * sv) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add hX (mul_le_mul hdist hV (norm_nonneg _) (by positivity))
      _ = _ := by ring
  refine ⟨hanchor, hlocal, ?_, ?_⟩
  · dsimp [nominalLocalVelocity]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsv, inv_mul_le_iff₀ hsv]
    simpa only [mul_comm] using hV
  · dsimp [nominalLocalPosition]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (mul_pos hsc hsv),
      inv_mul_le_iff₀ (mul_pos hsc hsv)]
    simpa only [mul_comm] using hres

theorem nominalGridLocalizers_separated {ε r sv : ℝ} (he : 0 < ε) (hsv : 0 < sv)
    {j j' : LocalizerGridLabel} (hne : j ≠ j') (htime : j.1 = j'.1) :
    sv ≤ ‖gridLocalizerVelocity sv j - gridLocalizerVelocity sv j'‖ ∨
    ε ^ r * sv ≤ ‖nominalGridLocalizerPosition ε r sv j - nominalGridLocalizerPosition ε r sv j'‖ := by
  by_cases hvel : j.2.1 = j'.2.1
  · have hpos : j.2.2 ≠ j'.2.2 := fun hpos => hne (Prod.ext htime (Prod.ext hvel hpos))
    exact Or.inr (localizerGridOrigin_separated (mul_pos (Real.rpow_pos_of_pos he r) hsv) hpos)
  · exact Or.inl (localizerGridOrigin_separated hsv hvel)

noncomputable def occupiedNominalGridLocalizers {m : ℕ} (ε r sv : ℝ)
    (c : Fin m → ℝ) (W Y : Fin m → E2) : Finset LocalizerGridLabel := by
  classical
  exact Finset.univ.image (fun O => nominalGridLocalizerLabel ε r sv (c O) (W O) (Y O))

theorem mem_occupiedNominalGridLocalizers {m : ℕ} (ε r sv : ℝ)
    (c : Fin m → ℝ) (W Y : Fin m → E2) (O : Fin m) :
    nominalGridLocalizerLabel ε r sv (c O) (W O) (Y O) ∈ occupiedNominalGridLocalizers ε r sv c W Y := by
  classical
  exact Finset.mem_image.mpr ⟨O, Finset.mem_univ O, rfl⟩

theorem nominalGridLocalizer_anchor_shift {ε r c : ℝ}
    (he : 0 < ε) (he1 : ε ≤ 1) (hr : 0 ≤ r) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    |nominalGridAnchor ε r (TimeBoxes.box (TimeBoxes.exponent ε r) c) -
      TimeBoxes.center (TimeBoxes.exponent ε r) (TimeBoxes.box (TimeBoxes.exponent ε r) c)| ≤
      (ε ^ r - gridTimeScale (TimeBoxes.exponent ε r)) / 2 :=
  NominalAnchor.containedAnchor_shift (Real.rpow_le_one he.le he1 hr) (TimeBoxes.width_le he r)
    (gridLocalizer_anchor_contained (TimeBoxes.exponent ε r) hc)

/-- Every occupied nominal localizer center stays in a fixed bounded
region, independently of the precision and population. -/
theorem occupiedNominalGridLocalizers_centers_bounded {m : ℕ}
    {ε r sv R : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (hr : 0 ≤ r)
    (hsv : 0 < sv) (hsv1 : sv ≤ 1)
    (c : Fin m → ℝ) (W Y : Fin m → E2)
    (hsite : ∀ O, c O ∈ Set.Icc (0 : ℝ) 1 ∧ ‖W O‖ ≤ R ∧ ‖Y O‖ ≤ R)
    (j : LocalizerGridLabel) (hj : j ∈ occupiedNominalGridLocalizers ε r sv c W Y) :
    ‖gridLocalizerVelocity sv j‖ ≤ 2 * R + 2 ∧
    ‖nominalGridLocalizerPosition ε r sv j‖ ≤ 2 * R + 2 := by
  classical
  obtain ⟨O, _, rfl⟩ := Finset.mem_image.mp hj
  let j := nominalGridLocalizerLabel ε r sv (c O) (W O) (Y O)
  let Cr := nominalGridAnchor ε r j.1
  have hsc : 0 < ε ^ r := Real.rpow_pos_of_pos he r
  have hsc1 : ε ^ r ≤ 1 := Real.rpow_le_one he.le he1 hr
  have hCr : Cr ∈ Set.Icc (0 : ℝ) 1 := by
    have h := (nominalGridLocalizer_site_bounds he he1 hr hsv (hsite O).1 (W O) (Y O)).1
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hd : |Cr - c O| ≤ 1 := abs_le.mpr
    ⟨by linarith [(hsite O).1.1, (hsite O).1.2, hCr.1, hCr.2],
      by linarith [(hsite O).1.1, (hsite O).1.2, hCr.1, hCr.2]⟩
  have hP : ‖Y O + (Cr - c O) • W O‖ ≤ 2 * R := by
    calc
      _ ≤ ‖Y O‖ + ‖(Cr - c O) • W O‖ := norm_add_le _ _
      _ = ‖Y O‖ + |Cr - c O| * ‖W O‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ R + 1 * R := add_le_add (hsite O).2.2
        (mul_le_mul hd (hsite O).2.1 (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  have hmesh : ε ^ r * sv ≤ 1 := mul_le_one₀ hsc1 hsv.le hsv1
  have hV : ‖W O - gridLocalizerVelocity sv j‖ ≤ 2 * sv := localizerGridOrigin_close hsv _
  have hX : ‖Y O + (Cr - c O) • W O - nominalGridLocalizerPosition ε r sv j‖ ≤
      2 * (ε ^ r * sv) := localizerGridOrigin_close (mul_pos hsc hsv) _
  constructor
  · have htri : ‖gridLocalizerVelocity sv j‖ ≤ ‖W O‖ + ‖W O - gridLocalizerVelocity sv j‖ := by
      calc
        _ = ‖W O - (W O - gridLocalizerVelocity sv j)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    linarith only [htri, hV, hsv1, (hsite O).2.1, norm_nonneg (W O)]
  · have htri : ‖nominalGridLocalizerPosition ε r sv j‖ ≤ ‖Y O + (Cr - c O) • W O‖ +
        ‖Y O + (Cr - c O) • W O - nominalGridLocalizerPosition ε r sv j‖ := by
      calc
        _ = ‖(Y O + (Cr - c O) • W O) -
            ((Y O + (Cr - c O) • W O) - nominalGridLocalizerPosition ε r sv j)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    linarith only [htri, hX, hP, hmesh]

/-- The STRICT lower-width comparison keeps clamped nominal anchors
strictly inside their dyadic cells, including the first and last cells. -/
theorem nominal_scale_lt_two_grid {ε r : ℝ}
    (he : 0 < ε) (he1 : ε ≤ 1) (hr : 0 ≤ r) :
    ε ^ r < 2 * gridTimeScale (TimeBoxes.exponent ε r) := by
  have hlogb : 0 ≤ Real.logb 2 (1 / ε) := by
    apply Real.logb_nonneg (by norm_num)
    exact (one_le_div he).mpr he1
  have hceil : (TimeBoxes.exponent ε r : ℝ) < r * Real.logb 2 (1 / ε) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hr hlogb)
  have hbase : (2 : ℝ) ^ (r * Real.logb 2 (1 / ε)) = ε ^ (-r) := by
    rw [mul_comm r (Real.logb 2 (1 / ε)), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
        (one_div_pos.mpr he), one_div, Real.inv_rpow he.le, Real.rpow_neg he.le]
  have hcount : (2 : ℝ) ^ TimeBoxes.exponent ε r < 2 * ε ^ (-r) := by
    calc
      _ = (2 : ℝ) ^ (TimeBoxes.exponent ε r : ℝ) := (Real.rpow_natCast _ _).symm
      _ < (2 : ℝ) ^ (r * Real.logb 2 (1 / ε) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hceil
      _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one, hbase]; ring
  have hproduct : (2 : ℝ) ^ TimeBoxes.exponent ε r * ε ^ r < 2 := by
    calc
      _ < (2 * ε ^ (-r)) * ε ^ r := mul_lt_mul_of_pos_right hcount (Real.rpow_pos_of_pos he r)
      _ = 2 := by rw [mul_assoc, ← Real.rpow_add he]; simp
  apply (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 ^ TimeBoxes.exponent ε r)).mp
  calc
    _ < 2 := hproduct
    _ = _ := by dsimp [gridTimeScale]; field_simp

/-- A contained nominal anchor remains in the ORIGINAL coarse time box.
Thus the earlier observation mixture can reuse that exact time label. -/
theorem nominalGridLocalizer_anchor_box {ε r c : ℝ}
    (he : 0 < ε) (he1 : ε ≤ 1) (hr : 0 ≤ r) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    TimeBoxes.box (TimeBoxes.exponent ε r)
      (nominalGridAnchor ε r (TimeBoxes.box (TimeBoxes.exponent ε r) c)) =
        TimeBoxes.box (TimeBoxes.exponent ε r) c := by
  let N := TimeBoxes.exponent ε r
  let k := TimeBoxes.box N c
  let Cr := nominalGridAnchor ε r k
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  have hshift : |Cr - TimeBoxes.center N k| < gridTimeScale N / 2 :=
    (nominalGridLocalizer_anchor_shift he he1 hr hc).trans_lt
      (by linarith only [nominal_scale_lt_two_grid he he1 hr])
  have hcenter : TimeBoxes.center N k * (2 : ℝ) ^ N = (k : ℝ) + 1 / 2 := by
    dsimp [TimeBoxes.center, Submission.Lib.BR3PacketAssembly.TimeBoxes.center]
    field_simp
  have hscaled : |Cr * (2 : ℝ) ^ N - ((k : ℝ) + 1 / 2)| < 1 / 2 := by
    rw [← hcenter, ← sub_mul, abs_mul, abs_of_pos hN]
    calc
      _ < gridTimeScale N / 2 * (2 : ℝ) ^ N := mul_lt_mul_of_pos_right hshift hN
      _ = _ := by dsimp [gridTimeScale]; field_simp
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hscaled
  have hfloor : ⌊Cr * (2 : ℝ) ^ N⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hk := (TimeBoxes.box_bounds N hc).2.1
  change min ⌊Cr * (2 : ℝ) ^ N⌋ ((2 : ℤ) ^ N - 1) = k
  rw [hfloor, min_eq_left (by dsimp [k]; omega)]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
