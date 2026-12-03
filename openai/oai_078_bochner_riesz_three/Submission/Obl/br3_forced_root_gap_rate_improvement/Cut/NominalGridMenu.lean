-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalGridMenu.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 8b0fb5a611fa38c8138231c10a10de661d992ab0, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalGridMenu.lean.
The packet model is the accepted o110 model via aliases.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalGrid

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

noncomputable def localizerGridMenu (s : ℝ) (z : E2) : Finset (ℤ × ℤ) :=
  Submission.Obl.br3_fixed_shape_cap_standardization.gridMenu s (planeComplex z)

theorem localizerGridMenu_card (s : ℝ) (z : E2) : (localizerGridMenu s z).card = 121 :=
  Submission.Obl.br3_fixed_shape_cap_standardization.gridMenu_card s (planeComplex z)

theorem localizerGridIndex_mem_menu {s : ℝ} (hs : 0 < s) {v z : E2}
    (h : ‖v - z‖ ≤ 4 * s) : localizerGridIndex s v ∈ localizerGridMenu s z := by
  apply Submission.Obl.br3_fixed_shape_cap_standardization.gridIndex_mem_menu hs
  simpa only [← map_sub, planeComplex_norm] using h

theorem inRect_norm_le {U : E2 →ₗᵢ[ℝ] E2} {v z : E2} {B A : ℝ}
    (h : InRect U z B A v) : ‖v - z‖ ≤ B + A := by
  obtain ⟨r, hr, hrect⟩ := exists_complex_rectangle_frame U
  have hh := Submission.Obl.br3_fixed_shape_cap_standardization.rectangle_norm_le hr
    ((hrect v z B A).mp h)
  simpa only [← map_sub, planeComplex_norm] using hh

noncomputable def nominalApertureTimeMenu (ε t r : ℝ) (k : ℤ) : Finset ℤ :=
  let j := ⌊TimeBoxes.center (TimeBoxes.exponent ε t) k * (2 : ℝ) ^ TimeBoxes.exponent ε r⌋
  Finset.Icc (j - 3) (j + 3)

theorem nominalApertureTimeMenu_card (ε t r : ℝ) (k : ℤ) :
    (nominalApertureTimeMenu ε t r k).card = 7 := by
  simp only [nominalApertureTimeMenu, Int.card_Icc]
  omega

theorem fine_aperture_center_close {ε t r c : ℝ} (he : 0 < ε) (he1 : ε ≤ 1)
    (hrt : r ≤ t) (hc : c ∈ Set.Icc (0 : ℝ) 1) {k : ℤ}
    (hbox : TimeBoxes.box (TimeBoxes.exponent ε t) c = k) :
    |c - TimeBoxes.center (TimeBoxes.exponent ε t) k| ≤ ε ^ r / 2 := by
  rw [← hbox]
  calc
    _ ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ TimeBoxes.exponent ε t := TimeBoxes.dist_center_le _ hc
    _ = (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ TimeBoxes.exponent ε t) := by ring
    _ ≤ (1 / 2 : ℝ) * ε ^ t := mul_le_mul_of_nonneg_left (TimeBoxes.width_le he t) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ε ^ r := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge he he1 hrt) (by norm_num)
    _ = _ := by ring

theorem coarse_box_mem_nominalApertureTimeMenu {ε t r c : ℝ}
    (he : 0 < ε) (he1 : ε ≤ 1) (hr : 0 ≤ r) (hrt : r ≤ t)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) {k : ℤ}
    (hbox : TimeBoxes.box (TimeBoxes.exponent ε t) c = k) :
    TimeBoxes.box (TimeBoxes.exponent ε r) c ∈ nominalApertureTimeMenu ε t r k := by
  let N := TimeBoxes.exponent ε r
  let C := TimeBoxes.center (TimeBoxes.exponent ε t) k
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  have hprod : ε ^ r * (2 : ℝ) ^ N < 2 := by
    have hh := mul_lt_mul_of_pos_right (nominal_scale_lt_two_grid he he1 hr) hN
    simpa [N, gridTimeScale, mul_assoc] using hh
  have hdist : |c - C| ≤ ε ^ r / 2 := fine_aperture_center_close he he1 hrt hc hbox
  have hscaled : |c * (2 : ℝ) ^ N - C * (2 : ℝ) ^ N| ≤ 1 := by
    rw [← sub_mul, abs_mul, abs_of_pos hN]
    calc
      _ ≤ ε ^ r / 2 * (2 : ℝ) ^ N := mul_le_mul_of_nonneg_right hdist hN.le
      _ ≤ 1 := by nlinarith only [hprod]
  obtain ⟨_, _, hlo, hhi⟩ := TimeBoxes.box_bounds N hc
  have hfloorlo := Int.floor_le (C * (2 : ℝ) ^ N)
  have hfloorhi := Int.lt_floor_add_one (C * (2 : ℝ) ^ N)
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hscaled
  have hklo : ⌊C * (2 : ℝ) ^ N⌋ - 3 ≤ TimeBoxes.box N c := by
    exact_mod_cast (show (⌊C * (2 : ℝ) ^ N⌋ : ℝ) - 3 ≤ (TimeBoxes.box N c : ℝ) by linarith)
  have hkhi : TimeBoxes.box N c ≤ ⌊C * (2 : ℝ) ^ N⌋ + 3 := by
    exact_mod_cast (show (TimeBoxes.box N c : ℝ) ≤ (⌊C * (2 : ℝ) ^ N⌋ : ℝ) + 3 by linarith)
  exact Finset.mem_Icc.mpr ⟨hklo, hkhi⟩

theorem nominalGridAnchor_dist {ε r c : ℝ} (he : 0 < ε) (he1 : ε ≤ 1)
    (hr : 0 ≤ r) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    |c - nominalGridAnchor ε r (TimeBoxes.box (TimeBoxes.exponent ε r) c)| ≤ ε ^ r / 2 := by
  apply NominalAnchor.time_mem_contained_interval (Real.rpow_le_one he.le he1 hr)
    (TimeBoxes.width_le he r) hc
  simpa only [gridTimeScale, div_div, one_mul, div_mul_eq_mul_div, mul_comm] using
    TimeBoxes.dist_center_le (TimeBoxes.exponent ε r) hc

/-- A literal list of localizer labels for each aperture. Its centers may
depend on the aperture and the seven candidate coarse time boxes, but its
cardinality is absolute and independent of the observation population. -/
noncomputable def nominalApertureLocalizerMenu (ε t r bstar : ℝ) (D : Aperture) :
    Finset LocalizerGridLabel := by
  classical
  exact (nominalApertureTimeMenu ε t r D.k).biUnion fun k => {k} ×ˢ
    (localizerGridMenu (ε ^ bstar) D.z ×ˢ localizerGridMenu (ε ^ r * ε ^ bstar)
      (D.w + (nominalGridAnchor ε r k - TimeBoxes.center (TimeBoxes.exponent ε t) D.k) • D.z))

theorem nominalApertureLocalizerMenu_card (ε t r bstar : ℝ) (D : Aperture) :
    (nominalApertureLocalizerMenu ε t r bstar D).card ≤ 102487 := by
  classical
  unfold nominalApertureLocalizerMenu
  calc
    _ ≤ ∑ k ∈ nominalApertureTimeMenu ε t r D.k, ({k} ×ˢ
        (localizerGridMenu (ε ^ bstar) D.z ×ˢ localizerGridMenu (ε ^ r * ε ^ bstar)
          (D.w + (nominalGridAnchor ε r k - TimeBoxes.center (TimeBoxes.exponent ε t) D.k) • D.z))).card :=
      Finset.card_biUnion_le
    _ = 102487 := by simp only [Finset.card_product, Finset.card_singleton, localizerGridMenu_card,
        Finset.sum_const, nominalApertureTimeMenu_card]; norm_num

/-- Actual aperture compatibility puts its occupied nominal localizer in
the fixed menu. The proof uses the real reference-anchor shear; no list or
entropy bound is assumed. -/
theorem nominalGridLocalizer_mem_apertureMenu {ε t r bstar c : ℝ}
    (he : 0 < ε) (he1 : ε ≤ 1) (hr : 0 ≤ r) (hrt : r ≤ t)
    (D : Aperture) (hb : bstar ≤ D.b) (hba : D.b ≤ D.a)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (W Y : E2)
    (hbox : TimeBoxes.box (TimeBoxes.exponent ε t) c = D.k)
    (hv : InRect D.U D.z (ε ^ D.b) (ε ^ D.a) W)
    (hp : InRect D.U D.w (ε ^ (D.b + t)) (ε ^ (D.a + t))
      (Y + (TimeBoxes.center (TimeBoxes.exponent ε t) D.k - c) • W)) :
    nominalGridLocalizerLabel ε r (ε ^ bstar) c W Y ∈
      nominalApertureLocalizerMenu ε t r bstar D := by
  classical
  let k := TimeBoxes.box (TimeBoxes.exponent ε r) c
  let Cr := nominalGridAnchor ε r k
  let Cf := TimeBoxes.center (TimeBoxes.exponent ε t) D.k
  have hsv : 0 < ε ^ bstar := Real.rpow_pos_of_pos he _
  have hsc : 0 < ε ^ r := Real.rpow_pos_of_pos he _
  have hvel : ‖W - D.z‖ ≤ 2 * ε ^ bstar := by
    have h := inRect_norm_le hv
    have h1 := Real.rpow_le_rpow_of_exponent_ge he he1 hb
    have h2 := Real.rpow_le_rpow_of_exponent_ge he he1 (hb.trans hba)
    linarith only [h, h1, h2]
  have hpos : ‖Y + (Cf - c) • W - D.w‖ ≤ 2 * (ε ^ r * ε ^ bstar) := by
    have h := inRect_norm_le hp
    have h1 : ε ^ (D.b + t) ≤ ε ^ r * ε ^ bstar := by
      rw [← Real.rpow_add he]
      exact Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith only [hb, hrt])
    have h2 : ε ^ (D.a + t) ≤ ε ^ r * ε ^ bstar := by
      rw [← Real.rpow_add he]
      exact Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith only [hb, hba, hrt])
    linarith only [h, h1, h2]
  have hshift : |Cr - Cf| ≤ ε ^ r := by
    calc
      _ = |(Cr - c) + (c - Cf)| := by congr 1; ring
      _ ≤ |Cr - c| + |c - Cf| := abs_add_le _ _
      _ ≤ ε ^ r / 2 + ε ^ r / 2 := add_le_add
        (by simpa only [abs_sub_comm] using nominalGridAnchor_dist he he1 hr hc)
        (fine_aperture_center_close he he1 hrt hc hbox)
      _ = _ := by ring
  have hposition : ‖Y + (Cr - c) • W - (D.w + (Cr - Cf) • D.z)‖ ≤ 4 * (ε ^ r * ε ^ bstar) := by
    rw [show Y + (Cr - c) • W - (D.w + (Cr - Cf) • D.z) =
      (Y + (Cf - c) • W - D.w) + (Cr - Cf) • (W - D.z) by module]
    calc
      _ ≤ ‖Y + (Cf - c) • W - D.w‖ + ‖(Cr - Cf) • (W - D.z)‖ := norm_add_le _ _
      _ ≤ 2 * (ε ^ r * ε ^ bstar) + ε ^ r * (2 * ε ^ bstar) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add hpos (mul_le_mul hshift hvel (norm_nonneg _) hsc.le)
      _ = _ := by ring
  apply Finset.mem_biUnion.mpr
  refine ⟨k, coarse_box_mem_nominalApertureTimeMenu he he1 hr hrt hc hbox, ?_⟩
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_singleton.mpr rfl, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
  · exact localizerGridIndex_mem_menu hsv (hvel.trans (by linarith only [hsv]))
  · exact localizerGridIndex_mem_menu (mul_pos hsc hsv) hposition

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
