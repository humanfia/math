
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Candidates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.NormalCrossings
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.RoundModel
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SX.Facts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SX.Rounded
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Transfer
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.TubeData

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
variable (ad : ArcData d) (T : TubeData q ρ d ad)
section Rounded
variable {ε : ℝ} {e : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.smin_of_eX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Charts.lean:26-32, lib 73afa41051ce.
/-- Values of the rounded map in the tube lie on the rounded corner over `[0, L]`. -/
theorem smin_of_eX (hε : 0 < ε) (hεr : 4 * ε < T.r)
    (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) {w : Disk} (hw : w ∈ seamX ad T) :
    smin ε (1 * (T.τ.symm (e w)).2.1) (1 * (T.τ.symm (e w)).2.2) = 0 ∧
      0 ≤ (T.τ.symm (e w)).1 ∧ (T.τ.symm (e w)).1 ≤ T.L := by
  rw [(eX_of_mem_seamX ad T hε hεr he hw).2.2.2]
  exact ⟨smin_roundCorner one_mul_one_real one_mul_one_real _, (onCorner_e0X ad T w hw).2⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.exists_eX_of_smin, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Charts.lean:34-85, lib 73afa41051ce.
/-- Every point of the rounded corner over `[0, L]` is a value of the rounded map. -/
theorem exists_eX_of_smin (hε : 0 < ε) (hεr : 4 * ε < T.r)
    (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) {x : Y} (hx : x ∈ T.τ.target)
    (hsm : smin ε (1 * (T.τ.symm x).2.1) (1 * (T.τ.symm x).2.2) = 0)
    (ha0 : 0 ≤ (T.τ.symm x).1) (haL : (T.τ.symm x).1 ≤ T.L) : ∃ w, e w = x := by
  obtain ⟨p₀, hp₀, hrc, hb₀, hc₀⟩ :=
    exists_corner_of_smin hε one_mul_one_real one_mul_one_real hsm
  obtain ⟨hXa, hXb, hXc⟩ := mem_tubeBox_symm ad T hx
  have hmax : max |(T.τ.symm x).2.1| |(T.τ.symm x).2.2| < T.r :=
    max_lt (abs_lt.mpr hXb) (abs_lt.mpr hXc)
  have hQ : ((T.τ.symm x).1, p₀) ∈ tubeBox T.L T.r :=
    ⟨hXa, abs_lt.mp (lt_of_le_of_lt hb₀ hmax), abs_lt.mp (lt_of_le_of_lt hc₀ hmax)⟩
  have hQs := mem_source_of_mem_tubeBox ad T hQ
  have key : ∀ w, e0X ad w = T.τ ((T.τ.symm x).1, p₀) → e w = x := by
    intro w hw
    have hws : w ∈ seamX ad T := by
      show e0X ad w ∈ T.τ.target
      rw [hw]
      exact T.τ.map_source hQs
    obtain ⟨-, heq, -, -⟩ := eX_of_mem_seamX ad T hε hεr he hws
    rw [heq, hw, T.τ.left_inv hQs]
    show T.τ ((T.τ.symm x).1, roundCorner ε 1 1 p₀) = x
    rw [hrc]
    exact T.τ.right_inv hx
  by_cases hc : p₀.2 = 0
  · have hb : 0 ≤ p₀.1 := by
      rcases hp₀ with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · rw [h]
    obtain ⟨z', hz', hdz'⟩ := T.fill_α _ hQ hc ha0 haL
    obtain ⟨-, hpos, hzero⟩ := T.sheet_α z' hz'
    rw [hdz', T.τ.left_inv hQs] at hpos hzero
    have him : ((ad.eα.symm z' : Disk) : ℂ).im ≤ 0 := by
      rcases hb.lt_or_eq with h | h
      · exact (hpos.mp h).le
      · exact (hzero.mp h.symm).le
    refine ⟨ad.eα.symm z', key _ ?_⟩
    rw [e0X_of_nonpos ad him, ad.eα.apply_symm_apply, hdz']
  · have hb : p₀.1 = 0 := by
      rcases hp₀ with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h hc
      · exact h
    have hc' : 0 < p₀.2 := by
      rcases hp₀ with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h hc
      · exact lt_of_le_of_ne (by linarith) (Ne.symm hc)
    obtain ⟨z', hz', hdz'⟩ := T.fill_β _ hQ hb ha0 haL
    obtain ⟨-, hpos, -⟩ := T.sheet_β z' hz'
    rw [hdz', T.τ.left_inv hQs] at hpos
    have him : 0 < ((ad.eβ.symm z' : Disk) : ℂ).im := hpos.mp hc'
    refine ⟨ad.eβ.symm z', key _ ?_⟩
    rw [e0X_of_pos ad him, ad.eβ.apply_symm_apply, hdz']

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.sheetChartAt_eX_seam, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Charts.lean:87-159, lib 73afa41051ce.
/-- The sheet chart of the rounded map at a seam parameter. -/
theorem sheetChartAt_eX_seam (hq : IsLocalHomeomorph q) (hε : 0 < ε) (hεr : 4 * ε < T.r)
    (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z))
    (hlev : ∀ z : Disk, ρ (q (e z)) = 0 ↔ ‖(z : ℂ)‖ = 1) {z : Disk} (hz : z ∈ seamX ad T) :
    SheetChartAt q ρ e z := by
  obtain ⟨hbox, heq, hmem, -⟩ := eX_of_mem_seamX ad T hε hεr he hz
  obtain ⟨-, ha0, haL⟩ := onCorner_e0X ad T z hz
  have hsm : smin ε (1 * ((T.τ.symm (e0X ad z)).1,
      roundCorner ε 1 1 (T.τ.symm (e0X ad z)).2).2.1)
      (1 * ((T.τ.symm (e0X ad z)).1, roundCorner ε 1 1 (T.τ.symm (e0X ad z)).2).2.2) = 0 :=
    smin_roundCorner one_mul_one_real one_mul_one_real _
  have hpW : T.τ ((T.τ.symm (e0X ad z)).1, roundCorner ε 1 1 (T.τ.symm (e0X ad z)).2) ∈
      T.τ.target := by
    rw [← heq]
    exact hmem
  obtain ⟨O, φ, hO, hpO, hOt, -, hqO, hsrc, hφ, hφs, hint, hw0, hwL⟩ :=
    exists_seam_chart hq T hε one_mul_one_real one_mul_one_real hbox hsm ⟨ha0, haL⟩
      T.τ.open_target hpW
  rw [← heq] at hpO
  have himg : ∀ x ∈ O, (x ∈ e '' (e ⁻¹' O) ↔ ∃ w, e w = x) := by
    intro x hx
    constructor
    · rintro ⟨w, -, hw⟩
      exact ⟨w, hw⟩
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_, hw⟩
      show e w ∈ O
      rw [hw]
      exact hx
  have hfwd : ∀ x ∈ O, (∃ w, e w = x) →
      smin ε (1 * (T.τ.symm x).2.1) (1 * (T.τ.symm x).2.2) = 0 ∧
        0 ≤ (T.τ.symm x).1 ∧ (T.τ.symm x).1 ≤ T.L := by
    rintro x hx ⟨w, rfl⟩
    exact smin_of_eX ad T hε hεr he ((eX_mem_target_iff ad T hε hεr he).mp (hOt hx))
  have hlvz : ρ (q (e z)) = 0 ↔
      (T.τ.symm (e0X ad z)).1 = 0 ∨ (T.τ.symm (e0X ad z)).1 = T.L := by
    rw [heq]
    exact T.level _ hbox
  refine ⟨e ⁻¹' O, O, φ, hO.preimage e.continuous, hpO, ?_, fun w hw => hw, hO, hpO, hqO,
    hsrc, hφ, hφs, ?_, ?_⟩
  · intro u hu v _ huv
    exact eq_of_eX_eq ad T hε hεr he
      ((eX_mem_target_iff ad T hε hεr he).mp (hOt (show e u ∈ O from hu))) huv
  · intro hz1 x hx
    have hne : ¬ (ρ (q (e z)) = 0) := fun h => (ne_of_lt hz1) ((hlev z).mp h)
    rw [hlvz, not_or] at hne
    obtain ⟨hxa0, hxaL, hiff⟩ :=
      hint (lt_of_le_of_ne ha0 (Ne.symm hne.1)) (lt_of_le_of_ne haL hne.2) x hx
    rw [himg x hx, hiff]
    constructor
    · intro h
      exact (hfwd x hx h).1
    · intro h
      exact exists_eX_of_smin ad T hε hεr he (hOt hx) h hxa0.le hxaL.le
  · intro hz1 x hx
    have hlv := hlvz.mp ((hlev z).mpr hz1)
    rcases hlv with h | h
    · obtain ⟨hxL, hiff, hlev'⟩ := hw0 h x hx
      refine ⟨?_, hlev'⟩
      rw [himg x hx, hiff]
      constructor
      · intro h'
        exact ⟨(hfwd x hx h').1, (hfwd x hx h').2.1⟩
      · rintro ⟨h1, h2⟩
        exact exists_eX_of_smin ad T hε hεr he (hOt hx) h1 h2 hxL.le
    · obtain ⟨hx0, hiff, hlev'⟩ := hwL h x hx
      refine ⟨?_, hlev'⟩
      rw [himg x hx, hiff]
      constructor
      · intro h'
        exact ⟨(hfwd x hx h').1, (hfwd x hx h').2.2⟩
      · rintro ⟨h1, h2⟩
        exact exists_eX_of_smin ad T hε hεr he (hOt hx) h1 hx0.le h2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.sheetChartAt_eX_off, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Charts.lean:161-180, lib 73afa41051ce.
/-- The sheet chart of the rounded map off the compact rounding region, transferred from `d`. -/
theorem sheetChartAt_eX_off (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hn : NormalCrossings q ρ d) (hε : 0 < ε) (hεr : 4 * ε < T.r)
    (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) {z : Disk} (hz : z ∉ seamK ad T ε) :
    SheetChartAt q ρ e z := by
  have hK : IsClosed (seamK ad T ε) := isClosed_seamK ad T hε hεr
  have him : (z : ℂ).im ≠ 0 := fun h => hz (mem_seamK_of_im_eq_zero ad T hε.le h)
  rcases him.lt_or_gt with hlt | hgt
  · have hΩ : IsOpen ({u : Disk | (u : ℂ).im < 0} ∩ (seamK ad T ε)ᶜ) :=
      isOpen_im_neg.inter hK.isOpen_compl
    refine sheetChartAt_of_reparam hq hd hn (localReparam_homeomorph ad.eα ad.eα_bdry hΩ)
      ?_ ⟨hlt, hz⟩
    intro u hu
    rw [eX_eq_of_not_mem_seamK ad T hε he hu.2, e0X_of_nonpos ad hu.1.le]
  · have hΩ : IsOpen ({u : Disk | 0 < (u : ℂ).im} ∩ (seamK ad T ε)ᶜ) :=
      isOpen_im_pos.inter hK.isOpen_compl
    refine sheetChartAt_of_reparam hq hd hn (localReparam_homeomorph ad.eβ ad.eβ_bdry hΩ)
      ?_ ⟨hgt, hz⟩
    intro u hu
    rw [eX_eq_of_not_mem_seamK ad T hε he hu.2, e0X_of_pos ad hu.1]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.goodImmersion_eX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Charts.lean:182-192, lib 73afa41051ce.
theorem goodImmersion_eX (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hn : NormalCrossings q ρ d) (hε : 0 < ε) (hεr : 4 * ε < T.r)
    (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) (hess : Essential q ρ (e0X ad)) :
    GoodImmersion q ρ e := by
  have hlev := level_eX ad T hd.2.1 hε hεr he
  refine ⟨atMostDouble_eX ad T hd.1 hε hεr he, hlev,
    essential_eX ad T hq.continuous hd.2.1 hε hεr he hess, ?_⟩
  intro z
  by_cases hz : z ∈ seamK ad T ε
  · exact sheetChartAt_eX_seam ad T hq hε hεr he hlev (seamK_subset_seamX ad T hε hεr hz)
  · exact sheetChartAt_eX_off ad T hq hd hn hε hεr he hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SX.normalCrossings_eX, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SX/Charts.lean:194-215, lib 73afa41051ce.
theorem normalCrossings_eX (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hn : NormalCrossings q ρ d) (hε : 0 < ε) (hεr : 4 * ε < T.r)
    (he : ∀ z, e z = tubeRound T ε 1 1 (e0X ad z)) : NormalCrossings q ρ e := by
  intro z w hzw h
  obtain ⟨hz, hw, -, hzs, hws⟩ := double_eX ad T hε hεr he hzw h
  have hK : IsClosed (seamK ad T ε) := isClosed_seamK ad T hε hεr
  have hΩ : IsOpen ({u : Disk | 0 < (u : ℂ).im} ∩ (seamK ad T ε)ᶜ) :=
    isOpen_im_pos.inter hK.isOpen_compl
  have hrep := localReparam_homeomorph ad.eβ ad.eβ_bdry hΩ
  have heΩ : ∀ u ∈ {u : Disk | 0 < (u : ℂ).im} ∩ (seamK ad T ε)ᶜ, e u = d (ad.eβ u) := by
    intro u hu
    rw [eX_eq_of_not_mem_seamK ad T hε he hu.2, e0X_of_pos ad hu.1]
  have hmd := atMostDouble_eX ad T hd.1 hε hεr he
  refine crossingChartAt_of_reparam hq hd hn hrep hrep heΩ heΩ
    ⟨hz, fun h' => hzs (seamK_subset_seamX ad T hε hεr h')⟩
    ⟨hw, fun h' => hws (seamK_subset_seamX ad T hε hεr h')⟩ hzw h
    (fun h' => hzw (ad.eβ.injective h')) ?_
  intro u hu
  rcases hmd z w u h hu.symm with h1 | h1 | h1
  · exact absurd h1 hzw
  · exact Or.inl h1.symm
  · exact Or.inr h1.symm

end Rounded
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.SX
end

end
