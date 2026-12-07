
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Candidates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.NormalCrossings
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.RoundModel
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SY.Exchange
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SY.Seam
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Transfer
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.TubeData

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d}
section Generic
variable (T : TubeData q ρ d ad)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_mem_image_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Charts.lean:25-59, lib 73afa41051ce.
/-- Near a rounded seam, the image of the seam piece is cut out by the rounded corner
equation over `[0, L]`. -/
theorem sy_mem_image_iff {ε s₁ s₂ : ℝ} (hε : 0 < ε) (hεr : 4 * ε < T.r) (hs₁ : s₁ * s₁ = 1)
    (hs₂ : s₂ * s₂ = 1) {e f : Disk → Y} {S : Set Disk}
    (he : ∀ u ∈ S, e u = tubeRound T ε s₁ s₂ (f u)) (hc : ∀ u ∈ S, OnCorner T s₁ s₂ (f u))
    (hfill : ∀ p ∈ tubeBox T.L T.r, p.2 ∈ corner s₁ s₂ → 0 ≤ p.1 → p.1 ≤ T.L →
      ∃ u ∈ S, f u = T.τ p)
    {O : Set Y} (hOt : O ⊆ T.τ.target) {x : Y} (hx : x ∈ O) :
    x ∈ e '' (e ⁻¹' O ∩ S) ↔ smin ε (s₁ * (T.τ.symm x).2.1) (s₂ * (T.τ.symm x).2.2) = 0 ∧
      0 ≤ (T.τ.symm x).1 ∧ (T.τ.symm x).1 ≤ T.L := by
  constructor
  · rintro ⟨u, ⟨huO, huS⟩, rfl⟩
    have h1 : tubeRound T ε s₁ s₂ (f u) ∈ T.τ.target := by
      rw [← he u huS]; exact hOt huO
    have hft : f u ∈ T.τ.target := sy_target_of_round T h1
    obtain ⟨-, -, -, hsym⟩ := tubeRound_of_mem T hε hεr hs₁ hs₂ hft (hc u huS)
    rw [he u huS, hsym]
    exact ⟨smin_roundCorner hs₁ hs₂ _, (hc u huS hft).2.1, (hc u huS hft).2.2⟩
  · rintro ⟨hsm, ha0, haL⟩
    obtain ⟨p₀, hp₀, hrc, hb, hc'⟩ := exists_corner_of_smin hε hs₁ hs₂ hsm
    obtain ⟨-, ⟨hb1, hb2⟩, hc1, hc2⟩ := syT_mem_tubeBox_symm T (hOt hx)
    have hm : max |(T.τ.symm x).2.1| |(T.τ.symm x).2.2| < T.r :=
      max_lt (abs_lt.mpr ⟨hb1, hb2⟩) (abs_lt.mpr ⟨hc1, hc2⟩)
    have hbox := syT_mem_tubeBox_mk T ha0 haL (hb.trans_lt hm) (hc'.trans_lt hm)
    obtain ⟨u, huS, hfu⟩ := hfill _ hbox hp₀ ha0 haL
    have hft : f u ∈ T.τ.target := by rw [hfu]; exact syT_mem_target_of_mem T hbox
    have hsym : T.τ.symm (f u) = ((T.τ.symm x).1, p₀) := by
      rw [hfu]; exact syT_symm_apply T hbox
    obtain ⟨-, heq, -, -⟩ := tubeRound_of_mem T hε hεr hs₁ hs₂ hft (hc u huS)
    have heu : e u = x := by
      rw [he u huS, heq, hsym]
      show T.τ ((T.τ.symm x).1, roundCorner ε s₁ s₂ p₀) = x
      rw [hrc, Prod.mk.eta]
      exact T.τ.right_inv (hOt hx)
    exact ⟨u, ⟨show e u ∈ O by rw [heu]; exact hx, huS⟩, heu⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_sheetChartAt_seam, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Charts.lean:61-104, lib 73afa41051ce.
/-- The sheet chart of a rounded seam piece at one of its points. -/
theorem sy_sheetChartAt_seam (hq : IsLocalHomeomorph q) {ε s₁ s₂ : ℝ} (hε : 0 < ε)
    (hεr : 4 * ε < T.r) (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1) {e : C(Disk, Y)}
    {f : Disk → Y} {S : Set Disk} (hS : IsOpen S)
    (he : ∀ u ∈ S, e u = tubeRound T ε s₁ s₂ (f u)) (hc : ∀ u ∈ S, OnCorner T s₁ s₂ (f u))
    (hinj : InjOn f (S ∩ f ⁻¹' T.τ.target))
    (hfill : ∀ p ∈ tubeBox T.L T.r, p.2 ∈ corner s₁ s₂ → 0 ≤ p.1 → p.1 ≤ T.L →
      ∃ u ∈ S, f u = T.τ p)
    (hlevel : ∀ u : Disk, ρ (q (e u)) = 0 ↔ ‖(u : ℂ)‖ = 1)
    {z : Disk} (hzS : z ∈ S) (hzt : f z ∈ T.τ.target) : SheetChartAt q ρ e z := by
  obtain ⟨hpbox, hez, -, -⟩ := tubeRound_of_mem T hε hεr hs₁ hs₂ hzt (hc z hzS)
  rw [← he z hzS] at hez
  have hsm := smin_roundCorner (ε := ε) hs₁ hs₂ (T.τ.symm (f z)).2
  have ha := hc z hzS hzt
  obtain ⟨O, φ, hO, hpO, hOt, -, hqO, hsrc, hφ, hφs, hint, hb0, hbL⟩ :=
    exists_seam_chart hq T hε hs₁ hs₂ hpbox hsm ⟨ha.2.1, ha.2.2⟩ T.τ.open_target
      (syT_mem_target_of_mem T hpbox)
  have hlev : ρ (q (e z)) = 0 ↔ ((T.τ.symm (f z)).1 = 0 ∨ (T.τ.symm (f z)).1 = T.L) := by
    rw [hez]; exact T.level _ hpbox
  have hsub : e ⁻¹' O ∩ S ⊆ S ∩ f ⁻¹' T.τ.target := by
    rintro u ⟨huO, huS⟩
    have h1 : tubeRound T ε s₁ s₂ (f u) ∈ T.τ.target := by
      rw [← he u huS]; exact hOt huO
    exact ⟨huS, sy_target_of_round T h1⟩
  have hezO : e z ∈ O := by rw [hez]; exact hpO
  refine ⟨e ⁻¹' O ∩ S, O, φ, (hO.preimage e.continuous).inter hS, ⟨hezO, hzS⟩,
    (sy_injOn_round T hε hεr hs₁ hs₂ he hc hinj).mono hsub, fun u hu => hu.1, hO, hezO,
    hqO, hsrc, hφ, hφs, ?_, ?_⟩
  · intro hz x hx
    have h1 : ¬ ((T.τ.symm (f z)).1 = 0 ∨ (T.τ.symm (f z)).1 = T.L) :=
      fun h => absurd ((hlevel z).mp (hlev.mpr h)) (ne_of_lt hz)
    have h0 : 0 < (T.τ.symm (f z)).1 := lt_of_le_of_ne ha.2.1 (fun h => h1 (Or.inl h.symm))
    have hL : (T.τ.symm (f z)).1 < T.L := lt_of_le_of_ne ha.2.2 (fun h => h1 (Or.inr h))
    obtain ⟨hx0, hxL, hiff⟩ := hint h0 hL x hx
    exact (sy_mem_image_iff T hε hεr hs₁ hs₂ he hc hfill hOt hx).trans
      ((and_iff_left ⟨hx0.le, hxL.le⟩).trans hiff.symm)
  · intro hz x hx
    rcases hlev.mp ((hlevel z).mpr hz) with h | h
    · obtain ⟨hxL, hiff, hρ'⟩ := hb0 h x hx
      exact ⟨(sy_mem_image_iff T hε hεr hs₁ hs₂ he hc hfill hOt hx).trans
        ((and_congr_right fun _ => and_iff_left hxL.le).trans hiff.symm), hρ'⟩
    · obtain ⟨hx0, hiff, hρ'⟩ := hbL h x hx
      exact ⟨(sy_mem_image_iff T hε hεr hs₁ hs₂ he hc hfill hOt hx).trans
        ((and_congr_right fun _ => and_iff_right hx0.le).trans hiff.symm), hρ'⟩

end Generic
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d}
section Main
variable (T : TubeData q ρ d ad) {ε : ℝ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_offseam_open, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Charts.lean:112-114, lib 73afa41051ce.
theorem sy_offseam_open (hε : 0 < ε) (hεr : 4 * ε < T.r) :
    IsOpen (e0Y ad ⁻¹' (T.τ '' yK T ε)ᶜ) :=
  (sy_isClosed_image_K T hε hεr).isOpen_compl.preimage (e0Y ad).continuous

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_exists_reparam, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Charts.lean:116-126, lib 73afa41051ce.
/-- Off the seam, the rounded candidate is locally `d` precomposed with a local
reparametrization, which is the exchange. -/
theorem sy_exists_reparam (hε : 0 < ε) (hεr : 4 * ε < T.r) {z : Disk}
    (hzt : e0Y ad z ∉ T.τ.target) :
    ∃ (σ : Disk → Disk) (Ω : Set Disk), LocalReparam σ Ω ∧ z ∈ Ω ∧
      (∀ u ∈ Ω, eYAux ad T ε u = d (σ u)) ∧ ∀ u ∈ Ω, σ u = yExch ad u := by
  obtain ⟨σ, Ω, hσ, hzΩ, hΩG, hσeq⟩ := sy_exists_localReparam ad
    (fun h => hzt (sy_αβ_target T h)) (sy_offseam_open T hε hεr)
    (fun h => hzt (sy_image_K_subset T hε hεr h))
  refine ⟨σ, Ω, hσ, hzΩ, fun u hu => ?_, hσeq⟩
  rw [eYAux_of_not_K T hε (hΩG hu), sy_e0Y_eq, hσeq u hu]

end Main
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d}
section Main
variable (T : TubeData q ρ d ad) {ε : ℝ}
variable (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_immersedCharts, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Charts.lean:131-146, lib 73afa41051ce.
include hq hd hn in
theorem sy_immersedCharts (hε : 0 < ε) (hεr : 4 * ε < T.r) {e : C(Disk, Y)}
    (he : ∀ z, e z = eYAux ad T ε z) : ImmersedCharts q ρ e := by
  rw [immersedCharts_iff_sheetChartAt]
  intro z
  have hlevel : ∀ u : Disk, ρ (q (e u)) = 0 ↔ ‖(u : ℂ)‖ = 1 := fun u => by
    rw [he]; exact eYAux_level T hd.2.1 hε hεr u
  by_cases hzt : e0Y ad z ∈ T.τ.target
  · rcases sy_mem_seam T hzt with hA | hB
    · exact sy_sheetChartAt_seam T hq hε hεr (by norm_num) (by norm_num) (isOpen_ySeamA T)
        (fun u hu => (he u).trans (eYAux_of_A T hu)) (fun u hu => sy_onCorner_A T hu)
        (sy_e0Y_injOn_A T) (fun p hp hc ha0 haL => sy_fill_A T hp hc ha0 haL) hlevel hA hzt
    · exact sy_sheetChartAt_seam T hq hε hεr (by norm_num) (by norm_num) (isOpen_ySeamB T)
        (fun u hu => (he u).trans (eYAux_of_B T hu)) (fun u hu => sy_onCorner_B T hu)
        (sy_e0Y_injOn_B T) (fun p hp hc ha0 haL => sy_fill_B T hp hc ha0 haL) hlevel hB hzt
  · obtain ⟨σ, Ω, hσ, hzΩ, hΩ, -⟩ := sy_exists_reparam T hε hεr hzt
    exact sheetChartAt_of_reparam hq hd hn hσ (fun u hu => (he u).trans (hΩ u hu)) hzΩ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_goodImmersion, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Charts.lean:149-164, lib 73afa41051ce.
include hq hd hn in
theorem sy_goodImmersion (hε : 0 < ε) (hεr : 4 * ε < T.r) {e : C(Disk, Y)}
    (he : ∀ z, e z = eYAux ad T ε z) (hess : Essential q ρ (e0Y ad)) :
    GoodImmersion q ρ e := by
  have he' : ⇑e = eYAux ad T ε := funext he
  refine ⟨?_, fun z => ?_, ?_, sy_immersedCharts T hq hd hn hε hεr he⟩
  · rw [he']
    exact eYAux_atMostDouble T hd.1 hε hεr
  · rw [he]
    exact eYAux_level T hd.2.1 hε hεr z
  · refine (essential_iff_of_tube_move hq.continuous T (isCompact_yK T ε)
      (yK_subset T hε hεr) (fun z hz => ?_) (fun z hz => ?_)
      (fun z hz => (sy_e0Y_level ad hd.2.1 z).mpr hz)).mp hess
    · rw [he]
      exact eYAux_of_not_K T hε hz
    · rw [he]
      exact eYAux_height T hε hεr hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_normalCrossings, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Charts.lean:167-188, lib 73afa41051ce.
include hq hd hn in
theorem sy_normalCrossings (hε : 0 < ε) (hεr : 4 * ε < T.r) {e : C(Disk, Y)}
    (he : ∀ z, e z = eYAux ad T ε z) : NormalCrossings q ρ e := by
  rw [normalCrossings_iff_crossingChartAt]
  intro z w hzw heq
  have heq' : eYAux ad T ε z = eYAux ad T ε w := (he z).symm.trans (heq.trans (he w))
  have hzt := eYAux_double_not_target T hε hεr hzw heq'
  have hwt := eYAux_double_not_target T hε hεr (Ne.symm hzw) heq'.symm
  obtain ⟨σ₁, Ω₁, hσ₁, hzΩ, hΩ₁, hσeq₁⟩ := sy_exists_reparam T hε hεr hzt
  obtain ⟨σ₂, Ω₂, hσ₂, hwΩ, hΩ₂, hσeq₂⟩ := sy_exists_reparam T hε hεr hwt
  have he' : ⇑e = eYAux ad T ε := funext he
  have hat : AtMostDouble ⇑e := by
    rw [he']
    exact eYAux_atMostDouble T hd.1 hε hεr
  refine crossingChartAt_of_reparam hq hd hn hσ₁ hσ₂ (fun u hu => (he u).trans (hΩ₁ u hu))
    (fun u hu => (he u).trans (hΩ₂ u hu)) hzΩ hwΩ hzw heq ?_ ?_
  · rw [hσeq₁ z hzΩ, hσeq₂ w hwΩ]
    exact (yExch_injective ad).ne hzw
  · intro u hu
    rcases hat z w u heq hu.symm with h | h | h
    · exact absurd h hzw
    · exact Or.inl h.symm
    · exact Or.inr h.symm

end Main
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
