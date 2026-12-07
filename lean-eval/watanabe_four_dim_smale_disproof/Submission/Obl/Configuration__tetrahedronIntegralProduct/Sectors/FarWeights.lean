import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarTrace
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarOpen

/-! # Logarithmic weights in the one-point end chart -/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarSector

open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open WeightedStokes CylinderSector Set Filter Topology
open scoped ContDiff

noncomputable section
variable (c : FarSector) {p q : SmoothLoop} (H : SmoothFamily p q)

def endSlots : Scale → Finset (Fin 19)
  | .inl e => if firstVertex e = c.far ∨ lastVertex e = c.far then ∅ else c.slots (endpoints_distinct e)
  | .inr j => if j = c.far then c.slots c.distinct else ∅

def chordLog {i j : Fin 4} (h : i ≠ j) (x : Coord 19) : ℝ := Real.log ‖c.sector.vector h x‖

def endUnit : Scale → Coord 19 → ℝ
  | .inl e => if firstVertex e = c.far ∨ lastVertex e = c.far then fun _ ↦ 1 else c.chordLog (endpoints_distinct e)
  | .inr j => if j = c.far then
      fun x ↦ c.chordLog c.distinct x - Real.log (Real.sqrt (1 + c.invLength x ^ 2))
    else fun x ↦ Real.log (inverseRadius (c.sector.point j x))

theorem smoothAt_chordLog {i j : Fin 4} (h : i ≠ j) {x : Coord 19} (hx : c.sector.valid x) :
    ContDiffAt ℝ ∞ (c.chordLog h) x :=
  (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr (c.sector.vector_ne h hx))).comp x
    ((contDiffAt_norm ℝ (c.sector.vector_ne h hx)).comp x (c.sector.smooth_vector h).contDiffAt)

theorem smoothAt_endUnit (z : Scale) {x : Coord 19} (hx : c.sector.valid x) :
    ContDiffAt ℝ ∞ (c.endUnit z) x := by
  cases z with
  | inl e =>
    simp only [endUnit]
    split
    · exact contDiffAt_const
    · exact c.smoothAt_chordLog _ hx
  | inr k =>
    simp only [endUnit]
    split
    · have hpos : 0 < 1 + c.invLength x ^ 2 := by positivity
      apply (c.smoothAt_chordLog _ hx).sub
      exact ((contDiffAt_const.add ((c.smoothAt_invLength hx).pow 2)).sqrt hpos.ne').log
        (Real.sqrt_pos.mpr hpos).ne'
    · exact smooth_log_inverseVertexRadius.contDiffAt.comp x (c.sector.smooth_point _).contDiffAt

theorem endSlots_lower (D : ℝ) (z : Scale) {l : Fin 19} (hl : l ∈ c.endSlots z) :
    cylinderLower D l = 0 := by
  cases z with
  | inl e =>
    by_cases he : firstVertex e = c.far ∨ lastVertex e = c.far
    · simp [endSlots,he] at hl
    · exact c.slot_lower_zero (endpoints_distinct e) (by simpa only [endSlots,ite_eq_right he] using hl) D
  | inr k =>
    by_cases hk : k = c.far
    · exact c.slot_lower_zero c.distinct (by simpa only [endSlots,ite_eq_left hk] using hl) D
    · simp [endSlots,hk] at hl

theorem normal_zero_slots (A : ThreeForm (ℝ × PolarChart)) (z : Scale) {l : Fin 19} (hl : l ∈ c.endSlots z)
    {x : Coord 19} (hx : c.sector.valid x) (hz : x l = 0) : normalCoefficients (c.endGraph H A) l x = 0 := by
  cases z with
  | inl e =>
    by_cases he : firstVertex e = c.far ∨ lastVertex e = c.far
    · simp [endSlots,he] at hl
    · apply c.normal_zero_near H A hx (endpoints_distinct e) (fun h ↦ he (Or.inl h)) (fun h ↦ he (Or.inr h)) _ hz
      simpa only [endSlots,ite_eq_right he] using hl
  | inr k =>
    by_cases hk : k = c.far
    · exact c.normal_zero_infinity H A hx (by simpa only [endSlots,ite_eq_left hk] using hl) hz
    · simp [endSlots,hk] at hl

theorem sectorLog_chord {i j : Fin 4} (h : i ≠ j) {x : Coord 19} (hr : ∀ l, 0 < c.sector.ratios x l) :
    sectorLog (c.slots h) (c.chordLog h) x = Real.log ‖c.sector.point j x - c.sector.point i x‖ := by
  have he (l : Fin 3) := coordinateSector_ratios c.projection.1 c.order c.ranks x l
  simp only [sectorLog,slots,chordLog,Finset.sum_map,← he]
  exact (chord_log_decomposition _ _ _ hr _ (c.order.symm.injective.ne h)).symm

private theorem inverseRadius_far {D : ℝ} {x : Coord 19} (hx : x ∈ sectorBox D) :
    inverseRadius (c.raw c.far x) = c.invLength x / Real.sqrt (1 + c.invLength x ^ 2) := by
  let d := c.invLength x
  have hd : 0 < d := c.invLength_pos (c.valid_box hx) (c.positive_box hx)
  rw [inverseRadius,c.norm_raw_far hx]
  change (Real.sqrt (1 + d⁻¹ ^ 2))⁻¹ = d / Real.sqrt (1 + d ^ 2)
  have he : 1 + d⁻¹ ^ 2 = (1 + d ^ 2) / d ^ 2 := by field_simp; ring
  rw [he,Real.sqrt_div (by positivity),Real.sqrt_sq hd.le,inv_div]

private theorem log_far_weight {D : ℝ} {x : Coord 19} (hx : x ∈ sectorBox D) :
    sectorLog (c.endSlots (.inr c.far)) (c.endUnit (.inr c.far)) x = Real.log (inverseRadius (c.raw c.far x)) := by
  have hr := c.positive_box hx
  have hs : 0 < c.sector.scale c.distinct x := sectorScale_pos _ hr _
  have hn : ‖c.sector.point c.far x - c.sector.point c.anchor x‖ = c.invLength x := by
    rw [c.sector.chord c.distinct,norm_smul,Real.norm_eq_abs,abs_of_pos hs,invLength]
  rw [c.inverseRadius_far hx,Real.log_div (c.invLength_pos (c.valid_box hx) hr).ne' (by positivity),← hn,
    ← c.sectorLog_chord c.distinct hr]
  simp only [endSlots,endUnit,ite_true,sectorLog,hn]
  ring

private theorem logCut_of_long {m : ℕ} {r : ℝ} (h : Real.exp 1 < r) : radialCut m r = 1 := by
  have hr := (Real.exp_pos _).trans h
  rw [radialCut,ite_eq_left hr]
  exact Real.smoothTransition.one_of_one_le (by linarith [(Real.lt_log_iff_exp_lt hr).mpr h,Nat.cast_nonneg (α := ℝ) m])

theorem endCut_eq (m : ℕ) (z : Scale) {R D : ℝ} {x : Coord 19} (hx : x ∈ c.chartOpen H R D) :
    logCut m (c.endSlots z) (c.endUnit z) x = radialCut m (WeightedStokes.scale (fun k ↦ c.raw k x) z) := by
  have hpos := WeightedStokes.scale_pos (c.raw_injective H hx) z
  cases z with
  | inl e =>
    have hsep := endpoints_distinct e
    by_cases he : firstVertex e = c.far ∨ lastVertex e = c.far
    · have hlong {k : Fin 4} (hk : k ≠ c.far) : Real.exp 1 < ‖c.raw c.far x - c.raw k x‖ := by
        apply lt_of_lt_of_le _ (norm_sub_norm_le _ _)
        rw [show c.raw k x = c.sector.point k x from c.nearPoint_eq hk x]
        linarith [(hx.2.2 k hk).1]
      have hh : Real.exp 1 < WeightedStokes.scale (fun k ↦ c.raw k x) (.inl e) := by
        change _ < ‖c.raw (lastVertex e) x - c.raw (firstVertex e) x‖
        rcases he with hi|hj
        · rw [hi,norm_sub_rev]
          exact hlong (hi ▸ hsep.symm)
        · rw [hj]
          exact hlong (hj ▸ hsep)
      rw [logCut_of_long hh]
      simp only [logCut,sectorLog,endSlots,endUnit,ite_eq_left he,Finset.sum_empty,add_zero]
      exact Real.smoothTransition.one_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
    · have hi : firstVertex e ≠ c.far := fun h ↦ he (Or.inl h)
      have hj : lastVertex e ≠ c.far := fun h ↦ he (Or.inr h)
      rw [radialCut,ite_eq_left hpos]
      simp only [logCut,endSlots,endUnit,ite_eq_right he]
      rw [c.sectorLog_chord _ (c.positive_box hx.1)]
      change Real.smoothTransition _ = Real.smoothTransition ((m:ℝ) + Real.log ‖c.raw (lastVertex e) x - c.raw (firstVertex e) x‖)
      rw [show c.raw (lastVertex e) x = _ from c.nearPoint_eq hj x,show c.raw (firstVertex e) x = _ from c.nearPoint_eq hi x]
  | inr k =>
    rw [radialCut,ite_eq_left hpos,logCut]
    apply congrArg (fun r ↦ Real.smoothTransition ((m:ℝ) + r))
    by_cases hk : k = c.far
    · subst k
      exact c.log_far_weight hx.1
    · simp only [sectorLog,endSlots,endUnit,ite_eq_right hk,Finset.sum_empty,add_zero,WeightedStokes.scale]
      exact congrArg (fun y ↦ Real.log (inverseRadius y)) (c.nearPoint_eq hk x).symm

theorem endWeight_eq (m : ℕ) {R D : ℝ} {x : Coord 19} (hx : x ∈ c.chartOpen H R D) :
    (∏ z : Scale, logCut m (c.endSlots z) (c.endUnit z) x) = weight m (cartVertices (c.decode x)) :=
  Finset.prod_congr rfl (fun z _ ↦ c.endCut_eq H m z hx)

end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarSector
