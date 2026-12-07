-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/RealizedBand.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.ClippedSpine
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.RealizedRays
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.IntervalGraphs

/-! The closed middle band of the lifted marked mass is a product.
Its reparametrizations preserve every carried level and side. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
namespace MarkedPatchData

open Set Function Filter Topology Geometry LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra (LiftedCells)
open Submission.Lib.LiftedPolyhedra.MarkedWeights

variable {Y ι : Type} [TopologicalSpace Y] [T2Space Y] {q : Y → R3} {T : SimplicialComplex ℝ R3}
    {F : LiftedCells q T ι} [Fintype ι] [Fintype F.vertices] [DecidableEq F.vertices]
    {S U : Set Y} {level side : Set R3} (D : MarkedPatchData F S U level side)

abbrev midWeights := Submission.Lib.LiftedPolyhedra.MarkedWeights.level F.faces D.marked (1/2)
abbrev closedBand := D.height ⁻¹' Icc (1/4:ℝ) (3/4)

theorem midWeights_compact : IsCompact D.midWeights :=
  (compact_body _).inter_right (isClosed_eq (continuous_mass D.marked) continuous_const)

def midBody (z : D.midWeights) : body F.faces := ⟨z.val,z.property.1⟩

theorem mid_mix (z : D.midWeights) : mass D.marked (D.midBody z).val ∈ Ioo (0:ℝ) 1 := by
  rw [show mass D.marked (D.midBody z).val = 1/2 from z.property.2]
  constructor <;> norm_num

private def bandTime (t : unitInterval) : ℝ := 1/4+(t:ℝ)/2

private theorem bandTime_mem (t : unitInterval) : bandTime t ∈ Icc (1/4:ℝ) (3/4) := by
  dsimp [bandTime]
  constructor <;> linarith [t.property.1,t.property.2]

private theorem bandTime_inner (t : unitInterval) : bandTime t ∈ Ioo (0:ℝ) 1 := by
  have h := bandTime_mem t
  constructor <;> linarith [h.1,h.2]

def intervalPoint (z : D.midWeights) (t : ℝ) : Y :=
  (D.realization (RealizedRadial.ray F D.marked (D.midBody z) (D.mid_mix z) t)).val

theorem intervalPoint_height (z : D.midWeights) {t : ℝ} (ht : t ∈ Icc 0 1) :
    D.height (D.intervalPoint z t) = t := by
  rw [intervalPoint,D.height_at,RealizedRadial.ray_on F D.marked _ _ ht]
  exact mass_shift (body_simplex z.property.1) (D.mid_mix z).1 t

theorem intervalPoint_continuous : Continuous (fun p : D.midWeights × ℝ => D.intervalPoint p.1 p.2) := by
  have h := continuous_shift D.marked (fun p : D.midWeights × ℝ => p.1.val)
    (fun p => (projIcc 0 1 zero_le_one p.2).val) (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp ((continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).comp continuous_snd))
    (fun p => body_simplex p.1.property.1) (fun p => D.mid_mix p.1)
  exact continuous_subtype_val.comp (D.realization.continuous.comp (h.subtype_mk _))

private def closedPoint (p : D.midWeights × unitInterval) : D.closedBand :=
  ⟨D.intervalPoint p.1 (bandTime p.2),by
    change D.height (D.intervalPoint p.1 (bandTime p.2)) ∈ Icc _ _
    rw [D.intervalPoint_height _ (Ioo_subset_Icc_self (bandTime_inner _))]
    exact bandTime_mem _⟩

/-- A homeomorphism from the full closed product, with its exact ambient
point specified at every parameter. -/
theorem closed_coordinates :
    ∃ e : (D.midWeights × unitInterval) ≃ₜ D.closedBand,
      ∀ z t, (e (z,t)).val = D.intervalPoint z (1/4+(t:ℝ)/2) := by
  let := isCompact_iff_compactSpace.mp D.midWeights_compact
  have c : Continuous D.closedPoint := (D.intervalPoint_continuous.comp (continuous_fst.prodMk
    ((continuous_const.add ((continuous_subtype_val.comp continuous_snd).div_const 2)) :
      Continuous (fun p : D.midWeights × unitInterval => bandTime p.2)))).subtype_mk _
  have bij : Bijective D.closedPoint := by
    constructor
    · rintro ⟨z,t⟩ ⟨v,u⟩ eq
      have height (x : D.midWeights) (s : unitInterval) : D.height (D.closedPoint (x,s)).val = bandTime s :=
        D.intervalPoint_height _ (Ioo_subset_Icc_self (bandTime_inner _))
      have same := (height z t).symm.trans ((congrArg (fun y : D.closedBand => D.height y.val) eq).trans (height v u))
      have tu : t = u := Subtype.ext (by dsimp [bandTime] at same; linarith)
      subst u
      have rays := D.realization.injective (Subtype.ext (congrArg (fun d : D.closedBand => d.val) eq) :
        D.realization (RealizedRadial.ray F D.marked (D.midBody z) (D.mid_mix z) (bandTime t)) =
          D.realization (RealizedRadial.ray F D.marked (D.midBody v) (D.mid_mix v) (bandTime t)))
      have pull (x : D.midWeights) : shift D.marked (1/2) (RealizedRadial.ray F D.marked
          (D.midBody x) (D.mid_mix x) (bandTime t)).val = x.val := by
        obtain ⟨i,wi⟩ := RealizedRadial.has_carrier F (D.midBody x)
        rw [RealizedRadial.ray_on F D.marked _ _ (Ioo_subset_Icc_self (bandTime_inner _)),
          shift_shift wi (D.mid_mix x) (bandTime_inner t)]
        have eq : mass D.marked (D.midBody x).val = 1/2 := x.property.2
        rw [← eq,shift_same wi.1 (D.mid_mix x)]
        rfl
      exact Prod.ext (Subtype.ext ((pull z).symm.trans
        ((congrArg (fun b : body F.faces => shift D.marked (1/2) b.val) rays).trans (pull v)))) rfl
    · intro y
      have h : D.height y.val ∈ Icc (1/4:ℝ) (3/4) := y.property
      have yf := belongs_of_positive D.realization D.marked (show 0 < D.height y.val by linarith [h.1])
      let w := D.realization.symm ⟨y.val,yf⟩
      have yw : (D.realization w).val = y.val := congrArg Subtype.val (D.realization.apply_symm_apply _)
      have mw : mass D.marked w.val = D.height y.val := (D.height_at w).symm.trans (congrArg D.height yw)
      have mix : mass D.marked w.val ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h.1],by linarith [h.2]⟩
      have half : (1/2:ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
      let z : D.midWeights := ⟨shift D.marked (1/2) w.val,shift_level ⟨w.property,mix⟩ half⟩
      let t : unitInterval := ⟨2*(D.height y.val-1/4),by constructor <;> linarith [h.1,h.2]⟩
      have tt : bandTime t = mass D.marked w.val := by dsimp [bandTime,t]; linarith
      obtain ⟨i,wi⟩ := RealizedRadial.has_carrier F w
      have back : RealizedRadial.ray F D.marked (D.midBody z) (D.mid_mix z) (bandTime t) = w := by
        apply Subtype.ext
        rw [RealizedRadial.ray_on F D.marked _ _ (Ioo_subset_Icc_self (bandTime_inner _)),tt]
        exact (shift_shift wi mix half _).trans (shift_same wi.1 mix)
      exact ⟨(z,t),Subtype.ext ((congrArg (fun b : body F.faces => (D.realization b).val) back).trans yw)⟩
  exact ⟨c.homeoOfEquivCompactToT2 (f := Equiv.ofBijective D.closedPoint bij),fun _ _ => rfl⟩

theorem intervalPoint_preserves (K : Set R3) (member : K ∈ ({level,side} : Set (Set R3))) (z : D.midWeights)
    {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    q (D.intervalPoint z a) ∈ K ↔ q (D.intervalPoint z b) ∈ K := by
  suffices forward : ∀ {t u : ℝ}, t ∈ Ioo 0 1 → u ∈ Ioo 0 1 →
      q (D.intervalPoint z t) ∈ K → q (D.intervalPoint z u) ∈ K from ⟨forward ha hb,forward hb ha⟩
  intro t u ht hu h
  let r := RealizedRadial.ray F D.marked (D.midBody z) (D.mid_mix z)
  have read (v : ℝ) : q (D.intervalPoint z v) = evaluate F.pos (r v).val := D.projects (r v)
  obtain ⟨i,mem,sub⟩ := D.carries K member (r t) ((read t) ▸ h)
  obtain ⟨j,zj⟩ := RealizedRadial.has_carrier F (D.midBody z)
  have tEq : (r t).val = shift D.marked t z.val := RealizedRadial.ray_on F _ _ _ (Ioo_subset_Icc_self ht)
  have mix : mass D.marked (r t).val ∈ Ioo (0:ℝ) 1 := by
    rw [tEq,mass_shift (body_simplex z.property.1) (M := D.marked) (show 0 < mass D.marked z.val from (D.mid_mix z).1)]; exact ht
  have uEq : shift D.marked u (r t).val = (r u).val := by
    rw [tEq,RealizedRadial.ray_on F _ _ _ (Ioo_subset_Icc_self hu)]
    exact shift_shift zj (D.mid_mix z) ht u
  rw [read]
  exact sub (RealizedRadial.in_hull F (uEq ▸ shift_mem mem mix (Ioo_subset_Icc_self hu)))

end MarkedPatchData
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
