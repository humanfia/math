import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.EscapeFace
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.FiniteFlux

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, EscapeScales.lean. -/

/-!
# The ten cutoff scales on a one-point end

The three long chord cutoffs are identically one. The escaping vertex
contributes its radial monomial times a smooth positive unit. The three
finite chords retain their ordinary collision monomials.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderSector

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open Set Filter Topology
open scoped ContDiff

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderSector (globalScale logSlots logUnit)

noncomputable section

variable (s : CylinderSector (Coord 19)) {a f : Fin 4} (af : a ≠ f)
variable {p q : SmoothLoop} {H : SmoothFamily p q}

def escapeUnit (x : Coord 19) : ℝ := (Real.sqrt ((s.scale af x)^2 + ‖s.escapeDirection af x‖^2))⁻¹

theorem escapeUnit_pos {x : Coord 19} (hx : s.valid x) : 0 < s.escapeUnit af x := by
  have hn := norm_pos_iff.mpr (s.escapeDirection_ne af hx)
  exact inv_pos.mpr (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hn)))

theorem smoothAt_log_escapeUnit {x : Coord 19} (hx : s.valid x) :
    ContDiffAt ℝ ∞ (fun y ↦ Real.log (s.escapeUnit af y)) x := by
  have hd := s.smoothAt_escapeDirection af hx
  have hsq := (contDiff_norm_sq ℝ).contDiffAt.comp x hd
  have hn := norm_pos_iff.mpr (s.escapeDirection_ne af hx)
  have hp := add_pos_of_nonneg_of_pos (sq_nonneg (s.scale af x)) (sq_pos_of_pos hn)
  have hs := (((s.smooth_scale af).contDiffAt.pow 2).add hsq).sqrt hp.ne'
  exact (hs.inv (Real.sqrt_pos.mpr hp).ne').log (s.escapeUnit_pos af hx).ne'

theorem radius_escapePoint {x : Coord 19} (hr : 0 < s.scale af x) :
    inverseVertexRadius (s.escapePoint af x) = s.scale af x * s.escapeUnit af x := by
  let r := s.scale af x
  let D := ‖s.escapeDirection af x‖
  have he : 1 + (D / r)^2 = (r^2+D^2)/r^2 := by field_simp [r,hr.ne']
  simp only [inverseVertexRadius,s.norm_escapePoint af hr,escapeUnit]
  change (Real.sqrt (1 + (D/r)^2))⁻¹ = r * (Real.sqrt (r^2+D^2))⁻¹
  rw [he,Real.sqrt_div (add_nonneg (sq_nonneg _) (sq_nonneg _)),Real.sqrt_sq hr.le,inv_div,div_eq_mul_inv]

def incident (f : Fin 4) (e : Fin 6) : Prop := firstVertex e = f ∨ lastVertex e = f

local instance (f : Fin 4) (e : Fin 6) : Decidable (incident f e) := inferInstanceAs (Decidable (_ ∨ _))

def escapeSlots (slots : Fin 3 ↪ Fin 19) (k : Fin 10) : Finset (Fin 19) :=
  Fin.addCases (m := 6) (n := 4) (fun e ↦ if incident f e then ∅ else s.logSlots slots (Fin.castAdd 4 e))
    (fun i ↦ if i = f then (s.radialIndices af).map slots else ∅) k

def escapeLogUnit (k : Fin 10) : Coord 19 → ℝ :=
  Fin.addCases (m := 6) (n := 4) (fun e ↦ if incident f e then fun _ ↦ 1 else s.logUnit (Fin.castAdd 4 e))
    (fun i ↦ if i = f then fun x ↦ Real.log (s.escapeUnit af x) else s.logUnit (Fin.natAdd 6 i)) k

def openedScale (k : Fin 10) (x : Coord 19) : ℝ :=
  Fin.addCases (m := 6) (n := 4) (fun e ↦ ‖s.openedPoint af (lastVertex e) x - s.openedPoint af (firstVertex e) x‖)
    (fun i ↦ inverseVertexRadius (s.openedPoint af i x)) k

theorem smoothAt_escapeLogUnit (k : Fin 10) {x : Coord 19} (hx : s.valid x) :
    ContDiffAt ℝ ∞ (s.escapeLogUnit af k) x := by
  induction k using Fin.addCases (m := 6) (n := 4) with
  | left e =>
    simp only [escapeLogUnit,Fin.addCases_left]
    split
    · exact contDiffAt_const
    · exact s.smoothAt_logUnit _ hx
  | right i =>
    simp only [escapeLogUnit,Fin.addCases_right]
    split
    · exact s.smoothAt_log_escapeUnit af hx
    · exact s.smoothAt_logUnit _ hx

theorem escapeSlots_radial (slots : Fin 3 ↪ Fin 19) {z : Fin 10} {l : Fin 19} (hl : l ∈ s.escapeSlots af slots z) :
    ∃ k, slots k = l ∧ (k ∈ s.radialIndices af ∨
      ∃ (i j : Fin 4) (h : i ≠ j), i ≠ f ∧ j ≠ f ∧ k ∈ s.radialIndices h) := by
  induction z using Fin.addCases (m := 6) (n := 4) with
  | left e =>
    by_cases hi : incident f e
    · simp [escapeSlots,hi] at hl
    · simp only [escapeSlots,Fin.addCases_left,ite_eq_right hi,logSlots,Finset.mem_map] at hl
      obtain ⟨k,hk,he⟩ := hl
      exact ⟨k,he,Or.inr ⟨_,_,endpoints_distinct e,fun h ↦ hi (.inl h),fun h ↦ hi (.inr h),hk⟩⟩
  | right i =>
    by_cases hi : i = f
    · simp only [escapeSlots,Fin.addCases_right,ite_eq_left hi,Finset.mem_map] at hl
      obtain ⟨k,hk,he⟩ := hl
      exact ⟨k,he,Or.inl hk⟩
    · simp [escapeSlots,hi] at hl

theorem openedScale_long {R : ℝ} {x : Coord 19} (hpos : 0 < s.scale af x) (hg : s.escapeGood af H R x)
    {e : Fin 6} (he : incident f e) : Real.exp 1 < s.openedScale af (Fin.castAdd 4 e) x := by
  rcases he with h | h
  · have hj : lastVertex e ≠ f := fun hj ↦ endpoints_distinct e (h.trans hj.symm)
    simpa only [openedScale,Fin.addCases_left,openedPoint,ite_eq_left h,ite_eq_right hj,norm_sub_rev (s.point _ x)] using
      s.escapePoint_far_from af H hpos hg (lastVertex e)
  · have hi : firstVertex e ≠ f := fun hi ↦ endpoints_distinct e (hi.trans h.symm)
    simpa only [openedScale,Fin.addCases_left,openedPoint,ite_eq_left h,ite_eq_right hi] using
      s.escapePoint_far_from af H hpos hg (firstVertex e)

theorem escape_logCut (slots : Fin 3 ↪ Fin 19) (hr : ∀ x l, s.ratios x l = x (slots l))
    {R : ℝ} {x : Coord 19} (hx : s.valid x) (hg : s.escapeGood af H R x) (hp : ∀ l, 0 < s.ratios x l)
    (m : ℕ) (z : Fin 10) : logCut m (s.escapeSlots af slots z) (s.escapeLogUnit af z) x =
      Real.smoothTransition (m + Real.log (s.openedScale af z x)) := by
  have hpos : 0 < s.scale af x := sectorScale_pos _ hp _
  induction z using Fin.addCases (m := 6) (n := 4) with
  | left e =>
    by_cases hi : incident f e
    · have hl := Real.lt_log_iff_exp_lt (x := (1 : ℝ)) (lt_trans (Real.exp_pos 1) (s.openedScale_long af hpos hg hi))
      have hone := (hl.mpr (s.openedScale_long af hpos hg hi)).le
      simp only [logCut,sectorLog,escapeSlots,escapeLogUnit,Fin.addCases_left,ite_eq_left hi,Finset.sum_empty,add_zero]
      have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
      rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (m:ℝ)+1),
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (m:ℝ)+Real.log (s.openedScale af (Fin.castAdd 4 e) x))]
    · have h₁ : firstVertex e ≠ f := fun h ↦ hi (.inl h)
      have h₂ : lastVertex e ≠ f := fun h ↦ hi (.inr h)
      have hs : s.openedScale af (Fin.castAdd 4 e) x = s.globalScale (Fin.castAdd 4 e) x := by
        simp only [openedScale,globalScale,Fin.addCases_left,openedPoint,ite_eq_right h₁,ite_eq_right h₂]
      simp only [logCut,hs,escapeSlots,escapeLogUnit,Fin.addCases_left,ite_eq_right hi,s.globalScale_log slots hr hp]
  | right i =>
    by_cases hi : i = f
    · subst i
      have hs := Real.log_prod (s := s.radialIndices af) (f := s.ratios x) (fun k _ ↦ (hp k).ne')
      have hunit := s.escapeUnit_pos af hx
      simp only [logCut,escapeSlots,escapeLogUnit,openedScale,Fin.addCases_right,openedPoint,ite_true,
        eq_self,sectorLog,Finset.sum_map,← hr,s.radius_escapePoint af hpos]
      rw [Real.log_mul hpos.ne' hunit.ne',s.scale_product,hs,add_comm (Real.log (s.escapeUnit af x))]
    · simp [logCut,sectorLog,escapeSlots,escapeLogUnit,openedScale,openedPoint,hi,logUnit]

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderSector
