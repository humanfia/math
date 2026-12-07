-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/ClippedSpine.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.RegularLiftedPatch
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.TerminalSpine

/-! The marked closed side of a regular neighborhood retracts onto the same
lifted disk image. This controls two-sheeted covers after clipping. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
namespace MarkedPatchData

open Set Function Geometry Topology LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra (LiftedCells)
open Submission.Lib.LiftedPolyhedra.MarkedWeights

variable {Y ι : Type} [TopologicalSpace Y] {q : Y → R3} {T : SimplicialComplex ℝ R3}
    {F : LiftedCells q T ι} [Fintype ι] [Fintype F.vertices] {S U : Set Y} {level side : Set R3}
    (D : MarkedPatchData F S U level side)

def height : Y → ℝ := ambientMass D.realization D.marked

def clipped : Set Y := {y | 1/2 ≤ D.height y ∧ q y ∈ side}

theorem height_at (w : body F.faces) : D.height (D.realization w).val = mass D.marked w.val :=
  ambientMass_apply D.realization D.marked w

theorem height_continuous [T2Space Y] : Continuous D.height := by
  classical
  exact continuous_ambientMass _ _ D.star

theorem height_on_mark {x : Y} (xs : x ∈ S) : D.height x = 1 := by
  classical
  obtain ⟨w,hw⟩ := D.realization.surjective ⟨x,D.contains xs⟩
  have eq := congrArg Subtype.val hw
  change (D.realization w).val = x at eq
  rw [← eq,D.height_at]
  exact mass_of_face ((D.recognizes w).mpr (eq.symm ▸ xs))

theorem clipped_inside : D.clipped ⊆ F.space :=
  fun _ h => belongs_of_positive D.realization D.marked ((by norm_num : (0:ℝ)<1/2).trans_le h.1)

theorem clipped_compact [T2Space Y] (qcont : Continuous q) (cl : IsClosed side) : IsCompact D.clipped :=
  (compact_patch D.realization).of_isClosed_subset
    ((isClosed_le continuous_const D.height_continuous).inter (cl.preimage qcont)) D.clipped_inside

theorem mark_in_clipped (sSide : MapsTo q S side) : S ⊆ D.clipped := fun x hx =>
  ⟨(by norm_num : (1/2:ℝ) ≤ 1).trans_eq (D.height_on_mark hx).symm,sSide hx⟩

/-- Run the barycentric retraction inside a lifted simplex contained in
the chosen closed side. Every intermediate point remains in that side. -/
theorem clipped_retract (sSide : MapsTo q S side) :
    S ⊆ D.clipped ∧ ∃ H : unitInterval × D.clipped → D.clipped, Continuous H ∧
      (∀ x, H (0,x) = x) ∧ (∀ x, (H (1,x)).val ∈ S) ∧
      ∀ t x, x.val ∈ S → H (t,x) = x := by
  classical
  let e := D.realization
  let M := D.marked
  let w (x : D.clipped) := e.symm ⟨x.val,D.clipped_inside x.property⟩
  have eq (x : D.clipped) : (e (w x)).val = x.val := congrArg Subtype.val (e.apply_symm_apply _)
  have weight (x : D.clipped) : 1/2 ≤ mass M (w x).val :=
    x.property.1.trans_eq ((congrArg D.height (eq x).symm).trans (D.height_at _))
  have pos (x : D.clipped) : 0 < mass M (w x).val := (by norm_num : (0:ℝ) < 1/2).trans_le (weight x)
  have supported (x : D.clipped) : ∃ i, (w x).val ∈ face (F.lifts i) ∧ F.hull i ⊆ side := by
    apply D.carries side (by simp) (w x)
    exact ((D.projects (w x)).symm.trans (congrArg q (eq x))).symm ▸ x.property.2
  let R (t : unitInterval) (x : D.clipped) : body F.faces := by
    refine ⟨deform M t.val (w x).val,?_⟩
    obtain ⟨i,wi,_⟩ := supported x
    exact mem_iUnion₂.mpr ⟨_,F.in_faces.mpr ⟨i,rfl⟩,deform_mem wi (pos x) t.property⟩
  have stay (t : unitInterval) (x : D.clipped) : (e (R t x)).val ∈ D.clipped := by
    obtain ⟨i,wi,within⟩ := supported x
    have wt := mass_deform wi (pos x) t.val
    have m1 := (mass_unit M wi.1).2
    have rise := mul_nonneg t.property.1 (sub_nonneg.mpr m1)
    constructor
    · rw [D.height_at]
      change 1/2 ≤ mass M (deform M t.val (w x).val)
      rw [wt]
      nlinarith [weight x]
    · rw [D.projects]
      exact within (RealizedRadial.in_hull F (deform_mem wi (pos x) t.property))
  let H (p : unitInterval × D.clipped) : D.clipped := ⟨(e (R p.1 p.2)).val,stay p.1 p.2⟩
  have cw : Continuous w := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have cweight : Continuous (fun p : unitInterval × D.clipped => (w p.2).val) :=
    (continuous_subtype_val.comp cw).comp continuous_snd
  have cp := (continuousOn_project M).comp_continuous cweight (fun p => pos p.2)
  have ct := continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : unitInterval × D.clipped → unitInterval))
  have cR : Continuous (fun p : unitInterval × D.clipped => R p.1 p.2) :=
    (((continuous_const.sub ct).smul cweight).add (ct.smul cp)).subtype_mk _
  have zero (x : D.clipped) : R 0 x = w x := Subtype.ext (by change deform M 0 (w x).val = _; simp [deform])
  refine ⟨D.mark_in_clipped sSide,H,(continuous_subtype_val.comp (e.continuous.comp cR)).subtype_mk _,?_,?_,?_⟩
  · intro x
    exact Subtype.ext ((congrArg (fun u : body F.faces => (e u).val) (zero x)).trans (eq x))
  · intro x
    apply (D.recognizes (R 1 x)).mp
    obtain ⟨i,wi,_⟩ := supported x
    have inM := face_mono Finset.inter_subset_right (project_mem wi (pos x))
    change deform M 1 (w x).val ∈ face M
    simpa [deform] using inM
  · intro t x hx
    have wm := (D.recognizes (w x)).mpr ((eq x).symm ▸ hx)
    have stayW : R t x = w x := by
      apply Subtype.ext
      change (1-t.val) • (w x).val + t.val • project M (w x).val = (w x).val
      rw [project_of_face wm,← add_smul,sub_add_cancel,one_smul]
    exact Subtype.ext ((congrArg (fun u : body F.faces => (e u).val) stayW).trans (eq x))

theorem clipped_sections (sSide : MapsTo q S side) (split : DoubleCoversSplit S) : DoubleCoversSplit D.clipped := by
  obtain ⟨sub,H,cont,start,last,fixed⟩ := D.clipped_retract sSide
  exact sections_of_spine split sub H cont start last fixed

end MarkedPatchData
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
