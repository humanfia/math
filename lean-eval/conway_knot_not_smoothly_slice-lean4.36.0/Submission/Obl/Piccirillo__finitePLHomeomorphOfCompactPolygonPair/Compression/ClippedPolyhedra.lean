-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/ClippedPolyhedra.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.ClippedSpine
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SquareCap

/-! Both faces of the cut neighborhood have an explicit finite
polyhedral presentation upstairs, including their common corner. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
namespace MarkedPatchData

open Set Function Geometry Topology LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra (LiftedCells PolyhedralSheet)
open Submission.Lib.LiftedPolyhedra.MarkedWeights
open Submission.Lib.PolyhedralRegions

variable {Y ι : Type} [TopologicalSpace Y] {q : Y → R3} {T : SimplicialComplex ℝ R3}
    {F : LiftedCells q T ι} [Fintype ι] [Fintype F.vertices] {S U : Set Y} {level side : Set R3}
    (D : MarkedPatchData F S U level side)

/-- Recognize a closed affine condition on the mass and the projection by
restricting each original simplex sheet to its corresponding polyhedron. -/
theorem conditioned_sheets (P : R3 → ℝ → Prop) (positive : ∀ x a, P x a → 0 < a)
    (geometry : ∀ W : R3 →ᵃ[ℝ] ℝ, IsClosed {x | P x (W x)} ∧ HasCutPlanes {x | P x (W x)}) :
    ∃ R : ι → PolyhedralSheet q, (⋃ i, (R i).image) = {y | P (q y) (D.height y)} := by
  classical
  choose W read using RealizedRadial.affine_mass F D.marked
  let b (i : ι) := F.hull i ∩ {x | P x (W i x)}
  let R (i : ι) : PolyhedralSheet q :=
    ⟨b i,((F.simplex i).finite_toSet.isCompact_convexHull ℝ).inter_right (geometry (W i)).1,
      cuts_inter (cuts_convexHull _) (geometry (W i)).2,F.sheet i,(F.continuous i).mono inter_subset_left,
      fun x hx => F.section_eq i x hx.1⟩
  refine ⟨R,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨i,x,⟨xi,condition⟩,rfl⟩ := mem_iUnion.mp hy
    obtain ⟨v,vi,vx⟩ := (F.image_weights i).symm.subset xi
    let w : body F.faces := ⟨v,mem_iUnion₂.mpr ⟨_,F.in_faces.mpr ⟨i,rfl⟩,vi⟩⟩
    have eq : (D.realization w).val = F.sheet i x := (D.onCell i w vi).trans (congrArg (F.sheet i) vx)
    change P (q (F.sheet i x)) (D.height (F.sheet i x))
    rw [F.section_eq i x xi,← eq,D.height_at,← read i v vi]
    exact vx.symm ▸ condition
  · intro hy
    have pos := positive _ _ hy
    have yf := belongs_of_positive D.realization D.marked pos
    let w := D.realization.symm ⟨y,yf⟩
    have eq : (D.realization w).val = y := congrArg Subtype.val (D.realization.apply_symm_apply _)
    obtain ⟨i,wi⟩ := RealizedRadial.has_carrier F w
    let x := evaluate F.pos w.val
    have px : q y = x := (congrArg q eq.symm).trans (D.projects w)
    have wx : D.height y = W i x := (congrArg D.height eq.symm).trans ((D.height_at w).trans (read i _ wi).symm)
    have cond : P x (W i x) := (congrArg₂ P px wx) ▸ hy
    exact mem_iUnion.mpr ⟨i,x,⟨RealizedRadial.in_hull F wi,cond⟩,(D.onCell i w wi).symm.trans eq⟩

private theorem affine_comparisons (W : R3 →ᵃ[ℝ] ℝ) (c : ℝ) :
    HasCutPlanes {x | c ≤ W x} ∧ HasCutPlanes {x | W x = c} := by
  let h := W-AffineMap.const ℝ R3 c
  have pos : {x | 0 ≤ h x} = {x | c ≤ W x} := by ext x; change 0 ≤ W x - c ↔ c ≤ W x; exact sub_nonneg
  have neg : {x | 0 ≤ (-h) x} = {x | W x ≤ c} := by
    ext x
    change 0 ≤ -(W x-c) ↔ W x ≤ c
    rw [neg_nonneg,sub_nonpos]
  have ge := pos ▸ cuts_half h
  have le := neg ▸ cuts_half (-h)
  refine ⟨ge,?_⟩
  have eq : {x | c ≤ W x} ∩ {x | W x ≤ c} = {x | W x = c} := by
    ext x
    exact ⟨fun hx => le_antisymm hx.2 hx.1,fun hx => ⟨hx.ge,hx.le⟩⟩
  exact eq ▸ cuts_inter ge le

def clippedRim : Set Y := {y | y ∈ D.clipped ∧ (D.height y = 1/2 ∨ q y ∈ level)}

theorem clipped_sheets (closed : IsClosed side) (cut : HasCutPlanes side) :
    ∃ R : ι → PolyhedralSheet q, (⋃ i, (R i).image) = D.clipped := by
  apply D.conditioned_sheets (fun x a => 1/2 ≤ a ∧ x ∈ side)
    (fun _ _ hx => (by norm_num : (0:ℝ)<1/2).trans_le hx.1)
  intro W
  exact ⟨(isClosed_le continuous_const W.continuous_of_finiteDimensional).inter closed,
    cuts_inter (affine_comparisons W _).1 cut⟩

theorem clipped_rim_sheets (cs : IsClosed side) (cl : IsClosed level)
    (s : HasCutPlanes side) (l : HasCutPlanes level) :
    ∃ R : ι → PolyhedralSheet q, (⋃ i, (R i).image) = D.clippedRim := by
  apply D.conditioned_sheets (fun x a => (1/2 ≤ a ∧ x ∈ side) ∧ (a = 1/2 ∨ x ∈ level))
    (fun _ _ hx => (by norm_num : (0:ℝ)<1/2).trans_le hx.1.1)
  intro W
  obtain ⟨ge,eq⟩ := affine_comparisons W (1/2)
  have cw := W.continuous_of_finiteDimensional
  exact ⟨((isClosed_le continuous_const cw).inter cs).inter ((isClosed_eq cw continuous_const).union cl),
    cuts_inter (cuts_inter ge s) (eq.union l)⟩

end MarkedPatchData
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
