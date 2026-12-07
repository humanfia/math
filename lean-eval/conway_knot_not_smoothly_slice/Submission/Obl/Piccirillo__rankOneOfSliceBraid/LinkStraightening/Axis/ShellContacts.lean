-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/ShellContacts.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ShellPresentation
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PageCard
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PolarGaps

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Geometry LeanEval.KnotTheory
open scoped Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh thirds)

noncomputable def PolarSeam.coarseEdge {h : R3 ≃ₜ R3} {S : MeasurableShell h} {σ l r : ℝ}
    (W : PolarSeam S σ l r) : CoarseEdge S.mesh :=
  ⟨{W.first,W.last},S.subcomplex W.edge,Finset.card_pair W.different⟩

theorem PolarSeam.hull {h : R3 ≃ₜ R3} {S : MeasurableShell h} {σ l r : ℝ}
    (W : PolarSeam S σ l r) : W.coarseEdge.hull = segment ℝ W.first W.last := by
  simp only [CoarseEdge.hull,PolarSeam.coarseEdge,Finset.coe_insert,Finset.coe_singleton,convexHull_pair]

theorem PolarSeam.card_page {h : R3 ≃ₜ R3} {S : MeasurableShell h} {σ l r : ℝ}
    (W : PolarSeam S σ l r) : Nat.card W.coarseEdge.Page = 1 :=
  (W.coarseEdge.card_pages W.different rfl).trans W.valence

namespace ShellCuts

variable {h : R3 ≃ₜ R3} {S : MeasurableShell h} {n : ℕ} (C : ShellCuts S n)

theorem center (i : Fin n) : C.m.level i ∈ Icc C.l C.r :=
  ⟨by linarith [(C.margin i).1,C.m.pos],by linarith [(C.margin i).2,C.m.pos]⟩

theorem increasing : StrictMono C.m.level := fun i j ij => by linarith [C.m.separated i j ij,C.m.pos]

/-- The two-page criterion for every single contact used to count glued
seams. It holds for the actual finite family, including the terminal hits. -/
theorem hit_pages (a : C.cuts.Hit) :
    C.cuts.hitTime a ∈ Ioo 0 1 ↔ Nat.card (C.cuts.hitEdge a).Page = 2 := by
  classical
  let D := C.cuts
  let e := D.hitEdge a
  let x := D.point a
  have hx := D.in_hitEdge a
  have ht := D.hit_time_mem a
  have coord := e.coord_interior hx (D.point_off a)
  have inK := C.inside a.1 ht
  have shell := measured_surface_in_shell C.m S.bounds.1 a.1 inK (C.level a.1 _ ht)
  have chart := S.regular x inK shell
  have restore : e.line (e.coord x) = x := e.line_coord hx
  have ch : ShellPointChart S.mesh.space (e.line (e.coord x)) (decide (x ∈ S.boundary.space)) := by
    rwa [restore]
  have val := shell_incident_triangles S.mesh S.finite e.first e.last e.ends.1
    (e.ends.2 ▸ e.property.1) coord _ ch
  have num := e.card_pages e.ends.1 e.ends.2
  have counts : Nat.card e.Page = if x ∈ S.boundary.space then 1 else 2 := by
    simpa only [decide_eq_true_eq] using num.trans val
  have ends := polar_seam_hits C.neg C.pos (C.center a.1) (D.path a.1)
    (C.start a.1) (C.finish a.1) (C.proper a.1) (D.hitTime a) ht
  constructor
  · intro u
    have off := Set.disjoint_left.mp (C.proper a.1) (mem_image_of_mem (D.path a.1) u)
    exact counts.trans (ite_eq_right off)
  · intro two
    have off : x ∉ S.boundary.space := by
      intro hit
      have one := counts.trans (ite_eq_left hit)
      exact (by decide : (1:ℕ) ≠ 2) (one.symm.trans two)
    exact ⟨lt_of_le_of_ne ht.1 (fun eq => off (C.neg.edge_subset (ends.1.mpr eq.symm))),
      lt_of_le_of_ne ht.2 (fun eq => off (C.pos.edge_subset (ends.2.mpr eq)))⟩

def sign (b : Bool) : ℝ := if b then 1 else -1
def endTime (b : Bool) : ℝ := if b then 1 else 0

def side (b : Bool) : PolarSeam S (sign b) C.l C.r := by
  cases b with
  | false => exact C.neg
  | true => exact C.pos

theorem pole_time (b : Bool) (i : Fin n) : C.cuts.hitTime (C.cuts.pole b i) = endTime b := by
  cases b with
  | false => exact (C.cuts.gaps i).order.first
  | true => exact (C.cuts.gaps i).order.last

theorem point_pole (b : Bool) (i : Fin n) :
    C.cuts.point (C.cuts.pole b i) = h (axialPoint (sign b*C.m.level i)) := by
  cases b with
  | false =>
    change C.cuts.path i (C.cuts.hitTime (C.cuts.pole false i)) = h (axialPoint ((-1)*C.m.level i))
    rw [C.pole_time,neg_one_mul]
    exact C.start i
  | true =>
    change C.cuts.path i (C.cuts.hitTime (C.cuts.pole true i)) = h (axialPoint (1*C.m.level i))
    rw [C.pole_time,one_mul]
    exact C.finish i

theorem pole_mem (b : Bool) (i : Fin n) : C.cuts.point (C.cuts.pole b i) ∈ (C.side b).coarseEdge.hull := by
  rw [PolarSeam.hull,C.point_pole]
  exact openSegment_subset_segment ℝ _ _ ((C.side b).inside _ (C.center i))

theorem hit_iff_pole (b : Bool) (a : C.cuts.Hit) :
    C.cuts.hitEdge a = (C.side b).coarseEdge ↔ a = C.cuts.pole b a.1 := by
  let D := C.cuts
  have hit := D.in_hitEdge a
  constructor
  · intro eq
    have inSide : D.point a ∈ (C.side b).coarseEdge.hull := eq ▸ hit
    rw [PolarSeam.hull] at inSide
    have ends := polar_seam_hits C.neg C.pos (C.center a.1) _ (C.start a.1) (C.finish a.1)
      (C.proper a.1) _ (D.hit_time_mem a)
    have clock : D.hitTime a = endTime b := by
      cases b with
      | false => exact ends.1.mp inSide
      | true => exact ends.2.mp inSide
    apply D.point_injective
    cases b <;> exact congrArg (D.path a.1) (clock.trans (C.pole_time _ a.1).symm)
  · intro eq
    exact (D.hitEdge a).unique (D.point_off a) hit (eq.symm ▸ C.pole_mem b a.1)

end ShellCuts
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
