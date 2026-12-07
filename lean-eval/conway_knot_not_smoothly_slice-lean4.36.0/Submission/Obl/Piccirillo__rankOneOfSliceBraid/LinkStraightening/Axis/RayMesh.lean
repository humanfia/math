-- Adapted from this LOT tree, o154/x0408 at f8aa8bb, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RayMesh.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.GenericRay
import Submission.Lib.PolyhedralRegions.Cells

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter Geometry LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Lib.PolyhedralRegions Submission.Lib.AffineArrangement

theorem cut_planes_intersection {S T : Set R3} (cs : HasCutPlanes S) (ct : HasCutPlanes T) :
    HasCutPlanes (S ∩ T) := by
  classical
  obtain ⟨F,hF⟩ := cs
  obtain ⟨G,hG⟩ := ct
  refine ⟨F ∪ G,fun A h => ?_⟩
  exact (hF A (Finset.subset_union_left.trans h)).inter (hG A (Finset.subset_union_right.trans h))

/-- The nonnegative set of a scalar finite-affine selection is cut out by its
own supporting planes. On each relative open cell, the signs of the candidates
are fixed and continuity makes the selected sign constant. -/
theorem cuts_scalar_superlevel (f : R3 → ℝ) (cf : Continuous f) (Ff : Formulas f) :
    HasCutPlanes {x | 0 ≤ f x} := by
  classical
  obtain ⟨F,sel⟩ := Ff
  refine ⟨F,fun A incl x hx => ?_⟩
  let S := {y : R3 | 0 ≤ f y}
  let B := F.filter (fun L => L x < 0)
  let V := ⋃ L ∈ B, {y : R3 | f y = L y}
  have closedS : IsClosed S := isClosed_le continuous_const cf
  have closedV : IsClosed V := B.finite_toSet.isClosed_biUnion (fun L _ =>
    isClosed_eq cf L.continuous_of_finiteDimensional)
  have cover : Cc A x ⊆ S ∪ V := by
    intro y hy
    by_cases pos : 0 ≤ f y
    · exact Or.inl pos
    · obtain ⟨L,hL,eq⟩ := sel y
      have negative : L x < 0 := lt_of_not_ge (fun nn => pos (eq ▸ (hy L (incl hL)).mpr nn))
      exact Or.inr (mem_iUnion₂.mpr ⟨L,Finset.mem_filter.mpr ⟨hL,negative⟩,eq⟩)
  have all : Cc A x ⊆ S := by
    intro y hy
    by_contra outside
    obtain ⟨p,hp,pos,neg⟩ := isPreconnected_closed_iff.mp (convex_open_cell A x).isPreconnected
      S V closedS closedV cover ⟨x,self_mem_Cc x,hx⟩ ⟨y,hy,(cover hy).resolve_left outside⟩
    obtain ⟨L,hL,eq⟩ := mem_iUnion₂.mp neg
    obtain ⟨hF,hxL⟩ := Finset.mem_filter.mp hL
    exact hxL.not_ge ((hp L (incl hF)).mp (eq ▸ pos))
  exact (closed_cell_subset_closure A x).trans (closure_minimal all closedS)

theorem cuts_scalar_zero (f : R3 → ℝ) (cf : Continuous f) (Ff : Formulas f) : HasCutPlanes {x | f x = 0} := by
  have neg : Formulas (fun x => -f x) := by simpa only [zero_sub] using! (Formulas.const 0).sub Ff
  have eq : {x | f x = 0} = {x | 0 ≤ f x} ∩ {x | 0 ≤ -f x} := by
    ext x; simp only [mem_ofPred_eq,mem_inter_iff,neg_nonneg]; exact ⟨fun h => ⟨h.ge,h.le⟩,fun h => le_antisymm h.2 h.1⟩
  rw [eq]
  exact cut_planes_intersection (cuts_scalar_superlevel f cf Ff) (cuts_scalar_superlevel _ cf.neg neg)

/-- Cut the inverse image of a closed angular ray and its zero boundary by
one finite geometric triangulation within a bounded polyhedron. -/
theorem angular_ray_mesh {D : Set R3} (bd : Bornology.IsBounded D) (cut : HasCutPlanes D)
    (s : ℝ) (q : R3 → ℂ) (cq : Continuous q) (Fq : Formulas q) :
    ∃ K J : SimplicialComplex ℝ R3, K.faces.Finite ∧ J ≤ K ∧
      K.space = D ∩ {x | rayHeight s (q x) = 0 ∧ 0 ≤ (q x).im} ∧
      J.space = D ∩ {x | q x = 0} := by
  classical
  let f := rayHeight s ∘ q
  let g (x : R3) := (q x).im
  have cg : Continuous g := Complex.continuous_im.comp cq
  have Fg : Formulas g := (Formulas.affine Complex.imLm.toAffineMap).comp Fq
  have cF : HasCutPlanes {x | f x = 0} := cuts_scalar_zero _ ((rayHeight s).continuous_of_finiteDimensional.comp cq)
    ((Formulas.affine (rayHeight s).toAffineMap).comp Fq)
  let R := D ∩ {x | f x = 0 ∧ 0 ≤ g x}
  let Z := D ∩ {x | q x = 0}
  have cr : HasCutPlanes R := cut_planes_intersection cut (cut_planes_intersection cF (cuts_scalar_superlevel _ cg Fg))
  have zero : {x | q x = 0} = {x | f x = 0} ∩ {x | g x = 0} := by
    ext x
    constructor
    · intro h
      change q x = 0 at h
      exact ⟨by simp [f,h],by simp [g,h]⟩
    · rintro ⟨hf,hg⟩
      apply Complex.ext _ hg
      change (q x).re+s*(q x).im = 0 at hf
      change (q x).im = 0 at hg
      simpa [hg] using hf
  have cz : HasCutPlanes Z := by
    change HasCutPlanes (D ∩ {x | q x = 0})
    rw [zero]
    exact cut_planes_intersection cut (cut_planes_intersection cF (cuts_scalar_zero _ cg Fg))
  have sub : Z ⊆ R := by
    intro x hx
    have z : q x = 0 := hx.2
    exact ⟨hx.1,by simp [f,z],by simp [g,z]⟩
  obtain ⟨H,hr⟩ := cr
  obtain ⟨B,hb⟩ := cz
  let A := ofForms (H ∪ B)
  have sr := hr A (fun _ h => mem_ofForms (Finset.mem_union_left _ h))
  have sz := hb A (fun _ h => mem_ofForms (Finset.mem_union_right _ h))
  refine ⟨complex A R,complex A Z,faces_finite _ _,?_,space_eq_of_cells (bd.subset inter_subset_left) sr,
    space_eq_of_cells (bd.subset inter_subset_left) sz⟩
  intro u hu
  obtain ⟨x,hx,hcell⟩ := hu.2.2
  exact ⟨hu.1,hu.2.1,x,sub hx,hcell⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
