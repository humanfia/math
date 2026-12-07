-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/PrepareComponent.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/PrepareComponent.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/PrepareComponent.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.RegionSides
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.ResolveDiagram

/-! From two unsigned sheet patches to the resolved region maps in an arbitrarily small tube. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open LeanEval.KnotTheory (R3)

noncomputable section

variable {I E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
    {q : Y → E} {J : NestedPolygons (I × Bool)} {f : Plane → Y} (P : PairedCaps J f) (N : J.Parents)

/-- The labels specify a continuous local adjustment on each cut region,
with exactly the required label on each of its cuffs. -/
structure ResolvedComponent (q : Y → E) (c : I) where
  support : Set Y
  width : ℝ
  positive : 0 < width
  tube : ProjectedTube q (P.physicalCore c) support width
  closed : IsClosed support
  wall : ∀ y : support, y.val ∈ frontier support → width ≤ radial (tube.chart.symm y).val.2
  contains : P.physicalCore c ⊆ support
  label : Option (I × Bool) → Plane → Bool
  marked : ∀ v s x, x ∈ J.rim (some (c,s)) → label v x = seamSide v (c,s)
  pieces : ∀ v, ContinuousOn (fun x => tube.shift (r := width) le_rfl (label v x) (f x)) (N.cutRegion v)
  rays : ∀ v x, x ∈ N.cutRegion v → ∀ hy : f x ∈ support, ∃ t : ℝ,
    (tube.chart.symm ⟨f x,hy⟩).val.2 = crossingBranch 0 (label v x) t

variable {P N}

theorem ComponentGerm.prepare [Finite I] [T2Space Y] {c : I} (G : ComponentGerm q P c)
    {position : Y → R3} (loc : IsLocalHomeomorph position) (cf : ContinuousOn f (J.cap none))
    (N : J.Parents) {U : Set Y} (op : IsOpen U) (around : P.physicalCore c ⊆ U) :
    ∃ Z : ResolvedComponent P N q c, Z.support ⊆ U ∧ Disjoint Z.support (f '' J.rim none) := by
  classical
  let j : I × Bool := (c,true)
  let k : I × Bool := (c,false)
  obtain ⟨H,V,oh,ov,jh,kv,apart⟩ := normal_separation (J.polygon (some j)).isCompact_carrier.isClosed
    (J.polygon (some k)).isCompact_carrier.isClosed (J.apart j k fun e => Bool.noConfusion (congrArg Prod.snd e))
  obtain ⟨L,lh⟩ := G.source_collar N cf true oh jh
  obtain ⟨R,rv⟩ := G.source_collar N cf false ov kv
  let wallImage := f '' J.rim none
  have closedWall : IsClosed wallImage := ((J.polygon none).isCompact_carrier.image_of_continuousOn
    (cf.mono (J.rim_in_cap none))).isClosed
  have missWall : Disjoint (P.physicalCore c) wallImage := by
    apply disjoint_left.mpr
    rintro _ hc ⟨x,hx,rfl⟩
    have outside : x ∉ interior (J.cap none) := by
      have rim : x ∈ frontier (J.cap none) := by rwa [(J.polygon _).frontier_closedRegion]
      exact rim.2
    rcases (P.over_core c x (J.rim_in_cap _ hx)).mp hc with first|second
    · exact outside (J.within _ (J.rim_in_cap _ first))
    · exact outside (J.within _ (J.rim_in_cap _ second))
  obtain ⟨δ,pos,small,allCore,allowed,collars⟩ := G.confine cf U wallImage op around L.domain R.domain
    L.isOpen R.isOpen L.contains R.contains closedWall missWall
  let S := G.tube.innerTube δ
  let T := (G.tube.shrink small).oriented L.keep (!R.keep)
  have closedS : IsClosed S := (G.tube.compact_inner (P.compact_core cf c) small).isClosed
  have outer (y : S) (atEdge : y.val ∈ frontier S) : δ ≤ radial (T.chart.symm y).val.2 :=
    T.wall_radial loc G.arcs y atEdge
  let color (v : Option (I × Bool)) (x : Plane) := if x ∈ H then seamSide v j else seamSide v k
  have root (v : Option (I × Bool)) : J.cap v ⊆ J.cap none := by
    cases v with
    | none => exact Subset.rfl
    | some i => exact (J.within i).trans interior_subset
  have boundary (x : Plane) (hx : x ∈ J.cap none) (lim : x ∈ frontier H) : f x ∉ S := by
    intro hit
    rcases collars x hx hit with a|b
    · apply lim.2
      rw [oh.interior_eq]
      exact lh a
    · exact disjoint_left.mp (apart.closure_left ov) lim.1 (rv b)
  refine ⟨⟨S,δ,pos,T,closedS,outer,allCore,color,?_,?_,?_⟩,allowed.trans sdiff_subset,
    disjoint_left.mpr fun x hx => (allowed hx).2⟩
  · intro v s x rim
    cases s
    · exact ite_eq_right (fun hh => disjoint_left.mp apart hh (kv rim))
    · exact ite_eq_left (jh rim)
  · intro v
    let C := N.cutRegion v
    have inc : C ⊆ J.cap none := fun x hx => root v hx.1
    have localCont (flag : Bool) : ContinuousOn (fun x => T.shift (r := δ) le_rfl flag (f x)) C :=
      (T.shift_continuous le_rfl flag closedS outer).comp_continuousOn (cf.mono inc)
    have valEq : (fun x => T.shift (r := δ) le_rfl (color v x) (f x)) =
        fun x => if x ∈ H then T.shift (r := δ) le_rfl (seamSide v j) (f x)
          else T.shift (r := δ) le_rfl (seamSide v k) (f x) := by
      funext x
      by_cases h : x ∈ H <;> simp [color,h]
    rw [valEq]
    apply ContinuousOn.if _ ((localCont _).mono inter_subset_left) ((localCont _).mono inter_subset_left)
    intro x hx
    have far := boundary x (inc hx.1) hx.2
    exact (T.shift_out le_rfl _ far).trans (T.shift_out le_rfl _ far).symm
  · intro v x region hit
    rcases collars x (root v region.1) hit with a|b
    · have col : color v x = seamSide v j := ite_eq_left (lh a)
      rw [col]
      exact G.region_rays N L R small v x region hit true a
    · have col : color v x = seamSide v k := ite_eq_right (fun hh => disjoint_left.mp apart hh (rv b))
      rw [col]
      exact G.region_rays N L R small v x region hit false b

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
