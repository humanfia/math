-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/ResolveDiagram.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/ResolveDiagram.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/ResolveDiagram.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.SimultaneousTubes
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.PairedRegions

/-! The prescribed embedded disk from simultaneous resolution of a marked double diagram. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open CapAttachments (PhysicalFormulas)

noncomputable section

variable {I E Y : Type*} [Finite I] [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : Y → E} {J : NestedPolygons (I × Bool)} {f : Plane → Y}

/-- Resolve every paired double circle in its own disjoint marked tube.
The resulting planar region tree has the unchanged exterior marking, and
all altered points lie inside one of the prescribed tubes. -/
theorem resolve_diagram (P : PairedCaps J f) (N : J.Parents) (T : DisjointTubes I Y E q)
    (label : Option (I × Bool) → I → Plane → Bool) (cf : ContinuousOn f (J.cap none))
    (fml : PhysicalFormulas q ((J.cap none).domRestrict f))
    (onRim : ∀ (i : I × Bool) x, x ∈ J.rim (some i) → f x ∈ T.support i.1)
    (marked : ∀ v (i : I × Bool) x, x ∈ J.rim (some i) → label v i.1 x = seamSide v i)
    (pieces : ∀ v i, ContinuousOn (fun x => (T.chart i).shift (T.small i) (label v i x) (f x)) (N.cutRegion v))
    (axes : ∀ v i x, x ∈ N.cutRegion v → ∀ ht : f x ∈ T.support i, ∃ u : ℝ,
      ((T.chart i).chart.symm ⟨f x,ht⟩).val.2 = crossingBranch 0 (label v i x) u) :
    ∃ g : J.cap none → Y, Continuous g ∧ Injective g ∧ PhysicalFormulas q g ∧
      (∀ x : J.cap none, x.val ∈ J.rim none → (∀ i, f x.val ∉ T.support i) → g x = f x.val) ∧
      range g ⊆ f '' J.cap none ∪ ⋃ i, T.support i := by
  classical
  let A := P.attachments N
  let b (v : Option (I × Bool)) (x : A.region v) := T.move (label v) f x.val
  have reg {v : Option (I × Bool)} (x : A.region v) : x.val ∈ N.cutRegion v := P.region_eq N v ▸ x.property
  have capRoot (v : Option (I × Bool)) : J.cap v ⊆ J.cap none := by
    cases v with
    | none => exact Subset.rfl
    | some i => exact (J.within i).trans interior_subset
  have domain (v : Option (I × Bool)) : A.region v ⊆ J.cap none := fun x hx => capRoot v (reg ⟨x,hx⟩).1
  have cb (v : Option (I × Bool)) : Continuous (b v) := by
    apply T.move_continuous (fun i (x : A.region v) => label v i x.val) (fun x : A.region v => f x.val)
      (continuousOn_iff_continuous_domRestrict.mp (cf.mono (domain v)))
    exact fun i => continuousOn_iff_continuous_domRestrict.mp
      ((pieces v i).mono (fun x hx => reg ⟨x,hx⟩))
  have fb (v : Option (I × Bool)) : PhysicalFormulas q (b v) := by
    apply T.move_formulas (fun i (x : A.region v) => label v i x.val) (fun x : A.region v => f x.val)
      (fun x => x.val)
    obtain ⟨F,hF⟩ := fml
    exact ⟨F,fun x => hF ⟨x.val,domain v x.property⟩⟩
  have seam (v : Option (I × Bool)) (i : A.Child v) (x : A.socket i.val) (atRim : x.val ∈ frontier (A.socket i.val)) :
      b v (CapAttachments.seamSource i x atRim) = b (some i.val) (CapAttachments.seamTarget i.val x atRim) := by
    let j := i.val
    have source : x.val ∈ J.rim (some (partner I j)) := by
      change x.val ∈ frontier (J.cap (some (partner I j))) at atRim
      rwa [(J.polygon _).frontier_closedRegion] at atRim
    have target := P.rim j x source
    have same := P.trace j x source
    have eq : N.parent (partner I j) = v := i.property
    have labelEq : label v j.1 x.val = label (some j) j.1 (P.mark j x).val := by
      have a := marked v (partner I j) x.val source
      have before := a.trans ((congrArg (fun w => seamSide w (partner I j)) eq.symm).trans (parent_side N _))
      exact before.trans ((inner_side j).symm.trans (marked _ j _ target).symm)
    change T.move (label v) f x.val = T.move (label (some j)) f (P.mark j x).val
    rw [T.move_in _ _ j.1 (onRim (partner I j) _ source),T.move_in _ _ j.1 (onRim j _ target),labelEq,same]
  have fibers (v w : Option (I × Bool)) (rv : AttachmentTree.Reached A.parent v) (rw' : AttachmentTree.Reached A.parent w)
      (x : A.region v) (y : A.region w) (eq : b v x = b w y) :
      A.position v (A.intoCap x) = A.position w (A.intoCap y) := by
    obtain ⟨shared,which⟩ := (T.move_fibers (label v) (label w) f f x.val y.val
      (fun i => axes v i x.val (reg x)) (fun i => axes w i y.val (reg y))).mp eq
    apply P.positions_of_quadrants N v w rv rw' x y shared
    intro i j index xi yj
    have tie := which i.1 (onRim i _ xi)
    exact (marked v i _ xi).symm.trans (tie.trans ((congrFun (congrArg (label w) index) y.val).trans (marked w j _ yj)))
  obtain ⟨g,cg,inject,fg,outer,covered⟩ := CapAttachments.fill_root cb fb seam fibers
  refine ⟨g,cg,inject,fg,?_,?_⟩
  · intro x rim off
    have fr : x.val ∈ frontier (A.cap none) := by
      change x.val ∈ frontier (J.cap none)
      rwa [(J.polygon _).frontier_closedRegion]
    let z : A.region none := ⟨x.val,A.outer_region _ fr⟩
    exact (outer z).trans (T.move_out _ _ off)
  · rintro _ ⟨x,rfl⟩
    obtain ⟨v,z,_,eq⟩ := covered x
    rw [eq]
    by_cases hit : ∃ i, f z.val ∈ T.support i
    · obtain ⟨i,hi⟩ := hit
      exact Or.inr (mem_iUnion.mpr ⟨i,(T.move_mem_iff (label v) f i z.val).mpr hi⟩)
    · exact Or.inl ⟨z.val,domain v z.property,(T.move_out (label v) f (not_exists.mp hit)).symm⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
