-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/ComponentExchange.lean.
-- Adapted from o150/x0392 at 715ed45, ComponentExchange.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.SheetExchange

open Set Function Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (SlicePlane)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram

variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y} (M : CrossingDiagram K f)

def componentExchange (i : M.graph.ConnectedComponent) : M.graph.ConnectedComponent :=
  i.map ⟨M.exchange,fun h => M.exchange_adj h⟩

theorem exchange_involutive : Involutive M.componentExchange := fun i => i.ind (fun _ => rfl)

private theorem member_swap (i : M.graph.ConnectedComponent) (e : CrossingPair K f) (h : M.firstNode e ∈ i.supp) :
    M.firstNode e.swap ∈ (M.componentExchange i).supp := by
  obtain rfl := (i.mem_supp_iff _).mp h
  have bound := (M.swap_endpoint (e := e) (z := M.a e) (Or.inl rfl)).imp
    (show (M.a e).swap = M.a e.swap → M.exchange (M.firstNode e) = M.firstNode e.swap from fun h => Subtype.ext h)
    (show (M.a e).swap = M.b e.swap → M.exchange (M.firstNode e) = M.lastNode e.swap from fun h => Subtype.ext h)
  change M.graph.connectedComponentMk (M.firstNode e.swap) = M.graph.connectedComponentMk (M.exchange (M.firstNode e))
  rcases bound with h | h
  · rw [h]
  · rw [h]
    exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (show M.graph.Adj (M.firstNode e.swap)
      (M.lastNode e.swap) from ⟨e.swap,rfl⟩)

/-- The whole component in the product of the two copies of the parameter disk. -/
def orderedCurve (i : M.graph.ConnectedComponent) : Set (R3 × R3) :=
  {z | ∃ e : CrossingPair K f, M.firstNode e ∈ i.supp ∧ z ∈ segment ℝ (M.a e) (M.b e)}

theorem orderedCurve_compact (fin : K.faces.Finite) (i : M.graph.ConnectedComponent) : IsCompact (M.orderedCurve i) := by
  let := CrossingPair.finite K f fin
  let S := {e : CrossingPair K f | M.firstNode e ∈ i.supp}
  have shape : M.orderedCurve i = ⋃ e ∈ S, segment ℝ (M.a e) (M.b e) := by ext; simp [orderedCurve,S]
  rw [shape]
  apply (Set.toFinite S).isCompact_biUnion
  intro e _
  rw [← convexHull_pair]
  exact ((Set.finite_singleton (M.b e)).insert (M.a e)).isCompact_convexHull ℝ

theorem valid_ordered {i : M.graph.ConnectedComponent} {z : R3 × R3} (h : z ∈ M.orderedCurve i) :
    z.1 ∈ K.space ∧ z.2 ∈ K.space ∧ z.1 ≠ z.2 ∧ f z.1 = f z.2 := by
  obtain ⟨e,_,hz⟩ := h
  have mem : z ∈ orderedFacePoints f e.s e.t := M.points e ▸ hz
  exact ⟨K.convexHull_subset_space e.hs mem.1,K.convexHull_subset_space e.ht mem.2.1,mem.2.2⟩

theorem swap_ordered {i : M.graph.ConnectedComponent} {z : R3 × R3} (h : z ∈ M.orderedCurve i) :
    z.swap ∈ M.orderedCurve (M.componentExchange i) := by
  obtain ⟨e,he,hz⟩ := h
  exact ⟨e.swap,M.member_swap i e he,M.points e.swap ▸ swap_mem_face_points.mpr (M.points e ▸ hz)⟩

private theorem unswap_ordered {i : M.graph.ConnectedComponent} {z : R3 × R3}
    (h : z ∈ M.orderedCurve (M.componentExchange i)) : z.swap ∈ M.orderedCurve i :=
  (congrArg (fun j => z.swap ∈ M.orderedCurve j) (M.exchange_involutive i)).mp (M.swap_ordered h)

noncomputable def swapCurve (i : M.graph.ConnectedComponent) : M.orderedCurve i ≃ₜ M.orderedCurve (M.componentExchange i) where
  toFun z := ⟨z.val.swap,M.swap_ordered z.2⟩
  invFun z := ⟨z.val.swap,M.unswap_ordered z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _

/-- Projecting one ordered component to the source parameter plane identifies it
homeomorphically with its polygon when all fibers have at most two points. -/
theorem project_curve (c : PlanarCoordinates K) (C : M.CurveRealization c) (fin : K.faces.Finite)
    (two : ∀ x ∈ K.space, ∀ y ∈ K.space, ∀ z ∈ K.space, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z)
    (i : M.graph.ConnectedComponent) :
    ∃ e : M.orderedCurve i ≃ₜ (C.circle i).carrier, ∀ z, (e z).val = c.project z.val.1 := by
  let project (z : M.orderedCurve i) : (C.circle i).carrier := ⟨c.project z.val.1,by
    obtain ⟨k,hk,mem⟩ := z.2
    exact (C.carrier i _).mpr ⟨k,hk,z.val,mem,rfl⟩⟩
  have inj : Injective project := by
    intro a b eq
    obtain ⟨ax,ay,ad,af⟩ := M.valid_ordered a.2
    obtain ⟨bx,by',bd,bf⟩ := M.valid_ordered b.2
    have same := c.left.injOn ax bx (congrArg Subtype.val eq)
    apply Subtype.ext (Prod.ext same ?_)
    exact ((two _ ax _ ay _ by' af ((congrArg f same).trans bf)).resolve_left ad).resolve_left
      (fun h => bd (same.symm.trans h))
  have onto : Surjective project := by
    intro w
    obtain ⟨k,hk,z,mem,eq⟩ := (C.carrier i w.val).mp w.2
    exact ⟨⟨z,k,hk,mem⟩,Subtype.ext eq⟩
  have := isCompact_iff_compactSpace.mp (M.orderedCurve_compact fin i)
  let e := Equiv.ofBijective project ⟨inj,onto⟩
  have ce : Continuous e := (c.project.continuous_of_finiteDimensional.comp
    (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  exact ⟨ce.homeoOfEquivCompactToT2,fun _ => rfl⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram
