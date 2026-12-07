-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/PartnerMarkings.lean.
-- Adapted from o150/x0392 at 715ed45, PartnerMarkings.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.ComponentExchange

open Set Function Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (SlicePlane)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram

variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y} (M : CrossingDiagram K f)

private theorem interpolate_pair {a b : SlicePlane} (ne : a ≠ b) (u v : SlicePlane) :
    ∃ L : SlicePlane →ᵃ[ℝ] SlicePlane, L a = u ∧ L b = v := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, a j ≠ b j := by
    by_contra! eq
    exact ne (by ext i; exact eq i)
  let p := (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap.toAffineMap
  let t := (p b - p a)⁻¹ • (p - AffineMap.const ℝ SlicePlane (p a))
  have tb : t b = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hj.symm)
  have ta : t a = 0 := by simp [t]
  exact ⟨(AffineMap.lineMap u v).comp t,by simp [ta],by simp [tb]⟩

/-- Both parameters on an ordered segment depend affinely on one another in the
actual source coordinates in the plane. -/
theorem affine_partner_on_edge (c : PlanarCoordinates K) (e : CrossingPair K f) :
    ∃ L : SlicePlane →ᵃ[ℝ] SlicePlane, ∀ z ∈ segment ℝ (M.a e) (M.b e), L (c.project z.1) = c.project z.2 := by
  let x : (R3 × R3) →ᵃ[ℝ] SlicePlane := c.project.comp AffineMap.fst
  let y : (R3 × R3) →ᵃ[ℝ] SlicePlane := c.project.comp AffineMap.snd
  have ne : x (M.a e) ≠ x (M.b e) := fun eq => M.ne₁ e (c.left.injOn (M.valid_node (M.firstNode e)).1
    (M.valid_node (M.lastNode e)).1 eq)
  obtain ⟨L,la,lb⟩ := interpolate_pair ne (y (M.a e)) (y (M.b e))
  have ends : EqOn (L.comp x) y ({M.a e,M.b e} : Set (R3 × R3)) := by
    rintro _ (rfl | h)
    · exact la
    · exact (show _ = M.b e from h) ▸ lb
  refine ⟨L,fun z hz => AffineMap.eqOn_affineSpan ends (convexHull_subset_affineSpan _ ?_)⟩
  rwa [convexHull_pair]

/-- The correspondence between paired polygonal curves is a homeomorphism with
finite ambient affine formulas in both directions. It records the exact other
preimage, including at vertices of either polygon. -/
theorem paired_markings (c : PlanarCoordinates K) (C : M.CurveRealization c) (fin : K.faces.Finite)
    (two : ∀ x ∈ K.space, ∀ y ∈ K.space, ∀ z ∈ K.space, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z) :
    ∃ F : Finset (SlicePlane →ᵃ[ℝ] SlicePlane), ∀ i : M.graph.ConnectedComponent,
      ∃ b : (C.circle i).carrier ≃ₜ (C.circle (M.componentExchange i)).carrier,
        (∀ x, c.lift x.val ∈ K.space ∧ c.lift (b x).val ∈ K.space ∧ c.lift x.val ≠ c.lift (b x).val ∧
          f (c.lift x.val) = f (c.lift (b x).val) ∧
          ∀ y ∈ K.space, f (c.lift x.val) = f y → y = c.lift x.val ∨ y = c.lift (b x).val) ∧
        (∀ x, ∃ A ∈ F, (b x).val = A x.val) ∧ (∀ y, ∃ A ∈ F, (b.symm y).val = A y.val) := by
  classical
  let := CrossingPair.finite K f fin
  choose L edge using M.affine_partner_on_edge c
  let F := (finite_range L).toFinset
  have inF (e) : L e ∈ F := (finite_range L).mem_toFinset.mpr (mem_range_self e)
  choose P first using M.project_curve c C fin two
  refine ⟨F,fun i => ?_⟩
  let b := ((P i).symm.trans (M.swapCurve i)).trans (P (M.componentExchange i))
  have along (x : (C.circle i).carrier) : ∃ z ∈ M.orderedCurve i, c.project z.1 = x.val ∧ c.project z.2 = (b x).val := by
    obtain ⟨z,rfl⟩ := (P i).surjective x
    refine ⟨z.val,z.2,(first i z).symm,?_⟩
    change c.project z.val.2 = ((P _) (M.swapCurve i ((P i).symm ((P i) z)))).val
    rw [Homeomorph.symm_apply_apply,first]
    rfl
  have affine {j : M.graph.ConnectedComponent} {z : R3 × R3} (hz : z ∈ M.orderedCurve j) :
      ∃ A ∈ F, c.project z.2 = A (c.project z.1) := by
    obtain ⟨e,_,mem⟩ := hz
    exact ⟨L e,inF e,(edge e z mem).symm⟩
  refine ⟨b,?_,?_,?_⟩
  · intro x
    obtain ⟨z,hz,p,q⟩ := along x
    obtain ⟨hx,hy,ne,eq⟩ := M.valid_ordered hz
    rw [← p,← q,c.left hx,c.left hy]
    refine ⟨hx,hy,ne,eq,fun w hw ew => ?_⟩
    exact ((two _ hx _ hw _ hy ew eq).imp Eq.symm (fun h => h.resolve_left ne))
  · intro x
    obtain ⟨z,hz,p,q⟩ := along x
    rw [← p,← q]
    exact affine hz
  · intro y
    obtain ⟨x,rfl⟩ := b.surjective y
    obtain ⟨z,hz,p,q⟩ := along x
    rw [b.symm_apply_apply,← p,← q]
    exact affine (M.swap_ordered hz)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram
