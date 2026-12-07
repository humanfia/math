import Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle.SmoothLink
import Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle.Triangle

namespace Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.MarkedHandles Submission.Lib.KirbyMeridians
open Submission.Lib.KnotTrace (Plane)
open scoped Topology

noncomputable section

theorem center_in_disk {r b g : Loop} (m : MeridianDisk r b g) :
    m.center ∈ convexHull ℝ ({m.a,m.b,m.c} : Set R3) :=
  ((m.disk_inter_killed ▸ mem_singleton m.center) :
    m.center ∈ convexHull ℝ _ ∩ loopImage b).1

theorem rim_in_disk {r b g : Loop} (m : MeridianDisk r b g) :
    loopImage r ⊆ convexHull ℝ ({m.a,m.b,m.c} : Set R3) := by
  rw [m.red, ← triangle_rim_hull]
  exact subset_convexHull ..

/-- Normalize the two affine spans at the piercing. The normalized rim is
the radial image of the standard circle by an isotopy with bounded support. -/
theorem normal_disk {r b g : Loop} (m : MeridianDisk r b g) :
    ∃ (A : R3 ≃L[ℝ] R3) (F : TopAmbientIsotopy) (k R : ℝ) (H : TopAmbientIsotopy),
      F.H 1 = A ∧ k ≠ 0 ∧ A (m.v-m.u) = k • vertical ∧ 1 < R ∧
      H.H 1 '' redCircle = (fun x => A (x-m.center)) '' loopImage r ∧
      (∀ t x, R ≤ ‖x‖ → H.H t x = x) ∧ ∀ t x, ∃ a : ℝ, H.H t x = a • x := by
  let L := LinearMap.toContinuousLinearMap m.height.linear
  have Lsub (x y : R3) : L (x-y) = m.height x - m.height y := m.height.linear_apply_vsub x y
  have tr : L (m.v-m.u) ≠ 0 := by
    rw [Lsub]
    intro h
    have e := sub_eq_zero.mp h
    have n := m.transverse
    rw [e] at n
    nlinarith [sq_nonneg (m.height m.u)]
  obtain ⟨A,F,k,l,ef,hk,_,axis,plane⟩ := transverse_frame L _ tr
  let B := AffineEquiv.ofLinearEquiv A.toLinearEquiv m.center (0 : R3)
  have Bx (x) : B x = A (x-m.center) := by simp [B]
  have Bc : B m.center = 0 := by simp [Bx]
  let v : Fin 3 → R3 := ![m.a,m.b,m.c]
  have vr : range v = {m.a,m.b,m.c} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [v]
    · rintro (rfl | rfl | hx)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,hx.symm⟩
  let P := horizontal.toLinearMap.toAffineMap.comp B.toAffineMap
  let p := P ∘ v
  have lift (i) : liftPlane (p i) = B (v i) := by
    apply floor_horizontal
    change (B (v i)) 2 = 0
    rw [Bx,plane,Lsub,m.height_zero _ (subset_convexHull ℝ _ (vr ▸ mem_range_self i)),
      m.height_zero _ (center_in_disk m),sub_self,mul_zero]
  have hi : AffineIndependent ℝ p := by
    apply AffineIndependent.of_comp liftPlane.toAffineMap
    change AffineIndependent ℝ (fun i => liftPlane (p i))
    simp_rw [lift]
    exact m.independent.map' B.toAffineMap B.injective
  have hz : 0 ∈ convexHull ℝ (range p) := by
    rw [show range p = P '' range v from range_comp .. , ← P.image_convexHull,vr]
    exact ⟨m.center,center_in_disk m,by change horizontal (B m.center) = 0; rw [Bc,map_zero]⟩
  let rim := segment ℝ (p 0) (p 1) ∪ segment ℝ (p 1) (p 2) ∪ segment ℝ (p 2) (p 0)
  have rim_eq : floorPoint '' rim = B '' loopImage r := by
    rw [m.red]
    change liftPlane.toAffineMap '' (_ ∪ _ ∪ _) = B.toAffineMap '' (_ ∪ _ ∪ _)
    simp only [image_union,image_segment]
    change segment ℝ (liftPlane (p 0)) (liftPlane (p 1)) ∪ segment ℝ (liftPlane (p 1)) (liftPlane (p 2))
      ∪ segment ℝ (liftPlane (p 2)) (liftPlane (p 0)) = _
    simp only [lift]
    rfl
  have hn : 0 ∉ rim := by
    intro h
    have h0 : B m.center ∈ floorPoint '' rim := by
      rw [Bc]
      exact ⟨0,h, liftPlane.map_zero⟩
    rw [rim_eq,B.injective.mem_set_image] at h0
    exact m.center_off_rim h0
  obtain ⟨R,H,hR,red,away,rays⟩ := triangle_isotopy p hi hz hn
  exact ⟨A,F,k,R,H,ef,hk,axis,hR,red.trans (rim_eq.trans (by simp_rw [← Bx])),away,rays⟩

end
end Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle
