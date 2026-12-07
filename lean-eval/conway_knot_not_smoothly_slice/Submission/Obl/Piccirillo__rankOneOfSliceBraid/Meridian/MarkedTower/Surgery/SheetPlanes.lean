-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/SheetPlanes.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/SheetPlanes.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/SheetPlanes.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.TransportFrame

/-! Reading the two physical sheets and the half-planes of an incident fold. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Matrix Module Set Function
open scoped Matrix

noncomputable section

namespace MarkedEdgeCell

variable {p q a b a' b' n m : Triple} (M : MarkedEdgeCell p q a b a' b')

/-- The signed plane equations in a transverse cell give the signed transverse
coordinates themselves, also where the interpolation meets a crease. -/
theorem sheet_planes (s : SheetDirections n m a b) {r ε : ℝ} (dir : q-p = r • (n ⨯₃ m))
    (u : PrismCoordinates) (nonneg : 0 ≤ ε*u.2) :
    let x := M.cell.cell ε u - p
    (x ⬝ᵥ n = 0 ↔ u.1.2 = 0) ∧ (x ⬝ᵥ m = 0 ↔ u.1.1 = 0) ∧
    (0 ≤ x ⬝ᵥ n ↔ 0 ≤ u.1.2) ∧ (0 ≤ x ⬝ᵥ m ↔ 0 ≤ u.1.1) := by
  obtain ⟨⟨v,w⟩,t⟩ := u
  let z := M.cell.frame.prism ε ((v,w),t)
  have dn : (q-p) ⬝ᵥ n = 0 := by rw [dir,smul_dotProduct,dotProduct_comm]; simp
  have dm : (q-p) ⬝ᵥ m = 0 := by rw [dir,smul_dotProduct,dotProduct_comm]; simp
  have expansion : M.cell.cell ε ((v,w),t) - p = z.1.1 • a + z.1.2 • b + z.2 • (q-p) := by
    rw [SpatialPrism.cell,SpatialPrism.place_apply,M.base,add_sub_cancel_left,M.axes]
  have sign := M.cell.frame.prism_axes nonneg v w
  dsimp only
  rw [expansion]
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,dn,dm,s.inA,s.inB,mul_zero,zero_add,add_zero,
    mul_eq_zero,s.crossesA.ne',s.crossesB.ne',or_false,mul_nonneg_iff_of_pos_right s.crossesA,
    mul_nonneg_iff_of_pos_right s.crossesB]
  exact ⟨sign.2.1,sign.1,sign.2.2.2,sign.2.2.1⟩

end MarkedEdgeCell

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If a cut plane contains one edge of a triangle and one point of the
triangle lies behind the plane, its intersection with the forward closed
half-space is exactly the edge. The opposite vertex need not be specified
as the test point. -/
theorem wing_against_plane (h : E →ᵃ[ℝ] ℝ) {a b v d : E}
    (ha : h a = 0) (hb : h b = 0) (mem : d ∈ convexHull ℝ ({v,a,b} : Set E)) (back : h d < 0) :
    ∀ x ∈ convexHull ℝ ({v,a,b} : Set E), 0 ≤ h x → x ∈ segment ℝ a b := by
  have flat (x : E) (hx : x ∈ segment ℝ a b) : h x = 0 := by
    obtain ⟨u,w,_,_,sum,rfl⟩ := hx
    rw [Convex.combo_affine_apply sum,ha,hb]
    simp
  have decompose (x : E) (hx : x ∈ convexHull ℝ ({v,a,b} : Set E)) :
      ∃ y ∈ segment ℝ a b, ∃ u w : ℝ, 0 ≤ u ∧ 0 ≤ w ∧ u+w=1 ∧ u • v + w • y = x := by
    rw [convexHull_insert (insert_nonempty a {b}),convexJoin_singleton_left,convexHull_pair] at hx
    obtain ⟨y,hy,u,w,hu,hw,sum,eq⟩ := mem_iUnion₂.mp hx
    exact ⟨y,hy,u,w,hu,hw,sum,eq⟩
  obtain ⟨y,hy,s,t,hs,_,sum,hsum⟩ := decompose d mem
  have hv : h v < 0 := by
    rw [← hsum,Convex.combo_affine_apply sum,flat y hy,smul_zero,add_zero,smul_eq_mul] at back
    exact lt_of_not_ge fun g => (not_lt_of_ge (mul_nonneg hs g)) back
  intro x hx forw
  obtain ⟨z,hz,u,w,hu,_,sum,hsum⟩ := decompose x hx
  rw [← hsum,Convex.combo_affine_apply sum,flat z hz,smul_zero,add_zero,smul_eq_mul] at forw
  have zu : u = 0 := le_antisymm (le_of_not_gt (fun hpos => (not_lt_of_ge forw) (mul_neg_of_pos_of_neg hpos hv))) hu
  have ow : w = 1 := by linarith
  simpa only [← hsum,zu,ow,zero_smul,one_smul,zero_add] using hz

namespace SpatialPrism

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (C D : SpatialPrism V)

/-- The complete forward cell lies on or above its start face. -/
theorem cell_height_nonneg {ε : ℝ} (pos : 0 ≤ ε) (small : (|C.frame.l| + |C.frame.m|)*ε < 1)
    (x : PrismCoordinates) (hx : inBox ε x) : 0 ≤ C.height (C.cell ε x) := by
  rcases x with ⟨⟨v,w⟩,t⟩
  change 0 ≤ C.height (C.place (C.frame.prism ε ((v,w),t)))
  rw [height_place]
  rcases eq_or_lt_of_le hx.1.1 with z|hp
  · change 0 = t at z
    subst t
    rw [C.frame.prism_start]
  · exact (C.frame.prism_after_start pos hp small v w).le

/-- With respect to the next start plane the previous cell lies behind it. -/
theorem cell_before_following (joined : C.Follows D) {ε : ℝ} (pos : 0 ≤ ε)
    (small : (|C.frame.l/C.frame.a|+|C.frame.m/C.frame.b|)*ε < 1)
    (x : PrismCoordinates) (hx : inBox ε x) : D.height (C.cell ε x) ≤ 0 := by
  obtain ⟨⟨v,w⟩,t⟩ := x
  rcases lt_or_eq_of_le hx.1.2 with less|last
  · change D.height (C.place (C.frame.prism ε ((v,w),t))) ≤ 0
    rw [following_height C D joined]
    exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr joined.direction.le)
      (sub_nonpos.mpr (C.frame.prism_before_end pos ⟨hx.1.1,less⟩ hx.2.1 hx.2.2 small).le)
  · change t = 1 at last
    subst t
    change D.height (C.place (C.frame.prism ε ((v,w),1))) ≤ 0
    rw [C.frame.prism_end hx.2.1 hx.2.2]
    change D.height (C.finish (v,w)) ≤ 0
    rw [joined.face]
    exact (D.height_place ((v,w),0)).le

end SpatialPrism

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
