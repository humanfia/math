-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/MarkedCrosscut.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.LevelCrosscuts

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh thirds vertex_of_face)
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Formulas)

/-- In a marked subcomplex, each isolated point on a level missing all
vertices is a crossing of an edge. The section of any face is convex, so
a finite section of a face contains at most one point. -/
theorem edge_of_finite_marked_section {B J : Mesh} (sub : J ≤ B) {f : R3 → ℝ} {c : ℝ}
    (aff : AffineOnMesh B f) (reg : ∀ v ∈ B.vertices, f v ≠ c) (fin : (J.space ∩ f ⁻¹' {c}).Finite)
    {x : R3} (hx : x ∈ J.space ∩ f ⁻¹' {c}) :
    ∃ e : LevelEdge B f c, e.point = x := by
  classical
  obtain ⟨s,hs,hxS⟩ := J.mem_space_iff.mp hx.1
  let T := convexHull ℝ (s : Set R3)
  obtain ⟨L,agree⟩ := aff s (sub hs)
  let S := T ∩ L ⁻¹' {c}
  have inS : x ∈ S := ⟨hxS,(agree hxS).symm.trans hx.2⟩
  have incl : S ⊆ J.space ∩ f ⁻¹' {c} := fun y hy =>
    ⟨J.convexHull_subset_space hs hy.1,(agree hy.1).trans hy.2⟩
  have cv : Convex ℝ S := (convex_convexHull ..).inter ((convex_singleton c).affine_preimage L)
  have uni : S.Subsingleton := cv.isPreconnected.isDiscrete_iff_subsingleton.mp ((fin.subset incl).isDiscrete)
  have val {v : R3} (hv : v ∈ s) : f v = L v := agree (subset_convexHull ℝ _ hv)
  have below : ∃ v ∈ s, f v < c := by
    by_contra! no
    have bounds : (s : Set R3) ⊆ L ⁻¹' Ioi c := fun v hv => by
      change c < L v
      rw [←val hv]
      exact lt_of_le_of_ne (no v hv) (reg v (vertex_of_face (sub hs) hv)).symm
    have inside := convexHull_min bounds ((convex_Ioi c).affine_preimage L) hxS
    exact (not_lt_of_ge inS.2.le) inside
  have above : ∃ v ∈ s, c < f v := by
    by_contra! no
    have bounds : (s : Set R3) ⊆ L ⁻¹' Iio c := fun v hv => by
      change L v < c
      rw [←val hv]
      exact lt_of_le_of_ne (no v hv) (reg v (vertex_of_face (sub hs) hv))
    have inside := convexHull_min bounds ((convex_Iio c).affine_preimage L) hxS
    exact (not_lt_of_ge inS.2.ge) inside
  obtain ⟨u,hu,lo⟩ := below
  obtain ⟨v,hv,hi⟩ := above
  let e : LevelEdge B f c := ⟨u,v,lo,hi,B.down_closed (sub hs)
    (by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hu hv)
    (Finset.insert_nonempty ..)⟩
  have et : e.point ∈ T := (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hv) e.point_mem
  exact ⟨e,uni ⟨et,(agree et).symm.trans (e.point_height aff)⟩ inS⟩

/-- A finite marked boundary meeting a regular level at two points, where
exactly the boundary crossings have odd incidence, supplies a crosscut
whose open part avoids the marked boundary. -/
theorem crosscut_of_marked_pair {B J : Mesh} (finite : B.faces.Finite) (sub : J ≤ B)
    {f : R3 → ℝ} {c : ℝ} (aff : AffineOnMesh B f) (reg : ∀ v ∈ B.vertices, f v ≠ c)
    {a b : R3} (pair : J.space ∩ f ⁻¹' {c} = {a,b}) (ne : a ≠ b)
    (parity : ∀ e : LevelEdge B f c, Odd (thirds B e.low e.high).ncard ↔ e.point ∈ J.space) :
    ∃ p : ℝ → R3, Continuous p ∧ Formulas p ∧ p 0 = a ∧ p 1 = b ∧ InjOn p (Icc 0 1) ∧
      MapsTo p (Icc 0 1) (B.space ∩ f ⁻¹' {c}) ∧ Disjoint (p '' Ioo 0 1) J.space := by
  have ah : a ∈ J.space ∩ f ⁻¹' {c} := pair ▸ (by simp)
  have bh : b ∈ J.space ∩ f ⁻¹' {c} := pair ▸ (by simp)
  have ends {x : R3} (hx : x ∈ J.space ∩ f ⁻¹' {c}) := edge_of_finite_marked_section sub aff reg (pair ▸ (finite_singleton b).insert a) hx
  obtain ⟨u,ua⟩ := ends ah
  obtain ⟨v,vb⟩ := ends bh
  have ne' : u ≠ v := fun e => ne (ua.symm.trans ((congrArg LevelEdge.point e).trans vb))
  obtain ⟨p,cp,fp,p0,p1,inj,level,_⟩ := polygonal_level_crosscut finite aff reg u v ne'
    ((parity u).mpr (ua ▸ ah.1)) (fun e h => by
      have he : e.point ∈ ({a,b} : Set R3) := pair ▸ ⟨(parity e).mp h,e.point_height aff⟩
      rcases he with he | he
      · exact Or.inl (LevelEdge.point_injective aff reg (he.trans ua.symm))
      · exact Or.inr (LevelEdge.point_injective aff reg (he.trans vb.symm)))
  have pa := p0.trans ua
  have pb := p1.trans vb
  refine ⟨p,cp,fp,pa,pb,inj,level,Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨t,ht,rfl⟩ onJ
  have ti := Ioo_subset_Icc_self ht
  have hp : p t ∈ ({a,b} : Set R3) := pair ▸ ⟨onJ,(level ti).2⟩
  rcases hp with ea | eb
  · exact ht.1.ne' (inj ti (by simp) (ea.trans pa.symm))
  · exact ht.2.ne (inj ti (by simp) (eb.trans pb.symm))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
