-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/SurfaceCylinder.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.MeshSlab
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.LevelDisks

/-! A simultaneous vertical cylinder chart of an unfilled polyhedral surface. -/

open Set Geometry LeanEval.KnotTheory
open scoped unitInterval
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

theorem surface_cylinder_unit (B : Mesh) (hb : B.faces.Finite) (hT : SurfaceTriangles B)
    (q : Frame) (hv : Slab.AvoidsVertices B (height q)) :
    ∃ G : R3 ≃ₜ R3, AffineCharts G ∧ (∀ x, height q (G x) = height q x) ∧
      ∀ z t, t ∈ Icc (0:ℝ) 1 → (level q t z ∈ G '' B.space ↔ level q 0 z ∈ B.space) := by
  obtain ⟨n,m,hm,he⟩ := Slab.surface_segment_graph q hv hT hb
  obtain ⟨F,hF,hz,_,hc⟩ := Slab.graph_cylinder m hm
  let j := q.toContinuousAffineEquiv.toHomeomorph
  let G := (j.trans F.symm).trans j.symm
  have hj : AffineCharts j := ⟨Formulas.affine q.toAffineMap,Formulas.affine q.symm.toAffineMap⟩
  have hG (x : R3) : q (G x) = F.symm (q x) := q.apply_symm_apply _
  refine ⟨G,(hj.trans hF.symm).trans hj.symm,fun x => ?_,?_⟩
  · exact (congrArg Prod.snd (hG x)).trans ((hz (F.symm (q x))).symm.trans
      (congrArg Prod.snd (F.apply_symm_apply (q x))))
  · intro z t ht
    have hpre : G.symm (level q t z) = q.symm (F (z,t)) := by
      change q.symm (F (q (q.symm (z,t)))) = _
      rw [q.apply_symm_apply]
    have hFt : (((F (z,t)).1,t) : Slab.Space) = F (z,t) := Prod.ext rfl (hz (z,t)).symm
    rw [G.image_eq_preimage_symm,mem_preimage,hpre,← hFt]
    exact (he ⟨t,ht⟩ _).trans ((hc z ⟨t,ht⟩).trans (he 0 z).symm)

private theorem height_scale (a b : ℝ) (hab : a < b) :
    ∃ e : ℝ ≃ᵃ[ℝ] ℝ, ∀ t, e t = (t-a)/(b-a) := by
  let w : ℝ →ᵃ[ℝ] ℝ := (b-a)⁻¹ • (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ a)
  have hw (t : ℝ) : w t = (t-a)/(b-a) := by change (b-a)⁻¹ * (t-a) = _; ring
  have hne := (sub_pos.mpr hab).ne'
  have hwj : Function.Bijective w := by
    constructor
    · intro x y h
      rw [hw,hw,div_left_inj₀ hne] at h
      linarith
    · intro y
      exact ⟨a+y*(b-a),by rw [hw]; field_simp; ring⟩
  exact ⟨AffineEquiv.ofBijective hwj,hw⟩

/-- The actual height coordinates and the original mesh vertices suffice. No
bounded chamber or extraneous subdivision heights enter this product chart. -/
theorem surface_cylinder (B : Mesh) (hb : B.faces.Finite) (hT : SurfaceTriangles B)
    (q : Frame) {a b : ℝ} (hab : a < b) (hv : ∀ v ∈ B.vertices, height q v ∉ Icc a b) :
    ∃ G : R3 ≃ₜ R3, AffineCharts G ∧ (∀ x, height q (G x) = height q x) ∧
      ∀ z t, t ∈ Icc a b → (level q t z ∈ G '' B.space ↔ level q a z ∈ B.space) := by
  obtain ⟨e,he⟩ := height_scale a b hab
  let r := q.trans ((AffineEquiv.refl ℝ SlicePlane).prodCongr e)
  have hp (x : R3) : height r x = e (height q x) := rfl
  have hmem (t : ℝ) : e t ∈ Icc 0 1 ↔ t ∈ Icc a b := by
    rw [he]
    change 0 ≤ (t-a)/(b-a) ∧ (t-a)/(b-a) ≤ 1 ↔ _
    rw [le_div_iff₀ (sub_pos.mpr hab),div_le_iff₀ (sub_pos.mpr hab),zero_mul,one_mul]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hr : Slab.AvoidsVertices B (height r) := fun v hh hv' => hv v hh ((hmem _).mp hv')
  have hl (t : ℝ) (z : SlicePlane) : level r (e t) z = level q t z := by
    change q.symm (z,e.symm (e t)) = q.symm (z,t)
    rw [e.symm_apply_apply]
  obtain ⟨G,hG,hz,h⟩ := surface_cylinder_unit B hb hT r hr
  refine ⟨G,hG,fun x => e.injective (hz x),?_⟩
  intro z t ht
  have hb' : e a = 0 := by rw [he]; simp
  simpa only [← hb',hl] using h z (e t) ((hmem t).mpr ht)

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
