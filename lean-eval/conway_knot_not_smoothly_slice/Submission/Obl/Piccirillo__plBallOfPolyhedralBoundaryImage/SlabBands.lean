-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/SlabBands.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FullMeshSlab

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab

private theorem interval_coordinates {a b : ℝ} (hab : a < b) :
    ∃ e : ℝ ≃ᵃ[ℝ] ℝ, ∀ t, e t ∈ Icc a b ↔ t ∈ Icc 0 1 := by
  let f : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ a + (b-a) • AffineMap.id ℝ ℝ
  have eval (t : ℝ) : f t = a + (b-a)*t := rfl
  have hd := sub_pos.mpr hab
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      rw [eval,eval] at h
      exact mul_left_cancel₀ hd.ne' (add_left_cancel h)
    · intro y
      refine ⟨(y-a)/(b-a),?_⟩
      rw [eval,mul_comm (b-a),div_mul_cancel₀ _ hd.ne']
      ring
  refine ⟨AffineEquiv.ofBijective hbij,fun t => ?_⟩
  change a ≤ a+(b-a)*t ∧ a+(b-a)*t ≤ b ↔ 0 ≤ t ∧ t ≤ 1
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨nonneg_of_mul_nonneg_right (by linarith only [hl]) hd,
      (mul_le_mul_iff_right₀ hd).mp (by linarith only [hu])⟩
  · rintro ⟨hl,hu⟩
    exact ⟨by linarith only [mul_nonneg hd.le hl],by linarith only [mul_le_mul_of_nonneg_left hu hd.le]⟩

/-- Use the original height units and fix any selected horizontal plane in
the band, including a critical height of a different marked mesh. -/
theorem subcomplex_band (B : Mesh) (q : R3 ≃ᵃ[ℝ] Space) (hB : B.faces.Finite)
    (hreg : closure (interior B.space) = B.space) {a b c : ℝ} (hab : a < b)
    (hc : c ∈ Icc a b) (hmiss : ∀ v ∈ B.vertices, (q v).2 ∉ Icc a b) :
    ∃ G : Space ≃ₜ R3, AffineCharts G ∧ (∀ p, (q (G p)).2 = p.2) ∧
      (∀ v, G (v,c) = q.symm (v,c)) ∧
      ∀ K : Mesh, K ≤ B → ∀ (v : ModelPlane) (t : ℝ), t ∈ Icc a b →
        (G (v,t) ∈ K.space ↔ q.symm (v,c) ∈ K.space) := by
  obtain ⟨e,he⟩ := interval_coordinates hab
  let d := (AffineEquiv.refl ℝ ModelPlane).prodCongr e
  let n := q.trans d.symm
  have unit (x : ℝ) : e.symm x ∈ Icc 0 1 ↔ x ∈ Icc a b := by
    simpa only [e.apply_symm_apply] using (he (e.symm x)).symm
  have hn : AvoidsVertices B (AffineMap.snd.comp n.toAffineMap) := by
    intro v hv h
    exact hmiss v hv ((unit _).mp h)
  obtain ⟨F,hF,hz,_,hs⟩ := regular_subcomplex_slab B n hB hreg hn
  let Φ := d.symm.toContinuousAffineEquiv.toHomeomorph.trans F
  have hΦ : AffineCharts Φ := (show AffineCharts d.symm.toContinuousAffineEquiv.toHomeomorph from
    ⟨Formulas.affine d.symm.toAffineMap,Formulas.affine d.toAffineMap⟩).trans hF
  have hheight (p : Space) : (q (Φ p)).2 = p.2 := by
    apply e.symm.injective
    exact hz (d.symm p)
  have hconst (K : Mesh) (hK : K ≤ B) (v : ModelPlane) (t : ℝ) (ht : t ∈ Icc a b) :
      Φ (v,t) ∈ K.space ↔ Φ (v,c) ∈ K.space :=
    (hs K hK v (e.symm t) ((unit t).mpr ht)).trans (hs K hK v (e.symm c) ((unit c).mpr hc)).symm
  let Q := q.toContinuousAffineEquiv.toHomeomorph
  have hQ : AffineCharts Q := ⟨Formulas.affine q.toAffineMap,Formulas.affine q.symm.toAffineMap⟩
  obtain ⟨f,hf,hslice⟩ := planar_restriction (Φ.trans Q) (hΦ.trans hQ) hheight c
  let G := (f.symm.prodCongr (Homeomorph.refl ℝ)).trans Φ
  have hfix (v : ModelPlane) : G (v,c) = q.symm (v,c) := by
    apply q.injective
    rw [q.apply_symm_apply]
    exact (hslice (f.symm v)).trans (by rw [f.apply_symm_apply])
  refine ⟨G,hf.symm.prodId.trans hΦ,fun p => hheight (f.symm p.1,p.2),hfix,?_⟩
  intro K hK v t ht
  rw [← hfix v]
  exact hconst K hK (f.symm v) t ht

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab
