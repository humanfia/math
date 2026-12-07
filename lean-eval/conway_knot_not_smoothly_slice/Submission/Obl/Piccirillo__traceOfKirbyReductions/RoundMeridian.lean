import Submission.Obl.Piccirillo__traceOfKirbyReductions.Frame
import Submission.Obl.Piccirillo__traceOfKirbyReductions.Shrink
import Submission.Obl.Piccirillo__traceOfKirbyReductions.TriangleLevel

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Metric Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.MarkedHandles
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding (dilate)
open scoped Topology unitInterval

noncomputable section

/-- Cartesian coordinates adapted to the horizontal complex plane and the transverse real line. -/
def meridianCoordinates : (ℂ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1.re,p.1.im,p.2]
  invFun f := (⟨f 0,f 1⟩,f 2)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' a p := by ext i; fin_cases i <;> simp

private theorem image_seg (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) (x y : ℂ × ℝ) :
    F '' segment ℝ x y = segment ℝ (F x) (F y) :=
  image_segment ℝ F.toAffineMap x y

private theorem scale_frame (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) (r : ℝ) (x : ℂ × ℝ) :
    F (r • x) = dilate (F 0) r (F x) := by
  have h := F.apply_lineMap 0 x r
  simpa [AffineMap.lineMap_apply_module',dilate,add_comm] using h

/-- Straighten the dotted polygon to an arbitrarily small round horizontal
meridian in affine coordinates. Both colored polygons are fixed pointwise
throughout. A neighborhood of the new meridian sees only the vertical crossing
edge of the killed polygon. -/
theorem MeridianDisk.round {dot killed survivor : Loop} (m : MeridianDisk dot killed survivor) :
    ∃ (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) (z ρ : ℝ), z ∈ Ioo 0 1 ∧ 0 < ρ ∧
      F 0 = m.center ∧ F (0,-z) = m.u ∧ F (0,1-z) = m.v ∧
      Disjoint (F '' ball 0 ρ) (m.rest ∪ loopImage survivor) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (k : ℝ) (Φ : TopAmbientIsotopy),
        0 < k ∧ k < min ε ρ ∧ Φ.H 1 '' loopImage dot = F '' horizontalCircle k ∧
        ∀ t : unitInterval, EqOn (Φ.H t) id (loopImage killed ∪ loopImage survivor) := by
  obtain ⟨A,s,t,z,hs,ht,hst,hz,h0,ha,hb,hc,hu,hv⟩ := meridian_affine_frame m
  let F := meridianCoordinates.toAffineEquiv.trans A
  let e := (AffineEquiv.toContinuousAffineEquiv F).toHomeomorph.symm
  have hF0 : F 0 = m.center := by
    change A (meridianCoordinates 0) = m.center
    rwa [map_zero]
  have hred : F '' triangleRim s t = loopImage dot := by
    rw [m.red]
    simp only [triangleRim,image_union,image_seg]
    rw [show F (horizontalPoint (-s) (-t)) = m.a from ha,
      show F (horizontalPoint (1-s) (-t)) = m.b from hb,
      show F (horizontalPoint (-s) (1-t)) = m.c from hc]
  let B := m.rest ∪ loopImage survivor
  have cl : IsClosed B := m.closed_rest.union (by
    rw [Submission.Lib.KirbyIsotopy.loopImage_closure]; exact isClosed_closure)
  have hD : m.center ∈ convexHull ℝ ({m.a,m.b,m.c} : Set R3) :=
    ((m.disk_inter_killed ▸ mem_singleton m.center) :
      m.center ∈ convexHull ℝ ({m.a,m.b,m.c} : Set R3) ∩ loopImage killed).1
  have zero : (0 : ℂ × ℝ) ∈ F ⁻¹' Bᶜ := by
    change F 0 ∉ B
    rw [hF0]
    exact Set.disjoint_left.mp m.clearance hD
  have near := (cl.isOpen_compl.preimage (AffineEquiv.toContinuousAffineEquiv F).toHomeomorph.continuous).mem_nhds zero
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp near
  have sep : Disjoint (F '' ball 0 ρ) B := Set.disjoint_left.mpr (by
    rintro _ ⟨x,hx,rfl⟩
    exact hball hx)
  obtain ⟨M,hM,hRound⟩ := round_triangle e hs ht hst
  refine ⟨F,z,ρ,hz,hρ,hF0,hu,hv,sep,?_⟩
  intro ε hε
  have hMpos := zero_lt_one.trans hM
  obtain ⟨k,Φ,hk,ksmall,shrink,fixed⟩ :=
    MeridianDisk.shrink m (lt_min (lt_min hε hρ) (div_pos hρ hMpos))
  obtain ⟨Ψ,round,stationary⟩ := hRound k hk
  have radius : M*k < ρ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hMpos).mp (ksmall.trans_le (min_le_right ..))
  have rimD : loopImage dot ⊆ convexHull ℝ ({m.a,m.b,m.c} : Set R3) :=
    m.red ▸ meridianRim_subset_hull m.a m.b m.c
  have first : Φ.H 1 '' loopImage dot =
      F '' ((fun x : ℂ × ℝ => k • x) '' triangleRim s t) := by
    rw [(shrink.mono rimD).image_eq,← hred,Set.image_image,Set.image_image]
    apply Set.image_congr
    intro x _
    rw [scale_frame, hF0]
  refine ⟨k,compIsotopy Ψ Φ,hk,ksmall.trans_le (min_le_left ..),?_,?_⟩
  · change (Ψ.H 1 ∘ Φ.H 1) '' _ = _
    rw [image_comp,first]
    exact round
  · intro τ x hx
    change Ψ.H τ (Φ.H τ x) = x
    rw [fixed τ hx]
    change Ψ.H τ x = x
    have endfix (h : M*k ≤ ‖e x‖ ∨ (e x).1 = 0) : Ψ.H τ x = x := by
      simpa using stationary τ (e x) h
    have outside (hxB : x ∈ B) : M*k ≤ ‖e x‖ := by
      apply radius.le.trans
      by_contra! hn
      apply Set.disjoint_left.mp sep _ hxB
      exact ⟨e x,by simpa using hn,e.symm_apply_apply x⟩
    rcases hx with hx | hx
    · rw [m.killed_eq,← hu,← hv] at hx
      rcases hx with hseg | hrest
      · change x ∈ segment ℝ (F (0,-z)) (F (0,1-z)) at hseg
        rw [← image_seg] at hseg
        obtain ⟨v,vseg,rfl⟩ := hseg
        apply endfix (Or.inr ?_)
        change (F.symm (F v)).1 = 0
        rw [F.symm_apply_apply]
        obtain ⟨a,b,_,_,_,eq⟩ := vseg
        rw [← eq]
        simp
      · exact endfix (Or.inl (outside (Or.inl hrest)))
    · exact endfix (Or.inl (outside (Or.inr hx)))

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
