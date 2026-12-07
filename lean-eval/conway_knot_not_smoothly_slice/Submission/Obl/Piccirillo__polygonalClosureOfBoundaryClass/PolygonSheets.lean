import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.PolygonClock
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.TorusPages
import Submission.Lib.ClosedBraidTrace
import Submission.Lib.OrientedPolygonMoves
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Sampling

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open LeanEval.KnotTheory Function Set
open Lib TubeCoords
open Lib.DiskMeridians Lib.ClosedBraidTrace Lib.OrientedBraidClosure Lib.PolygonMotion
open scoped unitInterval

noncomputable section

/-- The angular coordinate of one spatial arc, with both edge endpoints included. -/
def OnPolygonPage {n : ℕ} {K : Conf n} (p : Path K K) (v : I → R3) : Prop :=
  ∃ θ : C(I,I), StrictMono θ ∧ ∀ u : I, v u ∈ ClosedBraidTrace.page p (θ u)

private theorem disk_radius_pos {n : ℕ} {K : Conf n} {p : Path K K} (hd : InDisk p)
    {t : I} {z : ℂ} (hz : z ∈ ((p t).val : Set ℂ)) : 0 < 2+z.re := by
  have := Complex.abs_re_le_norm z
  linarith [neg_abs_le z.re,hd t z hz]

theorem page_coords {n : ℕ} {K : Conf n} {p : Path K K} (hd : InDisk p)
    {t : I} {v : R3} (hv : v ∈ ClosedBraidTrace.page p t) :
    planar v ≠ 0 ∧ longitude (planar v) = phaseCircle t ∧
      fiber v ∈ ((p t).val : Set ℂ) := by
  obtain ⟨z,hz,rfl⟩ := hv
  change planar (tubePoint (phase t) z) ≠ 0 ∧
    longitude (planar (tubePoint (phase t) z)) = _ ∧ fiber (tubePoint (phase t) z) ∈ _
  rw [←coe_phaseCircle]
  have hp := disk_radius_pos hd hz
  obtain ⟨hd,hp'⟩ := tube_coordinates (phaseCircle t) z hp
  refine ⟨?_,hd,by rwa [hp']⟩
  rw [planar_tubePoint]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (Circle.coe_ne_zero _)

theorem same_angular_page {n : ℕ} {K : Conf n} (p : Path K K) {u v : I}
    (h : phaseCircle u = phaseCircle v) : ClosedBraidTrace.page p u = ClosedBraidTrace.page p v := by
  have e : p u = p v := (onCircle_apply p u).symm.trans ((congrArg (onCircle p) h).trans (onCircle_apply p v))
  have e' : phase u = phase v := by simpa only [coe_phaseCircle] using congrArg Subtype.val h
  change tubePoint (phase u) '' ((p u).val : Set ℂ) = tubePoint (phase v) '' ((p v).val : Set ℂ)
  rw [e,e']

/-- Read an oriented, simple polygon in a family of disk pages. The clock
comes from the continuous lift of its longitude, so adjacent edges may have
different speeds and a full circuit may take several turns. -/
theorem polygon_strand {n : ℕ} {K : Conf n} {p : Path K K} (hd : InDisk p)
    (F : R3 ≃ₜ R3) (P : PLKnot) (hs : P.IsSimple)
    (start : F (plCurve P.vertices 0) ∈ ClosedBraidTrace.page p 0)
    (edges : ∀ j : ℤ, OnPolygonPage p (fun u => F (plCurve P.vertices (j+u)))) :
    ∃ s : Strand p, s.track 0 = F (plCurve P.vertices 0) ∧
      Carries F (Lib.OrientedPolygonMoves.loop P) (ClosedBraidTrace.component p s) := by
  let m : ℝ := P.vertices.length
  have hm : 0 < m := Piccirillo__inscribedPolygonRoundings.vertex_count_pos P
  let v (t : ℝ) := F (plCurve P.vertices t)
  have cv : Continuous v := by
    have h := (Piccirillo__inscribedPolygonRoundings.parameter_continuous P).comp
      (continuous_id.mul_const (Piccirillo__inscribedPolygonRoundings.period/P.vertices.length))
    exact F.continuous.comp (h.congr (fun t => Piccirillo__inscribedPolygonRoundings.parameter_edgeTime P t))
  have vp : Periodic v m := (pl_periodic P).comp F
  have onPage (x : ℝ) : ∃ u : I, v x ∈ ClosedBraidTrace.page p u := by
    obtain ⟨θ,_,hθ⟩ := edges ⌊x⌋
    let r : I := ⟨Int.fract x,Int.fract_nonneg x,(Int.fract_lt_one x).le⟩
    exact ⟨θ r,by simpa only [v,show (⌊x⌋ : ℝ)+(r:ℝ)=x from Int.floor_add_fract x] using hθ r⟩
  let g : C(ℝ,Circle) := ⟨fun t => longitude (planar (v t)),by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨u,hu⟩ := onPage t
    change ContinuousAt (longitude ∘ (planar ∘ v)) t
    exact (continuousAt_longitude (page_coords hd hu).1).comp (f := planar ∘ v) (continuous_planar.comp cv).continuousAt⟩
  have gp : Periodic g m := fun t => congrArg (longitude ∘ planar) (vp t)
  obtain ⟨k,a,hk,a0,as_,ha⟩ := polygon_angular_clock g hm (page_coords hd start).2.1 gp (by
    intro j
    obtain ⟨θ,hθ,eval⟩ := edges j
    exact ⟨⟨fun u => θ u,continuous_subtype_val.comp θ.continuous⟩,hθ,
      fun u => (page_coords hd (eval u)).2.1⟩)
  have a1 : a 1 = k := by simpa [a0] using as_ 0
  have inv0 : a.symm 0 = 0 := a.injective (by simp [a0])
  have invshift (t : ℝ) : a.symm (t+k) = a.symm t + 1 := a.injective (by simp [as_])
  let track : C(ℝ,R3) := ⟨fun t => v (a.symm t*m),cv.comp (a.symm.continuous.mul_const m)⟩
  let s : Strand p := {
    track := track
    turns := k
    positive := hk
    onPage := by
      intro t l
      obtain ⟨u,hu⟩ := onPage (a.symm ((t:ℝ)+l)*m)
      have he := (page_coords hd hu).2.1.symm.trans (ha (a.symm ((t:ℝ)+l))).symm
      simp only [OrderIso.apply_symm_apply] at he
      rwa [← same_angular_page p (he.trans (phaseCircle_eq.mpr ⟨l,rfl⟩))]
    periodic := by
      intro t
      change v (a.symm (t+k)*m) = v (a.symm t*m)
      rw [invshift,add_mul,one_mul,vp]
    firstReturn := by
      intro j hj hjk he
      have hj' : (0:ℝ) < j := Nat.cast_pos.mpr hj
      have hjk' : (j:ℝ) < k := Nat.cast_lt.mpr hjk
      have ht₁ : 0 < a.symm (j:ℝ) := a.lt_iff_lt.mp (by simpa [a0] using hj')
      have ht₂ : a.symm (j:ℝ) < 1 := a.lt_iff_lt.mp (by simpa [a1] using hjk')
      change F (plCurve P.vertices (a.symm (j:ℝ)*m)) = F (plCurve P.vertices (a.symm 0*m)) at he
      rw [inv0,zero_mul] at he
      have eq := hs _ _ ⟨(mul_pos ht₁ hm).le,by simpa using mul_lt_mul_of_pos_right ht₂ hm⟩
        ⟨le_rfl,hm⟩ (F.injective he)
      exact (mul_pos ht₁ hm).ne' eq }
  have kpos : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  let clock := a.trans (OrderIso.mulRight₀ (k:ℝ) kpos).symm
  have hclock (t : ℝ) : clock t = a t / k := rfl
  refine ⟨s,by change v (a.symm 0*m) = v 0; rw [inv0,zero_mul],clock,?_,?_⟩
  · intro t
    rw [hclock,hclock,as_,add_div,div_self kpos.ne']
  · intro t
    change v (t*m) = v (a.symm ((k:ℝ)*clock t)*m)
    rw [hclock,mul_comm (k:ℝ),div_mul_cancel₀ _ kpos.ne',OrderIso.symm_apply_apply]

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
