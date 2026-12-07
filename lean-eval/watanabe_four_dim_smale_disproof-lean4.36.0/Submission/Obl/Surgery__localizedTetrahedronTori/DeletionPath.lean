import Submission.Obl.Surgery__localizedTetrahedronTori.CoherentDeletions

/-! Paths from the identity to the suspended page switch. A path can start on
either of the two constant edges of the filling square. On the return edge
it fixes the mark, and the extreme filling choices protect a peg or tunnel. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.CoherentDeletions
open TypeIISurface Set Metric
open scoped ContDiff Manifold unitInterval

noncomputable section
abbrev Space := ℝ × V

namespace Motion

variable (K : Motion)

private abbrev ramp := Real.smoothTransition
private def u (m t : ℝ) := (1 - ramp t) * ramp (2*m)
private def v (m t : ℝ) := ramp t + (1-ramp t) * ramp (2*m-1)

private theorem in_unit (t : ℝ) : ramp t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

private theorem u_mem (m t : ℝ) : u m t ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h₀,h₁⟩ := in_unit t
  obtain ⟨h₂,h₃⟩ := in_unit (2*m)
  exact ⟨mul_nonneg (sub_nonneg.mpr h₁) h₂,
    (mul_le_of_le_one_right (sub_nonneg.mpr h₁) h₃).trans (by linarith)⟩

private theorem v_mem (m t : ℝ) : v m t ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h₀,h₁⟩ := in_unit t
  obtain ⟨h₂,h₃⟩ := in_unit (2*m-1)
  exact ⟨add_nonneg h₀ (mul_nonneg (sub_nonneg.mpr h₁) h₂),
    by dsimp [v]; linarith [mul_le_of_le_one_right (sub_nonneg.mpr h₁) h₃]⟩

private def input (m b t h : ℝ) : Params := (ramp b, (u m t,h),v m t)

private theorem smooth_input : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × Space ↦
    input z.1.1 z.1.2.1 z.1.2.2 z.2.1) := by
  unfold input u v ramp
  fun_prop

/-- The third coordinate of the parameter is the time along the isotopy.
The first selects the marked-ball filling, and the second interpolates the
tunnel and peg deletions. All these isotopies have the same endpoint. -/
def path (p : ℝ × ℝ × ℝ) : Space ≃ₘ[ℝ] Space where
  toFun x := (x.1, K.move (input p.1 p.2.1 p.2.2 x.1) x.2)
  invFun x := (x.1, (K.move (input p.1 p.2.1 p.2.2 x.1)).symm x.2)
  left_inv _ := Prod.ext rfl (Equiv.symm_apply_apply ..)
  right_inv _ := Prod.ext rfl (Equiv.apply_symm_apply ..)
  contMDiff_toFun := (contDiff_fst.prodMk (K.smooth.comp
    ((smooth_input.comp (contDiff_const.prodMk contDiff_id)).prodMk contDiff_snd))).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk (K.smooth_inv.comp
    ((smooth_input.comp (contDiff_const.prodMk contDiff_id)).prodMk contDiff_snd))).contMDiff

theorem smooth_path : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × Space ↦ K.path z.1 z.2) :=
  (contDiff_fst.comp contDiff_snd).prodMk
    (K.smooth.comp (smooth_input.prodMk (contDiff_snd.comp contDiff_snd)))

theorem smooth_path_inv : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × Space ↦ (K.path z.1).symm z.2) :=
  (contDiff_fst.comp contDiff_snd).prodMk
    (K.smooth_inv.comp (smooth_input.prodMk (contDiff_snd.comp contDiff_snd)))

theorem path_start (m b : ℝ) (x : Space) : K.path (m,b,0) x = x := by
  refine Prod.ext rfl ?_
  change K.move (input m b 0 x.1) x.2 = x.2
  by_cases hm : m ≤ 1/2
  · rw [input,v,ramp,Real.smoothTransition.zero_of_nonpos (by linarith : 2*m-1 ≤ 0)]
    simp [K.start]
  · rw [input,u,ramp,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*m)]
    simp [K.trivial]

def monodromy : Space ≃ₘ[ℝ] Space := K.path (0,0,1)

theorem path_finish (m b : ℝ) (x : Space) : K.path (m,b,1) x = K.monodromy x := by
  refine Prod.ext rfl ?_
  change K.move (input m b 1 x.1) x.2 = K.move (input 0 0 1 x.1) x.2
  simp only [input,u,v,ramp,Real.smoothTransition.one,sub_self,zero_mul,add_zero,
    Real.smoothTransition.zero]
  rw [K.common]

theorem path_seam (m b t : ℝ) {x : Space} (hx : x.1 ≤ 1/8 ∨ 7/8 ≤ x.1) :
    K.path (m,b,t) x = x :=
  Prod.ext rfl (DFunLike.congr_fun (K.seam _ _ _ _ hx) x.2)

private theorem fix_on_band {p : ℝ × ℝ × ℝ} {x : Space}
    (hh : ∀ _ : x.1 ∈ Icc (0:ℝ) 1, K.move (input p.1 p.2.1 p.2.2 x.1) x.2 = x.2) :
    K.path p x = x := by
  by_cases h : x.1 ∈ Icc (0:ℝ) 1
  · exact Prod.ext rfl (hh h)
  · have h' : x.1 < 0 ∨ 1 < x.1 := by simpa only [mem_Icc,not_and_or,not_le] using h
    exact K.path_seam _ _ _ (h'.imp (by intro; linarith) (by intro; linarith))

theorem path_far (m b t : ℝ) {x : Space} (hx : K.R-K.r ≤ ‖x.2‖) : K.path (m,b,t) x = x := by
  apply K.fix_on_band
  intro h
  exact K.exterior ⟨_,in_unit b⟩ ⟨_,u_mem m t⟩ ⟨_,h⟩ ⟨_,v_mem m t⟩ _ hx

theorem path_tunnel (m t : ℝ) {x : Space} (hx : ‖x.2.fst‖ ≤ 2*K.r) :
    K.path (m,0,t) x = x := by
  apply K.fix_on_band
  intro h
  simpa only [input,ramp,Real.smoothTransition.zero] using
    K.tunnel ⟨_,u_mem m t⟩ ⟨_,h⟩ ⟨_,v_mem m t⟩ _ hx

theorem path_common (b t : ℝ) (x : Space) : K.path (0,b,t) x = K.path (0,0,t) x := by
  refine Prod.ext rfl ?_
  change K.move (input 0 b t x.1) x.2 = K.move (input 0 0 t x.1) x.2
  simp only [input,u,ramp,mul_zero,Real.smoothTransition.zero]
  rw [K.common]

theorem path_peg (m t : ℝ) {x : Space} (hx : ‖x.2-peg‖ ≤ 2*K.r) :
    K.path (m,1,t) x = x := by
  apply K.fix_on_band
  intro h
  simpa only [input,ramp,Real.smoothTransition.one] using
    K.peg_fixed ⟨_,u_mem m t⟩ ⟨_,h⟩ ⟨_,v_mem m t⟩ _ hx

theorem path_mark (b t : ℝ) {x : Space} (hx : ‖x.2-mark‖ ≤ K.r) :
    K.path (1,b,t) x = x := by
  apply K.fix_on_band
  intro h
  have hv : v 1 t = 1 := by norm_num [v,ramp,show (2:ℝ)*1-1 = 1 by norm_num, Real.smoothTransition.one]
  have H := K.translate ⟨_,in_unit b⟩ ⟨_,u_mem 1 t⟩ ⟨_,h⟩ 1 (x.2-mark) hx
  change K.move (ramp b,(u 1 t,x.1),1) (mark+(x.2-mark)) =
    centers (ramp b,(u 1 t,x.1),1)+(x.2-mark) at H
  rw [centers_border _ _ _ _ (Or.inr (Or.inr (Or.inr (by norm_num))))] at H
  simpa only [input,hv,add_sub_cancel] using H

def carrier : Set Space := Icc 0 1 ×ˢ closedBall 0 K.R

theorem carrier_compact : IsCompact K.carrier := isCompact_Icc.prod (isCompact_closedBall ..)

theorem path_supported (p : ℝ × ℝ × ℝ) {x : Space} (hx : x ∉ K.carrier) :
    K.path p x = x := by
  by_cases h : x.1 ∈ Icc (0:ℝ) 1
  · have he : x.2 ∉ closedBall 0 K.R := fun hb ↦ hx ⟨h,hb⟩
    rw [mem_closedBall_zero_iff,not_le] at he
    exact K.path_far _ _ _ (by linarith [K.positive] : K.R-K.r ≤ ‖x.2‖)
  · apply K.fix_on_band
    intro hh
    exact (h hh).elim

end Motion
end
end Submission.Obl.Surgery__localizedTetrahedronTori.CoherentDeletions
