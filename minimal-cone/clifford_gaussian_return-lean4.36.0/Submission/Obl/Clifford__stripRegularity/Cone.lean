import Submission.Obl.Clifford__stripRegularity.Angular

/-! Lift the angular chart to a local regular minimal level set. All curvature
formulas here are pointwise, including at the collapsed orbits. -/
open Filter Set
open CliffordGaussianReturn hiding chart
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordStripTrials
open Submission.Lib.CliffordPolynomial Submission.Lib.CliffordAngular.BlockGraph
open Submission.Lib.CliffordAngular.Mode (bX_smooth)
open Submission.Lib.CliffordJets hiding radius
noncomputable section
namespace Submission.Obl.Clifford__stripRegularity


namespace Cone
variable {k : ℕ} {x : X} {w : W k} {G U A : Function2} {r q c M : ℝ}

def H (k : ℕ) (G : Function2) : W k → ℝ := coneFn k (lift (surface G))

theorem eval (hw : orbit (scale k) w = embed x) :
    H k G w = G (coordinates x) - bX x := by
  rw [H,coneFn,Function.comp_apply,hw,lift_embed,surface]

theorem regular (hw : orbit (scale k) w = embed x)
    (hg : ContDiffAt ℝ 3 G (coordinates x)) : ContDiffAt ℝ 3 (H k G) w := by
  have hs : ContDiffAt ℝ 3 (surface G) x :=
    (hg.comp x (coord_smooth.contDiffAt.of_le (by simp))).sub
      (bX_smooth.contDiffAt.of_le (by simp))
  have hl : ContDiffAt ℝ 3 (lift (surface G)) (orbit (scale k) w) := by
    rw [hw]
    refine ((radius_smooth (pos_embed x)).of_le (by simp)).mul
      (ContDiffAt.comp (g := surface G) _ ?_ ((normalize_smooth (pos_embed x)).of_le (by simp)))
    change ContDiffAt ℝ 3 (surface G) (Submission.Lib.CliffordJets.normalize (embed x))
    rwa [normalize_embed]
  exact hl.comp w ((orbit_smooth _ _).contDiffAt.of_le (by simp))

theorem match_lift (hw : orbit (scale k) w = embed x) (h : Two (coordinates x) G U) :
    Two w (H k G) (H k U) := by
  have hs : Two x (surface G) (surface U) :=
    (((Two.refl (coord_smooth.contDiffAt.of_le (by simp))).comp h).prod
      (Two.refl (bX_smooth.contDiffAt.of_le (by simp)))).comp
        (Two.refl (f := fun p : ℝ × ℝ => p.1-p.2) (by fun_prop))
  have hl : Two (orbit (scale k) w) (lift (surface G)) (lift (surface U)) := by
    rw [hw]
    exact (Two.refl ((radius_smooth (pos_embed x)).of_le (by simp))).mul
      ((Two.refl ((normalize_smooth (pos_embed x)).of_le (by simp))).comp
        (a := surface G) (b := surface U) (by rwa [normalize_embed]))
  exact (Two.refl ((orbit_smooth _ _).contDiffAt.of_le (by simp))).comp hl

theorem at_zero (hk : 2 ≤ k) (ha : Low c M (scale k) A) (hc : 0 < c)
    (hp : (r,q) ∈ domain) (h : Angular.Patch A G (r,q))
    (hw : orbit (scale k) w = embed x) (hx : coordinates x = chart A (r,q))
    (hb : bX x = G (chart A (r,q))) :
    curvature (H k G) w = 0 ∧ fderiv ℝ (H k G) w ≠ 0 := by
  have hr : dot x x = r := congrArg Prod.fst hx
  have ht : x 4 = time A (r,q) := congrArg Prod.snd hx
  obtain ⟨U,hU,hu⟩ := approx2 (h.sm.of_le (show (2:WithTop ℕ∞) ≤ 3 by decide))
  have hm := match_lift (G := G) (U := U) hw (by rwa [hx])
  have hl : ContDiffAt ℝ ∞ (lift (surface U)) (orbit (scale k) w) := by
    rw [hw]
    exact (lift_near (smooth hU) x).self_of_nhds
  constructor
  · have he : curvature (H k G) w = curvature (H k U) w := by
      apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
      rw [← Graph.curv hm.left,← Graph.curv hm.right]
      unfold Submission.Lib.CliffordElliptic.dd
      rw [hm.d,hm.d2]
    rw [he,H,cone_curvature hk hl,hw,formula hU,hx,← hu.jet_eq,
        Submission.Lib.CliffordAngular.Mode.radius,hr,ht,hb]
    exact h.solves ha hc hp
  · intro he
    rw [hm.d] at he
    have hz : gx (lift (surface U)) (embed x) = 0 := by
      rw [← hw,← grad_x (hl.differentiableAt (by simp))]
      change partX (grad (H k U) w) = 0
      ext i
      simp [partX,grad,he]
    have hv := fields hU x
    dsimp only at hv
    rw [hz,hx,← hu.jet_eq,Submission.Lib.CliffordAngular.Mode.radius,hr,ht,hb] at hv
    simp only [dot,Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_pow (by decide : 2 ≠ 0),
      sub_zero,jet] at hv
    rcases ((abs_nonneg q).trans (show |q| ≤ r from hp.1)).eq_or_lt with he|hr'
    · cases he
      obtain rfl := abs_nonpos_iff.mp (show |q| ≤ 0 from hp.1)
      have hd := h.positive ha hc hp
      have hg : G (0,0) = 0 := by simpa [chart,time,target] using h.eq.eq_of_nhds
      have he := hv.1
      simp [square,chart,time,hg] at he
      simp [chart,time] at hd
      exact (pow_pos hd 2).ne he
    · exact (h.gram_pos ha hc hp hr').ne hv.2

theorem radial (a : ℝ) (w : W k) :
    orbit (scale k) (a • w) = (a • (orbit (scale k) w).1, a^2*(orbit (scale k) w).2) := by
  refine Prod.ext rfl ?_
  change scale k * dot (a • partZ w) (a • partZ w) = a^2 * (scale k * dot (partZ w) (partZ w))
  rw [dot_left,dot_right]
  ring

theorem homog {a : ℝ} (ha : 0 < a) (w : W k) :
    H k G (a • w) = a * H k G w := by
  simp only [H,coneFn,Function.comp_apply,radial,lift,dot_left,dot_right,← mul_assoc a a,
    ← pow_two,← mul_add,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le]
  rw [mul_inv_rev,smul_smul,mul_assoc _ a⁻¹ a,inv_mul_cancel₀ ha.ne',mul_one,mul_assoc]

theorem curv_scale {a : ℝ} (ha : 0 < a) (w : W k) :
    curvature (H k G) w = a * curvature (H k G) (a • w) := by
  let _ := invertibleOfNonzero ha.ne'
  have hg (y : W k) : grad (H k G) (a • y) = grad (H k G) y := by
    have h : (fun z => H k G (a • z)) = a • H k G := funext (homog ha)
    have he := congrArg (fun f => fderiv ℝ f y) h
    rw [fderiv_comp_smul,fderiv_const_smul_of_invertible] at he
    unfold grad
    rw [smul_right_injective _ ha.ne' he]
  have hd := congrArg (fun f => fderiv ℝ f w) (funext hg)
  rw [fderiv_comp_smul] at hd
  simp only [curvature,hg,← hd,smul_apply,Pi.smul_apply,smul_eq_mul,
    dot_right,← Finset.mul_sum]
  ring

open Submission.Lib.CliffordJets (radius normalize) in
theorem to_section (w : W k) (h : 0 < radius (orbit (scale k) w)) :
    orbit (scale k) ((radius (orbit (scale k) w))⁻¹ • w) =
      embed (normalize (orbit (scale k) w)) := by
  rw [radial]
  refine Prod.ext rfl ?_
  generalize orbit (scale k) w = p at *
  change (radius p)⁻¹^2 * p.2 = 1 - dot ((radius p)⁻¹ • p.1) ((radius p)⁻¹ • p.1)
  rw [dot_left,dot_right]
  have he : radius p ^ 2 = dot p.1 p.1 + p.2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp h).le
  field_simp
  linarith

open Submission.Lib.CliffordJets (radius normalize) in
theorem section_graph (hk : 2 ≤ k) (ha : Low c M (scale k) A) (hc : 0 < c)
    (hp : (r,q) ∈ domain)
    (hw : orbit (scale k) w = embed x) (hx : coordinates x = chart A (r,q))
    (hb : bX x = target A (r,q)) :
    ∃ (G : Function2) (v : W k) (u : W k → ℝ), Angular.Patch A G (r,q) ∧
      ∀ᶠ y in 𝓝 w, ContDiffAt ℝ ∞ u y ∧ (H k G y = 0 →
        u y = 0 ∧ fderiv ℝ (H k G) y = (-fderiv ℝ (H k G) y v) • fderiv ℝ u y) := by
  obtain ⟨G,h,hi⟩ := Angular.patches ha.regular (hc.trans_le (ha.margins.slope _ hp))
  have hB : bX x = G (chart A (r,q)) := hb.trans h.eq.eq_of_nhds.symm
  have hn := (at_zero hk ha hc hp h hw hx hB).2
  have hs : ContDiffAt ℝ 3 (H k G) w := regular hw (by rw [hx]; exact h.sm)
  have hz : H k G w = 0 := by rw [eval hw,hx,hB,sub_self]
  have ho := (orbit_smooth k (scale k)).continuous.tendsto w
  rw [hw] at ho
  have hp' := ((radius_smooth (pos_embed x)).continuousAt.tendsto.comp ho)
  rw [radius_embed] at hp'
  have ht := ((normalize_smooth (pos_embed x)).continuousAt.tendsto.comp ho)
  rw [normalize_embed] at ht
  have hu := (coord_smooth.continuous.tendsto x).comp ht
  rw [hx] at hu
  have hm : ∀ᶠ y in 𝓝 w, H k G y = 0 → curvature (H k G) y = 0 := by
    filter_upwards [hp'.eventually (lt_mem_nhds zero_lt_one),hu.eventually hi] with y hy hp
    obtain ⟨⟨a,b⟩,hc',h'⟩ := hp
    let s := radius (orbit (scale k) y)
    let z := normalize (orbit (scale k) y)
    have hs : 0 < s⁻¹ := inv_pos.mpr hy
    have he : orbit (scale k) (s⁻¹ • y) = embed z := to_section y hy
    have hr : dot z z = a := congrArg Prod.fst hc'
    have ht' : z 4 = time A (a,b) := congrArg Prod.snd hc'
    intro h0
    have h1 := homog (G := G) hs y
    rw [eval he,h0,mul_zero,sub_eq_zero] at h1
    change coordinates z = chart A (a,b) at hc'
    rw [hc'] at h1
    have hab : (a,b) ∈ domain := by
      constructor
      · apply Angular.domain_of_graph h'
        have hd := abs_difference z
        rw [Submission.Lib.CliffordAngular.Mode.radius,hr,ht',← h1] at hd
        exact hd
      · have he' : 0 ≤ (embed z).2 := by
          rw [← he]
          exact mul_nonneg (scale_pos hk).le (dot_nonneg _)
        change 0 ≤ 1 - dot z z at he'
        rw [hr] at he'
        exact sub_nonneg.mp he'
    rw [curv_scale hs,(at_zero hk ha hc hab h' he hc' h1.symm).1,mul_zero]
  obtain ⟨v,u,_,hu⟩ := Graph.local_graph hs hz hn hm
  exact ⟨G,v,u,h,hu⟩

end Cone
end Submission.Obl.Clifford__stripRegularity
