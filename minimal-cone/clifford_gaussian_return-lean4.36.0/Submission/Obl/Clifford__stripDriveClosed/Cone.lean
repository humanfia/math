import Submission.Obl.Clifford__stripDriveClosed.Prescribed
import Submission.Obl.Clifford__stripDriveClosed.Level
import Submission.Obl.Clifford__stripRegularity.Cone

/-! # The lifted level set of a driven solution

Adapted from: here:o048 (`Submission/Obl/Clifford__stripRegularity/Cone.lean`,
`Cone.at_zero` and `Cone.section_graph`). The lifted graph of a twice
differentiable driven solution has curvature equal to the prescription times
the cube of its gradient length, so it is locally a smooth level set.
-/
open Filter Set
open CliffordGaussianReturn hiding chart
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordStripTrials
open Submission.Lib.CliffordPolynomial Submission.Lib.CliffordAngular.BlockGraph
open Submission.Lib.CliffordAngular.Mode (bX_smooth)
open Submission.Lib.CliffordJets hiding radius
open Submission.Lib.CliffordStripDrive (Solves)
open Submission.Obl.Clifford__stripRegularity
open Submission.Obl.Clifford__stripRegularity.Cone (H eval match_lift homog curv_scale to_section)
noncomputable section
namespace Submission.Obl.Clifford__stripDriveClosed
namespace Lift
variable {k : ℕ} {x : X} {w : W k} {G U A f : Function2} {r q c t : ℝ}

theorem regular (hw : orbit (scale k) w = embed x)
    (hg : ContDiffAt ℝ 2 G (coordinates x)) : ContDiffAt ℝ 2 (H k G) w := by
  have hs : ContDiffAt ℝ 2 (surface G) x :=
    (hg.comp x (coord_smooth.contDiffAt.of_le (by simp))).sub
      (bX_smooth.contDiffAt.of_le (by simp))
  have hl : ContDiffAt ℝ 2 (lift (surface G)) (orbit (scale k) w) := by
    rw [hw]
    refine ((radius_smooth (pos_embed x)).of_le (by simp)).mul
      (ContDiffAt.comp (g := surface G) _ ?_ ((normalize_smooth (pos_embed x)).of_le (by simp)))
    change ContDiffAt ℝ 2 (surface G) (Submission.Lib.CliffordJets.normalize (embed x))
    rwa [normalize_embed]
  exact hl.comp w ((orbit_smooth _ _).contDiffAt.of_le (by simp))

/-- The gradient length of the lift of a smooth graph, on the section. -/
theorem grad_sq (hU : ContDiff ℝ ∞ U) (hw : orbit (scale k) w = embed x) :
    dot (grad (H k U) w) (grad (H k U) w) =
      Chart.lsq (scale k) (jet U (coordinates x))
        (Submission.Lib.CliffordAngular.Mode.radius x) (x 4) (bX x) := by
  have hl : DifferentiableAt ℝ (lift (surface U)) (orbit (scale k) w) := by
    rw [hw]
    exact ((lift_near (smooth hU) x).self_of_nhds).differentiableAt (by simp)
  have hf := (fields hU x).1
  change dot (grad (lift (surface U) ∘ orbit (scale k)) w)
    (grad (lift (surface U) ∘ orbit (scale k)) w) = _
  rw [normalSq_eq hl,hw]
  delta normalSq
  rw [(Submission.Lib.CliffordAngular.SectionPDE.section_fields (smooth hU) x).2,hf,drift_eq hU]
  unfold Chart.lsq
  change _ + 4 * scale k * (1 - dot x x) * _ = _
  unfold Submission.Lib.CliffordAngular.Mode.radius
  ring

theorem grad_smul {a : ℝ} (ha : 0 < a) (y : W k) :
    grad (H k G) (a • y) = grad (H k G) y := by
  let _ := invertibleOfNonzero ha.ne'
  have h : (fun z => H k G (a • z)) = a • H k G := funext (homog ha)
  have he := congrArg (fun f => fderiv ℝ f y) h
  rw [fderiv_comp_smul,fderiv_const_smul_of_invertible] at he
  unfold grad
  rw [smul_right_injective _ ha.ne' he]

theorem at_point (hk : 2 ≤ k) (ha : ContDiff ℝ 2 A) (hodd : ∀ r y, f (r,-y) = -f (r,y))
    (hs : Solves k f t A) (hp : (r,q) ∈ domain) (hv : 0 < dt (time A) (r,q))
    (hup : |q| * A (r,q)^2 < 1) (h : Chart.Patch A G (r,q))
    (hw : orbit (scale k) w = embed x) (hx : coordinates x = chart A (r,q))
    (hb : bX x = G (chart A (r,q))) :
    curvature (H k G) w =
        t * f (coordinates x) * (√(dot (grad (H k G) w) (grad (H k G) w)))^3 ∧
      fderiv ℝ (H k G) w ≠ 0 := by
  have hr : dot x x = r := congrArg Prod.fst hx
  have ht : x 4 = time A (r,q) := congrArg Prod.snd hx
  obtain ⟨U,hU,hu⟩ := approx2 h.sm
  have hm := match_lift (G := G) (U := U) hw (by rwa [hx])
  have hl : ContDiffAt ℝ ∞ (lift (surface U)) (orbit (scale k) w) := by
    rw [hw]
    exact (lift_near (smooth hU) x).self_of_nhds
  have hg : grad (H k G) w = grad (H k U) w := by
    unfold grad
    rw [hm.d]
  constructor
  · have he : curvature (H k G) w = curvature (H k U) w := by
      apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
      rw [← Graph.curv hm.left,← Graph.curv hm.right]
      unfold Submission.Lib.CliffordElliptic.dd
      rw [hm.d,hm.d2]
    rw [he,hg,grad_sq hU hw,H,cone_curvature hk hl,hw,formula hU,hx,← hu.jet_eq,
        Submission.Lib.CliffordAngular.Mode.radius,hr,ht,hb]
    exact h.prescribed ha hodd hs hp hv
  · intro he
    rw [hm.d] at he
    have hz : gx (lift (surface U)) (embed x) = 0 := by
      rw [← hw,← grad_x (hl.differentiableAt (by simp))]
      change partX (grad (H k U) w) = 0
      ext i
      simp [partX,grad,he]
    have hv' := fields hU x
    dsimp only at hv'
    rw [hz,hx,← hu.jet_eq,Submission.Lib.CliffordAngular.Mode.radius,hr,ht,hb] at hv'
    simp only [dot,Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_pow (by decide : 2 ≠ 0),
      sub_zero,jet] at hv'
    rcases ((abs_nonneg q).trans (show |q| ≤ r from hp.1)).eq_or_lt with he|hr'
    · cases he
      obtain rfl := abs_nonpos_iff.mp (show |q| ≤ 0 from hp.1)
      have hd := h.positive ha hv le_rfl
      have hg : G (0,0) = 0 := by simpa [chart,time,target] using h.eq.eq_of_nhds
      have he := hv'.1
      simp [square,chart,time,hg] at he
      simp [chart,time] at hd
      exact (pow_pos hd 2).ne he
    · exact (h.gram_pos ha hp.1 hup hr').ne hv'.2

open Submission.Lib.CliffordJets (radius normalize) in
theorem section_graph (hk : 2 ≤ k) (ha : ContDiff ℝ 2 A) (hf : ContDiff ℝ ∞ f)
    (hodd : ∀ r y, f (r,-y) = -f (r,y)) (hs : Solves k f t A) (hc : 0 < c)
    (hslope : ∀ p ∈ domain, c ≤ dt (time A) p)
    (hupper : ∀ p ∈ domain, |p.2| * A p ^ 2 ≤ 1 - c)
    (hp : (r,q) ∈ domain)
    (hw : orbit (scale k) w = embed x) (hx : coordinates x = chart A (r,q))
    (hb : bX x = target A (r,q)) :
    ∃ (G : Function2) (v : W k) (u : W k → ℝ), Chart.Patch A G (r,q) ∧
      ∀ᶠ y in 𝓝 w, ContDiffAt ℝ ∞ u y ∧ (H k G y = 0 →
        u y = 0 ∧ fderiv ℝ (H k G) y = (-fderiv ℝ (H k G) y v) • fderiv ℝ u y) := by
  have hpos (p) (hp : p ∈ domain) : 0 < dt (time A) p := hc.trans_le (hslope p hp)
  have hup (p) (hp : p ∈ domain) : |p.2| * A p^2 < 1 := (hupper p hp).trans_lt (by linarith)
  obtain ⟨G,h,hi⟩ := Chart.patches ha (hpos _ hp)
  have hB : bX x = G (chart A (r,q)) := hb.trans h.eq.eq_of_nhds.symm
  have hn := (at_point hk ha hodd hs hp (hpos _ hp) (hup _ hp) h hw hx hB).2
  have hsm : ContDiffAt ℝ 2 (H k G) w := regular hw (by rw [hx]; exact h.sm)
  have hz : H k G w = 0 := by rw [eval hw,hx,hB,sub_self]
  have ho := (orbit_smooth k (scale k)).continuous.tendsto w
  rw [hw] at ho
  have hp' := ((radius_smooth (pos_embed x)).continuousAt.tendsto.comp ho)
  rw [radius_embed] at hp'
  have ht := ((normalize_smooth (pos_embed x)).continuousAt.tendsto.comp ho)
  rw [normalize_embed] at ht
  have hu := (coord_smooth.continuous.tendsto x).comp ht
  rw [hx] at hu
  let Ψ : W k → ℝ := fun y => (radius (orbit (scale k) y))⁻¹ *
    (t * f (coordinates (normalize (orbit (scale k) y))))
  have hΨ : ∀ᶠ y in 𝓝 w, ContDiffAt ℝ ∞ Ψ y := by
    filter_upwards [hp'.eventually (lt_mem_nhds zero_lt_one)] with y hy
    have hy' : 0 < dot (orbit (scale k) y).1 (orbit (scale k) y).1 + (orbit (scale k) y).2 :=
      Real.sqrt_pos.mp hy
    have hr := (radius_smooth hy').comp y (orbit_smooth k (scale k)).contDiffAt
    have hn := (normalize_smooth hy').comp y (orbit_smooth k (scale k)).contDiffAt
    exact (hr.inv hy.ne').mul (contDiffAt_const.mul
      (hf.contDiffAt.comp y (coord_smooth.contDiffAt.comp y hn)))
  have hm : ∀ᶠ y in 𝓝 w, H k G y = 0 →
      curvature (H k G) y = Ψ y * (√(dot (grad (H k G) y) (grad (H k G) y)))^3 := by
    filter_upwards [hp'.eventually (lt_mem_nhds zero_lt_one),hu.eventually hi] with y hy hp
    obtain ⟨⟨a,b⟩,hc',h'⟩ := hp
    let s := radius (orbit (scale k) y)
    let z := normalize (orbit (scale k) y)
    have hs' : 0 < s⁻¹ := inv_pos.mpr hy
    have he : orbit (scale k) (s⁻¹ • y) = embed z := to_section y hy
    have hr : dot z z = a := congrArg Prod.fst hc'
    have ht' : z 4 = time A (a,b) := congrArg Prod.snd hc'
    intro h0
    have h1 := homog (G := G) hs' y
    rw [eval he,h0,mul_zero,sub_eq_zero] at h1
    change coordinates z = chart A (a,b) at hc'
    rw [hc'] at h1
    have hab : (a,b) ∈ domain := by
      constructor
      · apply Chart.domain_of_graph h'
        have hd := abs_difference z
        rw [Submission.Lib.CliffordAngular.Mode.radius,hr,ht',← h1] at hd
        exact hd
      · have he' : 0 ≤ (embed z).2 := by
          rw [← he]
          exact mul_nonneg (scale_pos hk).le (dot_nonneg _)
        change 0 ≤ 1 - dot z z at he'
        rw [hr] at he'
        exact sub_nonneg.mp he'
    have key := (at_point hk ha hodd hs hab (hpos _ hab) (hup _ hab) h' he hc' h1.symm).1
    rw [curv_scale hs' y,key,grad_smul hs']
    change _ = s⁻¹ * (t * f (coordinates z)) * _
    ring
  obtain ⟨v,u,_,hu⟩ := Level.local_graph hsm hz hn hΨ hm
  exact ⟨G,v,u,h,hu⟩

end Lift
end Submission.Obl.Clifford__stripDriveClosed
