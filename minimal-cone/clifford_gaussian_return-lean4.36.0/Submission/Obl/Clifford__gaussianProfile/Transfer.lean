import Submission.Obl.Clifford__gaussianProfile.Change
import Submission.Obl.Clifford__gaussianProfile.Follow

/-! # Bounds at the center of a tilted displacement chart -/
open Filter Set Metric CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordGraph Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordDisplacement (cylinder)
open Submission.Obl.Clifford__uniformDisplacementCharts
open Submission.Obl.Clifford__displacementSpatialBounds.Flow
open Submission.Obl.Clifford__stripUniformJets.Sol (annulus)
open Submission.Obl.Clifford__prescribedDisplacementFlow (prescribed_level cylinder_geometry)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Tilt

open Regularity
variable {g f : Scalar} {U : Profile} {e : X} {o p : Point} {R B t : ℝ}

structure Graph (g : Scalar) (U : Profile) (e : X) (o : Point) (R B : ℝ) : Prop where
  unit : dot e e = 1
  bound : ‖e‖ ≤ 1
  center : U o = 0
  patch : ∀ p ∈ cylinder o R, Patch (profile g) U e p
  whereAt : ∀ p ∈ cylinder o R, lifted (e,0) U p ∈ annulus
  size : ∀ p ∈ cylinder o R, ‖U p‖ ≤ B
  first : ∀ p ∈ cylinder o R, ‖fderiv ℝ U p‖ ≤ B

namespace Graph
variable (h : Graph g U e o R B)

def move (o : Point) (U : Profile) : Profile := fun x => U (x+o)

theorem dd_move (o : Point) (U : Profile) (p : Point) :
    dd (cut (move o U) p.2) p.1 = dd (cut U (p+o).2) (p+o).1 := by
  let k := cut U (p+o).2
  change dd (fun x => k (x+o.1)) p.1 = dd k (p.1+o.1)
  unfold dd
  simp_rw [show fderiv ℝ (fun x => k (x+o.1)) = fun x => fderiv ℝ k (x+o.1) from
      funext fun _ => fderiv_comp_add_right _, fderiv_comp_add_right]

theorem shifted_eq (o : Point) (e : X) (c : ℝ) (U : Profile) (p : Point) :
    shifted (Sheet.formatArg (state (o,e,c) (move o U) p)) = lifted (e,0) U (p+o) := by
  apply Prod.ext
  · rfl
  · simp [shifted,Sheet.formatArg,state,lifted]

include h

theorem sign (hR : 0 < R) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ p ∈ cylinder o R, |factor (profile g) U e p| =
      σ * factor (profile g) U e p := by
  let a := factor (profile g) U e
  have hc : ContinuousOn a (cylinder o R) :=
    fun x hx => (h.patch x hx).smooth.continuousAt.continuousWithinAt
  have hn (x) (hx : x ∈ cylinder o R) (y) (hy : y ∈ cylinder o R)
      (hx' : a x ≤ 0) (hy' : 0 ≤ a y) : False := by
    obtain ⟨p,hp,he⟩ := (cylinder_geometry o hR).1.intermediate_value hx hy hc
      (show 0 ∈ Icc (a x) (a y) from ⟨hx',hy'⟩)
    exact (h.patch p hp).f_ne he
  have ho : o ∈ cylinder o R := by simp [cylinder,hR.le]
  rcases le_total (a o) 0 with h₁|h₁
  · refine ⟨-1,by simp,fun p hp => ?_⟩
    rw [neg_one_mul,abs_of_neg (lt_of_not_ge (hn o ho p hp h₁))]
  · refine ⟨1,abs_one,fun p hp => ?_⟩
    rw [one_mul,abs_of_pos (lt_of_not_ge (fun hp' => hn p hp o ho hp' h₁))]

theorem prescribed (hg : Shape g) (ht : Prescribed f t g)
    (hp : p ∈ cylinder o R) {σ : ℝ} (hs : |σ| = 1)
    (hσ : |factor (profile g) U e p| = σ * factor (profile g) U e p) :
    metric (gx U p + e) (dd (cut U p.2) p.1) + dt U p =
      (t * σ) * f (coord (lifted (e,0) U p)) * Real.sqrt (1 + dot (gx U p + e) (gx U p + e)) /
        rad (lifted (e,0) U p) / 2 := by
  have hh := h.patch p hp
  have hw := h.whereAt p hp
  have he := prescribed_level hg ht hw.2 (annulus_ne hw) hh.germ.self_of_nhds
  have hq : 0 < Q U p := (hh.sq h.unit).symm ▸ denom_pos (gx U p + e)
  have hsq : σ^2 = 1 := by rw [← sq_abs,hs,one_pow]
  rw [hh.level,hh.normSq,hh.parabolic h.unit,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs,hσ,mul_pow,mul_pow,pow_succ σ,hsq,one_mul,
    pow_succ (Real.sqrt _), Real.sq_sqrt hq.le] at he
  rw [← hh.sq h.unit]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hh.f_ne) (mul_ne_zero two_ne_zero hq.ne'))
  convert he using 1 <;> ring

theorem solution (hf : SmoothOdd f) (hg : Shape g)
    (ht : Prescribed f t g) (ht' : t ∈ Icc (0:ℝ) 1) (hR : 0 < R) (hr : R ≤ 1) :
    ∃ c : ℝ, Solves (Sheet.model hf B) R (o,e,c) (move o U) := by
  have ho : o ∈ cylinder o R := by simp [cylinder,hR.le]
  have hs := (h.patch o ho).sm
  have hm : ContDiff ℝ ∞ (move o U) := hs.comp (f := fun p => p+o) (contDiff_id.add contDiff_const)
  obtain ⟨σ,hσ,ha⟩ := h.sign hR
  have hb : t*σ ∈ Icc (-1:ℝ) 1 := abs_le.mp (by
    rw [abs_mul,hσ,mul_one,abs_of_nonneg ht'.1]; exact ht'.2)
  have hn := h.whereAt o ho
  rw [lifted,h.center,zero_smul,add_zero] at hn
  refine ⟨t*σ,hm,?_,?_⟩
  · rintro ⟨x,s⟩ ⟨hx,hs'⟩
    have hp := mem_cylinder o hx hs'
    refine ⟨⟨⟨(o,e,t*σ,s),⟨mem_closedBall_zero_iff.mpr (annulus_norm hn),
      mem_closedBall_zero_iff.mpr h.bound,hb,hs'.1,hs'.2.trans hr⟩,rfl⟩,
        closedBall_subset_closedBall hr hx,?_⟩,?_⟩
    · rw [mem_closedBall_zero_iff]
      change ‖oneJet (cut (move o U) s) x‖ ≤ B
      rw [oneJet,Prod.norm_def,max_le_iff]
      refine ⟨h.size _ hp,?_⟩
      have hd : fderiv ℝ (cut (move o U) s) x =
          (fderiv ℝ (move o U) (x,s)).comp (ContinuousLinearMap.inl ℝ X ℝ) :=
        ContinuousLinearMap.ext fun v => cut_dir hm.contDiffAt v
      rw [hd]
      refine (Sheet.spatial_bound _).trans ?_
      unfold move
      rw [fderiv_comp_add_right]
      exact h.first _ hp
    · change 1/2 ≤ rad (shifted (Sheet.formatArg (state (o,e,t*σ) (move o U) (x,s))))
      rw [shifted_eq]
      exact (annulus_rad (h.whereAt _ hp)).1
  · intro p hp
    have hy : p+o ∈ cylinder o R := mem_cylinder o hp.1 hp.2
    let a := Sheet.formatArg (state (o,e,t*σ) (move o U) p)
    have hv : vector a = gx U (p+o)+e := by
      funext i
      have hh := cut_dir (hm.contDiffAt (x := (p.1,p.2))) (axis i)
      unfold dir move at hh
      rw [fderiv_comp_add_right] at hh
      exact congrArg (· + e i) hh
    have hd : dt (move o U) p = dt U (p+o) := by
      unfold dt dir move
      rw [fderiv_comp_add_right]
    change metric (vector a) _ + _ = (t*σ) * f (coord (shifted a)) *
      Real.sqrt (1 + dot (vector a) (vector a)) / rad (shifted a) / 2
    rw [hv,dd_move,hd,show shifted a = _ from shifted_eq o e (t*σ) U p]
    exact h.prescribed hg ht hy hσ (ha _ hy)

end Graph

theorem chart_estimates (hf : SmoothOdd f) (hB : 0 ≤ B) (hR : 0 < R) (hr : R ≤ 1)
    (e : X) (j : ℕ) : ∃ A : ℝ, ∀ (o : Point) (g : Scalar) (t : ℝ) (U : Profile),
      Shape g → Prescribed f t g → t ∈ Icc (0:ℝ) 1 → Graph g U e o R B →
        ∀ n ≤ j, ‖iteratedFDeriv ℝ n U o‖ ≤ A := by
  obtain ⟨A,hA⟩ := Sheet.estimates_first hf hB hR hr e j
  refine ⟨A,fun o g t U hg ht ht' h n hn => ?_⟩
  obtain ⟨c,hc⟩ := h.solution hf hg ht ht' hR hr
  have hb (p : Point) (hp : p ∈ box X R) : ‖fderiv ℝ (Graph.move o U) p‖ ≤ B := by
    unfold Graph.move
    rw [fderiv_comp_add_right]
    exact h.first _ (mem_cylinder o hp.1 hp.2)
  have ha := hA o c _ hc hb n hn
  unfold Graph.move at ha
  rwa [iteratedFDeriv_comp_add_right,zero_add] at ha

end Submission.Obl.Clifford__gaussianProfile.Tilt
