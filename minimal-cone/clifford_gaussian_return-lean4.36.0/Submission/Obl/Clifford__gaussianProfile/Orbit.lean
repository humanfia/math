import Submission.Obl.Clifford__gaussianProfile.RootGerm
import Submission.Lib.CliffordDisplacement

/-! # A chart allowing the two squared transverse coordinates to vary independently -/

open Set Filter Metric
open CliffordGaussianReturn hiding chart
open scoped Topology ContDiff
open Submission.Lib.CliffordGraph Submission.Lib.CliffordProfile
open Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordStationary (mass mass_smooth)
open Submission.Lib.CliffordDisplacement (Chart shift cylinder)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Orbit

abbrev Param := Triple × ℝ
def move (o : Point) (i : X) (p : Param × ℝ) : Point :=
  (o.1 + p.1.1.2.2 • axis 4 + p.2 • i, o.2 + p.1.2)

def adjustedMass (o : Point) (i : X) (p : Param × ℝ) :=
  mass (move o i p) + (p.1.1.1 + p.1.1.2.1)

def equation (g : Scalar) (o : Point) (i : X) (p : Param × ℝ) : ℝ :=
  let x := (move o i p).1
  let r := Real.sqrt (adjustedMass o i p)
  (L x + (p.1.1.1 - p.1.1.2.1)) / r +
    r * g ((q x + (p.1.1.1 + p.1.1.2.1)) / r^2,x 4/r)

variable {g : Scalar} {z : Base} {i : X} {o : Point} {R M : ℝ} {U : Profile}

theorem move_smooth (o : Point) (i : X) : ContDiff ℝ ∞ (move o i) := by
  unfold move; fun_prop

theorem adjustedMass_smooth (o : Point) (i : X) : ContDiff ℝ ∞ (adjustedMass o i) :=
  ((show ContDiff ℝ ∞ mass from contDiff_iff_contDiffAt.mpr mass_smooth).comp
    (move_smooth o i)).add (by fun_prop)

theorem eq_smooth (hg : ContDiff ℝ ∞ g) (ho : mass o = 1) (i : X) :
    ∀ᶠ p in 𝓝 (0 : Param × ℝ), ContDiffAt ℝ ∞ (equation g o i) p := by
  have h0 : adjustedMass o i 0 = 1 := by simp [adjustedMass,move,ho]
  have hp : 0 < adjustedMass o i 0 := h0.symm ▸ zero_lt_one
  filter_upwards [(adjustedMass_smooth o i).continuous.continuousAt.eventually (lt_mem_nhds hp)]
    with p h
  have hh : 0 < adjustedMass o i p := h
  have hr := (adjustedMass_smooth o i).contDiffAt.sqrt hh.ne'
  have hne := (Real.sqrt_pos.mpr hh).ne'
  have hx := (move_smooth o i).fst
  have hq : ContDiff ℝ ∞ q := by unfold q A B; fun_prop
  have hL : ContDiff ℝ ∞ L := by unfold L A B; fun_prop
  refine ContDiffAt.add (ContDiffAt.div ?_ hr hne) (hr.mul (hg.contDiffAt.comp p
    ((ContDiffAt.div ?_ (hr.pow 2) (pow_ne_zero _ hne)).prodMk (ContDiffAt.div ?_ hr hne))))
  · exact (hL.comp hx).contDiffAt.add (by fun_prop)
  · exact (hq.comp hx).contDiffAt.add (by fun_prop)
  · exact (contDiff_pi.mp hx 4).contDiffAt

theorem eq_fiber (g : Scalar) (i : X) (ho : 0 ≤ o.2) (t : ℝ) :
    equation g o i (0,t) = profile g (o.1 + t • i,o.2) := by
  simp [equation,move,adjustedMass,profile,vary,coord,rad_eq (p := (o.1+t • i,o.2)) ho]

theorem eq_vertical (hg : ContDiff ℝ ∞ g) (hz : z ∈ domain g) (i : X) :
    dir (0,1) (equation g (chart g z) i) 0 = dir (i,0) (profile g) (chart g z) := by
  let o := chart g z
  have h := (eq_smooth hg (chart_mass hz) i).self_of_nhds
  rw [← fiber_deriv h]
  have hp : HasDerivAt (fun t : ℝ => (o.1+t • i,o.2)) (i,0) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const i).const_add o.1).prodMk (hasDerivAt_const _ o.2)
  have hs : ContDiffAt ℝ ∞ (profile g) (o.1 + (0:ℝ) • i,o.2) := by
    simpa only [zero_smul,add_zero] using profile_smooth (chart_ne hz) hg
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun t : ℝ => (o.1+t • i,o.2)) 0 hp
  change deriv (fun t : ℝ => equation g o i (0,t)) 0 = _
  simp only [eq_fiber g i (show 0 ≤ o.2 from chart_nonneg hz)]
  simpa only [zero_smul,add_zero] using! hd.deriv

theorem eq_zero (hz : z ∈ domain g) (i : X) : equation g (chart g z) i 0 = 0 := by
  have he := eq_fiber g i (chart_nonneg hz) 0
  simpa only [zero_smul,add_zero,chart_zero hz] using! he

theorem available {i : Idx} (hg : ContDiff ℝ ∞ g) (hz : z ∈ domain g)
    (hi : gx (profile g) (chart g z) i ≠ 0) : i ≠ 1 ∧ i ≠ 3 := by
  have hz₁ : (chart g z).1 1 = 0 := rfl
  have hz₃ : (chart g z).1 3 = 0 := rfl
  let F := equation g (chart g z) (axis i)
  have hd : dir (0,1) F 0 ≠ 0 := by rw [show F = _ from rfl,eq_vertical hg hz]; exact hi
  have hs : ContDiffAt ℝ ∞ F 0 := (eq_smooth hg (chart_mass hz) (axis i)).self_of_nhds
  have ht : HasDerivAt (fun t : ℝ => F (0,t)) (dir (0,1) F 0) 0 :=
    (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0:ℝ) (0:Param)).prodMk (hasDerivAt_id' 0))
  by_contra! h
  have he (t : ℝ) : F (0,-t) = F (0,t) := by
    have ht' : i = 1 ∨ i = 3 := or_iff_not_imp_left.mpr h
    rcases ht' with rfl|rfl <;>
      simp [F,equation,adjustedMass,mass,dot_q,move,q,A,B,L,axis,hz₁,hz₃]
  have hb := ht.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).neg) (by simp)
  have hv := ht.unique (hb.congr_of_eventuallyEq (Eventually.of_forall fun t => (he t).symm))
  exact hd (by linarith)

def perturb (p : Param) : Point :=
  (p.1.1 • axis 1 + p.1.2.1 • axis 3 + p.1.2.2 • axis 4,p.2)
def change (p : Param) : Param := (blocks p.1,p.2)

theorem perturb_sm : ContDiff ℝ ∞ perturb := by unfold perturb; fun_prop
theorem change_sm : ContDiff ℝ ∞ change := by unfold change blocks; fun_prop
theorem perturb_zero : perturb 0 = 0 := by simp [perturb]
theorem change_zero : change 0 = 0 := by ext <;> simp [change,blocks]

theorem shifted_blocks (g : Scalar) (z : Base) (p : Param) (t : ℝ) (hi : i 1 = 0 ∧ i 3 = 0) :
    let o := chart g z
    let y := o.1 + (perturb p).1 + t • i
    let x := (move o i (change p,t)).1
    q y = q x + (p.1.1^2 + p.1.2.1^2) ∧
    L y = L x + (p.1.1^2 - p.1.2.1^2) ∧ y 4 = x 4 := by
  have hz₁ : (chart g z).1 1 = 0 := rfl
  have hz₃ : (chart g z).1 3 = 0 := rfl
  have h₁ := hi.1
  have h₂ := hi.2
  simp [q,L,A,B,perturb,move,change,blocks,axis,hz₁,hz₃,h₁,h₂]
  constructor <;> ring

theorem perturb_eq (hz : z ∈ domain g) (hi : i 1 = 0 ∧ i 3 = 0)
    (p : Param) (hp : 0 ≤ p.2) (t : ℝ) :
    equation g (chart g z) i (change p,t) =
      profile g ((chart g z).1+(perturb p).1+t • i,(chart g z).2+p.2) := by
  let o := chart g z
  let y := o.1 + (perturb p).1 + t • i
  let x := (move o i (change p,t)).1
  obtain ⟨hq,hL,hy⟩ := shifted_blocks g z p t hi
  change q y = q x + (p.1.1^2 + p.1.2.1^2) at hq
  change L y = L x + (p.1.1^2 - p.1.2.1^2) at hL
  change y 4 = x 4 at hy
  have hR : rad (y,o.2 + p.2) = Real.sqrt (adjustedMass o i (change p,t)) := by
    rw [rad_eq (show 0 ≤ (y,o.2 + p.2).2 from add_nonneg (chart_nonneg hz) hp)]
    apply congrArg Real.sqrt
    change dot y y + _ = dot x x + (o.2+p.2) + (p.1.1^2+p.1.2.1^2)
    rw [dot_q,dot_q,hq,hy]
    ring
  change _ = profile g (y,o.2 + p.2)
  simp only [profile,vary,coord,hR,hq,hL,hy]
  rfl

structure Oblique (g : Scalar) (z : Base) (R : ℝ) (i : X) (U : Profile) : Prop where
  small : ‖i‖ ≤ 1
  free : i 1 = 0 ∧ i 3 = 0
  smooth : ContDiff ℝ ∞ U
  center : U (chart g z) = 0
  transverse : dir (i,0) (profile g) (chart g z) ≠ 0
  zero : ∀ p ∈ cylinder (chart g z) R, profile g (p.1 + U p • i,p.2) = 0

theorem agree (hz : z ∈ domain g)
    (hc : Oblique g z R i U) (hR : 0 < R)
    {w : Param → ℝ} (hr : Root (equation g (chart g z) i) w) :
    ∀ᶠ p in 𝓝 (0:Param), 0 < p.2 → w (change p) = U (chart g z + perturb p) := by
  let o := chart g z
  have ha := hc.free
  have ht : Tendsto perturb (𝓝 0) (𝓝 0) := by
    simpa only [perturb_zero] using perturb_sm.continuous.tendsto 0
  have hu : Tendsto (fun p => o + perturb p) (𝓝 0) (𝓝 o) := by
    simpa using (tendsto_const_nhds (x := o)).add ht
  have hv : Tendsto change (𝓝 0) (𝓝 0) := by
    simpa only [change_zero] using change_sm.continuous.tendsto 0
  have hw : Tendsto (fun p => U (o + perturb p)) (𝓝 0) (𝓝 0) := by
    simpa [o,hc.center] using! (hc.smooth.continuous.tendsto o).comp hu
  filter_upwards [(hv.prodMk_nhds hw).eventually hr.unique,
    ht.fst_nhds.norm.eventually (gt_mem_nhds (show ‖(0:X)‖ < R by simpa)),
    ht.snd_nhds.eventually (gt_mem_nhds hR)] with p he h₁ h₂
  intro hp
  apply he.mp
  rw [perturb_eq hz ha p hp.le]
  apply hc.zero (o+perturb p)
  exact ⟨by simpa [o] using (show ‖(perturb p).1‖ ≤ R from le_of_lt h₁),
    le_add_of_nonneg_right hp.le,add_le_add_right (le_of_lt h₂) _⟩

end Submission.Obl.Clifford__gaussianProfile.Orbit
