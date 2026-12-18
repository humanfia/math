import Submission.Obl.Clifford__triangleKernelEnergy.Euler
import Submission.Obl.Clifford__triangleKernelEnergy.Green.Integrate
import Submission.Lib.CliffordEnergy

/-! # Integration on the fixed strip with degenerating normal velocities -/

open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordEnergy hiding weight
open Submission.Obl.Clifford__triangleKernelEnergy.Green.Barrier
open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__triangleKernelEnergy.Euler

def barrier (p : Point) := p.1 * (1-p.1) * (1-p.2^2)
def speedR (r : ℝ) := 2*r*(1-r)
def radialFlux (F : Function2) (p : Point) := speedR p.1 * F p
def angularFlux (F : Function2) (p : Point) := (1-p.2^2) * F p

theorem region : Region closedStrip strip barrier := by
  refine ⟨isCompact_Icc.prod isCompact_Icc,isOpen_Ioo.prod isOpen_Ioo,strip_subset,
    by unfold barrier; fun_prop,?_,?_⟩
  · rintro ⟨r,z⟩ ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩
    change 0 < r*(1-r)*(1-z^2)
    exact mul_pos (mul_pos ha (sub_pos.mpr hb)) (sub_pos.mpr (by nlinarith))
  · rintro ⟨r,z⟩ ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ hn
    change r*(1-r)*(1-z^2) = 0
    dsimp only at ha hb hc hd
    rcases ha.eq_or_lt with h|h
    · simp [← h]
    rcases hb.eq_or_lt with k|k
    · simp [k]
    rcases hc.eq_or_lt with a|a
    · simp [← a]
    rcases hd.eq_or_lt with c|c
    · simp [c]
    exact (hn ⟨⟨h,k⟩,a,c⟩).elim

theorem normal (F G : Function2) (p : Point) :
    dr barrier p * radialFlux F p + dt barrier p * angularFlux G p =
      barrier p * (2*(1-2*p.1)*F p - 2*p.2*G p) := by
  have h : DifferentiableAt ℝ barrier p := region.smooth.differentiable one_ne_zero _
  rcases p with ⟨r,z⟩
  have x := hasDerivAt_id' r
  have t := hasDerivAt_id' z
  rw [(dR h).unique ((x.fun_mul (x.const_sub 1)).mul_const (1-z^2)),
      (dZ h).unique (((t.fun_pow 2).const_sub 1).const_mul (r*(1-r)))]
  dsimp only [barrier,radialFlux,angularFlux,speedR]
  ring

theorem integrate {F G H : ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ strip, ContDiffAt ℝ 1 F p)
    (hg : ∀ p ∈ strip, ContDiffAt ℝ 1 G p)
    (cf : ContinuousOn F closedStrip) (cg : ContinuousOn G closedStrip)
    (hi : IntegrableOn H strip)
    (he : ∀ p ∈ strip, dr (radialFlux F) p + dt (angularFlux G) p = H p) :
    (∫ p in strip, H p) = 0 := by
  have hc : ContinuousOn (fun p => 2*(1-2*p.1)*F p - 2*p.2*G p) closedStrip := by fun_prop
  refine integral_div region ?_ ?_ he (fun p _ => normal F G p) hi
    ((hc.integrableOn_compact region.compact).mono_set strip_subset)
  · exact fun p hp => (show ContDiff ℝ 1 (fun q : Point => speedR q.1) by
      unfold speedR; fun_prop).contDiffAt.mul (hf p hp)
  · exact fun p hp => (show ContDiff ℝ 1 (fun q : Point => 1-q.2^2) by
      fun_prop).contDiffAt.mul (hg p hp)

open Submission.Lib.CliffordTriangle.Cylinder hiding strip

def posR (x : Space) : ℝ := x.1^2*(1+x.2.1^2)^2*x.2.2.1 / lag x
def posZ (x : Space) : ℝ := 2*x.1*(1+x.2.1^2)*(x.2.1+2*x.1*x.2.2.2) / lag x
def frame (b : Function2) (p : Point) : Space :=
  (p.2,b p,speedR p.1 * dr b p,dt b p)
def vector (b : Function2) (p : Point) : Space :=
  (0,b p,speedR p.1 * dr b p,dt b p)

theorem regularity {x : Space} (hx : 0 < mass x) :
    ContDiffAt ℝ ∞ posR x ∧ ContDiffAt ℝ ∞ posZ x := by
  have hl : lag x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  constructor <;> apply ContDiffAt.div _ (lag_smooth hx) hl <;> fun_prop

theorem gradient (z b a c y u t : ℝ) (hm : 0 < area 1 z b a c) :
    fderiv ℝ lag (z,b,a,c) (0,y,u,t) =
    (source 1 z b a c*y+z^2*(1+b^2)^2*a*u+2*z*(1+b^2)*(1-z^2)*(b+2*z*c)*t)
      / lag (z,b,a,c) := by
  have d (k m : ℝ) : HasDerivAt (fun s : ℝ => k + s*m) m 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const m).const_add k
  let f := fun s : ℝ => (z,b+s*y,a+s*u,c+s*t)
  have hf : HasDerivAt f (0,y,u,t) 0 :=
    (hasDerivAt_const _ z).prodMk ((d b y).prodMk ((d a u).prodMk (d c t)))
  have he : f 0 = (z,b,a,c) := by simp [f]
  have hp : 0 < mass (f 0) := he.symm ▸ hm
  have h := ((d b y).fun_pow 2).const_add 1
  have v := (d b y).fun_add ((d c t).const_mul (2*z))
  have m := (h.fun_mul ((((v.fun_pow 2).const_mul (1-z^2)).add_const 1).fun_sub
    (((d b y).fun_pow 4).const_mul (z^2)))).fun_add
    (((h.fun_pow 2).const_mul (1*z^2)).fun_mul ((d a u).fun_pow 2))
  have hq := (((lag_smooth hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    hf).unique (m.sqrt (show mass (f 0) ≠ 0 from hp.ne'))
  rw [he] at hq
  rw [hq]
  simp only [zero_mul,add_zero,source,lag,mass,area]
  ring

theorem mass_eq (b : Function2) (p : Point) : mass (frame b p) = M b p := by
  dsimp only [frame,speedR,mass,M,area,radial]
  ring

theorem flux_eq (b : Function2) (p : Point) :
    fluxR b p = speedR p.1 * (weight p.1*posR (frame b p)) ∧
    fluxZ b p = (1-p.2^2) * (weight p.1*posZ (frame b p)) := by
  simp only [posR,posZ,lag,mass_eq]
  dsimp only [fluxR,fluxZ,X,Y,frame,speedR,radial]
  constructor <;> ring

theorem first_eq (b v : Function2) {p : Point} (hm : 0 < M b p) :
    first b v p = weight p.1 * fderiv ℝ lag (frame b p) (vector v p) := by
  rw [← mass_eq] at hm
  unfold frame vector
  rw [gradient p.2 (b p) (speedR p.1 * dr b p) (dt b p) _ _ _ hm]
  change _ = _ * (_ / lag (frame b p))
  rw [lag,mass_eq]
  dsimp only [first,S,X,Y,source,radial,speedR]
  ring

end Submission.Obl.Clifford__triangleKernelEnergy.Euler
