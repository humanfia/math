import Submission.Obl.Clifford__triangleKernelEnergy.Motion

/-! # Invariance of the linearized strip equation under reparametrization -/

open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordTriangle.Cylinder hiding strip
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordEnergy (Point)
open Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__triangleKernelEnergy.Motion

set_option maxHeartbeats 3000000 in
theorem strip_reparam (B L H r : ℝ) (t q z : Jet) :
    Cylinder.strip B L H (rAxis r) (composite t (rAxis r) z) (composite q (rAxis r) z) =
      z.b^3 * Cylinder.strip B L H (rAxis r) t q := by
  dsimp only [Cylinder.strip,rAxis,composite,lin,quad,pair,lower,lengthSq]
  ring

variable {f : Path ℝ} {p : Point} {A D F η : ℝ × ℝ → ℝ}

theorem self_contact (hf : Smooth f) : Contact f f := by
  refine ⟨hf,hf,fun _ _ => rfl,fun x hx => ?_⟩
  have h := ((hf x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x))
  exact ⟨_,h,h⟩

def shift (η : Function2) (s : ℝ) (x : Point) := x.2 + s * η x
def move (η : Function2) (s : ℝ) (x : Point) := (x.1,shift η s x)
def pull (η : Function2) (f : Path ℝ) : Path ℝ := fun s x => f s (move η s x)

@[simp] theorem move_zero (η : Function2) (x : Point) : move η 0 x = x := by
  simp [move,shift]

theorem move_smooth (hη : ∀ p ∈ strip, ContDiffAt ℝ ∞ η p) :
    Smooth (shift η) ∧ ∀ p ∈ strip, ContDiffAt ℝ ∞ (Function.uncurry (move η)) (0,p) := by
  have h : Smooth (shift η) := by
    intro p hp
    have hq := (hη p hp).comp ((0:ℝ),p) (f := Prod.snd) (contDiffAt_snd (𝕜 := ℝ))
    exact contDiffAt_snd.snd.add (contDiffAt_fst.mul hq)
  exact ⟨h,fun p hp => contDiffAt_snd.fst.prodMk (h p hp)⟩

theorem pull_smooth (hη : ∀ p ∈ strip, ContDiffAt ℝ ∞ η p) (hf : Smooth f) :
    Smooth (pull η f) := by
  intro p hp
  have hs := (move_smooth hη).2 p hp
  exact (show ContDiffAt ℝ ∞ (Function.uncurry f) (0,move η 0 p) by
    rw [move_zero]; exact hf p hp).comp ((0:ℝ),p) (contDiffAt_fst.prodMk hs)

theorem moving_zero (hf : Smooth f) (h0 : ∀ x ∈ strip, f 0 x = 0)
    (hp : p ∈ strip) (hs : deriv (fun t => f t p) 0 = 0) (η : Function2) :
    HasDerivAt (fun t => pull η f t p) 0 0 := by
  have hd := ((hf p hp).differentiableAt (by simp)).hasFDerivAt
  have hp' := hd.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).prodMk
    (hasDerivAt_const (0:ℝ) p))
  have h1 : fderiv ℝ (Function.uncurry f) (0,p) (1,0) = 0 := hp'.deriv.symm.trans hs
  have hm : HasDerivAt (fun t => move η t p) (0,η p) 0 := by
    apply (hasDerivAt_const (0:ℝ) p.1).prodMk
    simpa only [one_mul,shift] using ((hasDerivAt_id' (0:ℝ)).mul_const (η p)).const_add p.2
  have h2 := (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk hm
  have hd' : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (0,p))
      (0,move η 0 p) := by rw [move_zero]; exact hd
  have hz := hd'.comp_hasDerivAt 0 h2
  have hh : HasDerivAt (fun t => f 0 (move η t p)) 0 0 := by
    refine (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hm.continuousAt (Euler.region.openSet.mem_nhds
      (show move η 0 p ∈ strip by rwa [move_zero]))] with s hq using h0 _ hq
  refine (hd'.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).prodMk hm)).congr_deriv ?_
  rw [show ((1:ℝ),(0,η p)) = ((1,0) : ℝ × Point) + (0,(0,η p)) by simp,
    map_add,h1,hz.unique hh,zero_add]

def held (A : Function2) : Path ℝ := fun _ => T A
def fixed (A D : Function2) : Path ℝ := residual (held A) (shifted A D)

theorem q_smooth (ha : Data A) (hr : 0 < p.1) : ContDiffAt ℝ ∞ (Q A) p := by
  have hb := shape_smooth ha p.1 p.2 hr
  exact contDiffAt_snd.mul (contDiffAt_const.sub (hb.mul hb))

theorem held_smooth (ha : Data A) : Smooth (held A) :=
  fun p hp => (T_smooth ha _ _ hp.1.1).comp ((0:ℝ),p) (f := Prod.snd) contDiffAt_snd

theorem shifted_smooth (ha : Data A) (hd : ContDiff ℝ ∞ D) :
    Smooth (shifted A D) := by
  intro p hp
  have hq := (q_smooth ha hp.1.1).comp ((0:ℝ),p) (f := Prod.snd) (contDiffAt_snd (𝕜 := ℝ))
  have h := hd.contDiffAt.comp ((0:ℝ),p) (f := Prod.snd) (contDiffAt_snd (𝕜 := ℝ))
  exact hq.add (contDiffAt_fst.mul (h.div contDiffAt_snd.fst hp.1.1.ne'))

theorem fixed_smooth (ha : Data A) (hd : ContDiff ℝ ∞ D) : Smooth (fixed A D) :=
  ((self_contact (held_smooth ha)).residuals (self_contact (shifted_smooth ha hd))).fst

theorem fixed_zero (ha : Data A) (he : Equation 0 A) (D : Function2) (hp : p ∈ strip) :
    fixed A D 0 p = 0 := by
  rw [fixed,residual,held,show shifted A D 0 = Q A by ext; simp [shifted],
      jet_T ha p.1 p.2 hp.1.1,jet_Q ha p.1 p.2 hp.1.1]
  exact he p.1 p.2 hp.1.1 hp.1.2.le (abs_le.mpr ⟨hp.2.1.le,hp.2.2.le⟩)

theorem pull_eq (ha : Data A) (hd : ContDiff ℝ ∞ D)
    (hη : ∀ p ∈ strip, ContDiffAt ℝ ∞ η p) (hp : p ∈ strip) (s : ℝ) :
    residual (pull η (held A)) (pull η (shifted A D)) s p =
      dt (shift η s) p ^ 3 * pull η (fixed A D) s p := by
  have hs : ContDiffAt ℝ ∞ (shift η s) p :=
    contDiffAt_snd.add (contDiffAt_const.mul (hη p hp))
  have ht : ContDiffAt ℝ ∞ (T A) (p.1,shift η s p) :=
    T_smooth ha p.1 _ hp.1.1
  have hq : ContDiffAt ℝ ∞ (shifted A D s) (p.1,shift η s p) :=
    (q_smooth (p := (p.1,shift η s p)) ha hp.1.1).add (contDiffAt_const.mul
      (hd.contDiffAt.div contDiffAt_fst hp.1.1.ne'))
  unfold residual pull held move
  rw [jet_comp (g := Prod.fst) ht contDiffAt_fst hs,
      jet_comp (g := Prod.fst) hq contDiffAt_fst hs,jet_fst]
  exact strip_reparam _ _ _ p.1 _ _ _

theorem pull_zero (ha : Data A) (he : Equation 0 A) (hd : ContDiff ℝ ∞ D)
    (hη : ∀ p ∈ strip, ContDiffAt ℝ ∞ η p) (hp : p ∈ strip)
    (hs : deriv (fixedOp 0 A D p.1 p.2) 0 = 0) :
    HasDerivAt (fun s => residual (pull η (held A)) (pull η (shifted A D)) s p) 0 0 := by
  have hv := moving_zero (fixed_smooth ha hd) (fun _ hx => fixed_zero ha he D hx) hp hs η
  have hz := (spatial_smooth (move_smooth hη).1 (0,1) p hp).differentiableAt (by simp)
  have hr := hz.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) p))
  have hh : pull η (fixed A D) 0 p = 0 := by rw [pull,move_zero]; exact fixed_zero ha he D hp
  simp_rw [pull_eq ha hd hη hp]
  refine ((hr.fun_pow 3).fun_mul hv).congr_deriv ?_
  rw [hh,mul_zero,mul_zero,add_zero]

end Submission.Obl.Clifford__triangleKernelEnergy.Motion
