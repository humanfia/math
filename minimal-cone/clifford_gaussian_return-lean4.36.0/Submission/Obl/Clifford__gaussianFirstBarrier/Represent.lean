import Submission.Obl.Clifford__gaussianFirstBarrier.Normalize
import Submission.Obl.Clifford__gaussianFirstBarrier.Compare

/-! ## Expressing the solution's two jets as shifts of the normalized jets -/
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open Drive

def totalGrid (p z : Grid) : Grid :=
  ⟨p.a+z.a,p.u+z.u,p.v+z.v,p.i+z.i,p.j+z.j,p.h+z.h⟩

def remGrid (W H : Grid) (k : ℝ) : Grid :=
  ⟨0,0,0,H.i-k*W.i,H.j-k*W.j,H.h-k*W.h⟩

variable {a A f : Function2} {p z W H : Grid} {σ s r q c t : ℝ}

theorem total_read (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A) (x : ℝ × ℝ) :
    totalGrid (read a x) (read (A-a) x) = read A x := by
  unfold read
  rw [Outer.jet_sub hA.contDiffAt ha.contDiffAt]
  simp only [grid,totalGrid,Outer.sub,Grid.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem total_rate (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A) (x : ℝ × ℝ) :
    totalGrid (read (dx a) x) (read (dx (A-a)) x) = read (dx A) x := by
  have he : dx (A-a) = dx A - dx a := by
    funext p
    simp only [dx,dr,dt,Pi.sub_apply,
      fderiv_sub (hA.differentiable (by simp) p) (ha.differentiable (by simp) p),sub_apply]
    ring
  rw [he,total_read (smooth_dx ha) (smooth_dx hA)]

def Matches (d : Data) (W H P Z : Grid) (σ s c : ℝ) : Prop :=
  ∃ i j : ℝ, shift d.after i j W.h = P ∧
    raise d.later i j W.h d.k (remGrid W H d.k) = Z ∧
    σ*i = (contact W H σ c s d.r d.q).u ∧ σ*j = (contact W H σ c s d.r d.q).v

theorem match_grid (hσ : σ^2 = 1) (he : W.u ≠ 0)
    (hh : H.a = W.u ∧ H.u = W.i ∧ H.v = W.j) (p z : Grid) (r q s c : ℝ) :
    Matches (measure r q σ s c p z W) W H (totalGrid p W) (totalGrid z H) σ s c := by
  let d := measure r q σ s c p z W
  have hn : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  refine ⟨W.i-W.u*d.du,W.j-W.u*d.dv,?_,?_,?_,?_⟩
  · change shift d.after _ _ _ = _
    simp only [shift,Data.after,d,measure,totalGrid,Grid.mk.injEq,mul_div_cancel₀ _ he]
    exact ⟨trivial,trivial,trivial,by ring,by ring,trivial⟩
  · change raise d.later _ _ _ d.k (remGrid W H d.k) = _
    simp only [raise,shift,incline,Data.later,d,measure,totalGrid,remGrid,Grid.mk.injEq,
      hh.1,hh.2.1,hh.2.2]
    exact ⟨trivial,by ring,by ring,by ring,by ring,by ring⟩
  · simp only [d,Data.du,measure,contact,hh.2.1]
    field_simp
    ring
  · simp only [d,Data.dv,measure,contact,hh.2.2]
    field_simp
    ring

theorem Summit.matches (h : Summit (A-a) (r,q) σ s c) (ha : Prepared a f A t) :
    Matches (data a (A-a) r q σ s c) (read (A-a) (r,q)) (read (dx (A-a)) (r,q))
      (read A (r,q)) (read (dx A) (r,q)) σ s c := by
  have hv := Band.difference ha.seed.amplitude ha.amp
  have hσ : σ^2 = 1 := by rw [← sq_abs,h.sign,one_pow]
  have hm := match_grid hσ (show (read (A-a) (r,q)).u ≠ 0 from h.ne)
    (read_dx hv.1 (r,q)) (read a (r,q)) (read (dx a) (r,q)) r q s c
  rw [total_read ha.seed.amplitude.1 ha.amp.1,total_rate ha.seed.amplitude.1 ha.amp.1] at hm
  exact hm

end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
