import Submission.Obl.Clifford__gaussianFirstBarrier.Curves

/-! ## Radial differential inequality with the angular drift separated out -/
open Set
open Submission.Lib.CliffordAngular.Angular (Jet)
open Submission.Lib.CliffordTriangle.Cylinder (radial)
open Submission.Lib.CliffordTriangle.Triangle (op)
open Submission.Lib.CliffordStripPrincipal hiding split
open Submission.Lib.CliffordStripVariation (line)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
open Angle (Step C)
open scoped Angle.Step

variable {x : Input ℝ}

def leftRate (x : Input ℝ) :=
  let o := sample x
  x.z*o.S.rate - 2*(1-x.z^2)*(o.Y.rate*(x.z*x.w) + o.Y.start*x.u)

def rightRate (x : Input ℝ) :=
  let o := sample x
  x.z*o.S.slope - 2*(1-x.z^2)*(o.Y.slope*x.after.b + o.Y.finish*x.later.b)

def cost (x : Input ℝ) :=
  let o := sample x
  x.z*(o.S.finish-o.S.start) -
    2*(1-x.z^2)*(o.Y.finish*x.after.b-o.Y.start*(x.z*x.w))

theorem Frame.rates (hx : Frame x) :
    HasDerivAt (fun s => op 0 (x.R₀+s) x.z (line x.before x.initial s)) (leftRate x) 0 ∧
    HasDerivAt (fun s => op 0 (x.R₀+s) x.z (line x.after x.later s)) (rightRate x) 0 ∧
    op 0 x.R₀ x.z x.after - op 0 x.R₀ x.z x.before = cost x := by
  obtain ⟨hs,hy,_⟩ := x.paths hx
  have hz (p q : Jet) : HasDerivAt (fun s => (line p q s).b) q.b 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const q.b).const_add p.b)
  have hq (p q : Jet) : line p q 0 = p := by simp [line]
  simp_rw [split,show ∀ a b c : ℝ, 2*a*b*c = 2*a*(b*c) by intros; ring]
  refine ⟨?_,?_,?_⟩
  · apply ((hs.df.const_mul x.z).fun_sub
      ((hy.df.fun_mul (hz _ _)).const_mul (2*(1-x.z^2)))).congr_deriv
    rw [hy.first,hq]
    rfl
  · apply ((hs.dg.const_mul x.z).fun_sub
      ((hy.dg.fun_mul (hz _ _)).const_mul (2*(1-x.z^2)))).congr_deriv
    rw [hy.last,hq]
    rfl
  · have ha := hs.first
    have hb := hs.last
    have hc := hy.first
    have hd := hy.last
    simp only [hq,add_zero] at ha hb hc hd
    rw [ha,hb,hc,hd]
    unfold cost
    change _ - (_ - _ * (_ * (x.z*x.w))) = _
    ring

theorem Frame.coeff (hx : Frame x) :
    (sample x).Y.finish = Y (radial 0 x.R₀) x.z x.after ∧
    HasDerivAt (fun s => Y (radial 0 (x.R₀+s)) x.z (line x.after x.later s))
      (sample x).Y.slope 0 := by
  have h₁ := (x.paths hx).2.1
  refine ⟨?_,h₁.dg⟩
  simpa [line] using h₁.last.symm

theorem simple (x : Input ℝ) : (sample x).h.finish = h x.after ∧
    (sample x).g.finish = P x.z x.after ∧ (sample x).l.finish = 1-x.z^2 := by
  have hv (p q : Step x.σ x.k) : (p*q).finish = p.finish*q.finish := by
    change p.start*q.start+x.σ*(p.start*q.gap+p.gap*q.finish) = _
    unfold Step.finish; ring
  have ha (p q : Step x.σ x.k) : (p+q).finish = p.finish+q.finish := by
    change p.start+q.start+x.σ*(p.gap+q.gap) = _
    unfold Step.finish; ring
  have hs (p q : Step x.σ x.k) : (p-q).finish = p.finish-q.finish := by
    change p.start+-q.start+x.σ*(p.gap+-q.gap) = _
    unfold Step.finish; ring
  have h1 : (1 : Step x.σ x.k).finish = 1 := by change 1+x.σ*0 = 1; ring
  simp only [sample,Angle.parts,hv,ha,hs,h1,Input.after,P,h]
  simp only [Step.fixed,Step.finish,add_zero,mul_zero]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem Frame.gain_eq (hx : Frame x) : gain x = radial 0 x.R₀*
    (μ*h x.after*h x.after*P x.z x.after*x.α^2 - 10^6*C x.z x.after) := by
  obtain ⟨ha,hb,_⟩ := simple x
  rw [gain,ha,hb,(x.paths hx).2.2,← hx.radial_eq,Input.B]
  unfold μ
  ring

theorem formula {σ k : ℝ} (s y : Step σ k) (z w u β τ : ℝ) (hh : σ^2 = 1) :
    let v := z*w+σ*β
    let a := z*u+σ*(-τ+k*β)
    σ*(y.finish*((z*s.slope - 2*(1-z^2)*(y.slope*v+y.finish*a)) -
       (z*s.rate - 2*(1-z^2)*(y.rate*(z*w)+y.start*(z*u)))) -
       (k*y.finish+y.slope)*(z*(s.finish-s.start) - 2*(1-z^2)*(y.finish*v-y.start*(z*w)))) =
      z*(y.finish*s.cost-y.slope*s.gap -
        2*(1-z^2)*(y.finish*(y.gap*u+y.cost*w)-y.slope*y.gap*w)) +
        2*(1-z^2)*y.finish^2*τ := by
  have he : s.slope = s.rate+σ*(s.cost+k*s.gap) := rfl
  have hf : s.finish = s.start+σ*s.gap := rfl
  have hg : y.start = y.finish - σ*y.gap := by unfold Step.finish; ring
  have hi : y.rate = y.slope - σ*(y.cost+k*y.gap) := by unfold Step.slope; ring
  dsimp only
  rw [he,hf,hg,hi]
  linear_combination (z*(y.finish*s.cost-y.slope*s.gap -
        2*(1-z^2)*(y.finish*(y.gap*u+y.cost*w)-y.slope*y.gap*w)) +
        2*(1-z^2)*y.finish^2*τ)*hh

theorem Frame.identity (hx : Frame x) :
    let y := (sample x).Y.finish
    x.σ*(y*(rightRate x-leftRate x)-(x.k*y+(sample x).Y.slope)*cost x) + x.z*y*gain x =
      x.z * score x + 2*(1-x.z^2)*y^2*x.τ := by
  have ha : x.after.b = x.z*x.w+x.σ*x.β := rfl
  have hb : x.later.b = x.z*x.wr+x.σ*(-x.τ+x.k*x.β) := by
    change x.u+_ = _
    rw [hx.mixed]
  simp only [rightRate,leftRate,cost,score,ha,hb,hx.mixed,(simple x).2.2]
  rw [formula _ _ _ _ _ _ _ hx.sign]
  ring

end Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
