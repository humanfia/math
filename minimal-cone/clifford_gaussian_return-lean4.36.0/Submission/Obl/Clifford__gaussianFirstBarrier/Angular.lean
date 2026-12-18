import Submission.Obl.Clifford__gaussianFirstBarrier.Replace
import Submission.Obl.Clifford__gaussianFirstBarrier.Force

/-! ## Cancel the radial second derivative in the maximum calculation -/
open Set
open Submission.Lib.CliffordAngular.Angular (Function2 Jet)
open Submission.Lib.CliffordTriangle.Cylinder (radial driftR halfDeriv)
open Submission.Lib.CliffordTriangle.Triangle (op)
open Submission.Lib.CliffordStripPrincipal hiding split
open Submission.Lib.CliffordStripVariation (line)
open Submission.Lib.CliffordStripDrive (Reference)
open Submission.Lib.CliffordStripCommute (res)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Angle
open scoped Step

structure Frame (r : ℝ) (x : Inputs ℝ) : Prop where
  radial_eq : x.B = radial 0 r
  drift_eq : x.D = driftR 0 r
  half_eq : x.H = halfDeriv 0 r
  sign : x.σ^2 = 1
  square : x.square = 10^16*x.α^2

variable {r t : ℝ} {a f : Function2} {x : Inputs ℝ}

def slope₀ (x : Inputs ℝ) :=
  (samples x).S.start + x.z*(samples x).S.rate + (samples x).T.rate

def slope₁ (x : Inputs ℝ) :=
  (samples x).S.finish + x.z*(samples x).S.slope + (samples x).T.slope

def diff (x : Inputs ℝ) :=
  let u := samples x
  x.z*u.S.finish+u.T.finish-(x.z*u.S.start+u.T.start)

def gain (r : ℝ) (x : Inputs ℝ) :=
  x.z^2*C x.z x.after*h x.after*penalty*P x.z x.after*
    (radial 0 r*h x.after*x.α^2 + 4*(1-x.z^2)*x.β^2)

theorem Frame.right (u : Frame r x) (s : ℝ) :
    op 0 r (x.z+s) (line x.after x.later s) =
      (x.z+s)*(x.right s).S + (x.right s).T := by
  rw [Inputs.right,u.radial_eq,u.drift_eq,u.half_eq]
  exact (split ..).2

theorem Frame.left (u : Frame r x) (s : ℝ) :
    op 0 r (x.z+s) (line x.before x.initial s) =
      (x.z+s)*(x.left s).S + (x.left s).T := by
  rw [Inputs.left,u.radial_eq,u.drift_eq,u.half_eq]
  exact (split ..).2

theorem Frame.changes (u : Frame r x) :
    HasDerivAt (fun s => op 0 r (x.z+s) (line x.before x.initial s)) (slope₀ x) 0 ∧
    HasDerivAt (fun s => op 0 r (x.z+s) (line x.after x.later s)) (slope₁ x) 0 ∧
    op 0 r x.z x.after - op 0 r x.z x.before = diff x := by
  obtain ⟨_,hS,hT⟩ := x.paths
  have hz := (hasDerivAt_id' (0:ℝ)).const_add x.z
  refine ⟨?_,?_,?_⟩
  · simp_rw [u.left]
    apply ((hz.fun_mul hS.df).fun_add hT.df).congr_deriv
    simp only [one_mul,hS.first,add_zero,slope₀]
  · simp_rw [u.right]
    apply ((hz.fun_mul hS.dg).fun_add hT.dg).congr_deriv
    simp only [one_mul,hS.last,add_zero,slope₁]
  · have ha := u.right 0
    have hb := u.left 0
    simp only [hS.last,hS.first,hT.last,hT.first,add_zero,
      show ∀ p q, line p q 0 = p by intros; simp [line]] at ha hb
    exact congrArg₂ (· - ·) ha hb

theorem Frame.radial (u : Frame r x) :
    C x.z x.after = (samples x).C.finish ∧
    HasDerivAt (fun s => C (x.z+s) (line x.after x.later s)) (samples x).C.slope 0 := by
  have he (s : ℝ) : C (x.z+s) (line x.after x.later s) = (x.right s).C := by
    rw [Inputs.right,u.radial_eq,u.drift_eq,u.half_eq]
    exact (split ..).1.symm
  have h₀ := he 0
  rw [x.paths.1.last,add_zero,show line x.after x.later 0 = x.after by simp [line]] at h₀
  refine ⟨h₀,?_⟩
  simp_rw [he]
  exact x.paths.1.dg

theorem simple (x : Inputs ℝ) : (samples x).h.finish = h x.after ∧
    (samples x).g.finish = P x.z x.after ∧ (samples x).l.finish = 1-x.z^2 := by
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
  simp only [samples,parts,hv,ha,hs,h1,Inputs.after,P,h]
  simp only [Step.finish,add_zero,mul_zero]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem formula {σ k : ℝ} (s t : Step σ k) (z D J : ℝ) (hh : σ^2 = 1) :
    σ*(z*D*((s.finish+z*s.slope+t.slope)-(s.start+z*s.rate+t.rate)) -
        coeff z k D J*(z*s.finish+t.finish-(z*s.start+t.start))) =
      z*z*(D*s.cost-J*s.gap)+(z*(D*t.cost-J*t.gap)-D*t.gap) := by
  unfold Step.finish Step.slope coeff
  linear_combination (z*z*(D*s.cost-J*s.gap)+(z*(D*t.cost-J*t.gap)-D*t.gap))*hh

theorem Frame.identity (u : Frame r x) :
    score x = x.σ*(x.z*C x.z x.after*(slope₁ x-slope₀ x) -
      coeff x.z x.k (C x.z x.after) (samples x).C.slope*diff x) + gain r x := by
  obtain ⟨hh,hg,hl⟩ := simple x
  rw [gain,score,slope₁,slope₀,diff,u.radial.1,formula _ _ _ _ _ u.sign]
  congr 1
  rw [hh,hg,hl,u.square,u.radial_eq]
  unfold penalty
  ring

theorem exclude (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hf : Reference 1 a f) (u : Frame r x) (h : Limits x) (hz : 0 < x.z)
    (hb : 0 < P x.z x.before) (hp : 0 < P x.z x.after)
    (h₀ : Critical f 1 r x.z x.before x.initial)
    {c i j : ℝ} {L : Jet}
    (h₁ : Critical f t r x.z (shift x.after c (2*i) j)
      (raise (increase x.later x.k c i j L) i j))
    (hi : r = 1 ∨ i = 0) (hj : x.z = 1 ∨ j = 0)
    (hi' : 0 ≤ x.σ*i) (hj' : 0 ≤ x.σ*j)
    (hL : x.σ*action r x.z x.after L ≤ -penalty*form (radial 0 r) x.z x.after x.α x.β) :
    False := by
  have hB := h.radial
  rw [u.radial_eq] at hB
  obtain ⟨d₀,hd₀,hy₀,hv₀⟩ := small_rhs h.both.1 hr hB h.angle hb hf ⟨zero_le_one,le_rfl⟩
  obtain ⟨d₁,hd₁,hy₁,hv₁⟩ := small_rhs h.both.2 hr hB h.angle hp hf ht
  obtain ⟨hm,hp',hu',hs'⟩ := certify h
  rw [← u.radial.1] at hp' hu'
  have hc := cost_bound h.sign h.angle h.price hp' hu' hs' hv₁ hv₀ hy₁ hy₀
  obtain ⟨ho₀,ho₁,ho⟩ := u.changes
  have he : slope₀ x - d₀ = 0 := h₀.stationary.unique (ho₀.fun_sub hd₀) |>.symm
  have ha : HasDerivAt (path f t r x.z x.after x.later) (slope₁ x - d₁) 0 :=
    ho₁.fun_sub hd₁
  have hh := discard h₁ ha u.radial.2 hi hj hi' hj' hL hp.le ⟨hz,h.angle.2⟩ hp'
  have hE : res 0 f t r x.z x.after = diff x -
      (rhs f t r x.z x.after x.later 0 - rhs f 1 r x.z x.before x.initial 0) := by
    have he' := h₀.at_zero
    rw [← ho]
    simp only [res,rhs,zero_mul,add_zero,M,show ∀ p q, line p q 0 = p by intros; simp [line]] at he' ⊢
    linarith only [he']
  rw [hE] at hh
  rw [← eq_of_sub_eq_zero he] at hc
  rw [u.identity] at hm
  unfold coeff at hh hm
  unfold gain at hm
  linarith only [hh,hm,hc]

end Submission.Obl.Clifford__gaussianFirstBarrier.Angle
