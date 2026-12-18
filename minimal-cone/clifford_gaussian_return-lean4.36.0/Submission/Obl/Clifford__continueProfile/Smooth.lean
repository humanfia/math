import Submission.Lib.CliffordGauge
import Mathlib.Analysis.Calculus.ImplicitContDiff

-- Adapted from x0007 on o002, 7016b46, Submission/Lib/CliffordContinuation/Smooth.lean.
/-! # Smooth dependence of the reduced equation on families of profiles -/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__continueProfile
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn Submission.Lib.CliffordGauge

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {A : B → Profile} {x : B} {p : B → Point} {l : B → ℝ}

/-- Smooth parameter evaluations are preserved by the reduced curvature operator. -/
theorem equation_smooth
    (h : ContDiffAt ℝ ∞ (Function.uncurry A) (x, p x))
    (hp : ContDiffAt ℝ ∞ p x) (hl : ContDiffAt ℝ ∞ l x) :
    ContDiffAt ℝ ∞ (fun z => equation (l z) (A z) (p z)) x := by
  have h' : ContDiffAt ℝ ∞ (Function.uncurry (fun z => fderiv ℝ (A z))) (x, p x) :=
    ContDiffAt.fderiv (n := ∞) (f := fun z : B × Point => A z.1) (g := Prod.snd)
      (h.comp (f := fun z : (B × Point) × Point => (z.1.1,z.2)) ((x,p x),p x) (by fun_prop))
      contDiffAt_snd (by simp)
  have hg : ContDiffAt ℝ ∞ (Function.uncurry (fun z => gx (A z))) (x,p x) :=
    contDiffAt_pi.mpr fun i => h'.clm_apply (contDiffAt_const (c := (axis i,0)))
  have hs : ContDiffAt ℝ ∞ (Function.uncurry (fun z => ds (A z))) (x,p x) :=
    h'.clm_apply (contDiffAt_const (c := (0,1)))
  have g : ContDiffAt ℝ ∞ (fun z => gx (A z) (p z)) x :=
    hg.comp₂ (f₁ := id) contDiffAt_id hp
  have s : ContDiffAt ℝ ∞ (fun z => ds (A z) (p z)) x :=
    hs.comp₂ (f₁ := id) contDiffAt_id hp
  have dg := ContDiffAt.fderiv (f := fun z => gx (A z)) hg hp (by simp)
  have db := ContDiffAt.fderiv (f := fun z => ds (A z)) hs hp (by simp)
  have w : ContDiffAt ℝ ∞ (fun z => velocity (l z) (A z) (p z)) x := by
    delta velocity
    fun_prop
  have t : ContDiffAt ℝ ∞ (fun z => traceTerm (l z) (A z) (p z)) x := by
    delta traceTerm
    refine ContDiffAt.add (ContDiffAt.sum fun i _ => ?_) ?_
    · exact contDiffAt_pi.mp (dg.clm_apply (contDiffAt_const (c := (axis i,0)))) i
    · fun_prop
  have dd {u v : B → X} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
      ContDiffAt ℝ ∞ (fun z => dot (u z) (v z)) x :=
    ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hu i).mul (contDiffAt_pi.mp hv i)
  have m : ContDiffAt ℝ ∞ (fun z => normalSq (l z) (A z) (p z)) x := by
    delta normalSq
    exact (dd g g).add (by fun_prop)
  have n : ContDiffAt ℝ ∞ (fun z => normalTerm (l z) (A z) (p z)) x := by
    delta normalTerm
    exact (dd g (dg.clm_apply w)).add
      (ContDiffAt.mul (by fun_prop) ((db.clm_apply w).add (by fun_prop)))
  exact (m.mul t).sub n


/-- Upgrade local statements on a compact set to a common neighborhood. -/
theorem uniform {U V : Type*} [TopologicalSpace U] [TopologicalSpace V] {u : U}
    {K : Set V} (hK : IsCompact K) {Q : U → V → Prop}
    (h : ∀ v ∈ K, ∀ᶠ z : U × V in 𝓝 (u,v), Q z.1 z.2) :
    ∀ᶠ y in 𝓝 u, ∀ v ∈ K, Q y v := by
  obtain ⟨s,t,hs,_,hu,hv,hst⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := u)) hK
      (isOpen_interior (s := {z : U × V | Q z.1 z.2})) (by
        rintro ⟨a,b⟩ ⟨ha,hb⟩
        obtain rfl : a = u := ha
        exact mem_interior_iff_mem_nhds.mpr (h _ hb))
  filter_upwards [hs.mem_nhds (hu (mem_singleton u))] with y hy v hv'
  exact interior_subset (hst (show (y,v) ∈ s ×ˢ t from ⟨hy,hv hv'⟩))

/-- A smooth profile family, with all parameters in a normed space, evaluated
away from the vertex. Compact parameter sets will encode a priori bounds. -/
def Smooth (A : B → Profile) : Prop :=
  ∀ a p, p ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry A) (a,p)

theorem Smooth.at_point (h : Smooth A) (a : B) {p : Point} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (A a) p :=
  (h a p hp).comp (f := fun u => (a,u)) p (by fun_prop)

theorem Smooth.eval {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (h : Smooth A) {b : C} {f : C → B} {q : C → Point}
    (hf : ContDiffAt ℝ ∞ f b) (hq : ContDiffAt ℝ ∞ q b) (hp : q b ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => A (f z) (q z)) b :=
  (h _ _ hp).comp₂ hf hq

theorem implicit_scalar [CompleteSpace B] {f : B × ℝ → ℝ}
    (h : ContDiffAt ℝ ∞ f (x,0))
    (d : deriv (fun r => f (x,r)) 0 ≠ 0) :
    ∃ g : B → ℝ, g x = 0 ∧ ContDiffAt ℝ ∞ g x ∧
      (∀ᶠ a in 𝓝 x, f (a,g a) = f (x,0)) ∧
      ∀ᶠ z in 𝓝 (x,(0:ℝ)), f z = f (x,0) ↔ g z.1 = z.2 := by
  have hd : HasDerivAt (fun r => f (x,r)) (fderiv ℝ f (x,0) (0,1)) 0 :=
    (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0:ℝ) x).prodMk (hasDerivAt_id' (0:ℝ)))
  rw [hd.deriv] at d
  have hi : (fderiv ℝ f (x,0) ∘L ContinuousLinearMap.inr ℝ B ℝ).IsInvertible := by
    refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ _ d).toContinuousLinearEquiv,
      ContinuousLinearMap.ext_ring ?_⟩
    change _ * (1 : ℝ) = _
    exact mul_one _
  exact ⟨_, h.implicitFunction_apply_self (by simp) hi, h.contDiffAt_implicitFunction _ hi,
    h.eventually_apply_implicitFunction _ hi, h.eventually_apply_eq_iff_implicitFunction _ hi⟩

/-- Follow a regular zero at its original height, including at height zero. -/
theorem follow_zero [CompleteSpace B] {q : Point} (h : Smooth A)
    (hq : q ≠ 0) (hz : A x q = 0) {v : X}
    (hv : fderiv ℝ (A x) q (v,0) ≠ 0) :
    ∃ g : B → ℝ, g x = 0 ∧ ContDiffAt ℝ ∞ g x ∧
      ∀ᶠ a in 𝓝 x, A a (q + g a • (v,0)) = 0 := by
  let F (z : B × ℝ) := A z.1 (q + z.2 • (v,0))
  have hf : ContDiffAt ℝ ∞ F (x,0) :=
    h.eval contDiffAt_fst (q := fun z => q + z.2 • (v,0)) (by fun_prop) (by simpa)
  have hd : HasDerivAt (fun r : ℝ => q + r • ((v,0) : Point)) (v,0) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const ((v,0) : Point)).const_add q
  have ha : HasFDerivAt (A x) (fderiv ℝ (A x) q) (q + (0:ℝ) • ((v,0) : Point)) := by
    simpa using ((h.at_point x hq).differentiableAt (by simp)).hasFDerivAt
  have hf' : HasDerivAt (fun r => F (x,r)) (fderiv ℝ (A x) q (v,0)) 0 :=
    by have := ha.comp_hasDerivAt 0 hd; exact this
  obtain ⟨g,hg,cg,he,_⟩ := implicit_scalar hf (by rw [hf'.deriv]; exact hv)
  exact ⟨g,hg,cg,by simpa only [F,zero_smul,add_zero,hz] using he⟩


theorem Smooth.add {D : B → Profile} (h : Smooth A) (g : Smooth D) :
    Smooth (fun a => A a + D a) :=
  fun a p hp => (h a p hp).add (g a p hp)

theorem Smooth.smul {f : B → ℝ} (hf : ContDiff ℝ ∞ f) (h : Smooth A) :
    Smooth (fun a => f a • A a) :=
  fun a p hp => (hf.contDiffAt.comp (a,p) contDiffAt_fst).mul (h a p hp)

theorem Smooth.reparam {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] {f : C → B}
    (h : Smooth A) (hf : ContDiff ℝ ∞ f) : Smooth (fun a => A (f a)) :=
  fun a _ hp => h.eval (hf.contDiffAt.comp (a,_) contDiffAt_fst) contDiffAt_snd hp

theorem smooth_const {H : Profile} (h : Admissible H) :
    Smooth (fun _ : B => H) :=
  fun a p hp => (h.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hp)).comp
    (a,p) contDiffAt_snd

theorem residual_def (H : Profile) (l t : ℝ) (U : Profile) (p : Point) :
    residual H l t U p = equation l U p - t * (equation l H p - equation 0 H p) := rfl

theorem residual_smooth {H : Profile} (h : Admissible H) (ha : Smooth A) {t : B → ℝ}
    (hp : ContDiffAt ℝ ∞ p x) (hp0 : p x ≠ 0)
    (hl : ContDiffAt ℝ ∞ l x) (ht : ContDiffAt ℝ ∞ t x) :
    ContDiffAt ℝ ∞ (fun z => residual H (l z) (t z) (A z) (p z)) x := by
  have hH := smooth_const (B := B) h x (p x) hp0
  exact (equation_smooth (ha x (p x) hp0) hp hl).sub
    (ht.mul ((equation_smooth hH hp hl).sub (equation_smooth hH hp contDiffAt_const)))

end Submission.Obl.Clifford__continueProfile
