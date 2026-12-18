import Submission.Obl.Clifford__radialParametrizations.Inverse

/-! Smooth factorization along a chord and radius-preserving rotations. -/
open CliffordGaussianReturn Filter Set Submission.Lib.CliffordProfile
  Submission.Lib.CliffordLift Submission.Lib.CliffordChart Submission.Lib.CliffordReturn
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__radialParametrizations

def dual : X →L[ℝ] X →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => LinearMap.toContinuousLinearMap
        { toFun := dot x
          map_add' := dot_add_right x
          map_smul' := fun a y => dot_right x y a }
      map_add' := fun x y => by
        ext v
        change dot (x+y) v = dot x v + dot y v
        simp [dot_def,add_mul,Finset.sum_add_distrib]
      map_smul' := fun a x => by
        ext v
        exact dot_left x v a }

theorem comm (x y : X) : dot x y = dot y x := by simp [dot_def,mul_comm]

theorem dsub (x y z : X) : dot x (y-z) = dot x y - dot x z := map_sub (dual x) y z

theorem dadd' (x y z : X) : dot (x+y) z = dot x z + dot y z := by
  rw [comm, dot_add_right, comm z x, comm z y]

theorem dsub' (x y z : X) : dot (x-y) z = dot x z - dot y z := by
  rw [comm, dsub, comm z x, comm z y]

theorem cdDot {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : V → X} {p : V} (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) :
    ContDiffAt ℝ ∞ (fun x => dot (a x) (b x)) p :=
  (dual.contDiff.comp_contDiffAt p ha).clm_apply hb

theorem grad_dot (f : X → ℝ) (x v : X) : fderiv ℝ f x v = dot v (grad f x) := by
  have he : v = ∑ i, v i • axis i := by
    ext j
    simp [axis, Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [he, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul (fderiv ℝ f x) (v i) (axis i)

variable {f : X → ℝ}

theorem gradSmooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (grad f) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  unfold grad
  fun_prop

def avg (f : X → ℝ) (x y : X) : X :=
  ∫ t in (0:ℝ)..1, grad f (x + t • (y-x))

theorem avgSmooth (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : X × X => avg f p.1 p.2) := by
  have h : ContDiff ℝ ∞ (fun p : (X × X) × ℝ =>
      grad f (p.1.1 + p.2 • (p.1.2 - p.1.1))) := (gradSmooth hf).comp (by fun_prop)
  exact h.parametric_intervalIntegral

theorem avgSelf (f : X → ℝ) (x : X) : avg f x x = grad f x := by simp [avg]

theorem avgEq (hf : ContDiff ℝ ∞ f) (x y : X) :
    dot (y-x) (avg f x y) = f y - f x := by
  let c (t : ℝ) := x + t • (y-x)
  have hc : Continuous c := by unfold c; fun_prop
  have hg := (gradSmooth hf).continuous.comp hc
  change dual (y-x) (∫ t in (0:ℝ)..1, (grad f ∘ c) t) = _
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hg.intervalIntegrable _ _)]
  have hd (t : ℝ) : HasDerivAt (f ∘ c) (dual (y-x) ((grad f ∘ c) t)) t := by
    have dc : HasDerivAt c (y-x) t := by simpa [c] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
    have h := ((hf.differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt t dc)
    rw [grad_dot] at h
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (((dual (y-x)).continuous.comp hg).intervalIntegrable _ _)]
  simp [c]

def factor (f : X → ℝ) (x : X) := avg f 0 x

theorem factorSmooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (factor f) :=
  (avgSmooth hf).comp (f := fun x => (0,x)) (by fun_prop)

theorem factorEq (hf : ContDiff ℝ ∞ f) (hz : f 0 = 0) (x : X) :
    dot x (factor f x) = f x := by simpa [hz,factor] using avgEq hf 0 x

def skew (g u : X) : X →L[ℝ] X :=
  (dual u).smulRight g - (dual g).smulRight u

theorem skewApply (g u v : X) : skew g u v = dot u v • g - dot g v • u := rfl

theorem skewDot (g u v w : X) : dot (skew g u v) w = -dot v (skew g u w) := by
  simp only [skewApply,dsub',dsub,dot_left,dot_right]
  rw [comm v g, comm v u]
  ring

theorem skewSmooth : ContDiff ℝ ∞ (fun p : X × X => skew p.1 p.2) := by
  let m := ContinuousLinearMap.smulRightL ℝ X X
  change ContDiff ℝ ∞ (fun p : X × X => m (dual p.2) p.1 - m (dual p.1) p.2)
  fun_prop

def rot (g u x : X) := (ContinuousLinearMap.id ℝ X - skew g u).inverse (x + skew g u x)
def adj (g u v : X) := (ContinuousLinearMap.id ℝ X + skew g u).inverse v

theorem invSkew (g u : X) :
    (ContinuousLinearMap.id ℝ X - skew g u).IsInvertible ∧
    (ContinuousLinearMap.id ℝ X + skew g u).IsInvertible := by
  constructor <;> apply invertible <;> rw [injective_iff_map_eq_zero] <;> intro x hx <;>
    have h := skewDot g u x x <;> rw [comm x] at h <;>
    have e := congrArg (fun y => dot y x) hx <;>
    simp only [sub_apply,add_apply,
      ContinuousLinearMap.id_apply,dsub',dadd',show dot (0:X) x = 0 by simp [dot_def]] at e <;>
    exact (dot_eq_zero _).mp (by linarith)

theorem rotEq (g u x : X) :
    rot g u x - skew g u (rot g u x) = x + skew g u x := by
  change (ContinuousLinearMap.id ℝ X - skew g u) (rot g u x) = _
  unfold rot
  exact (invSkew g u).1.self_apply_inverse _

theorem adjEq (g u v : X) : adj g u v + skew g u (adj g u v) = v := by
  change (ContinuousLinearMap.id ℝ X + skew g u) (adj g u v) = _
  unfold adj
  exact (invSkew g u).2.self_apply_inverse _


theorem rotZero (g x : X) : rot g 0 x = x := by
  simpa [skewApply, show ∀ v : X, dot 0 v = 0 by simp [dot_def]] using rotEq g 0 x

theorem adjZero (g v : X) : adj g 0 v = v := by
  simpa [skewApply, show ∀ v : X, dot 0 v = 0 by simp [dot_def]] using adjEq g 0 v

theorem rotRadius (g u x : X) : dot (rot g u x) (rot g u x) = dot x x := by
  set y := rot g u x
  have h : y-x = skew g u (y+x) := by
    rw [map_add]
    exact sub_eq_iff_eq_add.mpr (by
      have he := sub_eq_iff_eq_add.mp (rotEq g u x)
      refine he.trans ?_
      abel)
  have hn := skewDot g u (y+x) (y+x)
  rw [← h,dsub',dsub,dot_add_right,dot_add_right,dadd',dadd',comm x y] at hn
  linarith

theorem rotDelta (g u x v : X) :
    dot (rot g u x - x) v = 2 * dot (skew g u x) (adj g u v) := by
  set y := rot g u x
  have h : y-x - skew g u (y-x) = skew g u x + skew g u x := by
    rw [map_sub]
    calc
      _ = (y - skew g u y) - x + skew g u x := by abel
      _ = _ := by rw [rotEq]; abel
  have he := congrArg (fun w => dot w (adj g u v)) h
  rw [dsub',skewDot,sub_neg_eq_add,← dot_add_right,adjEq,dadd'] at he
  exact he.trans (two_mul _).symm

theorem rotSmooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g u x : V → X} (hg : ContDiff ℝ ∞ g) (hu : ContDiff ℝ ∞ u) (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (fun p => rot (g p) (u p) (x p)) ∧
    ContDiff ℝ ∞ (fun p => adj (g p) (u p) (x p)) := by
  have hb : ContDiff ℝ ∞ (fun p => skew (g p) (u p)) := by
    exact (skewSmooth.comp (f := fun p => (g p, u p)) (hg.prodMk hu))
  constructor <;> rw [contDiff_iff_contDiffAt] <;> intro p
  · have h : ContDiffAt ℝ ∞ (fun q => ContinuousLinearMap.id ℝ X - skew (g q) (u q)) p :=
      contDiffAt_const.sub hb.contDiffAt
    have hi : ContDiffAt ℝ ∞ (fun q => (ContinuousLinearMap.id ℝ X - skew (g q) (u q)).inverse) p :=
      by exact ContDiffAt.comp (g := ContinuousLinearMap.inverse) p (invSkew (g p) (u p)).1.contDiffAt_map_inverse h
    exact hi.clm_apply (hx.add (hb.clm_apply hx)).contDiffAt
  · have h : ContDiffAt ℝ ∞ (fun q => ContinuousLinearMap.id ℝ X + skew (g q) (u q)) p :=
      contDiffAt_const.add hb.contDiffAt
    have hi : ContDiffAt ℝ ∞ (fun q => (ContinuousLinearMap.id ℝ X + skew (g q) (u q)).inverse) p :=
      by exact ContDiffAt.comp (g := ContinuousLinearMap.inverse) p (invSkew (g p) (u p)).2.contDiffAt_map_inverse h
    exact hi.clm_apply hx.contDiffAt

end Submission.Obl.Clifford__radialParametrizations
