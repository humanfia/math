import Submission.Obl.Clifford__roundOperator.Lift

/-! Covariance of the curvature numerator, including the degenerate face. -/
open CliffordGaussianReturn hiding disk
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
  Submission.Lib.CliffordReturn Submission.Lib.CliffordRound
  Submission.Lib.CliffordSobolev
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Submission.Obl.Clifford__roundOperator


open scoped RealInnerProductSpace
open Submission.Lib.CliffordStationary (Symm move move_apply)
open Submission.Lib.CliffordGraph (eq_closed move_ne)
open Submission.Obl.Clifford__interiorJetBounds
open Submission.Lib.CliffordJacobi (regular_near)
variable {H V U B : Profile} {δ e t a r s : ℝ} {J : Y → X} {k : ℕ}
  {q : Point} {y : Y} {p : Pt k} {x : W k}



structure Mirror (ι : Type) [Fintype ι] where
  L : Endo ι
  iso : ∀ x y, dot (L x) (L y) = dot x y
  inv : ∀ x, L (L x) = x

namespace Mirror
variable {ι : Type} [Fintype ι]

def refl (ι : Type) [Fintype ι] : Mirror ι :=
  ⟨.id ℝ _,fun _ _ => rfl,fun _ => rfl⟩

theorem between {x y : E ι} (h : dot x x = dot y y) : ∃ T : Mirror ι, T.L x = y := by
  let I := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
  have hd (v w : EuclideanSpace ℝ ι) : dot (I v) (I w) = ⟪w,v⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  have he : ‖I.symm x‖ = ‖I.symm y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← hd,← hd,I.apply_symm_apply,I.apply_symm_apply,h]
  let K := (ℝ ∙ (I.symm x - I.symm y))ᗮ
  let T := (I.symm.trans K.reflection.toContinuousLinearEquiv).trans I
  have ht (v : E ι) : T v = I (K.reflection (I.symm v)) := rfl
  refine ⟨⟨T.toContinuousLinearMap,?_,?_⟩,?_⟩
  · intro u v
    change dot (T u) (T v) = _
    rw [ht,ht,hd,K.reflection.inner_map_map,← hd,I.apply_symm_apply,I.apply_symm_apply]
  · intro u
    change T (T u) = u
    rw [ht,ht,I.symm_apply_apply,Submodule.reflection_reflection,I.apply_symm_apply]
  · change T x = y
    rw [ht,show K.reflection (I.symm x) = I.symm y from Submodule.reflection_sub he,
      I.apply_symm_apply]

variable [DecidableEq ι] {f : E ι → ℝ} {v : E ι} {c : ℝ} (T : Mirror ι)

theorem grad_move (ha : 0 < a) (h₁ : DifferentiableAt ℝ f v)
    (h₂ : DifferentiableAt ℝ f (a • T.L v))
    (he : ∀ᶠ y in 𝓝 v, f (a • T.L y) = (a*c) * f y) :
    grad f (a • T.L v) = c • T.L (grad f v) := by
  have hh : f ∘ (a • T.L) =ᶠ[𝓝 v] (a*c) • f := he
  have hd := hh.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp v h₂ (a • T.L).differentiableAt, (a • T.L).fderiv,
    (h₁.hasFDerivAt.const_smul _).fderiv] at hd
  funext i
  have hi := DFunLike.congr_fun hd (T.L (axis i))
  simp only [ContinuousLinearMap.comp_apply,smul_apply,T.inv,map_smul,smul_eq_mul,
    mul_assoc] at hi
  have hi' := mul_left_cancel₀ ha.ne' hi
  change _ = c * T.L (grad f v) i
  rw [← dot_of_axis (T.L (grad f v)) i, ← T.iso,T.inv,comm]
  exact hi'.trans (congrArg (c * ·) (vec_eval (fderiv ℝ f v) (T.L (axis i))).symm)

theorem hess_move (ha : 0 < a) (h₁ : ContDiffAt ℝ ∞ f v)
    (h₂ : ContDiffAt ℝ ∞ f (a • T.L v))
    (he : ∀ᶠ y in 𝓝 v, f (a • T.L y) = (a*c) * f y) :
    fderiv ℝ (grad f) (a • T.L v) =
      (c/a) • T.L.comp ((fderiv ℝ (grad f) v).comp T.L) := by
  have hh : grad f ∘ (a • T.L) =ᶠ[𝓝 v] (c • T.L) ∘ grad f := by
    filter_upwards [he.eventually_nhds,near_diff h₁,
      (a • T.L).continuous.continuousAt.eventually (near_diff h₂)] with y hy h₃ h₄
    exact T.grad_move ha h₃ h₄ hy
  have hd := hh.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp v (grad_diff h₂) (a • T.L).differentiableAt,(a • T.L).fderiv,
    fderiv_comp v (c • T.L).differentiableAt (grad_diff h₁),(c • T.L).fderiv] at hd
  apply ContinuousLinearMap.ext
  intro w
  have hw := DFunLike.congr_fun hd (T.L w)
  simp only [ContinuousLinearMap.comp_apply, smul_apply,T.inv,map_smul] at hw
  apply smul_right_injective (E ι) ha.ne'
  simp only [smul_apply,smul_smul,mul_div_cancel₀ _ ha.ne']
  exact hw

theorem curv_move (ha : 0 < a) (hc : c*c = 1) (h₁ : ContDiffAt ℝ ∞ f v)
    (h₂ : ContDiffAt ℝ ∞ f (a • T.L v))
    (he : ∀ᶠ y in 𝓝 v, f (a • T.L y) = (a*c) * f y) :
    curvature f (a • T.L v) = c/a * curvature f v := by
  let A := fderiv ℝ (grad f) v
  have et : tr ((c/a) • T.L.comp (A.comp T.L)) = c/a * tr A := by
    have e : (A.comp T.L).comp T.L = A := by ext w; simp [T.inv]
    have ht := tr_comm T.L (A.comp T.L)
    rw [e] at ht
    rw [← ht]
    simp only [tr,smul_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  change dot (grad f _) (grad f _) * tr (fderiv ℝ (grad f) _) -
    dot (grad f _) (fderiv ℝ (grad f) _ (grad f _)) =
    c/a * (dot (grad f v) (grad f v) * tr A - dot (grad f v) (A (grad f v)))
  rw [T.grad_move ha (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp)) he,
    T.hess_move ha h₁ h₂ he, et,smul_apply, map_smul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,T.inv,dot_left,dot_right,T.iso,dot_left,dot_right,dot_right,T.iso]
  linear_combination (c/a) * (dot (grad f v) (grad f v) * tr A -
    dot (grad f v) (A (grad f v))) * hc

end Mirror


variable (S : Symm) (T : Mirror (Fin k))

def act : Endo (Ix k) := ContinuousLinearMap.pi <| Sum.elim
  (fun i => (ContinuousLinearMap.proj i).comp (S.L.comp (px k)))
  (fun j => (ContinuousLinearMap.proj j).comp (T.L.comp (pz k)))

theorem act_x (x : W k) : partX (act S T x) = S.L (partX x) := rfl
theorem act_z (x : W k) : partZ (act S T x) = T.L (partZ x) := rfl

def joint : Mirror (Ix k) where
  L := act S T
  iso x y := by rw [dot_sum,act_x,act_x,act_z,act_z,S.iso,T.iso,← dot_sum]
  inv x := by
    funext i
    cases i with
    | inl i => exact congrFun (S.inv (partX x)) i
    | inr i => exact congrFun (T.inv (partZ x)) i

theorem orbit_act (x : W k) : orbit (scale k) (act S T x) =
    (S.L (partX x), (orbit (scale k) x).2) := by
  refine Prod.ext rfl ?_
  change scale k * dot (T.L (partZ x)) (T.L (partZ x)) = _
  rw [T.iso]
  rfl

theorem orbit_move (x : W k) (a : ℝ) :
    orbit (scale k) (a • act S T x) = move S a (orbit (scale k) x) := by
  refine Prod.ext rfl ?_
  change scale k * dot (a • T.L (partZ x)) (a • T.L (partZ x)) =
    a^2 * (scale k * dot (partZ x) (partZ x))
  rw [dot_left,dot_right,T.iso]
  ring

theorem orbit_nn (hk : 2 ≤ k) (x : W k) : 0 ≤ (orbit (scale k) x).2 :=
  mul_nonneg (scale_pos hk).le (dot_nonneg _)

theorem eq_move (hk : 2 ≤ k) (ha : 0 < a) (hv : Variation V)
    (hx : orbit (scale k) x ≠ 0) :
    equation (scale k) V (move S a (orbit (scale k) x)) =
      S.sign / a * equation (scale k) V (orbit (scale k) x) := by
  let T := Mirror.refl (Fin k)
  have he (y : W k) : coneFn k V (a • act S T y) = a*S.sign * coneFn k V y := by
    rw [coneFn, Function.comp_apply,orbit_move,move_apply,hv.2.1 _ _ (orbit_nn hk y) _ ha,
      S.action _ hv _ _ (orbit_nn hk y),mul_assoc]
    rfl
  have h₁ := (regular_near hv.1 hx).self_of_nhds
  have h₂ : ContDiffAt ℝ ∞ V (orbit (scale k) (a • act S T x)) := by
    rw [orbit_move]
    exact (regular_near hv.1 (move_ne S ha hx)).self_of_nhds
  rw [← orbit_move S T,← cone_curvature hk h₂,← cone_curvature hk h₁]
  exact (joint S T).curv_move (f := coneFn k V) ha S.sq
    (h₁.comp x (orbit_smooth k _).contDiffAt)
    (h₂.comp _ (orbit_smooth k _).contDiffAt) (Eventually.of_forall he)

namespace Geo
variable (C : Geo H δ J k e)

theorem residual_dilate (hu : Variation U) (hy : y ∈ disk) (hs : |s| < 2*e)
    (ha : 0 < a) (t : ℝ) :
    residual H (e^2) t U (Frame.dilate a (C.atHeight y s)) =
      (1/a) * residual H (e^2) t U (C.atHeight y s) := by
  obtain ⟨p,hp,rfl⟩ := shell_of_disk C.hk hy
  have hn := C.ne hy hs
  have hn' : orbit (scale k) (liftAt C p s) ≠ 0 := by rwa [C.orbit_lift hp]
  let S := Submission.Lib.CliffordStationary.trivial
  have h₁ (V : Profile) (h : Variation V) :
      equation (scale k) V (Frame.dilate a (C.atHeight (foot p) s)) =
        1/a * equation (scale k) V (C.atHeight (foot p) s) := by
    rw [← C.orbit_lift hp]
    exact eq_move S C.hk ha h hn'
  have h₂ : equation 0 H (Frame.dilate a (C.atHeight (foot p) s)) =
      1/a * equation 0 H (C.atHeight (foot p) s) :=
    eq_closed (varH C.hh) S ha (p := C.atHeight (foot p) s) (C.on_base hy).1.1 hn
  rw [Submission.Lib.CliffordGauge.residual,Submission.Lib.CliffordGauge.residual,C.sq,
    h₁ U hu,h₁ H (varH C.hh),h₂]
  ring

