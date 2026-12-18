import Submission.Lib.CliffordAngular.SectionPDE

/-! # Compact two-variable equation for a signed angular graph

Use the squared total radius r and the fifth coordinate t as independent
variables. A zero satisfies Q=G(r,t), where Q is the difference of the
two squared block radii. The angular graph can reverse direction in Q.
-/
open Filter Set CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordPolynomial
  Submission.Lib.CliffordSamples
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordAngular.Angular
open BlockGraph Mode Submission.Lib.CliffordAngular.Affine

abbrev Function2 := ℝ × ℝ → ℝ
def coordinates (x : X) := (radius x,x 4)
def surface (G : Function2) (x : X) := G (coordinates x) - bX x

def dr (G : Function2) (z : ℝ × ℝ) := fderiv ℝ G z (1,0)
def dt (G : Function2) (z : ℝ × ℝ) := fderiv ℝ G z (0,1)

structure Jet where
  y : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

def jet (G : Function2) (z : ℝ × ℝ) : Jet :=
  ⟨G z, dr G z, dt G z, dr (dr G) z, dt (dr G) z + dr (dt G) z, dt (dt G) z⟩

def vector (x : X) (m b : ℝ) : X := m • x + b • topVec - (2 : ℝ) • refl x

variable {G : Function2}

theorem coord_smooth : ContDiff ℝ ∞ coordinates :=
  radius_smooth.prodMk (contDiff_apply ℝ _ 4)

theorem smooth (hg : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (surface G) :=
  (hg.comp coord_smooth).sub bX_smooth

theorem dr_smooth (hg : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (dr G) :=
  (hg.fderiv_right (by simp)).clm_apply (contDiff_const (c := ((1,0) : ℝ × ℝ)))

theorem dt_smooth (hg : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (dt G) :=
  (hg.fderiv_right (by simp)).clm_apply (contDiff_const (c := ((0,1) : ℝ × ℝ)))

theorem chain (G : Function2) (x v : X) :
    fderiv ℝ G (coordinates x) (fderiv ℝ coordinates x v) =
      2 * dot x v * dr G (coordinates x) + v 4 * dt G (coordinates x) := by
  have hd := ((radius_smooth.differentiable (by simp) x).hasFDerivAt).prodMk
    (hasFDerivAt_apply (𝕜 := ℝ) 4 x)
  have he : fderiv ℝ coordinates x v =
      (2 * dot x v) • ((1,0) : ℝ × ℝ) + v 4 • ((0,1) : ℝ × ℝ) := by
    rw [show fderiv ℝ coordinates x = _ from hd.fderiv]
    have hr : fderiv ℝ radius x v = 2 * dot x v := dot_deriv _ _
    simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.proj_apply,hr,
      Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,mul_zero,add_zero,zero_add]
  rw [he,map_add,map_smul,map_smul]
  rfl

theorem gradient (hg : ContDiff ℝ ∞ G) :
    grad (surface G) = fun x =>
    vector x (2 * dr G (coordinates x)) (dt G (coordinates x)) := by
  funext x i
  have hu := ((hg.differentiable (by simp) (coordinates x)).hasFDerivAt).comp x
    (coord_smooth.differentiable (by simp) x).hasFDerivAt
  have hd := hu.fun_sub (bX_smooth.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (surface G) x (axis i) = _
  rw [show fderiv ℝ (surface G) x = _ from hd.fderiv,_root_.sub_apply,
    ContinuousLinearMap.comp_apply,chain,bX_deriv,dot_of_axis,dot_of_axis]
  have hi : axis i 4 = topVec i := by delta axis topVec; simp [Pi.single_apply,eq_comm]
  rw [hi]
  simp only [vector,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring


theorem hessian (hg : ContDiff ℝ ∞ G) (x v : X) :
    fderiv ℝ (grad (surface G)) x v =
      (2 * dr G (coordinates x)) • v +
        (2 * (2 * dot x v * dr (dr G) (coordinates x) + v 4 * dt (dr G) (coordinates x))) • x +
        (2 * dot x v * dr (dt G) (coordinates x) + v 4 * dt (dt G) (coordinates x)) • topVec -
        (2 : ℝ) • refl v := by
  have hc := (coord_smooth.differentiable (by simp) x).hasFDerivAt
  have hr := (((dr_smooth hg).differentiable (by simp) (coordinates x)).hasFDerivAt).comp x hc
  have ht := (((dt_smooth hg).differentiable (by simp) (coordinates x)).hasFDerivAt).comp x hc
  have hd := (((hr.const_mul 2).fun_smul (hasFDerivAt_id x)).fun_add
    (ht.fun_smul (hasFDerivAt_const topVec x))).fun_sub
      (refl.hasFDerivAt.const_smul (2 : ℝ))
  rw [gradient hg]
  delta vector
  rw [show fderiv ℝ (fun y => (2 * dr G (coordinates y)) • y +
    dt G (coordinates y) • topVec - (2 : ℝ) • refl y) x = _ from hd.fderiv]
  simp only [_root_.sub_apply,add_apply,smul_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,Function.comp_apply,
    chain,smul_eq_mul,smul_zero,zero_add,id_eq]

def quadratic (J : Jet) (N Q R T : ℝ) :=
  2 * J.a * N - 2 * Q + 4 * J.c * R^2 + 2 * J.d * R * T + J.e * T^2

theorem hess_value (hg : ContDiff ℝ ∞ G) (x v : X) :
    hess (surface G) x v =
      quadratic (jet G (coordinates x)) (dot v v) (bX v) (dot x v) (v 4) := by
  rw [hess,hessian hg,dot_diff,dot_add_right,dot_add_right,
    dot_right,dot_right,dot_right,dot_right,commute_dot v x,dot_refl,
    show dot v topVec = v 4 from dot_of_axis v 4]
  dsimp only [quadratic,jet]
  ring

def laplace (J : Jet) (r t : ℝ) := 10*J.a + 4*J.c*r + 2*J.d*t + J.e

theorem trace_value (hg : ContDiff ℝ ∞ G) (x : X) :
    trace (surface G) x = laplace (jet G (coordinates x)) (radius x) (x 4) := by
  have he (i : Fin 5) : fderiv ℝ (grad (surface G)) x (axis i) i =
      hess (surface G) x (axis i) :=
    ((commute_dot _ _).trans (dot_of_axis _ i)).symm
  delta trace
  rw [Finset.sum_congr rfl (fun i _ => (he i).trans (hess_value hg x (axis i)))]
  generalize jet G (coordinates x) = J
  have ha (i : Fin 5) : dot (axis i) (axis i) = 1 := by rw [dot_of_axis]; delta axis; simp
  have hb (i : Fin 5) := dot_of_axis x i
  delta axis at ha hb ⊢
  simp only [ha,hb]
  norm_num [quadratic,laplace,radius,normX,bX,Fin.sum_univ_succ,Pi.single_apply]
  ring


def axial (r t q m b : ℝ) := m*r+b*t-2*q

def square (r t q m b : ℝ) := m^2*r+2*m*b*t+b^2+4*(r-t^2)-4*m*q

def difference (r t q m : ℝ) := (m^2+4)*q-4*m*(r-t^2)

theorem vector_t (x : X) (m b : ℝ) : vector x m b 4 = m * x 4 + b := by
  simp [vector,refl_apply,sign,topVec]

theorem vector_axial (x : X) (m b : ℝ) :
    dot x (vector x m b) = axial (radius x) (x 4) (bX x) m b := by
  rw [vector,dot_diff,dot_add_right,dot_right,dot_right,dot_right,dot_refl,
    show dot x topVec = x 4 from dot_of_axis _ _]
  rfl

theorem vector_square (x : X) (m b : ℝ) :
    dot (vector x m b) (vector x m b) = square (radius x) (x 4) (bX x) m b := by
  simp [vector,normX,refl_apply,sign,topVec,radius,bX,square]
  ring

theorem vector_diff (x : X) (m b : ℝ) :
    bX (vector x m b) = difference (radius x) (x 4) (bX x) m := by
  simp [vector,normX,refl_apply,sign,topVec,radius,bX,difference]
  ring

def drift (J : Jet) (r t q : ℝ) := J.y + q - 2*J.a*r - J.b*t
def speed (J : Jet) (r t q : ℝ) := 2*J.a + drift J r t q

theorem drift_eq (hg : ContDiff ℝ ∞ G) (x : X) :
    SectionPDE.drift (surface G) x =
      drift (jet G (coordinates x)) (radius x) (x 4) (bX x) := by
  rw [SectionPDE.drift,gradient hg,vector_axial]
  dsimp only [surface,axial,drift,jet]
  ring

theorem field_eq (hg : ContDiff ℝ ∞ G) (x : X) :
    SectionPDE.field (surface G) x =
      vector x (speed (jet G (coordinates x)) (radius x) (x 4) (bX x)) (dt G (coordinates x)) := by
  rw [SectionPDE.field,gradient hg,drift_eq hg]
  simp only [speed,vector,jet,add_smul]
  abel

def value (l : ℝ) (J : Jet) (r t q : ℝ) :=
  let s := 1-r
  let d := drift J r t q
  let m := speed J r t q
  let N := square r t q m J.b
  let c := axial r t q m J.b + l*s*d
  let v := m-c
  (N + l*s*d^2) *
    (laplace J r t + (r+l*s-2)*quadratic J r q r t + (6+l-r-l*s)*d) -
    (quadratic J (square r t q v J.b) (difference r t q v)
      (axial r t q v J.b) (v*t+J.b) + d*(N+l^2*s*d^2-c^2))

theorem vector_sub (x : X) (m b c : ℝ) :
    vector x m b - c • x = vector x (m-c) b := by
  simp only [vector,sub_smul]
  abel

theorem formula (hg : ContDiff ℝ ∞ G) (l : ℝ) (x : X) :
    equation l (lift (surface G)) (embed x) =
      value l (jet G (coordinates x)) (radius x) (x 4) (bX x) := by
  rw [SectionPDE.on_section (smooth hg)]
  dsimp only [SectionPDE.residual]
  rw [field_eq hg,drift_eq hg,vector_square,vector_axial,trace_value hg,hess_value hg,
    vector_sub,hess_value hg,vector_square,vector_diff,vector_axial,vector_t]
  rfl


def gram (b r t q : ℝ) :=
  (r-t^2)*(b^2+4*r) + 4*q*(b*t-q)

theorem det_gram (r t q m b : ℝ) :
    r * square r t q m b - axial r t q m b ^ 2 = gram b r t q := by
  unfold square axial gram
  ring

theorem gram_split (r t q b : ℝ) :
    (r-t^2)*gram b r t q =
      ((r-t^2)*b+2*t*q)^2 + 4*r*((r-t^2)^2-q^2) := by
  unfold gram
  ring

theorem fields (hg : ContDiff ℝ ∞ G) (x : X) :
    let J := jet G (coordinates x)
    let r := radius x
    let q := bX x
    let g := gx (lift (surface G)) (embed x)
    dot g g = square r (x 4) q (speed J r (x 4) q) J.b ∧
      r * dot g g - dot x g ^ 2 = gram J.b r (x 4) q := by
  dsimp only
  rw [(SectionPDE.section_fields (smooth hg) x).1,field_eq hg,vector_square,vector_axial,det_gram]
  exact ⟨rfl,rfl⟩

theorem abs_difference (x : X) : |bX x| ≤ radius x - x 4^2 := by
  rw [radius,normX,bX,abs_le]
  constructor <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3)]

theorem point {r t q : ℝ} (h : |q| ≤ r-t^2) :
    ∃ x : X, radius x = r ∧ x 4 = t ∧ bX x = q := by
  let u := (r-t^2+q)/2
  let v := (r-t^2-q)/2
  have hu : 0 ≤ u := by unfold u; linarith only [(abs_le.mp h).1]
  have hv : 0 ≤ v := by unfold v; linarith only [(abs_le.mp h).2]
  refine ⟨![Real.sqrt u,0,Real.sqrt v,0,t],?_,rfl,?_⟩ <;>
    simp [radius,normX,bX,Real.sq_sqrt hu,Real.sq_sqrt hv] <;> unfold u v <;> ring

theorem equation_iff (hg : ContDiff ℝ ∞ G) (l : ℝ) :
    (∀ x : X, radius x ≤ 1 → surface G x = 0 →
      equation l (lift (surface G)) (embed x) = 0) ↔
    ∀ r t, r ≤ 1 → |G (r,t)| ≤ r-t^2 → value l (jet G (r,t)) r t (G (r,t)) = 0 := by
  constructor
  · intro h r t hr hq
    obtain ⟨x,hx,ht,he⟩ := point hq
    have hc : coordinates x = (r,t) := Prod.ext hx ht
    have hz := h x (hx.trans_le hr) (by rw [surface,hc,he,sub_self])
    rw [formula hg,hc,hx,ht,he] at hz
    exact hz
  · intro h x hx hz
    have he : G (radius x,x 4) = bX x := sub_eq_zero.mp hz
    rw [formula hg,← he]
    exact h _ _ hx (by rw [he]; exact abs_difference x)

end Submission.Lib.CliffordAngular.Angular
