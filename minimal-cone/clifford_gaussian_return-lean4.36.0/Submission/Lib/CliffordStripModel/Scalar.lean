import Submission.Lib.CliffordStripModel.Cofactors

/-! # Formula for the triangle scalar in strip coordinates

One can work entirely on a closed strip without any sign condition
on the slope of either projection onto a graph.
-/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle.Cylinder hiding D normal
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStripModel
namespace Scalar

variable {A : Shape}

theorem derivative (ha : ContDiff ℝ ∞ A) (z : Pair) :
    dr (D A) z = -z.2*A z^2 - 2*z.1*A z*dr (T A) z ∧
    dt (D A) z = 1+z.1*A z^2 - 2*z.1*A z*dt (T A) z := by
  have h := (ha.differentiable (by simp) z).hasFDerivAt
  have ht := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).fun_mul h
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).fun_mul
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fun_mul (h.pow 2)).const_sub 1)
  delta dr dt T D
  rw [ht.fderiv, hd.fderiv]
  constructor <;> norm_num <;> ring

theorem covectors {r : ℝ} (hr : 0 < r) (ha : ContDiff ℝ ∞ A) (q : ℝ) :
    let z := (r,q)
    let a := jet (T A) z
    let b := jet (D A) z
    detN a b = scaleN (1+r*A z^2) (normal A z) ∧
    cross (detN a b) (project A z) = ⟨1,a.a,b.a⟩ := by
  obtain ⟨hu,hv⟩ := derivative ha (r,q)
  have h0 : 1+r*A (r,q)^2 ≠ 0 := by positivity
  simp only [detN,jet,hu,hv,scaleN,normal,project,cross,Coeff.mk.injEq]
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> field_simp <;> ring

theorem hess {f : Shape} (hf : ContDiff ℝ ∞ f) (p v w : Pair) :
    fderiv ℝ (fderiv ℝ f) p v w =
      fderiv ℝ (fun x => fderiv ℝ f x w) p v := by
  have h := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt
  rw [(h.clm_apply (hasFDerivAt_const w p)).fderiv]
  simp

theorem bend_eq (ha : ContDiff ℝ ∞ A) (p : Pair) :
    curv A p = bend (normal A p) (jet (T A) p) (jet (D A) p) := by
  have ht : ContDiff ℝ ∞ (T A) := contDiff_snd.mul ha
  have hd : ContDiff ℝ ∞ (D A) := contDiff_snd.mul
    (contDiff_const.sub (contDiff_fst.mul (ha.pow 2)))
  delta curv bend jet dr dt
  simp only [add_apply,smul_apply,smul_eq_mul,hess ht,hess hd,Curv.mk.injEq]
  exact ⟨trivial,by ring,trivial⟩

theorem graph_scalar (l : ℝ) {r : ℝ} (hr : 0 < r) (ha : ContDiff ℝ ∞ A) (q : ℝ) :
    graph l r (jet (T A) (r,q)) (jet (D A) (r,q)) =
      (1+r*A (r,q)^2)^3 * scalar l A (r,q) := by
  obtain ⟨hn,hp⟩ := covectors hr ha q
  rw [graph_eq _ _ _ _ _ _ _ hn hp,← bend_eq ha]
  rfl


def pull (f : Shape) (x : Pair) := f (x.1,x.1*x.2)

theorem jet_pull {f : Shape} (hf : ContDiff ℝ ∞ f) (r z : ℝ) :
    jet (pull f) (r,z) = radialPull r z (jet f (r,r*z)) := by
  have hq : ContDiffAt ℝ ∞ (fun x : Pair => x.1*x.2) (r,z) := by fun_prop
  delta pull
  rw [jet_comp hf.contDiffAt contDiffAt_fst hq,jet_fst,jet_pair_mul]
  rfl

theorem shape_regular (ha : ContDiff ℝ ∞ A) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    ContDiffAt ℝ ∞ (Submission.Lib.CliffordTriangle.Triangle.shape A) (r,z) :=
  (contDiffAt_fst.sqrt hr.ne').mul
    (ha.contDiffAt.comp (r,z) (contDiffAt_fst.prodMk (contDiffAt_fst.mul contDiffAt_snd)))

open Submission.Lib.CliffordTriangle.Triangle (shape jet_diff)

theorem coords {a : ℝ} (ha : 0 < a) (hA : ContDiff ℝ ∞ A) (z : ℝ) :
    let p := jet (shape A) (a^2,z)
    jet (pull (T A)) (a^2,z) = prod (rootJet a) (latitude z p) ∧
    jet (pull (D A)) (a^2,z) = prod (ac a) (block z p) := by
  have h0 : 0 < a^2 := by positivity
  have hs := shape_regular hA h0 z
  have hc : ContDiffAt ℝ ∞ rootCoord (a^2,z) := contDiffAt_fst.sqrt h0.ne'
  have ht : pull (T A) =ᶠ[𝓝 (a^2,z)] fun x => rootCoord x * (x.2 * shape A x) := by
    filter_upwards [continuousAt_fst (p := (a^2,z)) (Ioi_mem_nhds h0)] with x hx
    have he := Real.sq_sqrt (le_of_lt (show 0 < x.1 from hx))
    delta pull T shape rootCoord
    dsimp only
    linear_combination -x.2*A (x.1,x.1*x.2)*he
  have hd : pull (D A) =ᶠ[𝓝 (a^2,z)] fun x => x.1 * (x.2 * (1-shape A x*shape A x)) := by
    filter_upwards [continuousAt_fst (p := (a^2,z)) (Ioi_mem_nhds h0)] with x hx
    have he := Real.sq_sqrt (le_of_lt (show 0 < x.1 from hx))
    delta pull D shape
    dsimp only
    linear_combination x.1*x.2*A (x.1,x.1*x.2)^2*he
  constructor
  · rw [jet_congr ht,jet_prod hc (contDiffAt_snd.mul hs),jet_prod contDiffAt_snd hs,
      jet_root ha,jet_snd]
    rfl
  · have hh := contDiffAt_const (c := (1 : ℝ)) |>.sub (hs.mul hs)
    rw [jet_congr hd,jet_prod contDiffAt_fst (contDiffAt_snd.mul hh),
      jet_prod contDiffAt_snd hh,jet_diff,jet_prod hs hs,jet_snd,jet_fst]
    rfl

theorem formula_sq (l : ℝ) {a : ℝ} (ha : 0 < a) (hA : ContDiff ℝ ∞ A) (z : ℝ) :
    Submission.Lib.CliffordTriangle.Triangle.op l (a^2) z (jet (shape A) (a^2,z)) =
      a*(1+a^2*A (a^2,a^2*z)^2)^3 * scalar l A (a^2,a^2*z) := by
  obtain ⟨ht,hd⟩ := coords ha hA z
  have hT : ContDiff ℝ ∞ (T A) := contDiff_snd.mul hA
  have hD : ContDiff ℝ ∞ (D A) := contDiff_snd.mul
    (contDiff_const.sub (contDiff_fst.mul (hA.pow 2)))
  rw [jet_pull hT] at ht
  rw [jet_pull hD] at hd
  have he := graph_pull l (a^2) z (jet (T A) (a^2,a^2*z)) (jet (D A) (a^2,a^2*z))
  rw [ht,hd,graph_angular _ _ ha.ne',graph_scalar l (by positivity) hA] at he
  delta Submission.Lib.CliffordTriangle.Triangle.op
  apply mul_left_cancel₀ (pow_ne_zero 5 ha.ne')
  rw [he]
  ring

theorem formula (l : ℝ) {r : ℝ} (hr : 0 < r) (hA : ContDiff ℝ ∞ A) (z : ℝ) :
    Submission.Lib.CliffordTriangle.Triangle.op l r z (jet (shape A) (r,z)) =
      √r*(1+r*A (r,r*z)^2)^3 * scalar l A (r,r*z) := by
  simpa only [Real.sq_sqrt hr.le] using formula_sq l (Real.sqrt_pos.mpr hr) hA z

theorem iff_equation (l : ℝ) (hA : ContDiff ℝ ∞ A) :
    Triangle l A ↔ Submission.Lib.CliffordTriangle.Triangle.Equation l A := by
  constructor
  · intro ht r z hr hr' hz
    rw [formula l hr hA, ht r (r*z) hr hr' (by
      rw [abs_mul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le hz),mul_zero]
  · intro ht r q hr hr' hq
    have hz : |q/r| ≤ 1 := by rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]; exact hq
    have he := ht r (q/r) hr hr' hz
    rw [formula l hr hA,mul_div_cancel₀ _ hr.ne'] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)

end Scalar
end Submission.Lib.CliffordStripModel
