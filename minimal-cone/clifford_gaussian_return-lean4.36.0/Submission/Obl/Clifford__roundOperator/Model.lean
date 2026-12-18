import Submission.Obl.Clifford__roundOperator.Algebra
import Submission.Lib.CliffordRotations.RotationIBP

/-! A family of level functions in the ambient space, expressed using angular derivatives. -/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
  Submission.Lib.CliffordReturn Submission.Lib.CliffordRound
  Submission.Lib.CliffordSobolev
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Submission.Obl.Clifford__roundOperator

variable {k : ℕ}
abbrev Ix (k : ℕ) := Fin 5 ⊕ Fin k

structure Model (k : ℕ) where
  F : W k → ℝ
  R : W k → ℝ
  P : W k → Pt k
  γ : Pt k × ℝ → W k
  D : W k → ℝ
  t : ℝ

namespace Model
variable (M : Model k)

def reg (x : W k) :=
  ContDiffAt ℝ ∞ M.F x ∧ ContDiffAt ℝ ∞ M.R x ∧ ContDiffAt ℝ ∞ M.P x ∧
    ContDiffAt ℝ ∞ M.D x

def Good (x : W k) := (∀ᶠ y in 𝓝 x, M.reg y ∧ M.P y ∈ shell k)

def field (u : Fn k) (x : W k) := M.F x + M.R x * u (M.P x)

def L (i : Spin k) (x : W k) : Cov (Ix k) :=
  M.P x i.1 • (ContinuousLinearMap.proj i.2).comp (fderiv ℝ M.P x)

def row (i : Spin k) (x : W k) := M.R x • vec (M.L i x)

def slope (x : W k) (c : ℝ) (z : E (Spin k)) :=
  grad M.F x + c • grad M.R x + ∑ j, z j • M.row j x

def lower (x : W k) (c : ℝ) (z : E (Spin k)) : Endo (Ix k) :=
  fderiv ℝ (grad M.F) x +
    (c • fderiv ℝ (grad M.R) x + rank (grad M.R x) (∑ i, z i • M.L i x)) +
    ∑ j, z j • fderiv ℝ (M.row j) x

def main (x : W k) (c : ℝ) (z : E (Spin k)) :=
  symb (M.slope x c z) (M.R x) (fun i => M.L i x)

variable {M} {u : Fn k} {x : W k} {p : Pt k}

theorem proj_id (hp : p ∈ shell k) : Angular.proj p = p := by
  simp [Angular.proj,show dot p p = 1 from hp]

theorem diff_proj (hp : p ∈ shell k) (hu : Smooth u) (v : Pt k) :
    fderiv ℝ (u ∘ Angular.proj) p v =
      ∑ i : Spin k, rot i u p * (p i.1 * v i.2) := by
  have h : dot p p = 1 := hp
  have hd : DifferentiableAt ℝ u (Angular.proj p) := by
    rw [proj_id hp]
    exact (hu p hp).differentiableAt (by simp)
  rw [fderiv_comp p hd ((Angular.proj_smooth (h ▸ zero_lt_one : 0 < dot p p)).differentiableAt
    (by simp)), ContinuousLinearMap.comp_apply,Fintype.sum_prod_type_right]
  conv => lhs; rw [← expand v,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change fderiv ℝ u (Angular.proj p) (fderiv ℝ Angular.proj p (v j • Angular.basisDir j)) = _
  rw [map_smul, Angular.dproj_turn (show 0 < dot p p by rw [h]; norm_num),h,
    proj_id hp,map_smul,map_sum,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,smul_eq_mul, div_one]
    change v j * (p i * rot (i,j) u p) = _
    dsimp only
    ring

theorem pull (hx : M.Good x) (hu : Smooth u) :
    HasFDerivAt (u ∘ M.P) (∑ i, rot i u (M.P x) • M.L i x) x := by
  have h := hx.self_of_nhds
  have hp := h.2
  have he : u ∘ M.P =ᶠ[𝓝 x] (u ∘ Angular.proj) ∘ M.P := by
    filter_upwards [hx] with y hy
    simp only [Function.comp_apply,proj_id hy.2]
  have hs := Angular.proj_smooth (show 0 < dot (M.P x) (M.P x) by
    rw [show dot (M.P x) (M.P x) = 1 from hp]; norm_num)
  have hd := ((hu _ (Angular.proj_mem (show 0 < dot (M.P x) (M.P x) by
    rw [show dot (M.P x) (M.P x) = 1 from hp]; norm_num))).comp _ hs).differentiableAt (by simp)
  have hd' := hd.hasFDerivAt.comp x (h.1.2.2.1.differentiableAt (by simp)).hasFDerivAt
  refine (show _ = (∑ i, rot i u (M.P x) • M.L i x) from ?_) ▸
    hd'.congr_of_eventuallyEq he
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply,diff_proj hp hu,sum_apply]
  rfl

theorem smooth_vec {ι : Type} [Fintype ι] [DecidableEq ι] :
    ContDiff ℝ ∞ (vec (ι := ι)) :=
  (vec (ι := ι)).toContinuousLinearMap.contDiff

theorem smooth_grad {ι : Type} [Fintype ι] [DecidableEq ι] {f : E ι → ℝ} {y : E ι}
    (hf : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (grad f) y :=
  (smooth_vec (ι := ι)).contDiffAt.comp y (deriv_smooth hf)

theorem reg.smoothL (h : M.reg x) (i : Spin k) : ContDiffAt ℝ ∞ (M.L i) x := by
  exact (contDiffAt_pi.mp h.2.2.1 i.1).smul
    (contDiffAt_const.clm_comp (deriv_smooth h.2.2.1))

theorem reg.smoothRow (h : M.reg x) (i : Spin k) : ContDiffAt ℝ ∞ (M.row i) x :=
  h.2.1.smul ((smooth_vec (ι := Ix k)).contDiffAt.comp x (h.smoothL i))

theorem grad_field (hx : M.Good x) (hu : Smooth u) :
    grad (M.field u) x = M.slope x (u (M.P x)) (fun j => rot j u (M.P x)) := by
  have h := hx.self_of_nhds.1
  have hd := (h.1.differentiableAt (by simp)).hasFDerivAt.fun_add
    (((h.2.1.differentiableAt (by simp)).hasFDerivAt).fun_mul (pull hx hu))
  change vec (fderiv ℝ (M.field u) x) = _
  rw [show fderiv ℝ (M.field u) x = _ from hd.fderiv]
  simp only [slope,row, map_add,map_smul,map_sum,Finset.smul_sum,Function.comp_apply]
  rw [add_comm (∑ _, _), ← add_assoc]
  congr 1
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem hess_field (hx : M.Good x) (hu : Smooth u) :
    fderiv ℝ (grad (M.field u)) x =
      M.lower x (u (M.P x)) (fun j => rot j u (M.P x)) +
      ∑ j, rank (M.row j x) (∑ i, rot i (rot j u) (M.P x) • M.L i x) := by
  have h := hx.self_of_nhds.1
  have he : grad (M.field u) =ᶠ[𝓝 x] fun y =>
      grad M.F y + u (M.P y) • grad M.R y +
      ∑ j, rot j u (M.P y) • M.row j y := by
    filter_upwards [hx.eventually_nhds] with y hy using grad_field hy hu
  have hd := ((grad_diff h.1).hasFDerivAt.fun_add
    ((pull hx hu).fun_smul (grad_diff h.2.1).hasFDerivAt)).fun_add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (pull hx (Angular.smooth.rot hu j)).fun_smul
          ((h.smoothRow j).differentiableAt (by simp)).hasFDerivAt)
  rw [he.fderiv_eq.trans hd.fderiv, Finset.sum_add_distrib, ← add_assoc]
  rfl

theorem curvature_field (hx : M.Good x) (hu : Smooth u) :
    curvature (M.field u) x =
      let c := u (M.P x)
      let z := fun j => rot j u (M.P x)
      (∑ i, ∑ j, M.main x c z i j * rot i (rot j u) (M.P x)) +
        pair (M.slope x c z) (M.lower x c z) := by
  change pair (grad (M.field u) x) (fderiv ℝ (grad (M.field u)) x) = _
  rw [grad_field hx hu,hess_field hx hu,map_add,add_comm]
  simp only [map_sum,map_smul,smul_eq_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

