import Submission.Obl.Clifford__collarJetBounds.CollarMax.Contact
import Submission.Obl.Clifford__collarJetBounds.CollarMax.Coords
import Submission.Lib.CliffordJacobi.Linear

/-! # Frozen operator applied to energies and barriers -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordSamples Filter Set
open scoped Topology ContDiff

set_option autoImplicit false
noncomputable section
open Submission.Lib.CliffordCollarForm
namespace Submission.Obl.Clifford__collarJetBounds.CollarMax
open Submission.Lib
open Submission.Obl.Clifford__collarJetBounds.Collar
variable {V F G : Profile} {p : Point} {n : ℕ} {A : Form} {b : ℝ}


theorem op_add_smul (hf : ContDiffAt ℝ ∞ F p) (hg : ContDiffAt ℝ ∞ G p)
    (t : ℝ) : op A b (F + t • G) p = op A b F p + t * op A b G p := by
  have hd := dir_add_smul (v := timeDir) (hf.differentiableAt (by simp))
    (hg.differentiableAt (by simp)) t
  change ds (F + t • G) p = ds F p + t * ds G p at hd
  delta op
  simp only [dir2_add_smul hf hg,hd,mul_add,Finset.sum_add_distrib,
    Finset.mul_sum,mul_left_comm]
  ring

theorem op_add (hf : ContDiffAt ℝ ∞ F p) (hg : ContDiffAt ℝ ∞ G p) :
    op A b (F + G) p = op A b F p + op A b G p := by
  simpa using op_add_smul (A := A) (b := b) hf hg 1

theorem op_const (c : ℝ) : op A b (fun _ => c) p = 0 := by
  delta op dir ds
  simp

theorem op_sum {α : Type} {s : Finset α} {f : α → Profile}
    (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) p) :
    op A b (fun y => ∑ i ∈ s, f i y) p = ∑ i ∈ s, op A b (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [op_const]
  | @insert i s hi ih =>
    have h : ∀ j ∈ s, ContDiffAt ℝ ∞ (f j) p := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [← ih h]
    exact op_add (hf i (Finset.mem_insert_self _ _)) (ContDiffAt.sum h)

theorem op_sq (hf : ContDiffAt ℝ ∞ F p) :
    op A b (fun z => F z ^ 2) p = 2 * (F p * op A b F p + gradSq A F p) := by
  have hd (u v : Point) : dir u (dir v (fun z => F z * F z)) p =
      2 * (F p * dir u (dir v F) p + dir u F p * dir v F p) := by
    rw [dir_dir (hf.mul hf),dir_dir hf]
    change CliffordElliptic.dd (fun z => F z * F z) p u v = _
    rw [CliffordElliptic.dd_mul hf hf]
    simp only [add_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,smul_eq_mul,dir,CliffordElliptic.dd]
    ring
  have ht : ds (fun z => F z * F z) p = 2 * (F p * ds F p) := by
    have h := hf.differentiableAt (by simp)
    delta ds
    rw [fderiv_fun_mul h h]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  delta op gradSq quad
  simp only [sq,ht,hd]
  rw [mul_add,mul_add]
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc,mul_left_comm]
  ring

theorem op_energy (h : ContDiffAt ℝ ∞ V p) (n : ℕ) :
    op A b (energy n V) p =
      2 * ((∑ w ∈ words n, partials V w p * op A b (partials V w) p) +
        ∑ w ∈ words n, gradSq A (partials V w) p) := by
  have he (w : Word) (_ : w ∈ words n) :
      ContDiffAt ℝ ∞ (fun z => partials V w z ^ 2) p := (smooth_word h w).pow 2
  rw [show energy n V = (fun _ => 1) + (fun z => ∑ w ∈ words n, partials V w z ^ 2)
    from rfl,op_add contDiffAt_const (ContDiffAt.sum he),op_const,zero_add,op_sum he]
  simp only [op_sq (smooth_word h _),mul_add,Finset.sum_add_distrib,Finset.mul_sum]

def shift (x : X) (i : Idx) : Profile := fun q => q.1 i - x i

theorem op_affine (L : Point →L[ℝ] ℝ) (c : ℝ) :
    op A b (fun q => L q - c) p = b * L timeDir := by
  have hd : fderiv ℝ (fun q => L q - c) = fun _ => L :=
    funext fun _ => (L.hasFDerivAt.sub_const c).fderiv
  delta op dir ds
  rw [hd]
  simp [timeDir]

theorem grad_shift (x : X) (i : Idx) :
    gradSq A (shift x i) p = A (some i) (some i) := by
  have hd (j : I) : dir (basis j) (shift x i) p = if j = some i then 1 else 0 := by
    change fderiv ℝ (fun q => coord i q - x i) p (basis j) = _
    rw [((coord i).hasFDerivAt.sub_const (x i)).fderiv]
    cases j with
    | none => simp [coord,basis,timeDir]
    | some j =>
      change axis j i = _
      delta axis
      simp [Pi.single_apply,eq_comm]
  delta gradSq quad
  simp only [hd,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem op_penalty (x : X) (a d : ℝ) :
    op A b (penalty x a d) p = b * d - 2 * a * (∑ i : Idx, A (some i) (some i)) := by
  let L : Point →L[ℝ] ℝ := d • ContinuousLinearMap.snd ℝ X ℝ
  have hf (i : Idx) : ContDiffAt ℝ ∞ (shift x i) p := by delta shift; fun_prop
  have hd (i : Idx) (_ : i ∈ Finset.univ) :
      ContDiffAt ℝ ∞ (fun y => shift x i y ^ 2) p := (hf i).pow 2
  have hz (i : Idx) : op A b (shift x i) p = 0 := by
    change op A b (fun q => coord i q - x i) p = _
    rw [op_affine]
    simp [coord,timeDir]
  have he : penalty x a d = (fun q => L q - 0) +
      (-a) • (fun y => ∑ i : Idx, shift x i y ^ 2) := by
    funext q
    delta penalty dot shift
    simp [L,sq,sub_eq_add_neg]
  rw [he,op_add_smul (L.contDiff.contDiffAt.sub contDiffAt_const) (ContDiffAt.sum hd),
    op_affine,op_sum hd]
  simp only [op_sq (hf _),hz,grad_shift,mul_zero,zero_add,← Finset.mul_sum]
  change b * (d * 1) + _ = _
  ring

end Submission.Obl.Clifford__collarJetBounds.CollarMax
