import Submission.Obl.Clifford__displacementSpatialBounds.Cylinder
import Submission.Lib.CliffordDisplacement

/-! # The inverse graphical metric as an elliptic symbol -/
open Set Filter CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordDisplacement (operator slope symbol)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__displacementSpatialBounds.Flow

def squareEval (v : X) : Symb X :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (Dual X) v)

/-- Normalize the spatial symbol so the time coefficient is one. -/
def metric (v : X) : Symb X :=
  (2:ℝ)⁻¹ • ((∑ i : Idx, squareEval (axis i)) - (1+dot v v)⁻¹ • squareEval v)

theorem metric_apply (v : X) (B : Hess X) :
    metric v B = ((∑ i : Idx, B (axis i) (axis i)) - B v v / (1+dot v v))/2 := by
  simp only [metric,smul_apply,sub_apply,
    sum_apply,smul_eq_mul]
  change (2:ℝ)⁻¹ * ((∑ i : Idx, B (axis i) (axis i)) - (1+dot v v)⁻¹ * B v v) = _
  ring

theorem denom_pos (v : X) : 0 < 1 + dot v v := by linarith [dot_nonneg v]

theorem axis_expand (v : X) : ∑ i, v i • axis i = v := by
  ext j
  simp [axis,Finset.sum_apply,Pi.single_apply]

theorem axis_apply (B : Hess X) (v : X) :
    (∑ i, v i * B v (axis i)) = B v v ∧ (∑ i, v i * B (axis i) v) = B v v := by
  have h := congrArg (B v) (axis_expand v)
  have h' := congrArg B (axis_expand v)
  rw [map_sum] at h'
  exact ⟨by simpa [map_sum] using h,by
    simpa [map_smul,sum_apply] using DFunLike.congr_fun h' v⟩

def corrected (v : X) (i : Idx) : X := (1+dot v v) • axis i - v i • v

theorem metric_squares (v : X) (B : Hess X) :
    2 * (1 + dot v v)^2 * metric v B =
      (∑ i, B (corrected v i) (corrected v i)) + B v v := by
  let d := 1 + dot v v
  have h (i : Idx) : B (corrected v i) (corrected v i) =
      d^2 * B (axis i) (axis i) - d * (v i * B (axis i) v) -
      d * (v i * B v (axis i)) + v i * v i * B v v := by
    unfold corrected d
    simp only [map_sub,map_smul,sub_apply,smul_apply,
      smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl (fun i _ => h i),Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,
    (axis_apply B v).1,(axis_apply B v).2,metric_apply]
  change _ = _ + dot v v * B v v + _
  have := denom_pos v
  unfold d
  field_simp
  ring

def pairEval (i j : Idx) : Symb X :=
  (ContinuousLinearMap.apply ℝ ℝ (axis j)).comp (ContinuousLinearMap.apply ℝ (Dual X) (axis i))

theorem eval_expand (v : X) (B : Hess X) :
    (∑ i, ∑ j, v i * v j * B (axis i) (axis j)) = B v v := by
  rw [← (axis_apply B v).2]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_assoc,← Finset.mul_sum]
  have h := congrArg (B (axis i)) (axis_expand v)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  rw [h]

theorem metric_smooth : ContDiff ℝ ∞ metric := by
  have he : squareEval = fun v => ∑ i, ∑ j, (v i * v j) • pairEval i j := by
    ext v B
    simp only [sum_apply,smul_apply,smul_eq_mul]
    exact (eval_expand v B).symm
  have hs : ContDiff ℝ ∞ squareEval := by
    rw [he]
    fun_prop
  have hd : ContDiff ℝ ∞ (fun v : X => 1+dot v v) := by unfold dot; fun_prop
  unfold metric
  exact (contDiff_const (c := (2:ℝ)⁻¹)).smul (contDiff_const.sub ((hd.inv fun x => (denom_pos x).ne').smul hs))

theorem metric_ell (v : X) : Ell (metric v) := by
  have hp := denom_pos v
  have hd : 0 < 2 * (1+dot v v)^2 := by positivity
  constructor
  · intro B hb
    apply nonpos_of_mul_nonpos_right _ hd
    rw [metric_squares]
    exact add_nonpos (Finset.sum_nonpos fun _ _ => hb _) (hb _)
  intro z hz
  apply pos_of_mul_pos_right _ hd.le
  rw [metric_squares]
  simp only [ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul,← sq]
  have h : 0 ≤ ∑ i, z (corrected v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_contra! hnp
  have h0 : z v = 0 := by nlinarith
  have hsum : ∑ i, z (corrected v i) ^ 2 = 0 := by nlinarith
  have hv (i : Idx) : z (axis i) = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp
      hsum i (Finset.mem_univ i)
    simpa [corrected,map_sub,map_smul,h0,hp.ne'] using hi
  apply hz
  ext w
  rw [← axis_expand w,map_sum]
  simp [hv]

theorem metric_form (v : X) (B : Hess X) :
    (∑ i : Idx, ∑ j : Idx, symbol v (some i) (some j) * B (axis i) (axis j)) =
      2 * metric v B := by
  rw [metric_apply,← eval_expand v B]
  simp only [symbol,Matrix.of_apply,sub_mul,ite_mul,one_mul,zero_mul,
    Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,div_mul_eq_mul_div,
    ← Finset.sum_div]
  ring

theorem cut_dir_dir {U : Profile} (hU : ContDiff ℝ ∞ U) (x v w : X) (s : ℝ) :
    dd (cut U s) x v w = dir (v,0) (dir (w,0) U) (x,s) := by
  have he : dir w (cut U s) = cut (dir (w,0) U) s :=
    funext fun _ => cut_dir hU.contDiffAt w
  rw [← dir_dir (cut_sm (hU.contDiffAt (x := (x,s)))) v w,he]
  exact cut_dir (dir_smooth hU.contDiffAt _) _

theorem operator_heat {U : Profile} (hU : ContDiff ℝ ∞ U) (x : X) (s : ℝ) (i : Idx) :
    operator i U U (x,s) =
      2 * (metric (Submission.Lib.CliffordDisplacement.slope i U (x,s)) (dd (cut U s) x) +
        dt U (x,s)) := by
  rw [operator,Submission.Lib.CliffordCollarForm.op,mul_add,← metric_form]
  apply congrArg (· + 2 * ds U (x,s))
  simp only [Fintype.sum_option,cut_dir_dir hU]
  simp [symbol,Submission.Lib.CliffordSamples.basis,space]

end Submission.Obl.Clifford__displacementSpatialBounds.Flow
