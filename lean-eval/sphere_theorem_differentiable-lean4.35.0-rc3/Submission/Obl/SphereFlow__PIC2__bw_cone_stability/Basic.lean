import Submission.Obl.SphereFlow__PIC2__bw_deform_algebra
import Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds
import Submission.Obl.SphereFlow__PIC2__bw_active_constraints_euler

open scoped BigOperators Topology

namespace Submission.Obl.SphereFlow__PIC2__bw_cone_stability

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step (Tensor Alg round scal alg_round scal_smul)
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
open Submission.Obl.SphereFlow__PIC2__bw_deform_algebra
open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin (PIC test IsFrame Frame)
open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder (form dot)

noncomputable section

variable {n : ℕ}

def gap (p : ℝ) (R : Tensor n) (v : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, ric R i j * v i * v j) - p * scal R / (n : ℝ) * (∑ i, v i * v i)

def Pinch (p : ℝ) (R : Tensor n) : Prop :=
  ∀ v : Fin n → ℝ, p * scal R / (n : ℝ) * (∑ i, v i * v i) ≤
    ∑ i, ∑ j, ric R i j * v i * v j

def Cone (a b p : ℝ) : Set (Tensor n) :=
  {R | ∃ S, PIC S ∧ Pinch p S ∧ R = deformation a b S}

lemma scalar_bounds (hn : 4 ≤ n) {R : Tensor n} (hR : PIC R) :
    0 ≤ scal R ∧ ∀ u v : Fin n → ℝ, dot u u = 1 → dot v v = 1 → dot u v = 0 →
      form R u v u v ≤ scal R := by
  have hsec := SphereFlow__PIC2__strict_pic2_margin.sectional_nonneg_orthonormal hn hR
  have h := Submission.SphereFlow.PIC2.nonneg_sectional_trace_bounds n (by omega) R hR.1
    (by simpa only [SphereFlow__PIC2__shifted_pinching_remainder.form_apply,
      SphereFlow__PIC2__shifted_pinching_remainder.dot_apply] using hsec)
  refine ⟨h.1, ?_⟩
  simpa only [SphereFlow__PIC2__shifted_pinching_remainder.form_apply,
    SphereFlow__PIC2__shifted_pinching_remainder.dot_apply, scal] using h.2.1

lemma isClosed_pic : IsClosed {R : Tensor n | PIC R} := by
  simp only [PIC, SphereFlow__PIC2__shifted_pinching_remainder.Algebraic,
    Set.ofPred_and, Set.ofPred_forall]
  repeat' apply IsClosed.inter
  all_goals
    repeat' (apply isClosed_iInter; intro)
    first
    | apply isClosed_eq <;> fun_prop
    | apply isClosed_le continuous_const
      simp only [test, SphereFlow__PIC2__shifted_pinching_remainder.form_apply]
      fun_prop

lemma compact_scalar_section (hn : 4 ≤ n) (M : ℝ) :
    IsCompact {R : Tensor n | PIC R ∧ scal R ≤ M} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_pic.inter (isClosed_le continuous_scal continuous_const)
  · apply (SphereFlow__PIC2__shifted_pinching_remainder.bounded_of_sectional_bounds n 0 M).subset
    intro R hR
    refine ⟨hR.1.1, ?_⟩
    intro u v hu hv huv
    exact ⟨SphereFlow__PIC2__strict_pic2_margin.sectional_nonneg_orthonormal hn hR.1 u v hu hv huv,
      ((scalar_bounds hn hR.1).2 u v hu hv huv).trans hR.2⟩

lemma gap_smul_vec (p : ℝ) (R : Tensor n) (c : ℝ) (v : Fin n → ℝ) :
    gap p R (c • v) = c ^ 2 * gap p R v := by
  have hq : (∑ i, ∑ j, ric R i j * (c * v i) * (c * v j)) =
      c ^ 2 * (∑ i, ∑ j, ric R i j * v i * v j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hv : (∑ i, (c * v i) * (c * v i)) = c ^ 2 * (∑ i, v i * v i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [gap, Pi.smul_apply, smul_eq_mul, hq, hv]
  ring

lemma pinch_of_unit (p : ℝ) (R : Tensor n)
    (h : ∀ v : Fin n → ℝ, (∑ i, v i * v i) = 1 → 0 ≤ gap p R v) : Pinch p R := by
  intro v
  apply sub_nonneg.mp
  change 0 ≤ gap p R v
  by_cases hv : dot v v = 0
  · rw [SphereFlow__PIC2__shifted_pinching_remainder.dot_self_zero hv]
    simp [gap]
  have hvpos : 0 < dot v v :=
    (SphereFlow__PIC2__shifted_pinching_remainder.dot_self_nonneg v).lt_of_ne' hv
  let c : ℝ := (Real.sqrt (dot v v))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hvpos)
  have he : c ^ 2 * dot v v = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hvpos.le, inv_mul_cancel₀ hvpos.ne']
  have hu : (∑ i, (c • v) i * (c • v) i) = 1 := by
    change dot (c • v) (c • v) = 1
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, sq, mul_assoc] using he
  have hh := h (c • v) hu
  rw [gap_smul_vec] at hh
  exact nonneg_of_mul_nonneg_right hh (sq_pos_of_pos hc)

lemma denom_pos (hn : 4 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < 1 + 2 * ((n : ℝ) - 1) * a ∧ 0 < 1 + ((n : ℝ) - 2) * b := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  constructor <;> nlinarith

end
end Submission.Obl.SphereFlow__PIC2__bw_cone_stability
