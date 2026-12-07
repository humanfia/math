-- Adapted from this LOT tree, o060 at f6e9829, TransverseGraph.lean.
-- Adapted from this LOT tree, o058/x0147 at 45f5aa8, TransverseGraph.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombIndex
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.GaugeCutoffSpace

/-! Uniform graph estimates on the hyperplane orthogonal to a smooth phase.
The loss in the reference operator is its single component along the
projected phase. -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex.CoulombGap

open Module GaugeInertia
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- On an invariant test space, removing one smooth phase costs at most
its graph norm divided by a lower bound on its projected norm. -/
theorem transverse_graph_bound (D A : End ℝ V) (hd : D.IsSymmetric) (ψ : V)
    (K T : Submodule ℝ V) [FiniteDimensional ℝ K] [FiniteDimensional ℝ T]
    (inv : ∀ v ∈ K, D v ∈ K)
    (slice : ∀ v, v ∈ T ↔ v ∈ K ∧ ⟪v,ψ⟫ = 0)
    {M m : ℝ} (bounded : ∀ v, ‖A v-D v‖ ≤ M*‖v‖)
    (hm : 0 < m) (lower : m ≤ ‖K.starProjection ψ‖) (v : T) :
    ‖D v‖ ≤ ‖compression A T v‖ + (M+‖D ψ‖/m)*‖v‖ := by
  let q := K.starProjection ψ
  have pos : 0 < ‖q‖ := hm.trans_le lower
  have innerq (z : V) (hz : z ∈ K) : ⟪z,q⟫ = ⟪z,ψ⟫ := by
    change ⟪z,K.starProjection ψ⟫ = _
    rw [← K.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hz]
  have inK := inv _ ((slice _).mp v.property).1
  let t := ⟪D v,q⟫ / ‖q‖^2
  have proj : T.starProjection (D v) = D v-t • q := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · apply (slice _).mpr
      have mem := K.sub_mem inK (K.smul_mem t (K.starProjection_apply_mem ψ))
      refine ⟨mem,?_⟩
      rw [← innerq _ mem,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero _ pos.ne')).symm
    intro w hw
    rw [sub_sub_cancel,real_inner_smul_left,real_inner_comm w q,innerq _ ((slice _).mp hw).1,
      ((slice _).mp hw).2,mul_zero]
  have loss : ‖t • q‖ ≤ (‖D ψ‖/m)*‖v‖ := calc
    _ = |⟪D v,ψ⟫|/‖q‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      dsimp only [t]
      rw [abs_div,abs_of_nonneg (sq_nonneg ‖q‖),innerq _ inK]
      field_simp
    _ = |⟪(v:V),D ψ⟫|/‖q‖ := by rw [hd]
    _ ≤ (‖(v:V)‖*‖D ψ‖)/m := div_le_div₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (abs_real_inner_le_norm ..) hm lower
    _ = _ := by change _ = (‖D ψ‖/m)*‖(v:V)‖; ring
  have discrepancy := T.norm_starProjection_apply_le (D v-A v)
  rw [map_sub,norm_sub_rev (D v) (A v)] at discrepancy
  have dv := norm_le_norm_sub_add (T.starProjection (D v)) (T.starProjection (A v))
  have full := norm_le_norm_sub_add (D v) (t • q)
  rw [← proj] at full
  change ‖D v‖ ≤ ‖T.starProjection (A v)‖ + (M+‖D ψ‖/m)*‖(v:V)‖
  change ‖t • q‖ ≤ (‖D ψ‖/m)*‖(v:V)‖ at loss
  rw [add_mul]
  linarith only [full,loss,dv,discrepancy,bounded (v:V)]

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex.CoulombGap
