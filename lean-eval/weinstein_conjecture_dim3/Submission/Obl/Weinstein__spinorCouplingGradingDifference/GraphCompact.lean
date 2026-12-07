-- Adapted from o008/x0023, cdadef8, Submission/Obl/Weinstein__fixedDegreeCriticalFamily/GraphCompact.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.GraphHilbert
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-! # Compact graph embedding from estimates on kernels of finite samples -/

noncomputable section

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.GraphHilbert

open UniformSpace Set Metric
open scoped Topology RealInnerProductSpace

variable {D W H : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- The closure of a finite-codimension subspace of a dense domain also has
finite codimension. The samples cutting out the original subspace may be algebraic. -/
theorem finite_orthogonal_closure (j : D →ₗ[ℝ] W) (hd : DenseRange j)
    (N : Submodule ℝ D) [FiniteDimensional ℝ (D ⧸ N)] :
    FiniteDimensional ℝ (N.map j).topologicalClosureᗮ := by
  let K := (N.map j).topologicalClosure
  have hclosed : IsClosed (K : Set W) := (N.map j).isClosed_topologicalClosure
  let : CompleteSpace K := hclosed.completeSpace_coe
  let P := Kᗮ.orthogonalProjectionOnto
  let F := P.toLinearMap.comp j
  have hker : N ≤ F.ker := by
    intro v hv
    apply Subtype.ext
    change Kᗮ.starProjection (j v) = 0
    rw [Submodule.starProjection_orthogonal_val, K.starProjection_eq_self_iff.mpr
      ((N.map j).le_topologicalClosure ⟨v,hv,rfl⟩),sub_self]
  let G := N.liftQ F hker
  have hP : Function.Surjective P := fun w => ⟨w, Kᗮ.orthogonalProjectionOnto_mem_subspace_eq_self w⟩
  have hr : DenseRange F := hP.denseRange.comp hd P.continuous
  have hsur : Function.Surjective G := by
    intro w
    apply G.range.isClosed_of_finiteDimensional.closure_subset
    rw [show (G.range : Set _) = Set.range F from congrArg SetLike.coe (N.range_liftQ F hker)]
    exact hr w
  exact FiniteDimensional.of_surjective G hsur

/-- A bounded operator is compact if on dense test vectors its norm is
arbitrarily small relative to the domain norm after finitely many linear constraints. -/
theorem compact_of_finite_codimension (j : D →ₗ[ℝ] W) (hd : DenseRange j)
    (T : W →L[ℝ] H) (hs : ∀ ε > (0 : ℝ), ∃ N : Submodule ℝ D,
      FiniteDimensional ℝ (D ⧸ N) ∧ ∀ v ∈ N, ‖T (j v)‖ ≤ ε*‖j v‖) :
    IsCompactOperator T := by
  let S := {U : W →L[ℝ] H | IsCompactOperator U}
  have hc : IsClosed S := isClosed_setOfPred_isCompactOperator
  apply hc.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨N,hn,small⟩ := hs (ε/2) (half_pos he)
  let : FiniteDimensional ℝ (D ⧸ N) := hn
  let K := (N.map j).topologicalClosure
  have hcK : IsClosed (K : Set W) := (N.map j).isClosed_topologicalClosure
  let : CompleteSpace K := hcK.completeSpace_coe
  let : FiniteDimensional ℝ Kᗮ := finite_orthogonal_closure j hd N
  have hsmall : ∀ w ∈ K, ‖T w‖ ≤ (ε/2)*‖w‖ := by
    apply closure_minimal _ (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm))
    rintro _ ⟨v,hv,rfl⟩
    exact small v hv
  let P := Kᗮ.orthogonalProjectionOnto
  let U := (T.comp Kᗮ.subtypeL).comp P
  have hU : IsCompactOperator U := (isCompactOperator_of_locallyCompactSpace_dom P).clm_comp (T.comp Kᗮ.subtypeL)
  refine ⟨U,hU,?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply ContinuousLinearMap.opNorm_le_bound _ (half_pos he).le
  intro w
  change ‖T w - T (Kᗮ.starProjection w)‖ ≤ _
  rw [← T.map_sub,Submodule.starProjection_orthogonal_val,sub_sub_cancel]
  exact (hsmall _ (K.starProjection_apply_mem w)).trans (mul_le_mul_of_nonneg_left
    (K.norm_starProjection_apply_le w) (half_pos he).le)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : V →ₗ[ℝ] V)

/-- Kernel estimates on the smooth graph domain imply compactness of its
completed inclusion into the physical Hilbert space. -/
theorem compact_inclusion_of_samples
    (hs : ∀ ε > (0:ℝ), ∃ N : Submodule ℝ (Domain A),
      FiniteDimensional ℝ (Domain A ⧸ N) ∧ ∀ v ∈ N, ‖value A v‖ ≤ ε * ‖v‖) :
    IsCompactOperator (inclusion A) := by
  apply compact_of_finite_codimension (Completion.toComplₗᵢ (𝕜 := ℝ)).toLinearMap Completion.denseRange_coe
  intro ε he
  obtain ⟨N,hN,h⟩ := hs ε he
  refine ⟨N,hN,fun v hv => ?_⟩
  change ‖inclusion A (v : Space A)‖ ≤ ε * ‖(v : Space A)‖
  simpa only [inclusion_coe,Completion.norm_coe] using h v hv

end Submission.Obl.Weinstein__spinorCouplingGradingDifference.GraphHilbert
