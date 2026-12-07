import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TensorEncoding

/-! Positivity and metric construction for the scalar tensor encoding. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace SystemGeometry

section Bilinear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Positive bilinear forms in finite dimension have a uniform quadratic lower bound. -/
lemma bilinear_coercive (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ B v v := by
  have hcont : Continuous (fun v => B v v) := B.continuous.clm_apply continuous_id
  obtain ⟨c, hc, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_forall_le'
    hcont.continuousOn (a := (0 : ℝ)) (by
      intro v hv
      apply hB v
      intro hz
      simp [hz] at hv)
  refine ⟨c, hc, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let z : V := ‖v‖⁻¹ • v
  have hz : z ∈ Metric.sphere (0 : V) 1 := by simp [z, norm_smul, inv_mul_cancel₀ hn.ne']
  have heq : ‖v‖ • z = v := by simp [z, smul_smul, mul_inv_cancel₀ hn.ne']
  calc
    c * ‖v‖ ^ 2 ≤ B z z * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (hmin z hz) (sq_nonneg _)
    _ = B (‖v‖ • z) (‖v‖ • z) := by simp [smul_eq_mul]; ring
    _ = B v v := by rw [heq]

lemma bilinear_unitBall_bounded (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : ∀ v, v ≠ 0 → 0 < B v v) : Bornology.IsVonNBounded ℝ {v | B v v < 1} := by
  obtain ⟨c, hc, hbound⟩ := bilinear_coercive B hB
  apply (NormedSpace.isVonNBounded_closedBall ℝ V (Real.sqrt (1 / c))).subset
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt (norm_nonneg v) (by positivity) |>.mpr
  exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using (hbound v).trans (show B v v < 1 from hv).le)

/-- Strict positivity is open even before restricting to symmetric forms. -/
lemma isOpen_positive_bilinear :
    IsOpen {B : V →L[ℝ] V →L[ℝ] ℝ | ∀ v, v ≠ 0 → 0 < B v v} := by
  let : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
  rw [isOpen_iff_mem_nhds]
  intro B hB
  obtain ⟨c, hc, hbound⟩ := bilinear_coercive B hB
  have hopen : IsOpen {C : V →L[ℝ] V →L[ℝ] ℝ | ‖C - B‖ < c} :=
    isOpen_lt ((@continuous_norm (V →L[ℝ] V →L[ℝ] ℝ) _).comp
      ((continuous_id (X := V →L[ℝ] V →L[ℝ] ℝ)).sub continuous_const)) continuous_const
  apply Filter.mem_of_superset (hopen.mem_nhds (by simpa using hc))
  intro C hd v hv
  have hn : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hnorm : |(C - B) v v| ≤ ‖C - B‖ * ‖v‖ ^ 2 := by
    simpa [Real.norm_eq_abs, pow_two, mul_assoc] using (C - B).le_opNorm₂ v v
  have hlow := neg_abs_le ((C - B) v v)
  have hstrict := mul_lt_mul_of_pos_right (show ‖C - B‖ < c from hd) hn
  have hbase := hbound v
  simp only [sub_apply] at hnorm hlow
  linarith

end Bilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

noncomputable local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)

noncomputable local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

/-- A positive symmetric bilinear tensor is a Riemannian metric. -/
noncomputable def metricOfTensor
    (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hsym : ∀ x v w, B x v w = B x w v)
    (hpos : ∀ x v, v ≠ 0 → 0 < B x v v) :
    RiemannianMetric (TangentSpace I : M → Type _) where
  inner := B
  symm := hsym
  pos := hpos
  continuousAt x := ((B x).continuous.clm_apply continuous_id).continuousAt
  isVonNBounded x := bilinear_unitBall_bounded (B x) (hpos x)

namespace SmoothSpanningFrame

variable {κ : Type} [Fintype κ] (F : SmoothSpanningFrame (I := I) (M := M) κ)

/-- The admissible scalar matrices are precisely those with positive reconstructed form. -/
def Positive (x : M) (U : κ → κ → ℝ) : Prop :=
  ∀ v : TangentSpace I x, v ≠ 0 → 0 < F.decode x U v v

/-- Reconstruct a metric, symmetrizing the redundant unknown matrix first. -/
noncomputable def metric (U : M → κ → κ → ℝ) (hU : ∀ x, F.Positive x (U x)) :
    RiemannianMetric (TangentSpace I : M → Type _) :=
  metricOfTensor (fun x => F.decodeContinuous x (symmetrize (U x)))
    (fun x v w => F.decode_symm x (symmetrize_symm (U x)) v w) (by
      intro x v hv
      change 0 < F.decode x (symmetrize (U x)) v v
      rw [decode_symmetrize]
      have h := hU x v hv
      linarith)

@[simp] lemma metric_inner (U : M → κ → κ → ℝ) (hU : ∀ x, F.Positive x (U x))
    (x : M) (v w : TangentSpace I x) :
    (F.metric U hU).inner x v w = F.decode x (symmetrize (U x)) v w := rfl

lemma positive_encode (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M) :
    F.Positive x (F.encode x (g.inner x).toLinearMap₁₂) := by
  intro v hv
  rw [decode_encode]
  exact g.pos x v hv

lemma metric_encode (g : RiemannianMetric (TangentSpace I : M → Type _)) :
    F.metric (fun x => F.encode x (g.inner x).toLinearMap₁₂) (F.positive_encode g) = g := by
  have hinner : (F.metric (fun x => F.encode x (g.inner x).toLinearMap₁₂)
      (F.positive_encode g)).inner = g.inner := by
    funext x
    ext v w
    rw [metric_inner, decode_symmetrize_encode F x _ (g.symm x)]
    rfl
  generalize F.metric (fun x => F.encode x (g.inner x).toLinearMap₁₂) (F.positive_encode g) = g' at hinner ⊢
  cases g
  cases g'
  cases hinner
  rfl

lemma metric_jointlySmooth {D : Set ℝ} (U : ℝ → M → κ → κ → ℝ)
    (hpos : ∀ t x, F.Positive x (U t x))
    (hU : ∀ a b, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => U p.1 p.2 a b) (D ×ˢ univ)) :
    JointlySmooth (fun t => F.metric (U t) (hpos t)) D := by
  apply jointlySmooth_of_pair_fields
  intro X Y
  exact F.decode_pair_jointlySmooth (U := fun t x => symmetrize (U t x)) (fun a b => ((hU a b).add (hU b a)).div_const 2) X Y

end SmoothSpanningFrame
end SystemGeometry
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
