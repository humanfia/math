import Submission.Obl.SphereFlow__PIC2__curvature_compact.Parameters

open Bundle Set Filter
open scoped Manifold ContDiff Topology Classical

namespace Submission.Obl.SphereFlow__PIC2__curvature_compact

open Submission.Obl.SphereFlow__quarter_pinched_pic2

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Unit vectors have bounded coefficients in a fixed family of global smooth fields
on a compact neighborhood of any given point. -/
lemma exists_local_parameters (x : M) :
    ∃ X : Fin (Module.finrank ℝ E) → Fields I M,
    ∃ S ∈ 𝓝 x, IsCompact S ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ S, ∀ v : TangentSpace I y, ‖v‖ = 1 →
        ∃ a : Fin (Module.finrank ℝ E) → ℝ, ‖a‖ ≤ C ∧ combination X a y = v := by
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) := by
    obtain ⟨g, hg, heq⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
      (IB := I) (n := ∞) (F := E) (E := (TangentSpace I : M → Type _))
    exact ⟨g, hg.continuous, heq⟩
  let b := Module.finBasis ℝ E
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  choose X hX hXe using fun i : Fin (Module.finrank ℝ E) ↦
    Submission.Obl.SphereFlow__metric_regularity.exists_smooth_symm (I := I) x (b i)
  let Y : Fin (Module.finrank ℝ E) → Fields I M := fun i ↦ ⟨X i, hX i⟩
  obtain ⟨D, hD, hbound⟩ := eventually_norm_trivializationAt_lt E (TangentSpace I : M → Type _) x
  have hn : {y | y ∈ e.baseSet ∧ (∀ i, X i y = e.symm y (b i)) ∧
      ‖e.continuousLinearMapAt ℝ y‖ < D} ∈ 𝓝 x := by
    filter_upwards [e.open_baseSet.mem_nhds hx, (eventually_all.mpr hXe), hbound] with y hy hY hd
    exact ⟨hy, hY, hd⟩
  obtain ⟨S, hS, hSn, hSc⟩ := local_compact_nhds hn
  let L := b.equivFunL.toContinuousLinearMap
  let C := ‖L‖ * D
  refine ⟨Y, S, hS, hSc, C, mul_nonneg (norm_nonneg _) hD.le, ?_⟩
  intro y hy v hv
  have hyb := (hSn hy).1
  have hyX := (hSn hy).2.1
  have hyD := (hSn hy).2.2
  let w := e.continuousLinearMapAt ℝ y v
  let a := b.equivFunL w
  refine ⟨a, ?_, ?_⟩
  · calc
      ‖a‖ ≤ ‖L‖ * ‖w‖ := L.le_opNorm w
      _ ≤ ‖L‖ * (‖e.continuousLinearMapAt ℝ y‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((e.continuousLinearMapAt ℝ y).le_opNorm v) (norm_nonneg _)
      _ ≤ C := by
        rw [hv, mul_one]
        exact mul_le_mul_of_nonneg_left hyD.le (norm_nonneg _)
  · rw [combination_apply]
    calc
      (∑ i, a i • Y i y) = ∑ i, b.repr w i • e.symmL ℝ y (b i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [a, Module.Basis.equivFunL_apply, Y]
        change b.repr w i • X i y = b.repr w i • e.symmL ℝ y (b i)
        rw [hyX i, e.symmL_apply hyb]
      _ = e.symmL ℝ y (∑ i, b.repr w i • b i) := by simp only [map_sum, map_smul]
      _ = v := by rw [b.sum_repr, e.symmL_continuousLinearMapAt hyb]

variable [Nontrivial E]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (htor : cov.torsion = 0)
  (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)

include htor hmet

/-- Near each point, all orthonormal-frame tensors lie in one compact set of
orthonormal-frame tensors. -/
lemma exists_local_compact_frames (x : M) :
    ∃ S ∈ 𝓝 x, ∃ K : Set (Tensor (Fin (Module.finrank ℝ E))), IsCompact K ∧
      (∀ R ∈ K, ∃ X : Fin (Module.finrank ℝ E) → Fields I M,
        ∃ y : M, IsFrame X y ∧ frameTensor cov X y = R) ∧
      ∀ y ∈ S, ∀ X : Fin (Module.finrank ℝ E) → Fields I M,
        IsFrame X y → frameTensor cov X y ∈ K := by
  obtain ⟨Y, S, hS, hSc, C, hC, hrep⟩ := exists_local_parameters (I := I) x
  refine ⟨S, hS, parameterImage cov Y S C, isCompact_parameterImage cov Y hSc C, ?_, ?_⟩
  · rintro R ⟨p, hp, rfl⟩
    exact ⟨fun i ↦ combination Y (p.2 i), p.1, hp.2, rfl⟩
  · intro y hy X hX
    choose A hA hAX using fun i ↦ hrep y hy (X i y) (norm_of_isFrame hX i)
    have hA' : ‖A‖ ≤ C := (pi_norm_le_iff_of_nonneg hC).mpr hA
    have heq := frameTensor_congr cov htor hmet hAX
    have hf : IsFrame (fun i ↦ combination Y (A i)) y := by
      intro i j
      simpa only [metricForm_apply, hAX] using hX i j
    refine ⟨(y, A), ⟨⟨hy, ?_⟩, hf⟩, heq⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hA'

/-- Compactness of all frame tensors, represented without a separate frame-bundle type. -/
lemma compact_frames :
    ∃ K : Set (Tensor (Fin (Module.finrank ℝ E))), IsCompact K ∧
      (∀ R ∈ K, ∃ X : Fin (Module.finrank ℝ E) → Fields I M,
        ∃ y : M, IsFrame X y ∧ frameTensor cov X y = R) ∧
      ∀ X : Fin (Module.finrank ℝ E) → Fields I M, ∀ x : M,
        IsFrame X x → frameTensor cov X x ∈ K := by
  choose S hS K hK hKframe hcontains using exists_local_compact_frames cov htor hmet
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover S hS
  refine ⟨⋃ x ∈ s, K x, s.isCompact_biUnion (fun x _ ↦ hK x), ?_, ?_⟩
  · intro R hR
    obtain ⟨x, hx, hRx⟩ := Set.mem_iUnion₂.mp hR
    exact hKframe x R hRx
  · intro X x hX
    have hx : x ∈ ⋃ y ∈ s, S y := by rw [hs]; trivial
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨y, hy, hcontains y x hxy X hX⟩

end Submission.Obl.SphereFlow__PIC2__curvature_compact
