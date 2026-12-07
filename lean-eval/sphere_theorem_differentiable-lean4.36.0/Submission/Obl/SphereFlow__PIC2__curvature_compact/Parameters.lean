import Submission.Obl.SphereFlow__PIC2__curvature_compact.Geometry
import Submission.Obl.SphereFlow__PIC2__curvature_compact.Algebra
import Submission.Obl.SphereFlow__metric_regularity

open Bundle Set Filter
open scoped Manifold ContDiff Topology Classical

namespace Submission.Obl.SphereFlow__PIC2__curvature_compact

open Submission.Obl.SphereFlow__quarter_pinched_pic2

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {ι : Type*} [Fintype ι]

lemma combination_apply (X : ι → Fields I M) (a : ι → ℝ) (x : M) :
    combination X a x = ∑ i, a i • X i x := by
  change (ContMDiffSection.coeAddHom I E ∞ (TangentSpace I)
    (∑ i, a i • X i)) x = _
  rw [map_sum, Finset.sum_apply]
  rfl

def IsFrame (X : ι → Fields I M) (x : M) : Prop :=
  ∀ i j, metricForm x (X i) (X j) = if i = j then 1 else 0

lemma norm_of_isFrame {X : ι → Fields I M} {x : M} (hX : IsFrame X x) (i : ι) :
    ‖X i x‖ = 1 := by
  have h : inner ℝ (X i x) (X i x) = 1 := by simpa [IsFrame, metricForm_apply] using hX i i
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (X i x)]

lemma continuous_combination_metric (X : ι → Fields I M) (i j : ι) :
    Continuous (fun p : M × (ι → ι → ℝ) ↦
      metricForm p.1 (combination X (p.2 i)) (combination X (p.2 j))) := by
  simp only [bilinear_combination]
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetSum
  intro b _
  have h : Continuous (fun x : M ↦ metricForm x (X a) (X b)) :=
    (pairing (X a) (X b)).contMDiff.continuous
  exact (by fun_prop : Continuous (fun p : M × (ι → ι → ℝ) ↦ p.2 i a * p.2 j b)).mul
    (h.comp continuous_fst)

noncomputable def parameterDomain (X : ι → Fields I M) (S : Set M) (C : ℝ) :
    Set (M × (ι → ι → ℝ)) :=
  (S ×ˢ Metric.closedBall 0 C) ∩ {p | IsFrame (fun i ↦ combination X (p.2 i)) p.1}

lemma isCompact_parameterDomain (X : ι → Fields I M) {S : Set M} (hS : IsCompact S) (C : ℝ) :
    IsCompact (parameterDomain X S C) := by
  apply (hS.prod (isCompact_closedBall _ _)).inter_right
  simp only [IsFrame, ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  exact isClosed_eq (continuous_combination_metric X i j) continuous_const

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

lemma frameTensor_combination (X : ι → Fields I M) (A : ι → ι → ℝ) (x : M) :
    frameTensor cov (fun i ↦ combination X (A i)) x = action (frameTensor cov X x) A := by
  funext i j k l
  exact quadrilinear_combination (curvatureForm cov x) X (A i) (A j) (A k) (A l)

lemma continuous_frameTensor (X : ι → Fields I M) : Continuous (frameTensor cov X) := by
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  apply continuous_pi; intro k
  apply continuous_pi; intro l
  exact (pairing (curvature cov (X i) (X j) (X l)) (X k)).contMDiff.continuous

lemma continuous_parameterTensor (X : ι → Fields I M) :
    Continuous (fun p : M × (ι → ι → ℝ) ↦
      frameTensor cov (fun i ↦ combination X (p.2 i)) p.1) := by
  simp only [frameTensor_combination]
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  apply continuous_pi; intro k
  apply continuous_pi; intro l
  apply continuous_finsetSum; intro a _
  apply continuous_finsetSum; intro b _
  apply continuous_finsetSum; intro c _
  apply continuous_finsetSum; intro d _
  have h : Continuous (fun p : M × (ι → ι → ℝ) ↦ frameTensor cov X p.1 a b c d) := by
    have hR := continuous_frameTensor cov X
    fun_prop
  fun_prop

noncomputable def parameterImage (X : ι → Fields I M) (S : Set M) (C : ℝ) : Set (Tensor ι) :=
  (fun p : M × (ι → ι → ℝ) ↦ frameTensor cov (fun i ↦ combination X (p.2 i)) p.1) ''
    parameterDomain X S C

lemma isCompact_parameterImage (X : ι → Fields I M) {S : Set M} (hS : IsCompact S) (C : ℝ) :
    IsCompact (parameterImage cov X S C) :=
  (isCompact_parameterDomain X hS C).image (continuous_parameterTensor cov X)

end Submission.Obl.SphereFlow__PIC2__curvature_compact
