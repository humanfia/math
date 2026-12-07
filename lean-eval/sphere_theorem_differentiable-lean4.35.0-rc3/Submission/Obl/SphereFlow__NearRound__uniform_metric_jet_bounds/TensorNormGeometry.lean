/- Adapted from the same proof tree, o084/x0245 at f32046e90a3ff8a7d45f4e1f0b86209debe219ba. -/
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.TensorNorms
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.MetricForm
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Glue

/-! Intrinsic tensor norms and their fixed-chart realizations. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I]

/-- The coordinate frame is a linear equivalence on its chart domain. -/
noncomputable def frameEquiv (x q : M) (hq : q ∈ (chartAt H x).source) :
    E ≃ₗ[ℝ] TangentSpace I q :=
  ((trivializationAt E (TangentSpace I : M → Type _) x).linearEquivAt ℝ q
    (mem_baseSet_of_mem_chart hq)).symm

lemma frameEquiv_apply (x q : M) (hq : q ∈ (chartAt H x).source) (v : E) :
    frameEquiv (I := I) x q hq v = frameMap I x q v := by
  simp only [frameEquiv, Trivialization.linearEquivAt_symm_apply, frameMap,
    Trivialization.symmL_apply _ (mem_baseSet_of_mem_chart hq)]

lemma frameEquiv_toLinearMap (x q : M) (hq : q ∈ (chartAt H x).source) :
    (frameEquiv (I := I) x q hq).toLinearMap = (frameMap I x q).toLinearMap := by
  ext v
  exact frameEquiv_apply (I := I) x q hq v

/-- Pull a covariant tensor field into the fixed coordinate frame. -/
noncomputable def chartTensor {k : ℕ} (A : M → TensorNorm.Covariant (E := E) k)
    (x : M) (z : E) : TensorNorm.Covariant (E := E) k :=
  (A ((extChartAt I x).symm z)).compLinearMap
    (fun _ => (frameMap I x ((extChartAt I x).symm z)).toLinearMap)

/-- The squared norm of a covariant tensor. Its value is independent of `b`. -/
noncomputable def tensorNormSq {n k : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (A : M → TensorNorm.Covariant (E := E) k) (x : M) : ℝ :=
  TensorNorm.pair b (bil (E := E) (g.inner x)) k (A x) (A x)

lemma tensorNormSq_nonneg {n k : ℕ} (hn : Module.finrank ℝ E = n)
    (b : Module.Basis (Fin n) ℝ E)
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (A : M → TensorNorm.Covariant (E := E) k) (x : M) :
    0 ≤ tensorNormSq b g A x :=
  TensorNorm.pair_self_nonneg hn b _ (fun v w => g.symm x v w)
    (fun v hv => g.pos x v hv) k (A x)

/-- In a fixed chart the intrinsic squared norm is exactly the inverse-Gram
contraction of the pulled-back tensor coefficients. -/
lemma tensorNormSq_chart {n k : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (A : M → TensorNorm.Covariant (E := E) k) (x : M) {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    tensorNormSq b g A ((extChartAt I x).symm z) =
      TensorNorm.pair b (bil (chartMetricForm g x z)) k (chartTensor (I := I) A x z) (chartTensor (I := I) A x z) := by
  let q := (extChartAt I x).symm z
  have hq : q ∈ (chartAt H x).source := by
    simpa only [q, extChartAt_source] using (extChartAt I x).map_target hz
  let e := frameEquiv (I := I) x q hq
  have hdet := (gram_posDef b (bil (E := E) (g.inner q))
    (fun v w => g.symm q v w) (fun v hv => g.pos q v hv)).det_pos.ne'
  have h := TensorNorm.pair_comp_equiv b b e (bil (E := E) (g.inner q)) hdet k (A q) (A q)
  rw [show e.toLinearMap = (frameMap I x q).toLinearMap from frameEquiv_toLinearMap (I := I) x q hq] at h
  exact h.symm

lemma chartMetricForm_gram_posDef {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (x : M) {z : E} (hz : z ∈ (extChartAt I x).target) :
    (Matrix.of fun i j => chartMetricForm g x z (b i) (b j)).PosDef := by
  let q := (extChartAt I x).symm z
  have hq : q ∈ (chartAt H x).source := by
    simpa only [q, extChartAt_source] using (extChartAt I x).map_target hz
  apply gram_posDef b (bil (chartMetricForm g x z))
  · intro u v
    exact g.symm q _ _
  · intro v hv
    apply g.pos q
    rw [← frameEquiv_apply (I := I) x q hq]
    simpa only [map_zero] using (frameEquiv (I := I) x q hq).injective.ne hv

/-- Continuity in every fixed space-time chart gives continuity on the manifold. -/
lemma scalar_continuousOn_of_chart (D : Set ℝ) (f : ℝ → M → ℝ)
    (hf : ∀ x, ContinuousOn (fun p : ℝ × E => f p.1 ((extChartAt I x).symm p.2))
      (D ×ˢ (extChartAt I x).target)) :
    ContinuousOn (fun p : ℝ × M => f p.1 p.2) (D ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have hW : IsOpen (univ ×ˢ (chartAt H x).source : Set (ℝ × M)) :=
    isOpen_univ.prod (chartAt H x).open_source
  have hmem : (t, x) ∈ (univ ×ˢ (chartAt H x).source : Set (ℝ × M)) :=
    ⟨trivial, mem_chart_source H x⟩
  rw [← continuousWithinAt_inter (hW.mem_nhds hmem)]
  have hF : ContinuousOn (fun p : ℝ × M => (p.1, extChartAt I x p.2))
      ((D ×ˢ univ) ∩ (univ ×ˢ (chartAt H x).source)) :=
    continuousOn_fst.prodMk ((continuousOn_extChartAt x).comp continuousOn_snd
      (fun p hp => by simpa using hp.2.2))
  have hmaps : MapsTo (fun p : ℝ × M => (p.1, extChartAt I x p.2))
      ((D ×ˢ univ) ∩ (univ ×ˢ (chartAt H x).source)) (D ×ˢ (extChartAt I x).target) :=
    fun p hp => ⟨hp.1.1, (extChartAt I x).map_source (by simpa using hp.2.2)⟩
  have hc := (hf x).comp hF hmaps
  refine (hc (t, x) ⟨⟨ht, trivial⟩, hmem⟩).congr (fun p hp => ?_) ?_
  · simp only [Function.comp_apply, (extChartAt I x).left_inv (by simpa using hp.2.2)]
  · simp only [Function.comp_apply, extChartAt_to_inv]

/-- Local joint smoothness of tensor coefficients gives joint smoothness of the
intrinsic squared norm in the same space-time chart. -/
theorem tensorNormSq_chart_contDiffOn {n k : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (D : Set ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (D ×ˢ univ))
    (A : ℝ → M → TensorNorm.Covariant (E := E) k) (x : M)
    (hA : ∀ v, ContDiffOn ℝ ∞ (fun p : ℝ × E => chartTensor (I := I) (A p.1) x p.2 v)
      (D ×ˢ (extChartAt I x).target)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => tensorNormSq b (g p.1) (A p.1) ((extChartAt I x).symm p.2))
      (D ×ˢ (extChartAt I x).target) := by
  have hp := TensorNorm.pair_contDiffOn b (fun p : ℝ × E => bil (chartMetricForm (g p.1) x p.2))
    (fun i j => coordMetric_contDiffOn g D hsm x (b i) (b j))
    (fun p hp => (chartMetricForm_gram_posDef b (g p.1) x hp.2).det_pos.ne') k
    (fun p => chartTensor (I := I) (A p.1) x p.2) (fun p => chartTensor (I := I) (A p.1) x p.2) hA hA
  exact hp.congr fun p hp => tensorNormSq_chart b (g p.1) (A p.1) x hp.2

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
