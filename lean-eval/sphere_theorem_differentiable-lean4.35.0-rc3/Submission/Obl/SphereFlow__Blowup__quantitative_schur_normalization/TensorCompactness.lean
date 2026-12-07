import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.TensorEvaluation
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.Frames

open Bundle Finset Set Filter
open scoped Manifold ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SystemGeometry
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {κ : Type} [Fintype κ]
  (F : SmoothSpanningFrame (I := I) (M := M) κ)

noncomputable def bundleCoefficient (a : κ)
    (p : TotalSpace E (TangentSpace I : M → Type _)) : ℝ :=
  F.coefficients p.proj p.2 a

lemma continuous_bundleCoefficient (a : κ) : Continuous (bundleCoefficient F a) := by
  classical
  rw [continuous_iff_continuousAt]
  intro p
  let e := trivializationAt E (TangentSpace I : M → Type _) p.proj
  let b := Module.finBasis ℝ E
  have hb : ContinuousAt (fun q : TotalSpace E (TangentSpace I : M → Type _) => q.proj) p :=
    (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).continuousAt
  have hv : ContinuousAt (fun q : TotalSpace E (TangentSpace I : M → Type _) => (e q).2) p :=
    ((FiberBundle.continuousAt_totalSpace E
      (fun q : TotalSpace E (TangentSpace I : M → Type _) => q)).mp continuousAt_id).2
  have hs : ContinuousAt (fun q : TotalSpace E (TangentSpace I : M → Type _) =>
      ∑ i, b.repr (e q).2 i * F.coefficients q.proj (frameMap I p.proj q.proj (b i)) a) p := by
    apply tendsto_finsetSum
    intro i _
    apply (((b.coord i).toContinuousLinearMap.continuous.continuousAt).comp hv).mul
    exact ((F.coefficients_frame_contMDiffAt (mem_chart_source H p.proj) (b i) a).continuousAt).comp hb
  apply hs.congr_of_eventuallyEq
  filter_upwards [hb.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) p.proj))] with q hq
  have hrec : (∑ i, b.repr (e q).2 i • frameMap I p.proj q.proj (b i)) = q.2 := by
    change (∑ i, b.repr (e q).2 i • e.symmL ℝ q.proj (b i)) = q.2
    simp_rw [← map_smul]
    rw [← map_sum, b.sum_repr]
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hq q.2]
    exact e.symmL_continuousLinearMapAt hq q.2
  change F.coefficients q.proj q.2 a = _
  conv_lhs => rw [← hrec]
  simp [map_sum, map_smul]

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

include F in
/-- Every smooth tensor has continuous components on the orthonormal frame bundle. -/
lemma continuous_tensor_frame {k : ℕ} (T : SmoothTensor (I := I) (M := M) k)
    (idx : Fin k → Fin (Module.finrank ℝ E)) :
    Continuous (frameFunction (I := I) (M := M)
      (fun X x => T (fun i => X (idx i)) x)) := by
  let f : frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E)) → ℝ :=
    fun z => ∑ J : Fin k → κ, T (fun i => F.field (J i)) z.val.1 *
      ∏ i, bundleCoefficient F (J i) (z.val.2 (idx i))
  have hf : Continuous f := by
    apply continuous_finsetSum
    intro J _
    apply ((T (fun i => F.field (J i))).contMDiff.continuous.comp continuous_subtype_val.fst).mul
    apply continuous_finsetProd
    intro i _
    exact (continuous_bundleCoefficient F (J i)).comp
      ((continuous_apply (idx i)).comp continuous_subtype_val.snd)
  apply hf.congr
  intro z
  change f z = T (fun i => frameRepresentative z (idx i)) z.val.1
  rw [← pointTensor_fields F T, pointTensor_apply]
  apply Finset.sum_congr rfl
  intro J _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have h := congrFun (congrArg Prod.snd (packedFrame_representative z)) (idx i)
  change bundleCoefficient F (J i) (z.val.2 (idx i)) = _
  rw [← h]
  rfl

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
