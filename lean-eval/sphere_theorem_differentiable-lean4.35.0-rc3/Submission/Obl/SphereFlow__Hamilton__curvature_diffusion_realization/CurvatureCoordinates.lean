import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.CurvatureArrays
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.MetricRate

open Set Filter
open scoped Topology ContDiff Manifold
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M] {n : ℕ}

/-- A pointwise trilinear curvature map represents all smooth test fields. -/
def RepresentsCurvature
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (S : Set ℝ)
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop :=
  ∀ t ∈ S, ∀ X Y Z : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent ∞ (fun x => Bundle.TotalSpace.mk' E x (X x)) →
    ContMDiff I I.tangent ∞ (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
    ContMDiff I I.tangent ∞ (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
    ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (D t) X Y Z x

theorem frameBasis_repr_coordinates (e : Module.Basis (Fin n) ℝ E) (x₀ q : M)
    (hq : q ∈ (chartAt H x₀).source) (v : E) :
    (frameBasis (I := I) e x₀ q hq).repr v =
      e.repr (((trivializationAt E (TangentSpace I : M → Type _) x₀)
        (Bundle.TotalSpace.mk' E q v)).2) := rfl

variable (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S) (hD : ConnectionTests g D S)
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hR : RepresentsCurvature D S R)

include hS hg hD hR in
/-- Every intrinsic frame array is the coordinate tensor pulled back by its frame matrix. -/
theorem intrinsicArray_coordinates (e : Module.Basis (Fin n) ℝ E) (x₀ q : M)
    (hq : q ∈ (chartAt H x₀).source) {t : ℝ} (ht : t ∈ S) (V : Fin n → E) :
    intrinsicArray (metricAt (g t) q) (R t q) V =
      Submission.Obl.SphereFlow__PIC2__curvature_compact.action
        (fun i j k l => coordinateCurvature g S e x₀ i j k l (t, extChartAt I x₀ q))
        (fun i => e.repr (((trivializationAt E (TangentSpace I : M → Type _) x₀)
          (Bundle.TotalSpace.mk' E q (V i))).2)) := by
  rw [intrinsicArray_basis (metricAt (g t) q) (R t q) (frameBasis (I := I) e x₀ q hq)]
  congr 1
  · funext i j k l
    simp only [intrinsicArray, frameBasis_apply]
    exact coordinateCurvature_eq g D S hS hg hD R hR e x₀ q hq ht i j k l

/-- The metric Gram matrix of a coordinate frame computes the metric on combinations. -/
theorem coordinate_metric_combination (e : Module.Basis (Fin n) ℝ E) (x₀ q : M)
    (hq : q ∈ (chartAt H x₀).source) (t : ℝ) (a c : Fin n → ℝ) :
    (g t).inner q (frameMap I x₀ q (∑ i, a i • e i))
      (frameMap I x₀ q (∑ j, c j • e j)) =
      matrixForm (fun i j => gco e g x₀ i j (t, extChartAt I x₀ q)) a c := by
  have hs (a : Fin n → ℝ) : frameMap I x₀ q (∑ i, a i • e i) =
      ∑ i, a i • frameMap I x₀ q (e i) := by simp only [map_sum, map_smul]
  rw [hs, hs]
  change metricAt (g t) q _ _ = _
  rw [metric_combination (metricAt (g t) q)]
  apply congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => matrixForm A a c)
  funext i j
  convert (gco_eq_frame e g x₀ t hq i j).symm using 1 <;>
    simp only [metricAt, frameBasis_apply] <;> rfl

include hS hg hD hR in
/-- Joint continuity of tensor evaluation on any continuous tuple of tangent vectors. -/
theorem intrinsicArray_continuous (A : Set ℝ) (hA : A ⊆ S) {Z : Type*} [TopologicalSpace Z]
    (x : Z → M) (hx : Continuous x) (V : ℝ × Z → Fin (Module.finrank ℝ E) → E)
    (hV : ∀ i, ContinuousOn (fun p : ℝ × Z =>
      @Bundle.TotalSpace.mk' M (TangentSpace I) E (x p.2) (V p i)) (A ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Z => intrinsicArray (metricAt (g p.1) (x p.2))
      (R p.1 (x p.2)) (V p)) (A ×ˢ univ) := by
  intro p hp
  let x₀ := x p.2
  let e := Module.finBasis ℝ E
  let τ := trivializationAt E (TangentSpace I : M → Type _) x₀
  let c : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := e.equivFun.toContinuousLinearEquiv
  let F := fun r : ℝ × Z => (r.1, extChartAt I x₀ (x r.2))
  let B := fun r : ℝ × Z => fun i => c ((τ (Bundle.TotalSpace.mk' E (x r.2) (V r i))).2)
  have hbase : ContinuousAt (fun r : ℝ × Z => x r.2) p := hx.continuousAt.comp continuousAt_snd
  have hF : ContinuousAt F p := continuousAt_fst.prodMk
    ((continuousAt_extChartAt (I := I) x₀).comp (f := fun r : ℝ × Z => x r.2) hbase)
  have hnear : ∀ᶠ r : ℝ × Z in 𝓝 p, x r.2 ∈ (extChartAt I x₀).source :=
    hbase.eventually ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
  have hmem : F ⁻¹' (S ×ˢ (extChartAt I x₀).target) ∈ 𝓝[A ×ˢ univ] p := by
    filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with r hr hxr
    exact ⟨hA hr.1, (extChartAt I x₀).map_source hxr⟩
  have hcurv (i j k l : Fin (Module.finrank ℝ E)) : ContinuousWithinAt
      (fun r : ℝ × Z => coordinateCurvature g S e x₀ i j k l (F r)) (A ×ˢ univ) p :=
    ((coordinateCurvature_smooth g S hS hg e x₀ i j k l).continuousOn (F p)
      ⟨hA hp.1, mem_extChartAt_target x₀⟩).comp_of_preimage_mem_nhdsWithin
        hF.continuousWithinAt hmem
  have hB (i j : Fin (Module.finrank ℝ E)) :
      ContinuousWithinAt (fun r => B r i j) (A ×ˢ univ) p := by
    have hi := (FiberBundle.continuousWithinAt_totalSpace E _).mp (hV i p hp) |>.2
    exact (continuous_apply j).continuousAt.comp_continuousWithinAt
      (c.continuous.continuousAt.comp_continuousWithinAt hi)
  have hc : ContinuousWithinAt (fun r : ℝ × Z =>
      Submission.Obl.SphereFlow__PIC2__curvature_compact.action
        (fun i j k l => coordinateCurvature g S e x₀ i j k l (F r)) (B r)) (A ×ˢ univ) p := by
    apply continuousWithinAt_pi.mpr
    intro i
    apply continuousWithinAt_pi.mpr
    intro j
    apply continuousWithinAt_pi.mpr
    intro k
    apply continuousWithinAt_pi.mpr
    intro l
    unfold Submission.Obl.SphereFlow__PIC2__curvature_compact.action
      Submission.Obl.SphereFlow__PIC2__curvature_compact.contract
    apply tendsto_finsetSum
    intro a _
    apply tendsto_finsetSum
    intro b _
    apply tendsto_finsetSum
    intro c _
    apply tendsto_finsetSum
    intro d _
    exact ((((hcurv a b c d).mul (hB i a)).mul (hB j b)).mul (hB k c)).mul (hB l d)
  apply hc.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with r hr hxr
  exact intrinsicArray_coordinates g D S hS hg hD R hR e x₀ (x r.2)
    (by simpa using hxr) (hA hr.1) (V r)

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
