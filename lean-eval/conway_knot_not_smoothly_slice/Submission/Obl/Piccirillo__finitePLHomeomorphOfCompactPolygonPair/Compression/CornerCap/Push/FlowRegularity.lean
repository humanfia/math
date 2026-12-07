-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/FlowRegularity.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.SmoothTrajectory

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push

open Set Function Filter Topology Manifold
open scoped ContDiff RealInnerProductSpace

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- NoExotic.modelChartPartialDiffeomorph.
noncomputable def NoExotic.modelChartPartialDiffeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (x : M) :
    PartialDiffeomorph I 𝓘(ℝ, E) M E ∞
    where
  toPartialEquiv := extChartAt I x
  open_source := isOpen_extChartAt_source x
  open_target := isOpen_extChartAt_target x
  contMDiffOn_toFun := by
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := x) (n := ∞))
  contMDiffOn_invFun := contMDiffOn_extChartAt_symm x

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- MorseCancel.coordinateField.
def MorseCancel.coordinateField {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {V : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M E ∞) (z : E) : E :=
  VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm V z

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- MorseCancel.coordinateField_chart.
theorem MorseCancel.coordinateField_chart {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {V : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M E ∞) {x : M} (hx : x ∈ e.source) :
    coordinateField (V := V) e (e x) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x (V x) := by
  let e' := e.toOpenPartialHomeomorph
  have he : e'.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨e.contMDiffOn.mdifferentiableOn (by simp), e.symm.contMDiffOn.mdifferentiableOn (by simp)⟩
  have h₂ := he.comp_symm_deriv (e'.map_source hx)
  rw [e'.left_inv hx] at h₂
  have hi := ContinuousLinearMap.inverse_eq (he.symm_comp_deriv hx) h₂
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e'.symm (e' x)
  let B : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e' x
  have hAB : A.inverse = B := hi
  have hvx : (show E from V (e'.symm (e' x))) = V x :=
    congrArg (fun y : M => (show E from V y)) (e'.left_inv hx)
  change A.inverse (V (e'.symm (e' x))) = B (V x)
  rw [hAB]
  exact congrArg B hvx

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- MorseCancel.contDiffOn_coordinateField.
theorem MorseCancel.contDiffOn_coordinateField {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {V : (x : M) → TangentSpace 𝓘(ℝ, E) x} [CompleteSpace E] [IsManifold 𝓘(ℝ, E) ∞ M]
    (hV : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞ (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M E ∞) :
    ContDiffOn ℝ ∞ (coordinateField (V := V) e) e.target := by
  apply contMDiffOn_vectorSpace_iff_contDiffOn.mp
  let e' := e.toOpenPartialHomeomorph
  have he : e'.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨e.contMDiffOn.mdifferentiableOn (by simp), e.symm.contMDiffOn.mdifferentiableOn (by simp)⟩
  intro z hz
  have hinv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z).IsInvertible := ⟨he.symm.mfderiv hz, rfl⟩
  exact
    ((hV (e.symm z)).mpullback_vectorField_preimage
        ((e.symm.contMDiffOn z hz).contMDiffAt (e.open_target.mem_nhds hz)) hinv
        (by simp)).contMDiffWithinAt

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- MorseCancel.hasDerivAt_coordinate_integralCurve.
theorem MorseCancel.hasDerivAt_coordinate_integralCurve {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {V : (x : M) → TangentSpace 𝓘(ℝ, E) x} (e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M E ∞)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ V) {t : ℝ} (ht : γ t ∈ e.source) :
    HasDerivAt (e ∘ γ) (coordinateField (V := V) e (e (γ t))) t := by
  have he :=
    ((e.contMDiffOn (γ t) ht).contMDiffAt (e.open_source.mem_nhds ht)).mdifferentiableAt (by simp)
  have hd := he.hasMFDerivAt.comp t (hγ t)
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hasMFDerivAt_iff_hasFDerivAt.mp
  apply hd.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  change
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (γ t) ((NormedSpace.fromTangentSpace t r) • V (γ t)) =
      (NormedSpace.fromTangentSpace t r) • coordinateField (V := V) e (e (γ t))
  rw [map_smul, coordinateField_chart e ht]
  rfl

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.contMDiffAt_native_flow_zero.
theorem Degree.SmoothODE.contMDiffAt_native_flow_zero {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {V : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞ (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (F : Flow ℝ M) (hcurve : ∀ x, IsMIntegralCurve (fun t => F t x) V) (p : M) :
    ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ (fun q : M × ℝ => F q.2 q.1) (p, 0) := by
  let e := NoExotic.modelChartPartialDiffeomorph (I := 𝓘(ℝ, E)) p
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hz : e p ∈ e.target := e.map_source' hp
  have he : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e p :=
    (e.contMDiffOn p hp).contMDiffAt (e.open_source.mem_nhds hp)
  have hi : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm (e p) :=
    (e.symm.contMDiffOn (e p) hz).contMDiffAt (e.open_target.mem_nhds hz)
  let C (q : E × ℝ) : M := F q.2 (e.symm q.1)
  let H (q : E × ℝ) : E := e (C q)
  have hC0 : C (e p, 0) = p := by
    change F 0 (e.symm (e p)) = p
    rw [F.map_zero_apply]
    exact e.left_inv' hp
  have hFC : Continuous (fun q : ℝ × M => F q.1 q.2) := F.continuous continuous_fst continuous_snd
  have hic : ContinuousAt (fun q : E × ℝ => e.symm q.1) (e p, 0) :=
    hi.continuousAt.comp_of_eq
      (show ContinuousAt (Prod.fst : E × ℝ → E) (e p, 0) from continuousAt_fst) rfl
  have hC : ContinuousAt C (e p, 0) := hFC.continuousAt.comp (continuousAt_snd.prodMk hic)
  have hHC : ContinuousAt H (e p, 0) := by
    have heC : ContinuousAt e (C (e p, 0)) := by rw [hC0]; exact he.continuousAt
    exact heC.comp hC
  have htarget : ∀ᶠ q : E × ℝ in 𝓝 (e p, 0), q.1 ∈ e.target :=
    continuousAt_fst (e.open_target.mem_nhds hz)
  have hstay : ∀ᶠ q : E × ℝ in 𝓝 (e p, 0), C q ∈ e.source := by
    apply hC
    rw [hC0]
    exact e.open_source.mem_nhds hp
  obtain ⟨δ, hδ, hδsub⟩ := Metric.eventually_nhds_iff.mp (htarget.and hstay)
  have hrect (z : E) (hz' : z ∈ Metric.ball (e p) δ) (t : ℝ) (ht : t ∈ Set.Ioo (-δ) δ) :
    z ∈ e.target ∧ C (z, t) ∈ e.source := by
    apply hδsub (y := (z, t))
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hz', by simpa only [dist_zero_right, Real.norm_eq_abs] using abs_lt.mpr ht⟩
  have hinit (z : E) (hz' : z ∈ Metric.ball (e p) δ) : H (z, 0) = z := by
    change e (F 0 (e.symm z)) = z
    rw [F.map_zero_apply]
    exact e.right_inv' (hrect z hz' 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).1
  have hODE (z : E) (hz' : z ∈ Metric.ball (e p) δ) (t : ℝ) (ht : t ∈ Set.Ioo (-δ) δ) :
    HasDerivAt (fun s => H (z, s)) (MorseCancel.coordinateField (V := V) e (H (z, t))) t :=
    MorseCancel.hasDerivAt_coordinate_integralCurve e (hcurve (e.symm z)) (hrect z hz' t ht).2
  have hH : ContDiffAt ℝ ∞ H (e p, 0) :=
    contDiffAt_local_field_flow (MorseCancel.contDiffOn_coordinateField hV e) e.open_target hz
      Metric.isOpen_ball (Metric.mem_ball_self hδ) hδ hHC hinit hODE
  let A (q : M × ℝ) : E × ℝ := (e q.1, q.2)
  have hA : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × ℝ) ∞ A (p, 0) := by
    apply (contMDiffAt_prod_module_iff A).mpr
    have hefst :
      ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ (e ∘ (Prod.fst : M × ℝ → M)) (p, 0) :=
      he.comp (p, 0) contMDiffAt_fst
    exact ⟨hefst, contMDiffAt_snd⟩
  have hHA : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ (H ∘ A) (p, 0) :=
    hH.contMDiffAt.comp (p, 0) hA
  have hHA0 : (H ∘ A) (p, 0) = e p := congrArg e hC0
  have hi' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm ((H ∘ A) (p, 0)) := by
    rw [hHA0]
    exact hi
  apply (hi'.comp (p, 0) hHA).congr_of_eventuallyEq
  have hstart : ∀ᶠ q : M × ℝ in 𝓝 (p, 0), q.1 ∈ e.source :=
    continuousAt_fst (e.open_source.mem_nhds hp)
  have hfinish : ∀ᶠ q : M × ℝ in 𝓝 (p, 0), F q.2 q.1 ∈ e.source := by
    have hc : Continuous (fun q : M × ℝ => F q.2 q.1) :=
      F.continuous continuous_snd continuous_fst
    apply hc.continuousAt
    simpa only [F.map_zero_apply] using e.open_source.mem_nhds hp
  filter_upwards [hstart, hfinish] with q hq hFq
  have heq : e.symm (e q.1) = q.1 := e.left_inv' hq
  change F q.2 q.1 = e.symm (e (F q.2 (e.symm (e q.1))))
  rw [heq]
  exact (e.left_inv' hFq).symm

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
