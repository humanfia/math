-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/TimeDependentFlow/AddCircleUniqueness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/GaugeNormalizationUniqueness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParabolicReparametrization.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ReparametrizationExistence.lean, DifferentialGeometry/Geometry/Metric/Family/AddCircle.lean, DifferentialGeometry/Topology/Manifold/Embedding/ProductRetraction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SobolevExistence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParabolicReparametrizationExistence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/LocalUniqueness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParabolicUniqueness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Submission.DG.Analysis.ODE.TimeDependentFlow.SmoothInSpace.VariationalODE.ForwardIntegralCurveUniqueness
import Submission.DG.Analysis.ODE.TimeDependentFlow.SmoothDependence.GlobalClosedManifold
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.GaugeNormalization
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Reparametrization
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ParabolicReconstruction
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSolutionLift
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LocalExistenceDimensionOne
import Submission.DG.Geometry.Metric.AddCircle
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Submission.DG.Analysis.ODE.TimeDependentFlow.AddCircleLift
import Submission.DG.Analysis.Calculus.Inverse.InjectiveParameterizedInverse
import Submission.DG.Topology.Compactness.UniformBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Submission.DG.Bundle.Section
import Submission.DG.Geometry.Metric.Conformal.Basic
import Submission.DG.Geometry.Metric.Family.JointSmoothness
import Submission.DG.Topology.Manifold.Embedding.CompactRetraction
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Sobolev.Uniqueness
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.AddCircleShiftedCoefficients
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Sobolev.InitialState
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Sobolev.SpatialRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Sobolev.Regularity
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Connection
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.WindowGluing
import Mathlib.Topology.Order.IntermediateValue

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/AddCircleUniqueness.lean ======
section


noncomputable section

open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace AddCircle

private theorem hasMFDerivWithinAt_of_local_lift
    {J : Set ℝ} {t b : ℝ} {l : ℝ → ℝ} {γ : ℝ → AddCircle (1 : ℝ)}
    (ht : t ∈ J) (hl : HasDerivWithinAt l b J t)
    (heq : (fun s => (l s : AddCircle (1 : ℝ))) =ᶠ[𝓝[J] t] γ) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ J t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (b • parameterTangent (γ t))) := by
  have heqt := heq.eq_of_nhdsWithin ht
  have hq := (contMDiff_coe.mdifferentiableAt (x := l t)
    (by decide : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
  have hcomp := hq.comp_hasMFDerivWithinAt t hl.hasFDerivWithinAt.hasMFDerivWithinAt
  have hval : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun x : ℝ => (x : AddCircle (1 : ℝ))) (l t) b =
      b • parameterTangent (γ t) := by
    rw [← heqt, parameterTangent_coe]
    let L : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun x : ℝ => (x : AddCircle (1 : ℝ))) (l t)
    change L b = b • L 1
    simpa only [smul_eq_mul, mul_one] using L.map_smul b (1 : ℝ)
  have hcomp' : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun s => (l s : AddCircle (1 : ℝ))) J t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (b • parameterTangent (γ t))) := by
    refine hcomp.congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro r
    change ℝ at r
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun x : ℝ => (x : AddCircle (1 : ℝ))) (l t) (r • b) =
      r • (b • parameterTangent (γ t))
    erw [map_smul, hval]
    rfl
  exact hcomp'.congr_of_eventuallyEq heq.symm heqt.symm

theorem eqOn_of_periodic_ode {a b : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => β p.1 p.2)
      (Icc a b ×ˢ (univ : Set ℝ)))
    (hper : ∀ t ∈ Icc a b, Function.Periodic (β t) 1)
    {γ η : ℝ → AddCircle (1 : ℝ)}
    (hγ : ∀ t ∈ Icc a b, ∃ l : ℝ → ℝ,
      (fun s => (l s : AddCircle (1 : ℝ))) =ᶠ[𝓝[Icc a b] t] γ ∧
      HasDerivWithinAt l (β t (l t)) (Icc a b) t)
    (hη : ∀ t ∈ Icc a b, ∃ l : ℝ → ℝ,
      (fun s => (l s : AddCircle (1 : ℝ))) =ᶠ[𝓝[Icc a b] t] η ∧
      HasDerivWithinAt l (β t (l t)) (Icc a b) t)
    (hstart : γ a = η a) : EqOn γ η (Icc a b) := by
  obtain ⟨f, hf, hfeq⟩ := exists_contMDiff_extension_of_periodic hβ hper
  let X : ℝ → ∀ z : AddCircle (1 : ℝ), TangentSpace 𝓘(ℝ, ℝ) z :=
    fun t z => f (t, z) • parameterTangent z
  have hX := DifferentialGeometry.Analysis.ODE.autonomizedFieldJointC1_of_contMDiff
    X (contMDiff_parameterTangent_smul hf)
  have hcurve (σ : ℝ → AddCircle (1 : ℝ))
      (hσ : ∀ t ∈ Icc a b, ∃ l : ℝ → ℝ,
        (fun s => (l s : AddCircle (1 : ℝ))) =ᶠ[𝓝[Icc a b] t] σ ∧
        HasDerivWithinAt l (β t (l t)) (Icc a b) t) :
      ∀ t ∈ Icc a b,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) σ (Icc a b) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (σ t))) := by
    intro t ht
    obtain ⟨l, hleq, hld⟩ := hσ t ht
    have hval : f (t, σ t) = β t (l t) := by
      rw [← hleq.eq_of_nhdsWithin ht, hfeq t ht]
    simpa only [X, hval] using hasMFDerivWithinAt_of_local_lift ht hld hleq
  exact DifferentialGeometry.Analysis.ODE.forward_integral_curves_eqOn_of_jointC1
    X hX (fun t _ => γ t) (fun t _ => η t) 0 0
    (hcurve γ hγ) (hcurve η hη) hstart

end AddCircle

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/AddCircleUniqueness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/GaugeNormalizationUniqueness.lean ======
section


noncomputable section

open Set Filter Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem normalizing_localLift_hasDerivWithinAt
    {c : CurveMap M} {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    {α : ℝ → ℝ → ℝ} (hc : c.IsGeometricSolutionOn g J α)
    (φ : CircleReparametrization J)
    (hnormal : CurveMap.IsSolutionOn (I := I) (fun z t => c (φ.map t z) t) g J)
    {x t : ℝ} (ht : t ∈ J) (hJ : UniqueDiffWithinAt ℝ J t)
    {l : ℝ × ℝ → ℝ} (hl : ContDiffWithinAt ℝ ∞ l (univ ×ˢ J) (x, t))
    (hleq : ∀ᶠ p in 𝓝[univ ×ˢ J] (x, t),
      (l p : AddCircle (1 : ℝ)) = φ.map p.2 (p.1 : AddCircle (1 : ℝ))) :
    HasDerivWithinAt (fun s => l (x, s))
      (-(α (l (x, t)) t) / c.speed g (l (x, t)) t) J t := by
  let d : CurveMap M := fun z t => c (φ.map t z) t
  have hspaceMaps : MapsTo (fun y : ℝ => (y, t)) univ (univ ×ˢ J) :=
    fun _ _ => ⟨mem_univ _, ht⟩
  have hls : ContDiffAt ℝ ∞ (fun y => l (y, t)) x :=
    contDiffWithinAt_univ.mp (hl.comp x
      (contDiff_id.prodMk contDiff_const).contDiffWithinAt hspaceMaps)
  have hspace : ∀ᶠ y in 𝓝 x,
      (l (y, t) : AddCircle (1 : ℝ)) = φ.map t (y : AddCircle (1 : ℝ)) := by
    exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_id.prodMk continuous_const).continuousAt
      (Filter.Eventually.of_forall (fun _ => hspaceMaps trivial))).eventually hleq
  have htimeMaps : MapsTo (fun s : ℝ => (x, s)) J (univ ×ˢ J) :=
    fun _ hs => ⟨mem_univ _, hs⟩
  have htime : ∀ᶠ s in 𝓝[J] t,
      (l (x, s) : AddCircle (1 : ℝ)) = φ.map s (x : AddCircle (1 : ℝ)) :=
    ((continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
      htimeMaps).eventually hleq
  have hlt : DifferentiableWithinAt ℝ (fun s => l (x, s)) J t :=
    (hl.comp t (contDiff_const.prodMk contDiff_id).contDiffWithinAt
      htimeMaps).differentiableWithinAt (by simp)
  have heqtime : (fun s : ℝ => d.lift x s) =ᶠ[𝓝[J] t]
      (fun s => c.lift (l (x, s)) s) := by
    filter_upwards [htime] with s hs
    exact congrArg (fun z => c z s) hs.symm
  have heqspace : (fun y : ℝ => d.lift y t) =ᶠ[𝓝 x]
      (fun y => c.lift (l (y, t)) t) := by
    filter_upwards [hspace] with y hy
    exact congrArg (fun z => c z t) hy.symm
  have hcurv := CurveMap.curvatureVector_reparam c d g heqspace hc.smooth hc.immersed ht
    (hls.of_le (by simp)) (φ.deriv_localLift_ne_zero ht hl hleq)
  have hv : d.velocity (I := I) J x t =
      derivWithin (fun s => l (x, s)) J t • c.X (I := I) (l (x, t)) t +
        c.velocity (I := I) J (l (x, t)) t := by
    change mfderivWithin 𝓘(ℝ, ℝ) I (fun s => d.lift x s) J t (1 : ℝ) = _
    have hdv := congrArg (fun A : ℝ →L[ℝ] E => A 1)
      (heqtime.mfderivWithin_eq_of_mem (I := 𝓘(ℝ, ℝ)) (I' := I) ht)
    exact hdv.trans (CurveMap.mfderivWithin_lift_comp_time hc.smooth ht hJ hlt)
  have hnormalEq := hnormal.equation x t ht
  change d.velocity (I := I) J x t = d.curvatureVector g x t at hnormalEq
  rw [hv, hcurv, hc.equation (l (x, t)) t ht] at hnormalEq
  have hzero :
      (derivWithin (fun s => l (x, s)) J t +
        α (l (x, t)) t / c.speed g (l (x, t)) t) •
          (c.X (I := I) (l (x, t)) t : E) = 0 := by
    rw [add_smul, div_eq_mul_inv, mul_smul]
    apply add_right_cancel (b := c.curvatureVector g (l (x, t)) t)
    rw [zero_add]
    calc
      _ = derivWithin (fun s => l (x, s)) J t • c.X (I := I) (l (x, t)) t +
          (c.curvatureVector g (l (x, t)) t +
            α (l (x, t)) t • c.unitTangent g (l (x, t)) t) := by
        simp only [CurveMap.unitTangent]
        abel
      _ = _ := hnormalEq
  have hscalar := (smul_eq_zero.mp hzero).resolve_right (hc.immersed _ _ ht)
  have hderiv : derivWithin (fun s => l (x, s)) J t =
      -(α (l (x, t)) t) / c.speed g (l (x, t)) t := by
    rw [neg_div]
    linarith
  rw [← hderiv]
  exact hlt.hasDerivWithinAt

theorem CurveMap.IsGeometricSolutionOn.reparametrization_eqOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g)
    {a b : ℝ} (hJ : Icc a b ⊆ D.regular)
    {c : CurveMap M} {α : ℝ → ℝ → ℝ}
    (hc : c.IsGeometricSolutionOn g (Icc a b) α)
    (φ ψ : CircleReparametrization (Icc a b))
    (hφ : CurveMap.IsSolutionOn (I := I) (fun z t => c (φ.map t z) t) g (Icc a b))
    (hψ : CurveMap.IsSolutionOn (I := I) (fun z t => c (ψ.map t z) t) g (Icc a b))
    (hstart : ∀ z, φ.map a z = ψ.map a z) : EqOn φ.map ψ.map (Icc a b) := by
  rcases lt_or_ge a b with hab | hba
  swap
  · intro t ht
    have hta : t = a := le_antisymm (ht.2.trans hba) ht.1
    subst t
    ext z
    exact hstart z
  let β : ℝ → ℝ → ℝ := fun t x => -(α x t / c.speed g x t)
  have hspeed := CurveMap.Field.smoothOn_speed g hG hJ c hc.smooth hc.immersed
  have hβraw : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => -(α p.1 p.2 / c.speed g p.1 p.2))
      (univ ×ˢ Icc a b) :=
    (hc.tangentSmooth.div hspeed
      (fun p hp => (c.speed_pos g hc.immersed p.1 p.2 hp.2).ne')).neg
  have hβ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => β p.1 p.2)
      (Icc a b ×ˢ univ) :=
    hβraw.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun p hp => ⟨hp.2, hp.1⟩)
  have hper : ∀ t ∈ Icc a b, Function.Periodic (β t) 1 :=
    fun _ ht => hc.neg_tangent_div_speed_periodic ht
  have hdata (θ : CircleReparametrization (Icc a b))
      (hθ : CurveMap.IsSolutionOn (I := I) (fun z t => c (θ.map t z) t) g (Icc a b))
      (x : ℝ) : ∀ t ∈ Icc a b, ∃ l : ℝ → ℝ,
        (fun s => (l s : AddCircle (1 : ℝ))) =ᶠ[𝓝[Icc a b] t]
          (fun s => θ.map s (x : AddCircle (1 : ℝ))) ∧
        HasDerivWithinAt l (β t (l t)) (Icc a b) t := by
    intro t ht
    obtain ⟨l, hl, hleq⟩ := θ.smooth x t ht
    refine ⟨fun s => l (x, s), ?_, ?_⟩
    · have hm : MapsTo (fun s : ℝ => (x, s)) (Icc a b) (univ ×ˢ Icc a b) :=
        fun _ hs => ⟨mem_univ _, hs⟩
      exact ((continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
        hm).eventually hleq
    · simpa only [β, neg_div] using
        normalizing_localLift_hasDerivWithinAt hc θ hθ ht (uniqueDiffOn_Icc hab t ht) hl hleq
  intro t ht
  ext z
  obtain ⟨x, hx⟩ : ∃ x : ℝ, (x : AddCircle (1 : ℝ)) = z :=
    ⟨_, AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (0 : ℝ))⟩
  rw [← hx]
  exact AddCircle.eqOn_of_periodic_ode hβ hper (hdata φ hφ x) (hdata ψ hψ x)
    (hstart (x : AddCircle (1 : ℝ))) ht

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

noncomputable section

open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem CurveMap.IsSolutionOn.eqOn_of_parabolic_reparametrizations
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g)
    {a b : ℝ} (hJD : Icc a b ⊆ D.regular)
    {c₁ c₂ d : CurveMap M}
    (hc₁ : c₁.IsSolutionOn g (Icc a b)) (hc₂ : c₂.IsSolutionOn g (Icc a b))
    (hdequation : ∀ x t, t ∈ Icc a b → d.velocity (I := I) (Icc a b) x t =
      d.speed g x t ^ (-2 : ℤ) • d.Dx g d.X x t)
    (P Q : CircleReparametrization (Icc a b))
    (hP : ∀ z t, t ∈ Icc a b → d z t = c₁ (P.map t z) t)
    (hQ : ∀ z t, t ∈ Icc a b → d z t = c₂ (Q.map t z) t)
    (hstart : P.map a = Q.map a) :
    ∀ z t, t ∈ Icc a b → c₁ z t = c₂ z t := by
  have hPinverse (z : AddCircle (1 : ℝ)) (t : ℝ) (ht : t ∈ Icc a b) :
      d (P.symm.map t z) t = c₁ z t := by
    rw [CircleReparametrization.symm_map, hP _ _ ht, Homeomorph.apply_symm_apply]
  have hQinverse (z : AddCircle (1 : ℝ)) (t : ℝ) (ht : t ∈ Icc a b) :
      d (Q.symm.map t z) t = c₂ z t := by
    rw [CircleReparametrization.symm_map, hQ _ _ ht, Homeomorph.apply_symm_apply]
  rcases lt_or_ge a b with hab | hba
  swap
  · intro z t ht
    have hta : t = a := le_antisymm (ht.2.trans hba) ht.1
    subst t
    rw [← hPinverse z a ht, ← hQinverse z a ht]
    simp only [CircleReparametrization.symm_map, hstart]
  have hnormalP : CurveMap.IsSolutionOn (I := I)
      (fun z t => d (P.symm.map t z) t) g (Icc a b) :=
    CurveMap.isSolutionOn_congr
      (fun x t ht => hPinverse (x : AddCircle (1 : ℝ)) t ht) hc₁
  have hnormalQ : CurveMap.IsSolutionOn (I := I)
      (fun z t => d (Q.symm.map t z) t) g (Icc a b) :=
    CurveMap.isSolutionOn_congr
      (fun x t ht => hQinverse (x : AddCircle (1 : ℝ)) t ht) hc₂
  have hd : d.SmoothOn (I := I) (Icc a b) :=
    (hc₁.smooth.reparam P).congr
      (fun p hp => hP (p.1 : AddCircle (1 : ℝ)) p.2 hp.2)
  have hdi : d.ImmersedOn (I := I) (Icc a b) := by
    intro x t ht
    rw [CurveMap.X_congr (c := d) (d := fun z s => c₁ (P.map s z) s)
      (t := t) (fun y => hP (y : AddCircle (1 : ℝ)) t ht) x]
    exact (hc₁.immersed.reparam hc₁.smooth P) x t ht
  have hgeo := CurveMap.isGeometricSolutionOn_of_parabolicGauge hG
    (uniqueDiffOn_Icc hab) hJD hd hdi hdequation
  have hmaps := hgeo.reparametrization_eqOn hG hJD P.symm Q.symm hnormalP hnormalQ
    (fun z => by simp only [CircleReparametrization.symm_map, hstart])
  intro z t ht
  rw [← hPinverse z t ht, ← hQinverse z t ht, hmaps ht]

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/GaugeNormalizationUniqueness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParabolicReparametrization.lean ======
section


noncomputable section

open Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

private theorem reparametrization_lift_slices {J : Set ℝ}
    (P : CircleReparametrization J) {x t : ℝ} (ht : t ∈ J)
    {l : ℝ × ℝ → ℝ} (hl : ContDiffWithinAt ℝ ∞ l (univ ×ˢ J) (x, t))
    (heq : ∀ᶠ p in 𝓝[univ ×ˢ J] (x, t),
      (l p : AddCircle (1 : ℝ)) = P.map p.2 (p.1 : AddCircle (1 : ℝ))) :
    ContDiffAt ℝ ∞ (fun y => l (y, t)) x ∧
      DifferentiableWithinAt ℝ (fun s => l (x, s)) J t ∧
      (∀ᶠ y in 𝓝 x, (l (y, t) : AddCircle (1 : ℝ)) =
        P.map t (y : AddCircle (1 : ℝ))) ∧
      (∀ᶠ s in 𝓝[J] t, (l (x, s) : AddCircle (1 : ℝ)) =
        P.map s (x : AddCircle (1 : ℝ))) := by
  have hs : MapsTo (fun y : ℝ => (y, t)) univ (univ ×ˢ J) :=
    fun _ _ => ⟨mem_univ _, ht⟩
  have htime : MapsTo (fun s : ℝ => (x, s)) J (univ ×ˢ J) :=
    fun _ h => ⟨mem_univ _, h⟩
  refine ⟨contDiffWithinAt_univ.mp
    (hl.comp x (contDiff_id.prodMk contDiff_const).contDiffWithinAt hs),
    (hl.comp t (contDiff_const.prodMk contDiff_id).contDiffWithinAt htime).differentiableWithinAt
      (by simp), ?_, ?_⟩
  · exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_id.prodMk continuous_const).continuousAt
      (Filter.Eventually.of_forall (fun _ => hs trivial))).eventually heq
  · have hi : Continuous (fun s : ℝ => (x, s)) := continuous_const.prodMk continuous_id
    exact (hi.continuousWithinAt.tendsto_nhdsWithin htime).eventually heq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem speed_reparam_eq_of_induced_metric
    {c : CurveMap M} {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (P : CircleReparametrization J)
    (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (hmetric : ∀ (y t : ℝ), t ∈ J →
      (h t).inner (y : AddCircle (1 : ℝ))
          (AddCircle.parameterTangent (y : AddCircle (1 : ℝ)))
          (AddCircle.parameterTangent (y : AddCircle (1 : ℝ))) =
        (g t).inner (c.lift y t) (c.X (I := I) y t) (c.X (I := I) y t))
    {x t : ℝ} (ht : t ∈ J) :
    CurveMap.speed (fun z s => P.map s z) h x t =
      CurveMap.speed (fun z s => c (P.map s z) s) g x t := by
  let q : CurveMap (AddCircle (1 : ℝ)) := fun z _ => z
  obtain ⟨l, hl, heq⟩ := P.smooth x t ht
  obtain ⟨hls, -, hspace, -⟩ := reparametrization_lift_slices P ht hl heq
  have hqd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun y => q.lift y t) (l (x, t)) :=
    AddCircle.contMDiff_coe.mdifferentiableAt (by simp)
  have hcd := (c.smooth_slice hc ht).mdifferentiableAt (x := l (x, t)) (by simp)
  have hqeq : (fun y : ℝ => (P.map t (y : AddCircle (1 : ℝ)))) =ᶠ[𝓝 x]
      (fun y => q.lift (l (y, t)) t) := Filter.EventuallyEq.symm hspace
  have hceq : (fun y : ℝ => c (P.map t (y : AddCircle (1 : ℝ))) t) =ᶠ[𝓝 x]
      (fun y => c.lift (l (y, t)) t) := by
    filter_upwards [hspace] with y hy
    exact congrArg (fun z => c z t) hy.symm
  rw [CurveMap.speed_reparam q (fun z s => P.map s z) h hqeq hqd
      (hls.differentiableAt (by simp)),
    CurveMap.speed_reparam c (fun z s => c (P.map s z) s) g hceq hcd
      (hls.differentiableAt (by simp))]
  congr 1
  change Real.sqrt ((h t).inner (l (x, t) : AddCircle (1 : ℝ))
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun y : ℝ => (y : AddCircle (1 : ℝ))) (l (x, t)) 1)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun y : ℝ => (y : AddCircle (1 : ℝ))) (l (x, t)) 1)) = _
  erw [← AddCircle.parameterTangent_coe, hmetric _ _ ht]
  rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless]

theorem CurveMap.IsSolutionOn.parabolic_equation_reparam
    {c : CurveMap M} {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hc : c.IsSolutionOn g J) (P : CircleReparametrization J)
    (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (hJ : UniqueDiffOn ℝ J)
    (hmetric : ∀ (y t : ℝ), t ∈ J →
      (h t).inner (y : AddCircle (1 : ℝ))
          (AddCircle.parameterTangent (y : AddCircle (1 : ℝ)))
          (AddCircle.parameterTangent (y : AddCircle (1 : ℝ))) =
        (g t).inner (c.lift y t) (c.X (I := I) y t) (c.X (I := I) y t))
    (hparametric : ∀ x t, t ∈ J →
      CurveMap.velocity (I := 𝓘(ℝ, ℝ)) (fun z s => P.map s z) J x t =
        CurveMap.speed (fun z s => P.map s z) h x t ^ (-2 : ℤ) •
          CurveMap.Dx (fun z s => P.map s z) h (CurveMap.X (fun z s => P.map s z)) x t) :
    let d : CurveMap M := fun z t => c (P.map t z) t
    d.SmoothOn (I := I) J ∧ d.ImmersedOn (I := I) J ∧
      ∀ x t, t ∈ J → d.velocity (I := I) J x t =
        d.speed g x t ^ (-2 : ℤ) • d.Dx g d.X x t := by
  let d : CurveMap M := fun z t => c (P.map t z) t
  let ψ : CurveMap (AddCircle (1 : ℝ)) := fun z t => P.map t z
  let q : CurveMap (AddCircle (1 : ℝ)) := fun z _ => z
  have hq : q.SmoothOn (I := 𝓘(ℝ, ℝ)) J :=
    staticCurve_smoothOn id AddCircle.contMDiff_coe J
  have hqi : q.ImmersedOn (I := 𝓘(ℝ, ℝ)) J := by
    intro y t ht
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun y : ℝ => (y : AddCircle (1 : ℝ))) y 1 ≠ 0
    erw [← AddCircle.parameterTangent_coe]
    exact AddCircle.parameterTangent_ne_zero _
  have hψ : ψ.SmoothOn (I := 𝓘(ℝ, ℝ)) J := hq.reparam P
  have hψi : ψ.ImmersedOn (I := 𝓘(ℝ, ℝ)) J := hqi.reparam hq P
  have hd : d.SmoothOn (I := I) J := hc.smooth.reparam P
  have hdi : d.ImmersedOn (I := I) J := hc.immersed.reparam hc.smooth P
  refine ⟨hd, hdi, ?_⟩
  intro x t ht
  obtain ⟨l, hl, heq⟩ := P.smooth x t ht
  obtain ⟨hls, hlt, hspace, htime⟩ := reparametrization_lift_slices P ht hl heq
  have hnonzero := P.deriv_localLift_ne_zero ht hl heq
  have hcd := (c.smooth_slice hc.smooth ht).mdifferentiableAt (x := l (x, t)) (by simp)
  have hqd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun y => q.lift y t) (l (x, t)) :=
    AddCircle.contMDiff_coe.mdifferentiableAt (by simp)
  have hqeq : (fun y : ℝ => ψ.lift y t) =ᶠ[𝓝 x]
      (fun y => q.lift (l (y, t)) t) := Filter.EventuallyEq.symm hspace
  have hceq : (fun y : ℝ => d.lift y t) =ᶠ[𝓝 x]
      (fun y => c.lift (l (y, t)) t) := by
    filter_upwards [hspace] with y hy
    exact congrArg (fun z => c z t) hy.symm
  have hdX := CurveMap.X_reparam c d hceq hcd (hls.differentiableAt (by simp))
  have hψX := CurveMap.X_reparam q ψ hqeq hqd (hls.differentiableAt (by simp))
  have hspeed : (fun y => ψ.speed h y t) = (fun y => d.speed g y t) :=
    funext fun y => speed_reparam_eq_of_induced_metric hc.smooth P h hmetric ht
  have hψvel := hparametric x t ht
  have hzero := curvatureVector_eq_zero_of_finrank_eq_one (I := 𝓘(ℝ, ℝ))
    (Module.finrank_self ℝ) h hψ hψi (x := x) ht
  rw [(parabolic_gauge_velocity h ψ hψ hψi x t ht).2, hzero, zero_add] at hψvel
  have hspeedat : ψ.speed h x t = d.speed g x t := congrFun hspeed x
  rw [hspeed, hspeedat, hψX] at hψvel
  erw [smul_smul] at hψvel
  have hqtime : (fun s : ℝ => ψ.lift x s) =ᶠ[𝓝[J] t]
      (fun s => q.lift (l (x, s)) s) := Filter.EventuallyEq.symm htime
  have hψderiv := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1)
    (hqtime.mfderivWithin_eq_of_mem (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) ht)
  have hqchain := CurveMap.mfderivWithin_lift_comp_time hq ht (hJ t ht) hlt
  have hqvelocity : q.velocity (I := 𝓘(ℝ, ℝ)) J (l (x, t)) t = 0 :=
    staticCurve_velocity id J _ _
  rw [hqvelocity, add_zero] at hqchain
  have hscalar : derivWithin (fun s => l (x, s)) J t =
      (deriv (fun y => d.speed g y t) x / d.speed g x t ^ 3) *
        deriv (fun y => l (y, t)) x := by
    apply smul_left_injective ℝ (hqi (l (x, t)) t ht)
    exact (hψderiv.trans hqchain).symm.trans hψvel
  have hdtime : (fun s : ℝ => d.lift x s) =ᶠ[𝓝[J] t]
      (fun s => c.lift (l (x, s)) s) := by
    filter_upwards [htime] with s hs
    exact congrArg (fun z => c z s) hs.symm
  have hdderiv := congrArg (fun A : ℝ →L[ℝ] E => A 1)
    (hdtime.mfderivWithin_eq_of_mem (I := 𝓘(ℝ, ℝ)) (I' := I) ht)
  have hdchain := CurveMap.mfderivWithin_lift_comp_time hc.smooth ht (hJ t ht) hlt
  have hcurvature := CurveMap.curvatureVector_reparam c d g hceq hc.smooth hc.immersed ht
    (hls.of_le (by simp)) hnonzero
  have hvelocity : (d.velocity (I := I) J x t : E) =
      derivWithin (fun s => l (x, s)) J t • (c.X (I := I) (l (x, t)) t : E) +
        (c.velocity (I := I) J (l (x, t)) t : E) := hdderiv.trans hdchain
  rw [hscalar, hc.equation _ _ ht] at hvelocity
  change (d.velocity (I := I) J x t : E) =
    d.speed g x t ^ (-2 : ℤ) • (d.Dx g d.X x t : E)
  rw [(parabolic_gauge_velocity g d hd hdi x t ht).2]
  rw [hcurvature, hdX]
  erw [smul_smul]
  erw [add_comm]
  exact hvelocity

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParabolicReparametrization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ReparametrizationExistence.lean ======
section


noncomputable section

open Set Filter Function
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

private theorem exists_extended_affine_periodic_lift
    {a b : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (univ ×ˢ Icc a b))
    (hp : ∀ p ∈ univ ×ˢ Icc a b, g (p.1 + 1, p.2) = g p + 1)
    (hinit : ∀ x, g (x, a) = x) (hab : a ≤ b) :
    ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ ∞ F ∧
      (∀ t x, F (t, x + 1) = F (t, x) + 1) ∧
      (∀ t ∈ Icc a b, ∀ x, F (t, x) = g (x, t)) ∧
      ∀ x, F (a, x) = x := by
  let beta : ℝ → ℝ → ℝ := fun t x => g (x, t) - x
  have hbeta : ContDiffOn ℝ ∞ (Function.uncurry beta) (Icc a b ×ˢ univ) :=
    (hg.comp (s := Icc a b ×ˢ univ) (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun p hp => ⟨hp.2, hp.1⟩)).sub contDiffOn_snd
  have hbper : ∀ t ∈ Icc a b, Periodic (beta t) 1 := by
    intro t ht x
    change g (x + 1, t) - (x + 1) = g (x, t) - x
    rw [hp (x, t) ⟨mem_univ x, ht⟩]
    ring
  obtain ⟨gamma, hgamma, hgammaeq⟩ :=
    AddCircle.exists_contMDiff_extension_of_periodic hbeta hbper
  let F : ℝ × ℝ → ℝ := fun p => p.2 + gamma (p.1, (p.2 : AddCircle (1 : ℝ)))
  have hF : ContDiff ℝ ∞ F := by
    have hcomp := hgamma.comp
      (contMDiff_fst.prodMk (AddCircle.contMDiff_coe.comp contMDiff_snd))
    have hreal : ContDiff ℝ ∞
        (fun p : ℝ × ℝ => gamma (p.1, (p.2 : AddCircle (1 : ℝ)))) := by
      rw [← contMDiff_iff_contDiff, ← chartedSpaceSelf_prod,
        modelWithCornersSelf_prod]
      exact hcomp
    exact contDiff_snd.add hreal
  have heq : ∀ t ∈ Icc a b, ∀ x, F (t, x) = g (x, t) := by
    intro t ht x
    change x + gamma (t, (x : AddCircle (1 : ℝ))) = _
    rw [hgammaeq t ht x]
    dsimp only [beta]
    ring
  refine ⟨F, hF, ?_, heq, fun x => (heq a ⟨le_rfl, hab⟩ x).trans (hinit x)⟩
  intro t x
  dsimp only [F]
  rw [AddCircle.coe_add_period]
  ring

private theorem exists_open_pos_deriv_of_affine_periodic_initial_identity
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hper : ∀ t x, F (t, x + 1) = F (t, x) + 1)
    {a : ℝ} (hinit : ∀ x, F (a, x) = x) :
    ∃ V : Set ℝ, IsOpen V ∧ a ∈ V ∧
      ∀ t ∈ V, ∀ x, 0 < deriv (fun y => F (t, y)) x := by
  let D : ℝ × ℝ → ℝ := fun p => fderiv ℝ F p (0, 1)
  have hD : ContDiff ℝ ∞ D :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hDder (t x : ℝ) : deriv (fun y => F (t, y)) x = D (t, x) := by
    exact ((hF.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).deriv
  have hDper : ∀ t, Periodic (fun x => D (t, x)) 1 := by
    intro t x
    change D (t, x + 1) = D (t, x)
    rw [← hDder t (x + 1), ← deriv_comp_add_const]
    have heq : (fun y => F (t, y + 1)) = fun y => F (t, y) + 1 := funext (hper t)
    rw [heq, deriv_add_const, hDder]
  let d : ℝ × AddCircle (1 : ℝ) → ℝ := fun p => (hDper p.1).lift p.2
  have hd : Continuous d :=
    (AddCircle.contMDiff_periodic_lift_family hD hDper).continuous
  have hda (z : AddCircle (1 : ℝ)) : d (a, z) = 1 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    change D (a, x) = 1
    rw [← hDder]
    have heq : (fun y => F (a, y)) = id := funext hinit
    rw [heq, deriv_id]
  obtain ⟨m, hm, V, hV, hbound⟩ :=
    DifferentialGeometry.Topology.Compactness.exists_pos_uniform_lower_bound
      (K := (univ : Set (AddCircle (1 : ℝ)))) (q₀ := a) isCompact_univ
      (d := fun p : AddCircle (1 : ℝ) × ℝ => d (p.2, p.1))
      (fun _ _ => hd.continuousAt.comp
        (continuousAt_snd.prodMk continuousAt_fst))
      (fun z _ => by rw [hda]; norm_num)
  obtain ⟨U, hUV, hU, haU⟩ := mem_nhds_iff.mp hV
  refine ⟨U, hU, haU, ?_⟩
  intro t ht x
  rw [hDder]
  exact hm.trans_le (hbound (x : AddCircle (1 : ℝ)) (mem_univ _) t (hUV ht))

private def homeomorph_of_affine_periodic_inverse
    (F R : ℝ → ℝ) (hF : Continuous F)
    (hpF : ∀ x, F (x + 1) = F x + 1)
    (hpR : ∀ x, R (x + 1) = R x + 1)
    (hleft : LeftInverse R F) (hright : RightInverse R F) :
    AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) := by
  have hperF : Periodic (fun x => (F x : AddCircle (1 : ℝ))) 1 := by
    intro x
    change (F (x + 1) : AddCircle (1 : ℝ)) = (F x : AddCircle (1 : ℝ))
    rw [hpF, AddCircle.coe_add_period]
  have hperR : Periodic (fun x => (R x : AddCircle (1 : ℝ))) 1 := by
    intro x
    change (R (x + 1) : AddCircle (1 : ℝ)) = (R x : AddCircle (1 : ℝ))
    rw [hpR, AddCircle.coe_add_period]
  let e : AddCircle (1 : ℝ) ≃ AddCircle (1 : ℝ) :=
    { toFun := hperF.lift
      invFun := hperR.lift
      left_inv := by
        intro z
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
        change ((R (F x) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))
        rw [hleft]
      right_inv := by
        intro z
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
        change ((F (R x) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))
        rw [hright] }
  have he : Continuous e :=
    ((AddCircle.continuous_mk' (1 : ℝ)).comp hF).quotient_liftOn' _
  exact he.homeoOfEquivCompactToT2

private theorem exists_smooth_homeomorph_family_of_affine_periodic_initial_identity
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hper : ∀ t x, F (t, x + 1) = F (t, x) + 1)
    {a : ℝ} (hinit : ∀ x, F (a, x) = x) :
    ∃ V : Set ℝ, IsOpen V ∧ a ∈ V ∧
      ∃ P : ℝ → (AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)),
        (∀ t ∈ V, ∀ x : ℝ, P t (x : AddCircle (1 : ℝ)) =
          (F (t, x) : AddCircle (1 : ℝ))) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × AddCircle (1 : ℝ) => P p.1 p.2) (V ×ˢ univ) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × AddCircle (1 : ℝ) => (P p.1).symm p.2) (V ×ˢ univ) := by
  classical
  obtain ⟨V, hV, haV, hpos⟩ :=
    exists_open_pos_deriv_of_affine_periodic_initial_identity hF hper hinit
  have hslice (t : ℝ) : ContDiff ℝ ∞ (fun x => F (t, x)) :=
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hbij (t : ℝ) (ht : t ∈ V) : Bijective (fun x => F (t, x)) := by
    have hmono := strictMono_of_deriv_pos (hpos t ht)
    let L : CircleDeg1Lift :=
      { toFun := fun x => F (t, x)
        monotone' := hmono.monotone
        map_add_one' := hper t }
    exact ⟨hmono.injective, (CircleDeg1Lift.continuous_iff_surjective L).mp
      (hslice t).continuous⟩
  have hvertical (t : ℝ) (ht : t ∈ V) (x : ℝ) : fderiv ℝ F (t, x) (0, 1) ≠ 0 := by
    have hd := ((hF.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).deriv
    rw [← hd]
    exact (hpos t ht x).ne'
  obtain ⟨R, hR, hleft, hright⟩ :=
    DifferentialGeometry.Analysis.exists_contDiffOn_inverse_of_bijective
      hV hF.contDiffOn hbij hvertical
  have hRp (t : ℝ) (ht : t ∈ V) (x : ℝ) : R (t, x + 1) = R (t, x) + 1 := by
    apply (hbij t ht).injective
    change F (t, R (t, x + 1)) = F (t, R (t, x) + 1)
    rw [hright t ht (x + 1), hper, hright t ht x]
  let P : ℝ → (AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) := fun t =>
    if ht : t ∈ V then homeomorph_of_affine_periodic_inverse
      (fun x => F (t, x)) (fun x => R (t, x)) (hslice t).continuous
      (hper t) (hRp t ht) (hleft t ht) (hright t ht)
    else Homeomorph.refl _
  have hP (t : ℝ) (ht : t ∈ V) (x : ℝ) :
      P t (x : AddCircle (1 : ℝ)) = (F (t, x) : AddCircle (1 : ℝ)) := by
    simp only [P, dite_eq_left ht]
    rfl
  have hPinv (t : ℝ) (ht : t ∈ V) (x : ℝ) :
      (P t).symm (x : AddCircle (1 : ℝ)) = (R (t, x) : AddCircle (1 : ℝ)) := by
    simp only [P, dite_eq_left ht]
    rfl
  refine ⟨V, hV, haV, P, hP, ?_, ?_⟩
  · apply AddCircle.contMDiffOn_of_comp_coe
    have hh : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × ℝ => (F p : AddCircle (1 : ℝ))) (V ×ˢ univ) := by
      have hh := AddCircle.contMDiff_coe.comp hF.contMDiff
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hh.contMDiffOn
    exact hh.congr (fun p hp => hP p.1 hp.1 p.2)
  · apply AddCircle.contMDiffOn_of_comp_coe
    have hh : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × ℝ => (R p : AddCircle (1 : ℝ))) (V ×ˢ univ) := by
      have hh := AddCircle.contMDiff_coe.comp_contMDiffOn hR.contMDiffOn
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hh
    exact hh.congr (fun p hp => hPinv p.1 hp.1 p.2)

theorem CurveMap.SmoothOn.exists_reparametrization_of_initial_identity
    {c : CurveMap (AddCircle (1 : ℝ))} {a b : ℝ} (hab : a < b)
    (hc : c.SmoothOn (I := 𝓘(ℝ, ℝ)) (Icc a b))
    (hinit : ∀ z, c z a = z) :
    ∃ tau > 0, a + tau ≤ b ∧ ∃ P : CircleReparametrization (Icc a (a + tau)),
      ∀ t ∈ Icc a (a + tau), ∀ z, P.map t z = c z t := by
  obtain ⟨g, hg, hglift, hgperiod, hginitial⟩ :=
    AddCircle.exists_contDiffOn_affine_periodic_lift_of_initial_identity hab.le hc
      (fun p => by simp only [CurveMap.lift, AddCircle.coe_add_period])
      (fun x => hinit (x : AddCircle (1 : ℝ)))
  obtain ⟨F, hF, hFperiod, hFg, hFinitial⟩ :=
    exists_extended_affine_periodic_lift hg hgperiod hginitial hab.le
  obtain ⟨V, hV, haV, P, hP, hPsmooth, hPinverse⟩ :=
    exists_smooth_homeomorph_family_of_affine_periodic_initial_identity hF hFperiod hFinitial
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds haV)
  let tau := min (r / 2) ((b - a) / 2)
  have htau : 0 < tau := lt_min (half_pos hr) (half_pos (sub_pos.mpr hab))
  have htaub : a + tau ≤ b := by
    have h := min_le_right (r / 2) ((b - a) / 2)
    dsimp only [tau]
    linarith
  have hsubV : Icc a (a + tau) ⊆ V := by
    intro t ht
    apply hrV
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have h := min_le_left (r / 2) ((b - a) / 2)
    have htupper := ht.2
    dsimp only [tau] at htupper
    linarith
  let Q : CircleReparametrization (Icc a (a + tau)) :=
    CircleReparametrization.ofContMDiffOn P
      (hPsmooth.mono (prod_mono hsubV (subset_refl _)))
      (hPinverse.mono (prod_mono hsubV (subset_refl _)))
  refine ⟨tau, htau, htaub, Q, ?_⟩
  intro t ht z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  change P t (x : AddCircle (1 : ℝ)) = c (x : AddCircle (1 : ℝ)) t
  rw [hP t (hsubV ht) x, hFg t ⟨ht.1, ht.2.trans htaub⟩ x]
  exact hglift (x, t) ⟨mem_univ x, ht.1, ht.2.trans htaub⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ReparametrizationExistence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Family/AddCircle.lean ======
section


noncomputable section

open Bundle Filter Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold Topology

namespace AddCircle

theorem exists_metricFamilySmoothOn_extension_of_positive_periodic
    {a b : ℝ} {q : ℝ × ℝ → ℝ}
    (hq : ContDiffOn ℝ ∞ q ((univ : Set ℝ) ×ˢ Icc a b))
    (hper : ∀ t ∈ Icc a b, Function.Periodic (fun x => q (x, t)) 1)
    (hpos : ∀ x : ℝ, ∀ t ∈ Icc a b, 0 < q (x, t)) :
    ∃ g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)),
      (∀ D : RealTimeInterval, MetricFamilySmoothOn D g) ∧
        ∀ t ∈ Icc a b, ∀ x : ℝ,
          (g t).inner (x : AddCircle (1 : ℝ))
            (parameterTangent (x : AddCircle (1 : ℝ)))
            (parameterTangent (x : AddCircle (1 : ℝ))) = q (x, t) := by
  have hswap : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => q (p.2, p.1))
      (Icc a b ×ˢ (univ : Set ℝ)) :=
    hq.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hp => ⟨hp.2, hp.1⟩)
  have hlog : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Real.log (q (p.2, p.1)))
      (Icc a b ×ˢ (univ : Set ℝ)) :=
    hswap.log (fun p hp => (hpos p.2 p.1 hp.1).ne')
  have hlogper : ∀ t ∈ Icc a b,
      Function.Periodic (fun x => Real.log (q (x, t))) 1 := by
    intro t ht x
    exact congrArg Real.log (hper t ht x)
  obtain ⟨γ, hγ, hγeq⟩ := exists_contMDiff_extension_of_periodic hlog hlogper
  let u : ℝ → C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯ := fun t =>
    ⟨fun z => γ (t, z) / 2,
      (hγ.comp (contMDiff_const.prodMk contMDiff_id)).div_const 2⟩
  let g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) :=
    fun t => DifferentialGeometry.conformalMetric flatMetric (u t)
  have hscale : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × AddCircle (1 : ℝ) => Real.exp (2 * (γ p / 2))) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (hγ.div_const 2))
  refine ⟨g, ?_, ?_⟩
  · intro D
    apply metricFamilySmoothOn_of_contMDiffOn
    exact (hscale.smul_bundle (flatMetric.contMDiff.comp contMDiff_snd)).contMDiffOn
  · intro t ht x
    change Real.exp (2 * (γ (t, (x : AddCircle (1 : ℝ))) / 2)) *
      flatMetric.inner (x : AddCircle (1 : ℝ))
        (parameterTangent (x : AddCircle (1 : ℝ)))
        (parameterTangent (x : AddCircle (1 : ℝ))) = q (x, t)
    rw [flatMetric_parameterTangent_unit, mul_one, hγeq t ht x]
    rw [show 2 * (Real.log (q (x, t)) / 2) = Real.log (q (x, t)) by ring]
    exact Real.exp_log (hpos x t ht)

theorem exists_metricFamilySmoothOn_extension_of_periodic_sq
    {a b : ℝ} {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ ∞ v ((univ : Set ℝ) ×ˢ Icc a b))
    (hper : ∀ t ∈ Icc a b, Function.Periodic (fun x => v (x, t)) 1)
    (hne : ∀ x : ℝ, ∀ t ∈ Icc a b, v (x, t) ≠ 0) :
    ∃ g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)),
      (∀ D : RealTimeInterval, MetricFamilySmoothOn D g) ∧
        ∀ t ∈ Icc a b, ∀ x : ℝ,
          (g t).inner (x : AddCircle (1 : ℝ))
            (parameterTangent (x : AddCircle (1 : ℝ)))
            (parameterTangent (x : AddCircle (1 : ℝ))) = v (x, t) ^ 2 := by
  apply exists_metricFamilySmoothOn_extension_of_positive_periodic (hv.pow 2)
  · intro t ht x
    exact congrArg (fun s : ℝ => s ^ 2) (hper t ht x)
  · intro x t ht
    exact sq_pos_of_ne_zero (hne x t ht)

end AddCircle
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Family/AddCircle.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/Embedding/ProductRetraction.lean ======
section


noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]

theorem exists_smooth_neighborhood_retraction_prod_of_compact :
    ∃ (n : ℕ) (e : M × F → EuclideanSpace ℝ (Fin n))
      (r : EuclideanSpace ℝ (Fin n) → M × F) (U : Set (EuclideanSpace ℝ (Fin n))),
      ContMDiff (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e ∧
      IsOpen U ∧ range e ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (I.prod 𝓘(ℝ, F)) ∞ r U ∧
      ∀ p, r (e p) = p := by
  obtain ⟨n, e₀, he₀, hemb, hi⟩ :=
    exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨r₀, U₀, hU₀, heU₀, hr₀, hleft⟩ :=
    Geometry.exists_smooth_neighborhood_retraction_of_isCompact
      he₀ hemb.isEmbedding hi (isCompact_univ : IsCompact (univ : Set M))
  have heU : range e₀ ⊆ U₀ := by simpa only [image_univ] using heU₀
  let V := EuclideanSpace ℝ (Fin n) × F
  let N := Module.finrank ℝ V
  let L : V ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let e : M × F → EuclideanSpace ℝ (Fin N) := fun p => L (e₀ p.1, p.2)
  let r : EuclideanSpace ℝ (Fin N) → M × F := fun q =>
    (r₀ (L.symm q).1, (L.symm q).2)
  let U : Set (EuclideanSpace ℝ (Fin N)) :=
    (fun q => (L.symm q).1) ⁻¹' U₀
  have hL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, V) ∞ L.symm :=
    L.symm.toDiffeomorph.contMDiff
  have hfirst : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun q => (L.symm q).1) :=
    contDiff_fst.contMDiff.comp hL
  have hsecond : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      𝓘(ℝ, F) ∞ (fun q => (L.symm q).2) :=
    contDiff_snd.contMDiff.comp hL
  refine ⟨N, e, r, U, ?_, ?_, ?_, ?_, ?_⟩
  · exact L.toDiffeomorph.contMDiff.comp
      ((he₀.comp contMDiff_fst).prodMk_space contMDiff_snd)
  · exact hU₀.preimage hfirst.continuous
  · rintro _ ⟨p, rfl⟩
    change (L.symm (L (e₀ p.1, p.2))).1 ∈ U₀
    rw [L.symm_apply_apply]
    exact heU (mem_range_self _)
  · exact (hr₀.comp hfirst.contMDiffOn (fun _ hq => hq)).prodMk hsecond.contMDiffOn
  · intro p
    change (r₀ (L.symm (L (e₀ p.1, p.2))).1,
      (L.symm (L (e₀ p.1, p.2))).2) = p
    rw [L.symm_apply_apply, hleft p.1 (heU (mem_range_self _))]

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Embedding/ProductRetraction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SobolevExistence.lean ======
section


open private ScalarVectorTimeCoefficients.radius from
  Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Sobolev.InitialState

open private CircleHsPi circleHsPiInclusion from
  Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.AddCircleShiftedCoefficients
open private ambientSobolev ScalarVectorTimeCoefficients ambientCoefficients from
  Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Sobolev.InitialState
open private parameterDerivativeForcingFieldLift ambientSobolevSolutionFacts ambient_retraction_contMDiff_two_and_immersed_of_parameterDerivative_lift ambient_retraction_parametric_equation_of_parameterDerivative_lift ambient_retraction_smooth_of_contDiffOn ambient_retraction_exists_reparametrization_of_contDiffOn from
  Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Sobolev.SpatialRegularity
open private ambient_sobolev_solution_exists_with_smooth_chart from
  Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Sobolev.Regularity

noncomputable section
open MeasureTheory Filter Set
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.SmoothImmersion
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Curvature
open AddCircle (parameterPrincipalOperatorHsPi parameterPrincipalOperatorH0Pi)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {n : ℕ}
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

variable (c₀ : SmoothImmersion (I := I) (M := M))
variable (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval} (ht : 0 ∈ D.regular)
    {e : M → EuclideanSpace ℝ (Fin n)} (he : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e)
    {r : EuclideanSpace ℝ (Fin n) → M} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
variable (hr : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ r U)
variable (hEU : Set.range e ⊆ U) (hleft : ∀ p, r (e p) = p) (β : U)
variable (hG : MetricFamilySmoothOn D (fun t => Geometry.Riemannian.retractionMetric (g t) he hr))

private theorem ambient_sobolev_solution_exists_with_reparametrization [I.Boundaryless]
    (hg : MetricFamilySmoothOn D g) :
    let C := ambientCoefficients c₀ g ht he hr hEU hleft β hG
    let g₀ := c₀.pullbackMetric (g 0)
    let f₀ := ambientSobolev c₀ (g 0) e he (((1 : ℕ) : ℝ) + 2)
    let P := circleHsPiInclusion g₀ (Fin n)
      (show (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 2 by norm_num)
    let S := circleHsPiInclusion g₀ (Fin n)
      (show (1 : ℝ) ≤ ((1 : ℕ) : ℝ) by norm_num)
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ScalarVectorTimeCoefficients.radius C ∧ ρ ≤ 1 ∧
      ∃ (T : ℝ) (hT : 0 < T), T ≤ ρ ∧
        ∃ (u : timeH1 (CircleHsPi g₀ (Fin n) ((1 : ℕ) : ℝ)) T)
          (gforce : timeL2 (CircleHsPi g₀ (Fin n) ((1 : ℕ) : ℝ)) T),
          ambientSobolevSolutionFacts c₀ g ht he hr hEU hleft β hG ρ hT u gforce ∧
            parameterDerivativeForcingFieldLift g₀ hT gforce ∧
            let d : CurveMap (EuclideanSpace ℝ (Fin n)) := fun z t => WithLp.toLp 2
              (scalarH1PiToContinuous g₀ (P f₀ + S (u.toFun t)) z)
            let c : CurveMap M := fun z t => r (d z t)
            (∀ z, c z 0 = c₀.map z) ∧
              (∀ z t, t ∈ Icc 0 T → e (c z t) = d z t) ∧
              c.SmoothOn (I := I) (Icc 0 T) ∧
              c.ImmersedOn (I := I) (Icc 0 T) ∧
              ∃ φ : CircleReparametrization (Icc 0 T),
                (∀ z, φ.map 0 z = z) ∧
                CurveMap.IsSolutionOn (I := I) (fun z t => c (φ.map t z) t) g (Icc 0 T) ∧
                (∀ z, c (φ.map 0 z) 0 = c₀.map z) ∧
                (∀ z t, t ∈ Icc 0 T → e (c (φ.map t z) t) = d (φ.map t z) t) ∧
                ∀ t, t ∈ Icc 0 T →
                  range (fun z => e (c (φ.map t z) t)) = range (fun z => d z t) := by
  intro C g₀ f₀ P S
  obtain ⟨ρ, hρ, hρC, hρ1, T, hT, hTρ, u, gforce, hfacts, hlift, hsmooth⟩ :=
    ambient_sobolev_solution_exists_with_smooth_chart c₀ g ht he hr hEU hleft β hG
  refine ⟨ρ, hρ, hρC, hρ1, T, hT, hTρ, u, gforce, hfacts, hlift, ?_⟩
  exact ambient_retraction_exists_reparametrization_of_contDiffOn
    c₀ g ht he hr hEU hleft β hG hg hT hTρ hρC u gforce hfacts hlift hsmooth

include ht he hr hEU hleft β hG in
private theorem exists_solution_of_smooth_retraction [I.Boundaryless]
    (hg : MetricFamilySmoothOn D g) :
    ∃ T : ℝ, 0 < T ∧ ∃ c : CurveMap M,
      c.IsSolutionOn (I := I) g (Icc 0 T) ∧ ∀ z, c z 0 = c₀.map z := by
  obtain ⟨ρ, _, _, _, T, hT, _, u, gforce, _, _,
      _, _, _, _, φ, _, hsol, hinit, _, _⟩ :=
    ambient_sobolev_solution_exists_with_reparametrization
      c₀ g ht he hr hEU hleft β hG hg
  exact ⟨T, hT, _, hsol, hinit⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.SmoothImmersion

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
open DifferentialGeometry.Geometry.Curvature
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {n : ℕ}

private theorem curve_shortening_local_existence_of_retraction [I.Boundaryless]
    {D : RealTimeInterval} {a b : ℝ}
    (B : SmoothMetricWindow (I := I) (M := M) D a b)
    {e : M → EuclideanSpace ℝ (Fin n)}
    (he : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e)
    {r : EuclideanSpace ℝ (Fin n) → M}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hr : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ r U)
    (hEU : range e ⊆ U) (hleft : ∀ p, r (e p) = p) :
    curveShorteningLocalExistence (I := I) (M := M) B := by
  intro t₀ ht₀ c₀
  let gshift : ℝ → SmoothRiemannianMetric I M := fun s => B.family.metric (s + t₀)
  have hgshift : MetricFamilySmoothOn (D.timeShift t₀) gshift := B.smooth.timeShift t₀
  have hzero : (0 : ℝ) ∈ (D.timeShift t₀).regular := by
    change 0 + t₀ ∈ D.regular
    simpa only [zero_add] using B.regular ⟨ht₀.1, ht₀.2.le⟩
  let β : U := ⟨e (c₀.map 0), hEU (mem_range_self _)⟩
  have hG := metricFamilySmoothOn_retractionMetric gshift hgshift he hr
  obtain ⟨T, hT, c, hc, hinit⟩ :=
    SmoothImmersion.exists_solution_of_smooth_retraction
      c₀ gshift hzero he hr hEU hleft β hG hgshift
  let τ := min T (b - t₀)
  have hτ : 0 < τ := lt_min hT (sub_pos.mpr ht₀.2)
  have hτT : τ ≤ T := min_le_left _ _
  have hτb : t₀ + τ ≤ b := by
    have hle : τ ≤ b - t₀ := min_le_right _ _
    linarith
  have hmap : MapsTo (fun t : ℝ => t + -t₀) (Icc t₀ (t₀ + τ)) (Icc 0 T) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hshifted := hc.time_translate (-t₀) hmap
    (uniqueDiffOn_Icc (by linarith : t₀ < t₀ + τ))
  let d : CurveMap M := fun z t => c z (t + -t₀)
  have hd : d.IsSolutionOn (I := I) B.family.metric (Icc t₀ (t₀ + τ)) := by
    simpa only [gshift, neg_add_cancel_right] using hshifted
  refine ⟨τ, hτ, hτb, d, hd, ?_⟩
  intro z
  change c z (t₀ + -t₀) = c₀.map z
  rw [add_neg_cancel]
  exact hinit z

theorem curveShorteningLocalExistence_of_compact
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {D : RealTimeInterval} {a b : ℝ}
    (B : SmoothMetricWindow (I := I) (M := M) D a b) :
    curveShorteningLocalExistence (I := I) (M := M) B := by
  intro t₀ ht₀ c₀
  let : Nonempty M := ⟨c₀.map 0⟩
  obtain ⟨n, e, he, hemb, hi⟩ :=
    exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨r, V, hV, heV, hr, hleft⟩ :=
    DifferentialGeometry.Geometry.exists_smooth_neighborhood_retraction
      he hemb.isEmbedding hi
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨V, hV⟩
  have hrU : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ r U := hr
  exact curve_shortening_local_existence_of_retraction
    (I := I) (M := M) (n := n) B he hrU heV hleft t₀ ht₀ c₀

theorem curveShorteningParabolicGaugeLocalExistence_of_compact
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {D : RealTimeInterval} {a b : ℝ}
    (B : SmoothMetricWindow (I := I) (M := M) D a b) :
    curveShorteningParabolicGaugeLocalExistence (I := I) (M := M) B := by
  intro t₀ ht₀ c₀
  obtain ⟨τ, hτ, hτb, c, hc, hinit⟩ :=
    curveShorteningLocalExistence_of_compact B t₀ ht₀ c₀
  refine ⟨τ, hτ, hτb, c, hc.smooth, hinit, ?_⟩
  intro x t ht
  have hpar := parabolic_gauge_velocity (I := I) B.family.metric c
    hc.smooth hc.immersed x t ht
  rw [hc.equation x t ht, hpar.2, add_sub_cancel_right]

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end

noncomputable section
open MeasureTheory Filter Set
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.SmoothImmersion
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Curvature
open AddCircle (parameterPrincipalOperatorHsPi parameterPrincipalOperatorH0Pi)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {n : ℕ}
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

variable (c₀ : SmoothImmersion (I := I) (M := M))
variable (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval} (ht : 0 ∈ D.regular)
    {e : M → EuclideanSpace ℝ (Fin n)} (he : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e)
    {r : EuclideanSpace ℝ (Fin n) → M} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
variable (hr : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ r U)
variable (hEU : Set.range e ⊆ U) (hleft : ∀ p, r (e p) = p) (β : U)
variable (hG : MetricFamilySmoothOn D (fun t => Geometry.Riemannian.retractionMetric (g t) he hr))

include ht he hr hEU hleft β hG in
private theorem exists_parametric_solution_of_smooth_retraction [I.Boundaryless] :
    ∃ T : ℝ, 0 < T ∧ ∃ c : CurveMap M,
      c.SmoothOn (I := I) (Icc 0 T) ∧ c.ImmersedOn (I := I) (Icc 0 T) ∧
      (∀ z, c z 0 = c₀.map z) ∧
      ∀ x t, t ∈ Icc 0 T → c.velocity (I := I) (Icc 0 T) x t =
        c.speed g x t ^ (-2 : ℤ) • c.Dx g c.X x t := by
  obtain ⟨ρ, hρ, hρC, hρ1, T, hT, hTρ, u, gforce, hfacts, hlift, hsmooth⟩ :=
    ambient_sobolev_solution_exists_with_smooth_chart c₀ g ht he hr hEU hleft β hG
  let g₀ := c₀.pullbackMetric (g 0)
  let f₀ := ambientSobolev c₀ (g 0) e he (((1 : ℕ) : ℝ) + 2)
  let P := circleHsPiInclusion g₀ (Fin n)
    (show (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 2 by norm_num)
  let S := circleHsPiInclusion g₀ (Fin n)
    (show (1 : ℝ) ≤ ((1 : ℕ) : ℝ) by norm_num)
  let d : CurveMap (EuclideanSpace ℝ (Fin n)) := fun z t => WithLp.toLp 2
    (scalarH1PiToContinuous g₀ (P f₀ + S (u.toFun t)) z)
  let c : CurveMap M := fun z t => r (d z t)
  have hfinite := ambient_retraction_contMDiff_two_and_immersed_of_parameterDerivative_lift
    c₀ g ht he hr hEU hleft β hG hT hTρ hρC u gforce hfacts hlift
  have hcsm : c.SmoothOn (I := I) (Icc 0 T) :=
    ambient_retraction_smooth_of_contDiffOn
      c₀ g ht he hr hEU hleft β hG hT hTρ hρC u gforce hfacts hsmooth
  have hparam := ambient_retraction_parametric_equation_of_parameterDerivative_lift
    c₀ g ht he hr hEU hleft β hG hT hTρ hρC u gforce hfacts hlift
  exact ⟨T, hT, c, hcsm, hfinite.2.2.2, hfinite.1, hparam⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.SmoothImmersion
end

noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.SmoothImmersion
open DifferentialGeometry.Geometry.Curvature

theorem exists_parametric_solution_of_compact
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    (c₀ : SmoothImmersion (I := I) (M := M))
    (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval}
    (ht : 0 ∈ D.regular) (hg : MetricFamilySmoothOn D g) :
    ∃ T : ℝ, 0 < T ∧ ∃ c : CurveMap M,
      c.SmoothOn (I := I) (Icc 0 T) ∧ c.ImmersedOn (I := I) (Icc 0 T) ∧
      (∀ z, c z 0 = c₀.map z) ∧
      ∀ x t, t ∈ Icc 0 T → c.velocity (I := I) (Icc 0 T) x t =
        c.speed g x t ^ (-2 : ℤ) • c.Dx g c.X x t := by
  let : Nonempty M := ⟨c₀.map 0⟩
  obtain ⟨n, e, he, hemb, hi⟩ :=
    exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨r, V, hV, heV, hr, hleft⟩ :=
    DifferentialGeometry.Geometry.exists_smooth_neighborhood_retraction
      he hemb.isEmbedding hi
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨V, hV⟩
  have hrU : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ r U := hr
  let β : U := ⟨e (c₀.map 0), heV (mem_range_self _)⟩
  have hG := metricFamilySmoothOn_retractionMetric g hg he hrU
  exact exists_parametric_solution_of_smooth_retraction c₀ g ht he hrU heV hleft β hG

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.SmoothImmersion
end

section

open private
  DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.SmoothImmersion.exists_initial_interval_eq_of_parametric_curves_of_retraction from
  Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Sobolev.Uniqueness

noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open DifferentialGeometry.Geometry.Curvature

theorem exists_initial_interval_eq_of_parametric_curves_of_compact
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval} {T : ℝ}
    (hT : 0 < T) (hG : MetricFamilySmoothOn D g) (hJD : Icc (0 : ℝ) T ⊆ D.regular)
    {c₁ c₂ : CurveMap M}
    (hc₁ : c₁.SmoothOn (I := I) (Icc 0 T))
    (hc₂ : c₂.SmoothOn (I := I) (Icc 0 T))
    (hi₁ : c₁.ImmersedOn (I := I) (Icc 0 T))
    (hi₂ : c₂.ImmersedOn (I := I) (Icc 0 T))
    (heq₁ : ∀ x t, t ∈ Icc 0 T → c₁.velocity (I := I) (Icc 0 T) x t =
      c₁.speed g x t ^ (-2 : ℤ) • c₁.Dx g c₁.X x t)
    (heq₂ : ∀ x t, t ∈ Icc 0 T → c₂.velocity (I := I) (Icc 0 T) x t =
      c₂.speed g x t ^ (-2 : ℤ) • c₂.Dx g c₂.X x t)
    (hinit : ∀ z, c₁ z 0 = c₂ z 0) :
    ∃ δ > 0, δ ≤ T ∧ ∀ z t, t ∈ Icc 0 δ → c₁ z t = c₂ z t := by
  classical
  let c₀ := SmoothImmersion.slice c₁ hc₁ hi₁ 0 ⟨le_rfl, hT.le⟩
  let : Nonempty M := ⟨c₀.map 0⟩
  obtain ⟨n, e, he, hemb, hi⟩ :=
    exists_embedding_euclidean_of_compact (I := I) (M := M)
  let emb : Width.SmoothLoopEmbedding (I := I) (Q := M) n := ⟨e, he, hemb, hi⟩
  obtain ⟨ret, V, hV, heV, hret, hleft⟩ :=
    DifferentialGeometry.Geometry.exists_smooth_neighborhood_retraction
      he hemb.isEmbedding hi
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨V, hV⟩
  have hretU : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ ret U := hret
  let β : U := ⟨e (c₀.map 0), heV (mem_range_self _)⟩
  have hGret := metricFamilySmoothOn_retractionMetric g hG he hretU
  exact DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.SmoothImmersion.exists_initial_interval_eq_of_parametric_curves_of_retraction
    c₀ g (hJD ⟨le_rfl, hT.le⟩) emb hretU heV hleft β hGret hT
    hc₁ hc₂ hi₁ hi₂ (fun _ => rfl) (fun z => (hinit z).symm) heq₁ heq₂

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end

end

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.SmoothImmersion

open DifferentialGeometry.Geometry.Curvature

theorem exists_parametric_solution_prod_of_compact
    {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    (c₀ : SmoothImmersion (I := I.prod 𝓘(ℝ, F)) (M := M × F))
    (g : ℝ → SmoothRiemannianMetric (I.prod 𝓘(ℝ, F)) (M × F)) {D : RealTimeInterval}
    (ht : 0 ∈ D.regular) (hg : MetricFamilySmoothOn D g) :
    ∃ T : ℝ, 0 < T ∧ ∃ c : CurveMap (M × F),
      c.SmoothOn (I := I.prod 𝓘(ℝ, F)) (Icc 0 T) ∧
      c.ImmersedOn (I := I.prod 𝓘(ℝ, F)) (Icc 0 T) ∧
      (∀ z, c z 0 = c₀.map z) ∧
      ∀ x t, t ∈ Icc 0 T → c.velocity (I := I.prod 𝓘(ℝ, F)) (Icc 0 T) x t =
        c.speed g x t ^ (-2 : ℤ) • c.Dx g c.X x t := by
  let : Nonempty M := ⟨(c₀.map 0).1⟩
  obtain ⟨n, e, r, V, he, hV, heV, hr, hleft⟩ :=
    DifferentialGeometry.Topology.exists_smooth_neighborhood_retraction_prod_of_compact
      (I := I) (M := M) (F := F)
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨V, hV⟩
  have hrU : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (I.prod 𝓘(ℝ, F)) ∞ r U := hr
  let β : U := ⟨e (c₀.map 0), heV (mem_range_self _)⟩
  have hG := metricFamilySmoothOn_retractionMetric g hg he hrU
  exact DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.SmoothImmersion.exists_parametric_solution_of_smooth_retraction
    c₀ g ht he hrU heV hleft β hG

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.SmoothImmersion

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SobolevExistence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParabolicReparametrizationExistence.lean ======
section


noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem CurveMap.IsSolutionOn.exists_reparametrization_parabolic_equation
    {c : CurveMap M} {g : ℝ → SmoothRiemannianMetric I M}
    {D : RealTimeInterval} {b : ℝ} (hb : 0 < b)
    (hc : c.IsSolutionOn (I := I) g (Icc 0 b))
    (hG : MetricFamilySmoothOn D g) (hJD : Icc (0 : ℝ) b ⊆ D.regular) :
    ∃ τ > 0, τ ≤ b ∧ ∃ P : CircleReparametrization (Icc 0 τ),
      (∀ z, P.map 0 z = z) ∧
        let d : CurveMap M := fun z t => c (P.map t z) t
        d.SmoothOn (I := I) (Icc 0 τ) ∧ d.ImmersedOn (I := I) (Icc 0 τ) ∧
          ∀ x t, t ∈ Icc 0 τ → d.velocity (I := I) (Icc 0 τ) x t =
            d.speed g x t ^ (-2 : ℤ) • d.Dx g d.X x t := by
  have hspeed := CurveMap.Field.smoothOn_speed g hG hJD c hc.smooth hc.immersed
  have hperiodic : ∀ t ∈ Icc (0 : ℝ) b,
      Function.Periodic (fun x => c.speed g x t) 1 := by
    intro t ht x
    exact c.speed_add_period g t x
      ((c.smooth_slice hc.smooth ht).mdifferentiableAt (x := x + 1) (by simp))
  obtain ⟨h, hGsmooth, hmetric⟩ :=
    AddCircle.exists_metricFamilySmoothOn_extension_of_periodic_sq hspeed hperiodic
      (fun x t ht => (c.speed_pos g hc.immersed x t ht).ne')
  let q₀ : SmoothImmersion (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) :=
    { map := id
      smooth := AddCircle.contMDiff_coe
      immersed := by
        intro x
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
          (fun y : ℝ => (y : AddCircle (1 : ℝ))) x 1 ≠ 0
        erw [← AddCircle.parameterTangent_coe]
        exact AddCircle.parameterTangent_ne_zero _ }
  have hzero : (0 : ℝ) ∈ D.regular := hJD ⟨le_rfl, hb.le⟩
  obtain ⟨T, hT, q, hqsm, -, hqinitial, hqequation⟩ :=
    SmoothImmersion.exists_parametric_solution_of_compact q₀ h hzero (hGsmooth D)
  have hq₀ : ∀ z, q z 0 = z := hqinitial
  let L := min (T / 2) b
  have hL : 0 < L := lt_min (half_pos hT) hb
  have hLT : L < T := (min_le_left (T / 2) b).trans_lt (half_lt_self hT)
  have hLb : L ≤ b := min_le_right (T / 2) b
  have hqsmall : q.SmoothOn (I := 𝓘(ℝ, ℝ)) (Icc 0 L) :=
    hqsm.mono (prod_mono Subset.rfl (Icc_subset_Icc le_rfl hLT.le))
  have htop := CurveMap.SmoothOn.exists_reparametrization_of_initial_identity hL hqsmall hq₀
  simp only [zero_add] at htop
  obtain ⟨τ, hτ, hτL, P₀, hP⟩ := htop
  let P : CircleReparametrization (Icc 0 τ) :=
    { map := P₀.map
      smooth := by simpa only [zero_add] using P₀.smooth
      smooth_inverse := by simpa only [zero_add] using P₀.smooth_inverse }
  have hτT : τ < T := hτL.trans_lt hLT
  have hτb : τ ≤ b := hτL.trans hLb
  have hsubT : Icc (0 : ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτT.le
  have hsubb : Icc (0 : ℝ) τ ⊆ Icc 0 b := Icc_subset_Icc le_rfl hτb
  have hPinitial : ∀ z, P.map 0 z = z :=
    fun z => (hP 0 ⟨le_rfl, hτ.le⟩ z).trans (hq₀ z)
  let ψ : CurveMap (AddCircle (1 : ℝ)) := fun z t => P.map t z
  have hqτ : ∀ x t, t ∈ Icc (0 : ℝ) τ →
      q.velocity (I := 𝓘(ℝ, ℝ)) (Icc 0 τ) x t =
        q.speed h x t ^ (-2 : ℤ) • q.Dx h q.X x t := by
    intro x t ht
    have hvel : q.velocity (I := 𝓘(ℝ, ℝ)) (Icc 0 τ) x t =
        q.velocity (I := 𝓘(ℝ, ℝ)) (Icc 0 T) x t := by
      simpa only [zero_add] using
        (CurveMap.velocity_Icc_of_lt (c := q) (t₀ := 0) (σ := τ) (τ := T)
          hτ hτT (by simpa only [zero_add] using hqsm)
          (x := x) (t := t) (by simpa only [zero_add] using ht))
    exact hvel.trans (hqequation x t (hsubT ht))
  have hparametric : ∀ x t, t ∈ Icc 0 τ →
      ψ.velocity (I := 𝓘(ℝ, ℝ)) (Icc 0 τ) x t =
        ψ.speed h x t ^ (-2 : ℤ) • ψ.Dx h ψ.X x t := by
    intro x t ht
    apply CurveMap.velocity_eq_parametric_acceleration_of_eqOn
      (I := 𝓘(ℝ, ℝ)) (c := ψ) (d := q) (g := h)
      (fun z s hs => hP s hs z) ht
    exact hqτ x t ht
  have hinner : ∀ (y t : ℝ), t ∈ Icc (0 : ℝ) τ →
      (h t).inner (y : AddCircle (1 : ℝ))
          (AddCircle.parameterTangent (y : AddCircle (1 : ℝ)))
          (AddCircle.parameterTangent (y : AddCircle (1 : ℝ))) =
        (g t).inner (c.lift y t) (c.X (I := I) y t) (c.X (I := I) y t) := by
    intro y t ht
    refine (hmetric t (hsubb ht) y).trans ?_
    exact Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg (g t) _ _)
  refine ⟨τ, hτ, hτb, P, hPinitial, ?_⟩
  exact (hc.mono_Icc le_rfl hτb hτ).parabolic_equation_reparam
    P h (uniqueDiffOn_Icc hτ) hinner hparametric

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

noncomputable section

open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem CurveMap.IsSolutionOn.exists_reparametrization_parabolic_equation_on_Icc
    {c : CurveMap M} {g : ℝ → SmoothRiemannianMetric I M}
    {D : RealTimeInterval} {a b : ℝ} (hab : a < b)
    (hc : c.IsSolutionOn (I := I) g (Icc a b))
    (hG : MetricFamilySmoothOn D g) (hJD : Icc a b ⊆ D.regular) :
    ∃ τ > 0, a + τ ≤ b ∧ ∃ P : CircleReparametrization (Icc a (a + τ)),
      (∀ z, P.map a z = z) ∧
        let d : CurveMap M := fun z t => c (P.map t z) t
        d.SmoothOn (I := I) (Icc a (a + τ)) ∧
          d.ImmersedOn (I := I) (Icc a (a + τ)) ∧
            ∀ x t, t ∈ Icc a (a + τ) → d.velocity (I := I) (Icc a (a + τ)) x t =
              d.speed g x t ^ (-2 : ℤ) • d.Dx g d.X x t := by
  let c₀ : CurveMap M := fun z t => c z (t + a)
  let g₀ : ℝ → SmoothRiemannianMetric I M := fun t => g (t + a)
  have hforward : MapsTo (fun t : ℝ => t + a) (Icc 0 (b - a)) (Icc a b) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hc₀ : c₀.IsSolutionOn (I := I) g₀ (Icc 0 (b - a)) :=
    hc.time_translate a hforward (uniqueDiffOn_Icc (sub_pos.mpr hab))
  have hJD₀ : Icc (0 : ℝ) (b - a) ⊆ (D.timeShift a).regular :=
    fun _ ht => hJD (hforward ht)
  obtain ⟨τ, hτ, hτb, P₀, hP₀, he⟩ :=
    hc₀.exists_reparametrization_parabolic_equation (sub_pos.mpr hab)
      (hG.timeShift a) hJD₀
  let e : CurveMap M := fun z t => c₀ (P₀.map t z) t
  have hesm : e.SmoothOn (I := I) (Icc 0 τ) := he.1
  have heim : e.ImmersedOn (I := I) (Icc 0 τ) := he.2.1
  have heeq : ∀ x t, t ∈ Icc (0 : ℝ) τ →
      e.velocity (I := I) (Icc 0 τ) x t =
        e.speed g₀ x t ^ (-2 : ℤ) • e.Dx g₀ e.X x t := he.2.2
  have hbackward : MapsTo (fun t : ℝ => t + -a) (Icc a (a + τ)) (Icc 0 τ) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  let P : CircleReparametrization (Icc a (a + τ)) :=
    P₀.compTime (contDiff_id.add contDiff_const).contDiffOn hbackward
  have hPinitial : ∀ z, P.map a z = z := by
    intro z
    simpa only [P, CircleReparametrization.compTime, id_eq, add_neg_cancel] using hP₀ z
  let d : CurveMap M := fun z t => c (P.map t z) t
  have hde : d = fun z t => e z (t + -a) := by
    funext z t
    simp only [d, e, c₀, P, CircleReparametrization.compTime, id_eq, neg_add_cancel_right]
  refine ⟨τ, hτ, by linarith, P, hPinitial, ?_⟩
  change d.SmoothOn (I := I) (Icc a (a + τ)) ∧
    d.ImmersedOn (I := I) (Icc a (a + τ)) ∧
      ∀ x t, t ∈ Icc a (a + τ) → d.velocity (I := I) (Icc a (a + τ)) x t =
        d.speed g x t ^ (-2 : ℤ) • d.Dx g d.X x t
  rw [hde]
  refine ⟨CurveMap.smoothOn_time_translate hesm (-a) hbackward, ?_, ?_⟩
  · intro x t ht
    exact heim x (t + -a) (hbackward ht)
  · intro x t ht
    have htime := (e.time_slice_contMDiffWithinAt (Icc 0 τ) hesm x
      (t + -a) (hbackward ht)).mdifferentiableWithinAt (by simp)
    rw [CurveMap.velocity_time_translate (-a) hbackward htime
      ((uniqueDiffOn_Icc (by linarith : a < a + τ)) t ht)]
    have h := heeq x (t + -a) (hbackward ht)
    change e.velocity (I := I) (Icc 0 τ) x (t + -a) =
      e.speed (fun s => g (s + a)) x (t + -a) ^ (-2 : ℤ) •
        e.Dx (fun s => g (s + a)) e.X x (t + -a) at h
    simp only [CurveMap.speed, CurveMap.Dx, CurveMap.X, CurveMap.lift,
      neg_add_cancel_right] at h ⊢
    exact h

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParabolicReparametrizationExistence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/LocalUniqueness.lean ======
section


open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem curveShorteningLocalUniqueness_of_short_time
    {D : RealTimeInterval} {a b : ℝ}
    (B : SmoothMetricWindow (I := I) (M := M) D a b)
    (hshort : ∀ (s T : ℝ), a ≤ s → s < T → T ≤ b →
      ∀ c₁ c₂ : CurveMap M,
        c₁.IsSolutionOn B.family.metric (Icc s T) →
        c₂.IsSolutionOn B.family.metric (Icc s T) →
        (∀ z, c₁ z s = c₂ z s) →
        ∃ δ > 0, ∀ z t, t ∈ Icc s (min T (s + δ)) → c₁ z t = c₂ z t) :
    curveShorteningLocalUniqueness (I := I) (M := M) B := by
  intro s t₁ t₂ has _ _ hb₁ _ c₁ c₂ hc₁ hc₂ h₀
  let L := min t₁ t₂
  have hLt₁ : L ≤ t₁ := min_le_left t₁ t₂
  have hLt₂ : L ≤ t₂ := min_le_right t₁ t₂
  have hLb : L ≤ b := hLt₁.trans hb₁
  have hcont (c : CurveMap M) {T : ℝ}
      (hc : c.SmoothOn (I := I) (Icc s T)) (hLT : L ≤ T) :
      ContinuousOn (fun t => fun z => c z t) (Icc s L) := by
    apply continuousOn_pi.2
    intro z
    obtain ⟨x, -, hx⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) z
    rw [← hx]
    exact (c.time_slice_contMDiffOn (Icc s T) hc x).continuousOn.mono
      (Icc_subset_Icc le_rfl hLT)
  let A : Set ℝ := {t | (fun z => c₁ z t) = (fun z => c₂ z t)}
  have hclosed : IsClosed (A ∩ Icc s L) := by
    simpa only [A, inter_comm, Set.inter_def, Set.mem_ofPred_eq] using
      (isClosed_Icc.isClosed_eq (hcont c₁ hc₁.smooth hLt₁) (hcont c₂ hc₂.smooth hLt₂))
  have hsubset : Icc s L ⊆ A := by
    apply hclosed.Icc_subset_of_forall_mem_nhdsWithin (funext h₀)
    rintro u ⟨huA, hu⟩
    have hrestrict₁ : c₁.IsSolutionOn B.family.metric (Icc u L) :=
      hc₁.mono_Icc hu.1 hLt₁ hu.2
    have hrestrict₂ : c₂.IsSolutionOn B.family.metric (Icc u L) :=
      hc₂.mono_Icc hu.1 hLt₂ hu.2
    obtain ⟨δ, hδ, hagree⟩ :=
      hshort u L (has.trans hu.1) hu.2 hLb c₁ c₂ hrestrict₁ hrestrict₂
        (fun z => congrFun huA z)
    exact Filter.mem_of_superset
      (Ioo_mem_nhdsGT (lt_min hu.2 (lt_add_of_pos_right u hδ)))
      (fun t ht => funext (fun z => hagree z t ⟨ht.1.le, ht.2.le⟩))
  intro z t ht
  exact congrFun (hsubset ht) z

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/LocalUniqueness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParabolicUniqueness.lean ======
section


noncomputable section

open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem curveShorteningLocalUniqueness_of_parabolic_short_time
    {D : RealTimeInterval} {a b : ℝ}
    (B : SmoothMetricWindow (I := I) (M := M) D a b)
    (hparabolic : ∀ (s T : ℝ), a ≤ s → s < T → T ≤ b →
      ∀ d₁ d₂ : CurveMap M,
        d₁.SmoothOn (I := I) (Icc s T) → d₁.ImmersedOn (I := I) (Icc s T) →
        d₂.SmoothOn (I := I) (Icc s T) → d₂.ImmersedOn (I := I) (Icc s T) →
        (∀ x t, t ∈ Icc s T → d₁.velocity (I := I) (Icc s T) x t =
          d₁.speed B.family.metric x t ^ (-2 : ℤ) • d₁.Dx B.family.metric d₁.X x t) →
        (∀ x t, t ∈ Icc s T → d₂.velocity (I := I) (Icc s T) x t =
          d₂.speed B.family.metric x t ^ (-2 : ℤ) • d₂.Dx B.family.metric d₂.X x t) →
        (∀ z, d₁ z s = d₂ z s) →
        ∃ δ > 0, ∀ z t, t ∈ Icc s (min T (s + δ)) → d₁ z t = d₂ z t) :
    curveShorteningLocalUniqueness (I := I) (M := M) B := by
  apply curveShorteningLocalUniqueness_of_short_time B
  intro s T has hsT hTb c₁ c₂ hc₁ hc₂ hstart
  have hJD : Icc s T ⊆ D.regular :=
    (Icc_subset_Icc has hTb).trans B.regular
  obtain ⟨τ₁, hτ₁, hτ₁T, P, hPinitial, hd₁⟩ :=
    hc₁.exists_reparametrization_parabolic_equation_on_Icc hsT B.smooth hJD
  obtain ⟨τ₂, hτ₂, hτ₂T, Q, hQinitial, hd₂⟩ :=
    hc₂.exists_reparametrization_parabolic_equation_on_Icc hsT B.smooth hJD
  let d₁ : CurveMap M := fun z t => c₁ (P.map t z) t
  let d₂ : CurveMap M := fun z t => c₂ (Q.map t z) t
  have hd₁sm : d₁.SmoothOn (I := I) (Icc s (s + τ₁)) := hd₁.1
  have hd₂sm : d₂.SmoothOn (I := I) (Icc s (s + τ₂)) := hd₂.1
  have restrict_equation {d : CurveMap M} {r q : ℝ} (hr : 0 < r) (hrq : r < q)
      (hsm : d.SmoothOn (I := I) (Icc s (s + q)))
      (heq : ∀ x t, t ∈ Icc s (s + q) →
        d.velocity (I := I) (Icc s (s + q)) x t =
          d.speed B.family.metric x t ^ (-2 : ℤ) • d.Dx B.family.metric d.X x t) :
      ∀ x t, t ∈ Icc s (s + r) →
        d.velocity (I := I) (Icc s (s + r)) x t =
          d.speed B.family.metric x t ^ (-2 : ℤ) • d.Dx B.family.metric d.X x t := by
    intro x t ht
    rw [CurveMap.velocity_Icc_of_lt hr hrq hsm ht]
    exact heq x t ⟨ht.1, ht.2.trans (add_le_add (le_refl s) hrq.le)⟩
  let η := min τ₁ τ₂ / 2
  have hη : 0 < η := half_pos (lt_min hτ₁ hτ₂)
  have hητ₁ : η < τ₁ :=
    (half_lt_self (lt_min hτ₁ hτ₂)).trans_le (min_le_left τ₁ τ₂)
  have hητ₂ : η < τ₂ :=
    (half_lt_self (lt_min hτ₁ hτ₂)).trans_le (min_le_right τ₁ τ₂)
  have hηT : s + η ≤ T := (add_le_add (le_refl s) hητ₁.le).trans hτ₁T
  have hsub₁ : Icc s (s + η) ⊆ Icc s (s + τ₁) :=
    Icc_subset_Icc le_rfl (add_le_add (le_refl s) hητ₁.le)
  have hsub₂ : Icc s (s + η) ⊆ Icc s (s + τ₂) :=
    Icc_subset_Icc le_rfl (add_le_add (le_refl s) hητ₂.le)
  have hdstart : ∀ z, d₁ z s = d₂ z s := by
    intro z
    change c₁ (P.map s z) s = c₂ (Q.map s z) s
    rw [hPinitial z, hQinitial z]
    exact hstart z
  obtain ⟨δ, hδ, hagree⟩ := hparabolic s (s + η) has (lt_add_of_pos_right s hη)
    (hηT.trans hTb) d₁ d₂
    (hd₁sm.mono (prod_mono Subset.rfl hsub₁))
    (fun x t ht => hd₁.2.1 x t (hsub₁ ht))
    (hd₂sm.mono (prod_mono Subset.rfl hsub₂))
    (fun x t ht => hd₂.2.1 x t (hsub₂ ht))
    (restrict_equation hη hητ₁ hd₁sm hd₁.2.2)
    (restrict_equation hη hητ₂ hd₂sm hd₂.2.2) hdstart
  let ε := min η δ / 2
  have hε : 0 < ε := half_pos (lt_min hη hδ)
  have hεη : ε < η :=
    (half_lt_self (lt_min hη hδ)).trans_le (min_le_left η δ)
  have hεδ : ε ≤ δ :=
    (half_lt_self (lt_min hη hδ)).le.trans (min_le_right η δ)
  have hετ₁ : ε < τ₁ := hεη.trans hητ₁
  have hετ₂ : ε < τ₂ := hεη.trans hητ₂
  have hεT : s + ε ≤ T := (add_le_add (le_refl s) hεη.le).trans hηT
  have hsubε₁ : Icc s (s + ε) ⊆ Icc s (s + τ₁) :=
    Icc_subset_Icc le_rfl (add_le_add (le_refl s) hετ₁.le)
  have hsubε₂ : Icc s (s + ε) ⊆ Icc s (s + τ₂) :=
    Icc_subset_Icc le_rfl (add_le_add (le_refl s) hετ₂.le)
  have hagreeε : ∀ z t, t ∈ Icc s (s + ε) → d₁ z t = d₂ z t := by
    intro z t ht
    exact hagree z t ⟨ht.1, le_min
      (ht.2.trans (add_le_add (le_refl s) hεη.le))
      (ht.2.trans (add_le_add (le_refl s) hεδ))⟩
  have hnormal₁ := hc₁.mono_Icc le_rfl hεT (lt_add_of_pos_right s hε)
  have hnormal₂ := hc₂.mono_Icc le_rfl hεT (lt_add_of_pos_right s hε)
  have hmaps : (P.restrict hsubε₁).map s = (Q.restrict hsubε₂).map s := by
    ext z
    exact (hPinitial z).trans (hQinitial z).symm
  have hnormal := hnormal₁.eqOn_of_parabolic_reparametrizations B.smooth
    ((Icc_subset_Icc le_rfl hεT).trans hJD) hnormal₂
    (restrict_equation hε hετ₁ hd₁sm hd₁.2.2)
    (P.restrict hsubε₁) (Q.restrict hsubε₂)
    (fun _ _ _ => rfl) hagreeε hmaps
  refine ⟨ε, hε, ?_⟩
  intro z t ht
  exact hnormal z t ⟨ht.1, ht.2.trans (min_le_right T (s + ε))⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

noncomputable section

open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem parabolic_short_time_uniqueness_of_zero_start
    (hzero : ∀ (D₀ : RealTimeInterval) (g₀ : ℝ → SmoothRiemannianMetric I M)
      (T : ℝ), 0 < T → MetricFamilySmoothOn D₀ g₀ → Icc 0 T ⊆ D₀.regular →
      ∀ d₁ d₂ : CurveMap M,
        d₁.SmoothOn (I := I) (Icc 0 T) → d₁.ImmersedOn (I := I) (Icc 0 T) →
        d₂.SmoothOn (I := I) (Icc 0 T) → d₂.ImmersedOn (I := I) (Icc 0 T) →
        (∀ x t, t ∈ Icc 0 T → d₁.velocity (I := I) (Icc 0 T) x t =
          d₁.speed g₀ x t ^ (-2 : ℤ) • d₁.Dx g₀ d₁.X x t) →
        (∀ x t, t ∈ Icc 0 T → d₂.velocity (I := I) (Icc 0 T) x t =
          d₂.speed g₀ x t ^ (-2 : ℤ) • d₂.Dx g₀ d₂.X x t) →
        (∀ z, d₁ z 0 = d₂ z 0) →
        ∃ δ > 0, ∀ z t, t ∈ Icc 0 (min T δ) → d₁ z t = d₂ z t)
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {a b : ℝ} (hab : a < b) (hG : MetricFamilySmoothOn D g)
    (hJD : Icc a b ⊆ D.regular)
    (c₁ c₂ : CurveMap M)
    (hc₁ : c₁.SmoothOn (I := I) (Icc a b))
    (hi₁ : c₁.ImmersedOn (I := I) (Icc a b))
    (hc₂ : c₂.SmoothOn (I := I) (Icc a b))
    (hi₂ : c₂.ImmersedOn (I := I) (Icc a b))
    (heq₁ : ∀ x t, t ∈ Icc a b → c₁.velocity (I := I) (Icc a b) x t =
      c₁.speed g x t ^ (-2 : ℤ) • c₁.Dx g c₁.X x t)
    (heq₂ : ∀ x t, t ∈ Icc a b → c₂.velocity (I := I) (Icc a b) x t =
      c₂.speed g x t ^ (-2 : ℤ) • c₂.Dx g c₂.X x t)
    (hstart : ∀ z, c₁ z a = c₂ z a) :
    ∃ δ > 0, ∀ z t, t ∈ Icc a (min b (a + δ)) → c₁ z t = c₂ z t := by
  let d₁ : CurveMap M := fun z t => c₁ z (t + a)
  let d₂ : CurveMap M := fun z t => c₂ z (t + a)
  let g₀ : ℝ → SmoothRiemannianMetric I M := fun t => g (t + a)
  have hT : 0 < b - a := sub_pos.mpr hab
  have hmap : MapsTo (fun t : ℝ => t + a) (Icc 0 (b - a)) (Icc a b) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hreg : Icc (0 : ℝ) (b - a) ⊆ (D.timeShift a).regular :=
    fun _ ht => hJD (hmap ht)
  have hds₁ : d₁.SmoothOn (I := I) (Icc 0 (b - a)) :=
    CurveMap.smoothOn_time_translate hc₁ a hmap
  have hds₂ : d₂.SmoothOn (I := I) (Icc 0 (b - a)) :=
    CurveMap.smoothOn_time_translate hc₂ a hmap
  have hdi₁ : d₁.ImmersedOn (I := I) (Icc 0 (b - a)) := by
    intro x t ht
    exact hi₁ x (t + a) (hmap ht)
  have hdi₂ : d₂.ImmersedOn (I := I) (Icc 0 (b - a)) := by
    intro x t ht
    exact hi₂ x (t + a) (hmap ht)
  have hde₁ := CurveMap.parabolic_equation_time_translate hc₁ heq₁ a hmap
    (uniqueDiffOn_Icc hT)
  have hde₂ := CurveMap.parabolic_equation_time_translate hc₂ heq₂ a hmap
    (uniqueDiffOn_Icc hT)
  have hdstart : ∀ z, d₁ z 0 = d₂ z 0 := by
    intro z
    simpa only [d₁, d₂, zero_add] using hstart z
  obtain ⟨δ, hδ, hagree⟩ := hzero (D.timeShift a) g₀ (b - a) hT
    (hG.timeShift a) hreg d₁ d₂ hds₁ hdi₁ hds₂ hdi₂ hde₁ hde₂ hdstart
  refine ⟨δ, hδ, ?_⟩
  intro z t ht
  have htshift : t - a ∈ Icc (0 : ℝ) (min (b - a) δ) := by
    refine ⟨sub_nonneg.mpr ht.1, le_min ?_ ?_⟩
    · exact sub_le_sub_right (ht.2.trans (min_le_left _ _)) a
    · have hta : t ≤ a + δ := ht.2.trans (min_le_right _ _)
      linarith
  simpa only [d₁, d₂, sub_add_cancel] using hagree z (t - a) htshift

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

section
noncomputable section

open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

theorem curveShorteningLocalUniqueness_of_compact
    {D : RealTimeInterval} {a b : ℝ}
    (B : SmoothMetricWindow (I := I) (M := M) D a b) :
    curveShorteningLocalUniqueness (I := I) (M := M) B := by
  apply curveShorteningLocalUniqueness_of_parabolic_short_time B
  intro s T has hsT hTb c₁ c₂ hc₁ hi₁ hc₂ hi₂ heq₁ heq₂ hstart
  apply parabolic_short_time_uniqueness_of_zero_start (I := I) (M := M) ?_
    hsT B.smooth ((Icc_subset_Icc has hTb).trans B.regular)
    c₁ c₂ hc₁ hi₁ hc₂ hi₂ heq₁ heq₂ hstart
  intro D₀ g₀ T₀ hT₀ hG₀ hJD₀ d₁ d₂ hd₁ hi₁ hd₂ hi₂ hde₁ hde₂ hdstart
  obtain ⟨δ, hδ, hδT, heq⟩ := exists_initial_interval_eq_of_parametric_curves_of_compact
    g₀ hT₀ hG₀ hJD₀ hd₁ hd₂ hi₁ hi₂ hde₁ hde₂ hdstart
  refine ⟨δ, hδ, ?_⟩
  simpa only [min_eq_right hδT] using heq

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParabolicUniqueness.lean ======
