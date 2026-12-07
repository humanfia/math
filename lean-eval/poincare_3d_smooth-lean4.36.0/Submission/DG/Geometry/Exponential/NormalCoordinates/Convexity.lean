-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Exponential/Injectivity.lean, DifferentialGeometry/Geometry/Exponential/MinimizingVector.lean, DifferentialGeometry/Geometry/Exponential/NormalCoordinates/MetricExtension.lean, DifferentialGeometry/Geometry/Exponential/NormalCoordinates/Convexity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Calculus.Derivative.Curve
import Submission.DG.Analysis.Calculus.Inverse.MovingImplicit
import Submission.DG.Analysis.FunctionalAnalysis.BilinearCoercivity
import Submission.DG.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
import Submission.DG.Geometry.Exponential.Variation.EndpointShape
import Mathlib.Topology.Compactness.Compact
import Submission.DG.Bundle.FiberBundleHausdorff
import Submission.DG.Geometry.Comparison.Convexity.Geodesic
import Submission.DG.Geometry.Exponential.ConjugatePoint.CurvatureBound
import Submission.DG.Geometry.Geodesic.Naturality.LocalIsometry.Geodesic
import Submission.DG.Geometry.Exponential.Intrinsic.Agreement
import Submission.DG.Analysis.Calculus.SmoothExtension.Curve
import Submission.DG.Geometry.Comparison.RadialLength
import Submission.DG.Geometry.Exponential.GaussLemma.Framed
import Submission.DG.Geometry.Geodesic.Naturality.MetricLocality
import Submission.DG.Geometry.Geodesic.Naturality.OpenSubtype
import Submission.DG.Geometry.Metric.Completeness
import Submission.DG.Geometry.Metric.Distance.Basic
import Submission.DG.Geometry.Metric.Pullback.Local
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Open
import Submission.DG.Geometry.Comparison.Hessian.AlongGeodesic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Exponential/Injectivity.lean ======
section


noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Operator (gradientFun inner_gradientFun)
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private def shortBigons
    (F : E × E → E) (ell : E × E → Real) (a L : Real) :
    Set (E × E × E) :=
  {z |
    ‖z.1‖ ≤ a ∧
    ‖F (z.1, z.2.1)‖ ≤ a ∧
    F (z.1, z.2.1) = F (z.1, z.2.2) ∧
    ell (z.1, z.2.1) ≤ L ∧
    ell (z.1, z.2.2) ≤ L ∧
    z.2.1 ≠ z.2.2}

private theorem pinned_inj_nhds
    (F : E × E → E) (hF : ContDiff Real ∞ F)
    {x u : E}
    (hinj : Function.Injective (Analysis.partialFDeriv₂ F x u)) :
    ∃ U ∈ 𝓝 (x, u),
      Set.InjOn
        (fun z : E × E =>
          (F z, z.1))
        U := by
  classical
  have hsurj :
      Function.Surjective (Analysis.partialFDeriv₂ F x u) :=
    LinearMap.surjective_of_injective hinj
  let A : E ≃L[Real] E :=
    ContinuousLinearEquiv.ofBijective
      (Analysis.partialFDeriv₂ F x u)
      (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsurj)
  have hpartialInv :
      (Analysis.partialFDeriv₂ F x u).IsInvertible := by
    refine ⟨A, ?_⟩
    rfl
  let H : E × E → E × E := Analysis.pinnedRootMap F
  have hH : ContDiff Real ∞ H := by
    dsimp only [H, Analysis.pinnedRootMap]
    exact hF.prodMk contDiff_fst
  have hHInv :
      (fderiv Real H (x, u)).IsInvertible := by
    simpa only [H] using
      Analysis.pinnedFDeriv_inv
        ((hF.differentiable (by simp)).differentiableAt) hpartialInv
  rcases hHInv with ⟨B, hB⟩
  have hHD :
      HasFDerivAt H (B : (E × E) →L[Real] (E × E)) (x, u) := by
    rw [hB]
    exact ((hH.differentiable (by simp)).differentiableAt).hasFDerivAt
  let e := hH.contDiffAt.toOpenPartialHomeomorph H hHD (by simp)
  have hmem : (x, u) ∈ e.source := by
    exact hH.contDiffAt.mem_toOpenPartialHomeomorph_source hHD (by simp)
  refine ⟨e.source, e.open_source.mem_nhds hmem, ?_⟩
  have hinj := e.injOn
  change Set.InjOn H e.source at hinj
  dsimp only [H, Analysis.pinnedRootMap] at hinj
  exact hinj

private theorem shortBigons_compact
    (F : E × E → E) (ell : E × E → Real) (a L B : Real)
    (hF : Continuous F) (hell : Continuous ell)
    (hdiag :
      ∀ x u : E, ‖x‖ ≤ a → ell (x, u) ≤ L →
        ∃ U ∈ 𝓝 (x, u),
          Set.InjOn (fun z : E × E => (F z, z.1)) U)
    (hbound :
      ∀ z ∈ shortBigons F ell a L,
        ‖z.2.1‖ ≤ B ∧ ‖z.2.2‖ ≤ B) :
    IsCompact (shortBigons F ell a L) := by
  let pu : E × E × E → E × E := fun z => (z.1, z.2.1)
  let pv : E × E × E → E × E := fun z => (z.1, z.2.2)
  let Raw : Set (E × E × E) :=
    {z |
      ‖z.1‖ ≤ a ∧
      ‖F (pu z)‖ ≤ a ∧
      F (pu z) = F (pv z) ∧
      ell (pu z) ≤ L ∧
      ell (pv z) ≤ L}
  have hpu : Continuous pu :=
    continuous_fst.prodMk continuous_snd.fst
  have hpv : Continuous pv :=
    continuous_fst.prodMk continuous_snd.snd
  have hRawClosed : IsClosed Raw := by
    have hxClosed : IsClosed {z : E × E × E | ‖z.1‖ ≤ a} :=
      isClosed_le (continuous_norm.comp continuous_fst) continuous_const
    have hyClosed : IsClosed {z : E × E × E | ‖F (pu z)‖ ≤ a} :=
      isClosed_le (continuous_norm.comp (hF.comp hpu)) continuous_const
    have heqClosed : IsClosed {z : E × E × E | F (pu z) = F (pv z)} :=
      isClosed_eq (hF.comp hpu) (hF.comp hpv)
    have huClosed : IsClosed {z : E × E × E | ell (pu z) ≤ L} :=
      isClosed_le (hell.comp hpu) continuous_const
    have hvClosed : IsClosed {z : E × E × E | ell (pv z) ≤ L} :=
      isClosed_le (hell.comp hpv) continuous_const
    rw [show Raw =
        {z : E × E × E | ‖z.1‖ ≤ a} ∩
          ({z : E × E × E | ‖F (pu z)‖ ≤ a} ∩
            ({z : E × E × E | F (pu z) = F (pv z)} ∩
              ({z : E × E × E | ell (pu z) ≤ L} ∩
                {z : E × E × E | ell (pv z) ≤ L}))) by
      ext z
      simp only [Raw, Set.mem_ofPred_eq, Set.mem_inter_iff]]
    exact hxClosed.inter
      (hyClosed.inter (heqClosed.inter (huClosed.inter hvClosed)))
  have hBadRaw :
      shortBigons F ell a L =
        Raw ∩ {z : E × E × E | z.2.1 ≠ z.2.2} := by
    ext z
    simp only [shortBigons, Raw, pu, pv, Set.mem_ofPred_eq,
      Set.mem_inter_iff]
    tauto
  have hBadClosed : IsClosed (shortBigons F ell a L) := by
    rw [hBadRaw, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    change z ∉ Raw ∩ {w : E × E × E | w.2.1 ≠ w.2.2} at hz
    by_cases hzRaw : z ∈ Raw
    · have huv : z.2.1 = z.2.2 := by
        by_contra hne
        exact hz ⟨hzRaw, hne⟩
      obtain ⟨U, hU, hUinj⟩ :=
        hdiag z.1 z.2.1 hzRaw.1 hzRaw.2.2.2.1
      have hUu : U ∈ 𝓝 (pu z) := by
        simpa only [pu] using hU
      have hUv : U ∈ 𝓝 (pv z) := by
        simpa only [pu, pv, huv] using hU
      have hV :
          {w : E × E × E | pu w ∈ U ∧ pv w ∈ U} ∈ 𝓝 z :=
        Filter.inter_mem (hpu.continuousAt.preimage_mem_nhds hUu) (hpv.continuousAt.preimage_mem_nhds hUv)
      refine Filter.mem_of_superset hV ?_
      intro w hw
      change w ∉ Raw ∩ {r : E × E × E | r.2.1 ≠ r.2.2}
      intro hwBad
      have hpairs : pu w = pv w := by
        apply hUinj hw.1 hw.2
        apply Prod.ext
        · exact hwBad.1.2.2.1
        · rfl
      exact hwBad.2 (congrArg Prod.snd hpairs)
    · have hRawCompl : Rawᶜ ∈ 𝓝 z :=
        hRawClosed.isOpen_compl.mem_nhds hzRaw
      refine Filter.mem_of_superset hRawCompl ?_
      intro w hw
      change w ∉ Raw ∩ {r : E × E × E | r.2.1 ≠ r.2.2}
      exact fun h => hw h.1
  let Box : Set (E × E × E) :=
    Metric.closedBall (0 : E) a ×ˢ
      (Metric.closedBall (0 : E) B ×ˢ Metric.closedBall (0 : E) B)
  have hBox : IsCompact Box :=
    (isCompact_closedBall (0 : E) a).prod
      ((isCompact_closedBall (0 : E) B).prod
        (isCompact_closedBall (0 : E) B))
  apply hBox.of_isClosed_subset hBadClosed
  intro z hz
  have hb := hbound z hz
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hb.1
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hb.2

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem periodic_core_bound
    {γu γv : Real → E} {a c d T : Real}
    (hTdef : T = 1 + d) (hcPos : 0 < c) (hcd : c * d = 1)
    (hjoin : ∀ s : Real, γu (s + 1) = γv (1 - c * s))
    (hperiod : ∀ s : Real, γu (s + T) = γu s)
    (hcoreU : ∀ t ∈ Set.Icc (0 : Real) 1, ‖γu t‖ ≤ a)
    (hcoreV : ∀ t ∈ Set.Icc (0 : Real) 1, ‖γv t‖ ≤ a) :
    ∀ t ∈ Set.Ioo (0 : Real) (2 * T), ‖γu t‖ ≤ a := by
  have honeCore :
      ∀ t ∈ Set.Icc (0 : Real) T, ‖γu t‖ ≤ a := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · exact hcoreU t ⟨ht.1, ht1⟩
    · have hs0 : 0 ≤ t - 1 := sub_nonneg.mpr (le_of_not_ge ht1)
      have hsd : t - 1 ≤ d := by
        have ht' : t ≤ 1 + d := by
          simpa only [hTdef] using ht.2
        exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using ht')
      have hcs : 0 ≤ c * (t - 1) :=
        mul_nonneg hcPos.le hs0
      have hcs1 : c * (t - 1) ≤ 1 := by
        calc
          c * (t - 1) ≤ c * d :=
            mul_le_mul_of_nonneg_left hsd hcPos.le
          _ = 1 := hcd
      have hj := hjoin (t - 1)
      have htime : (t - 1) + 1 = t := by ring
      rw [htime] at hj
      rw [hj]
      exact hcoreV (1 - c * (t - 1))
        ⟨sub_nonneg.mpr hcs1, sub_le_self 1 hcs⟩
  intro t ht
  by_cases htT : t ≤ T
  · exact honeCore t ⟨ht.1.le, htT⟩
  · have hred : t - T ∈ Set.Icc (0 : Real) T := by
      constructor
      · exact sub_nonneg.mpr (le_of_not_ge htT)
      · apply sub_le_iff_le_add.mpr
        simpa only [two_mul] using ht.2.le
    have hp := hperiod (t - T)
    have heq : (t - T) + T = t := by ring
    rw [heq] at hp
    rw [hp]
    exact honeCore (t - T) hred

variable [NeZero (Module.finrank ℝ E)]

private theorem exists_nonzero_minimizing_bigon_of_loop
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {a L : ℝ} :
    let : RiemannianBundle
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.toRiemannianMetric⟩
    let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
      fun _ => inferInstance
    let : IsContinuousRiemannianBundle E
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
    let : EMetricSpace E :=
      EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
    let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
    let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
    let : CompleteSpace E :=
      hcomplete.complete
    let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
      fun z w =>
        tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := 𝓘(Real, E)) gExt z w
    (∀ x y q : E, ‖x‖ ≤ a → ‖y‖ ≤ a →
      Real.sqrt (gExt.inner x q q) ≤ L →
      intrinsicGeodesic gExt hExt x q 1 = y →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖intrinsicGeodesic gExt hExt x q t‖ ≤ a) →
    let F : E × E → E := fun z =>
      expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt z.1 z.2
    let ell : E × E → Real := fun z =>
      Real.sqrt (gExt.inner z.1 z.2 z.2)
    let total : E × E × E → Real := fun z =>
      ell (z.1, z.2.1) + ell (z.1, z.2.2)
    ∀ (z₀ : E × E × E),
      IsMinOn total (shortBigons F ell a L) z₀ →
      total z₀ < 2 * L →
      ∀ (x₀ q₀ : E), ‖x₀‖ ≤ a →
        ell (x₀, q₀) ≤ L → q₀ ≠ 0 →
        F (x₀, q₀) = x₀ → total z₀ = ell (x₀, q₀) →
        ∃ z₁ : E × E × E,
          z₁ ∈ shortBigons F ell a L ∧
          IsMinOn total (shortBigons F ell a L) z₁ ∧
          z₁.2.1 ≠ 0 ∧ z₁.2.2 ≠ 0 ∧
          ell (z₁.1, z₁.2.1) < L ∧
          ell (z₁.1, z₁.2.2) < L := by
  dsimp only
  let : RiemannianBundle
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.toRiemannianMetric⟩
  let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
  let : EMetricSpace E :=
    EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
  let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E :=
    hcomplete.complete
  let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
    fun z w =>
      tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := 𝓘(Real, E)) gExt z w
  intro hcore
  let F : E × E → E := fun z =>
    expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt z.1 z.2
  let ell : E × E → Real := fun z =>
    Real.sqrt (gExt.inner z.1 z.2 z.2)
  let total : E × E × E → Real := fun z =>
    ell (z.1, z.2.1) + ell (z.1, z.2.2)
  intro z₀ hmin htotalLt x₀ q₀ hx₀ hqL hqne hloop htot
  let γ : Real → E :=
    intrinsicGeodesic (I := 𝓘(Real, E)) gExt hExt x₀ q₀
  let m : E := γ (1 / 2)
  let w : E :=
    mfderiv 𝓘(Real, Real) 𝓘(Real, E) γ (1 / 2) (1 : Real)
  have hγ0 : γ 0 = x₀ :=
    intrinsicGeodesic_zero
      (I := 𝓘(Real, E)) gExt hExt x₀ q₀
  have hγ1 : γ 1 = x₀ := by
    dsimp only [γ]
    with_unfolding_all
      change expMapIntrinsic (I := 𝓘(Real, E))
        gExt hExt x₀ q₀ = x₀
      exact hloop
  have hm : ‖m‖ ≤ a := by
    exact hcore x₀ x₀ q₀ hx₀ hx₀ hqL hγ1 (1 / 2) (by constructor <;> norm_num)
  have hcont :
      (fun s : Real => γ (s + 1 / 2)) =
        intrinsicGeodesic (I := 𝓘(Real, E)) gExt hExt m w := by
    simpa only [γ, m, w] using
      intrinsicGeodesic_continuation
        (I := 𝓘(Real, E)) gExt hExt x₀ q₀ (1 / 2)
  have hplus : F (m, (1 / 2 : Real) • w) = x₀ := by
    change
      intrinsicGeodesic (I := 𝓘(Real, E)) gExt hExt
        m ((1 / 2 : Real) • w) 1 = x₀
    have hscale :
        intrinsicGeodesic (I := 𝓘(Real, E)) gExt hExt
            m ((1 / 2 : Real) • w) 1 =
          intrinsicGeodesic (I := 𝓘(Real, E)) gExt hExt m w (1 / 2) :=
      intrinsicGeodesic_smul
        (I := 𝓘(Real, E)) gExt hExt m w (1 / 2)
    rw [hscale]
    rw [← congrFun hcont (1 / 2)]
    norm_num
    exact hγ1
  have hminus : F (m, (-1 / 2 : Real) • w) = x₀ := by
    change
      intrinsicGeodesic (I := 𝓘(Real, E)) gExt hExt
        m ((-1 / 2 : Real) • w) 1 = x₀
    have hscale :
        intrinsicGeodesic (I := 𝓘(Real, E)) gExt hExt
            m ((-1 / 2 : Real) • w) 1 =
          intrinsicGeodesic (I := 𝓘(Real, E)) gExt hExt m w (-1 / 2) :=
      intrinsicGeodesic_smul
        (I := 𝓘(Real, E)) gExt hExt m w (-1 / 2)
    rw [hscale]
    rw [← congrFun hcont (-1 / 2)]
    norm_num
    exact hγ0
  have hspeed :
      gExt.inner m w w = gExt.inner x₀ q₀ q₀ := by
    with_unfolding_all
      exact intrinsicGeodesic_speedSq_eq
        (I := 𝓘(Real, E)) gExt hExt x₀ q₀ (1 / 2)
  have hellPlus :
      ell (m, (1 / 2 : Real) • w) =
        (1 / 2 : Real) * ell (x₀, q₀) := by
    simp only [ell]
    have hscale :
        Real.sqrt
            (gExt.inner m ((1 / 2 : Real) • w)
              ((1 / 2 : Real) • w)) =
          (1 / 2 : Real) * Real.sqrt (gExt.inner m w w) :=
      sqrt_gInner_smul_self
        (I := 𝓘(Real, E)) gExt m (by norm_num) w
    rw [hscale, hspeed]
  have hellMinus :
      ell (m, (-1 / 2 : Real) • w) =
        (1 / 2 : Real) * ell (x₀, q₀) := by
    simp only [ell]
    rw [show (-1 / 2 : Real) • w =
        (1 / 2 : Real) • (-w) by module]
    have hscale :
        Real.sqrt
            (gExt.inner m ((1 / 2 : Real) • (-w))
              ((1 / 2 : Real) • (-w))) =
          (1 / 2 : Real) * Real.sqrt (gExt.inner m (-w) (-w)) :=
      sqrt_gInner_smul_self
        (I := 𝓘(Real, E)) gExt m (by norm_num) (-w)
    have hneg : gExt.inner m (-w) (-w) = gExt.inner m w w := by
      have h :=
        gInner_smul_self
          (I := 𝓘(Real, E)) gExt m (-1 : Real) w
      rw [show (-w : E) = (-1 : Real) • w by
        exact (neg_one_smul Real w).symm]
      calc
        _ = (-1 : Real) ^ 2 * gExt.inner m w w := h
        _ = gExt.inner m w w := by norm_num
    rw [hscale, hneg, hspeed]
  have hwne : w ≠ 0 := by
    have hvelne := intrinsicGeo_velocity_ne
      (I := 𝓘(Real, E)) gExt hExt x₀ q₀ hqne (1 / 2)
    intro hw
    apply hvelne
    with_unfolding_all
      exact hw
  have hplusNe : (1 / 2 : Real) • w ≠ 0 :=
    smul_ne_zero (by norm_num) hwne
  have hminusNe : (-1 / 2 : Real) • w ≠ 0 :=
    smul_ne_zero (by norm_num) hwne
  let z₁ : E × E × E :=
    (m, ((1 / 2 : Real) • w, (-1 / 2 : Real) • w))
  have hz₁ : z₁ ∈ shortBigons F ell a L := by
    change
      ‖m‖ ≤ a ∧
      ‖F (m, (1 / 2 : Real) • w)‖ ≤ a ∧
      F (m, (1 / 2 : Real) • w) = F (m, (-1 / 2 : Real) • w) ∧
      ell (m, (1 / 2 : Real) • w) ≤ L ∧
      ell (m, (-1 / 2 : Real) • w) ≤ L ∧
      (1 / 2 : Real) • w ≠ (-1 / 2 : Real) • w
    refine ⟨hm, ?_, hplus.trans hminus.symm, ?_, ?_, ?_⟩
    · rw [hplus]
      exact hx₀
    · rw [hellPlus]
      have hqnonneg : 0 ≤ ell (x₀, q₀) := Real.sqrt_nonneg _
      exact (mul_le_of_le_one_left hqnonneg (by norm_num)).trans hqL
    · rw [hellMinus]
      have hqnonneg : 0 ≤ ell (x₀, q₀) := Real.sqrt_nonneg _
      exact (mul_le_of_le_one_left hqnonneg (by norm_num)).trans hqL
    · intro heq
      let q : E := (1 / 2 : Real) • w
      have hqneg : q = -q := by
        calc
          q = (-1 / 2 : Real) • w := heq
          _ = -q := by simp only [q]; module
      have htwo : (2 : Real) • q = 0 := by
        rw [two_smul]
        nth_rewrite 1 [hqneg]
        exact neg_add_cancel q
      have hq0 : q = 0 :=
        (smul_eq_zero.mp htwo).resolve_left (by norm_num)
      exact hplusNe (by simpa only [q] using hq0)
  have htotal₁ : total z₁ = total z₀ := by
    calc
      total z₁ =
          ell (m, (1 / 2 : Real) • w) +
            ell (m, (-1 / 2 : Real) • w) := by
              rfl
      _ = ell (x₀, q₀) := by
        rw [hellPlus, hellMinus]
        ring
      _ = total z₀ := htot.symm
  have hmin₁ : IsMinOn total (shortBigons F ell a L) z₁ := by
    apply isMinOn_iff.mpr
    intro z hz
    rw [htotal₁]
    exact (isMinOn_iff.mp hmin) z hz
  have hqLt : ell (x₀, q₀) < 2 * L := by
    have hqLtRaw := htotalLt
    rw [htot] at hqLtRaw
    simpa only [ell] using hqLtRaw
  have hplusLt : ell (m, (1 / 2 : Real) • w) < L := by
    rw [hellPlus]
    calc
      (1 / 2 : Real) * ell (x₀, q₀) < (1 / 2 : Real) * (2 * L) :=
        mul_lt_mul_of_pos_left hqLt (by norm_num)
      _ = L := by ring
  have hminusLt : ell (m, (-1 / 2 : Real) • w) < L := by
    rw [hellMinus]
    calc
      (1 / 2 : Real) * ell (x₀, q₀) < (1 / 2 : Real) * (2 * L) :=
        mul_lt_mul_of_pos_left hqLt (by norm_num)
      _ = L := by ring
  exact
    ⟨z₁, hz₁, hmin₁,
      by simpa only [z₁] using hplusNe,
      by simpa only [z₁] using hminusNe,
      by simpa only [z₁] using hplusLt,
      by simpa only [z₁] using hminusLt⟩

private theorem branch_radius_reverse_derivative
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) :
    let : RiemannianBundle
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.toRiemannianMetric⟩
    let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
      fun _ => inferInstance
    let : IsContinuousRiemannianBundle E
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
    let : EMetricSpace E :=
      EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
    let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
    let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
    let : CompleteSpace E :=
      hcomplete.complete
    let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
      fun z w =>
        tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := 𝓘(Real, E)) gExt z w
    ∀ (x u v : E) (Br : ExponentialInverseBranch gExt hExt x),
      v ∈ Br.hom.source → v ≠ 0 →
      expMapIntrinsic gExt hExt x u = expMapIntrinsic gExt hExt x v →
      HasDerivAt
        (fun s : ℝ => branchRadius gExt Br (intrinsicGeodesic gExt hExt x u (1 - s)))
        (gExt.inner (intrinsicGeodesic gExt hExt x u 1)
          ((Real.sqrt (gExt.inner x v v))⁻¹ •
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (intrinsicGeodesic gExt hExt x v) 1 (1 : ℝ))
          (-mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (intrinsicGeodesic gExt hExt x u) 1 (1 : ℝ))) 0 := by
  dsimp only
  let : RiemannianBundle
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.toRiemannianMetric⟩
  let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
  let : EMetricSpace E :=
    EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
  let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E :=
    hcomplete.complete
  let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
    fun z w =>
      tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := 𝓘(Real, E)) gExt z w
  intro x₀ u₀ v₀ Br hvSource hzv huvEnd
  let y₀ : E := expMapIntrinsic gExt hExt x₀ u₀
  let lv : ℝ := Real.sqrt (gExt.inner x₀ v₀ v₀)
  let γu : ℝ → E := intrinsicGeodesic gExt hExt x₀ u₀
  let U : E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γu 1 (1 : ℝ)
  let V : E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
    (intrinsicGeodesic gExt hExt x₀ v₀) 1 (1 : ℝ)
  have hγu1 : γu 1 = y₀ := rfl
  have hyvExp : y₀ = expMapIntrinsic gExt hExt x₀ v₀ := huvEnd
  have hvPos : 0 < gExt.inner x₀ v₀ v₀ :=
    gExt.pos x₀ v₀ hzv
  have hbrDiff :
      MDifferentiableAt 𝓘(Real, E) 𝓘(Real, Real)
        (branchRadius (I := 𝓘(Real, E)) gExt Br) y₀ := by
    rw [hyvExp]
    exact branchRadius_diff
      (I := 𝓘(Real, E)) Br hvSource hvPos
  let η : Real → E := fun s => γu (1 - s)
  have hη0 : η 0 = y₀ := by
    simpa only [η, sub_zero] using hγu1
  have hηInf :
      ContMDiff 𝓘(Real, Real) 𝓘(Real, E) ∞ η := by
    convert
      (intrinsicGeodesic_contMDiff
        (I := 𝓘(Real, E)) gExt hExt x₀ u₀).comp
          (contMDiff_const.sub contMDiff_id) using 1
    all_goals rfl
  have hηDiff :
      MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, E) η 0 :=
    hηInf.contMDiffAt.mdifferentiableAt (by simp)
  have hηVelocity :
      mfderiv 𝓘(Real, Real) 𝓘(Real, E) η 0 (1 : Real) = -U := by
    have h :=
      curveVelocity_comp_affine
        (I := 𝓘(Real, E)) γu (-1) 1 0
          ((intrinsicGeodesic_contMDiff
            (I := 𝓘(Real, E)) gExt hExt x₀ u₀).contMDiffAt
              |>.mdifferentiableAt (by simp))
    have hfun :
        η = fun s : Real => γu ((-1 : Real) * s + 1) := by
      funext s
      dsimp only [η]
      congr 1
      ring
    rw [hfun]
    have harg : (-1 : Real) * 0 + 1 = 1 := by norm_num
    rw [harg] at h
    with_unfolding_all
      change Variation.curveVelocity (I := 𝓘(Real, E))
        (fun s : Real => γu ((-1 : Real) * s + 1)) 0 =
          -Variation.curveVelocity (I := 𝓘(Real, E)) γu 1
    rw [neg_one_smul (R := Real)] at h
    with_unfolding_all
      exact h
  have hgrad :
      gradientFun (I := 𝓘(Real, E)) gExt
          (branchRadius (I := 𝓘(Real, E)) gExt Br) y₀ =
        lv⁻¹ • V := by
    rw [hyvExp]
    convert grad_branchRadius
      (I := 𝓘(Real, E)) Br hvSource hvPos using 1
    all_goals rfl
  have hbrDeriv :
      HasDerivAt
        (fun s : Real =>
          branchRadius (I := 𝓘(Real, E)) gExt Br (η s))
        (gExt.inner y₀ (lv⁻¹ • V) (-U)) 0 := by
    have hbrDiffη :
        MDifferentiableAt 𝓘(Real, E) 𝓘(Real, Real)
          (branchRadius (I := 𝓘(Real, E)) gExt Br) (η 0) := by
      rw [hη0]
      exact hbrDiff
    have hηVelocityOne :
        mfderiv 𝓘(Real, Real) 𝓘(Real, E) η 0
            (DifferentialGeometry.Analysis.Calculus.realTangentOne 0) =
          -U := by
      with_unfolding_all exact hηVelocity
    have hraw :=
      DifferentialGeometry.Analysis.Calculus.hasDerivAt_comp_mfderiv_along
        𝓘(Real, E)
        (branchRadius (I := 𝓘(Real, E)) gExt Br) η 0
        hbrDiffη hηDiff
    refine hraw.congr_deriv ?_
    change mvfderiv 𝓘(Real, E) (branchRadius gExt Br) (η 0)
      (mfderiv 𝓘(Real, Real) 𝓘(Real, E) η 0
        (DifferentialGeometry.Analysis.Calculus.realTangentOne 0)) = _
    rw [hηVelocityOne]
    calc
      _ = gExt.inner (η 0) (gradientFun gExt (branchRadius gExt Br) (η 0)) (-U) :=
        (inner_gradientFun (I := 𝓘(Real, E)) gExt (branchRadius gExt Br) (η 0) (-U)).symm
      _ = gExt.inner y₀ (lv⁻¹ • V) (-U) := by
        exact (congrArg (fun y : E =>
          gExt.inner y (gradientFun gExt (branchRadius gExt Br) y) (-U)) hη0).trans
            (congrArg (fun w => gExt.inner y₀ w (-U)) hgrad)
  exact hbrDeriv

private theorem eventual_competing_bigon
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {a L : ℝ} :
    let : RiemannianBundle
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.toRiemannianMetric⟩
    let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
      fun _ => inferInstance
    let : IsContinuousRiemannianBundle E
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
    let : EMetricSpace E :=
      EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
    let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
    let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
    let : CompleteSpace E :=
      hcomplete.complete
    let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
      fun z w =>
        tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := 𝓘(Real, E)) gExt z w
    let F : E × E → E := fun z =>
      expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt z.1 z.2
    let ell : E × E → Real := fun z =>
      Real.sqrt (gExt.inner z.1 z.2 z.2)
    ∀ (z : E × E × E) (hz : z ∈ shortBigons F ell a L)
      (hzv : z.2.2 ≠ 0)
      (hzvLt : ell (z.1, z.2.2) < L),
      (∀ t ∈ Icc (0 : ℝ) 1,
        ‖intrinsicGeodesic gExt hExt z.1 z.2.1 t‖ ≤ a) →
      ∀ (Br : ExponentialInverseBranch gExt hExt z.1),
        z.2.2 ∈ Br.hom.source →
        ∀ᶠ s in 𝓝[>] (0 : ℝ),
          (z.1, (1 - s) • z.2.1,
            Br.inv (intrinsicGeodesic gExt hExt z.1 z.2.1 (1 - s))) ∈ shortBigons F ell a L := by
  dsimp only
  let : RiemannianBundle
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.toRiemannianMetric⟩
  let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
  let : EMetricSpace E :=
    EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
  let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E :=
    hcomplete.complete
  let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
    fun z w =>
      tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := 𝓘(Real, E)) gExt z w
  let F : E × E → E := fun z =>
    expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt z.1 z.2
  let ell : E × E → Real := fun z =>
    Real.sqrt (gExt.inner z.1 z.2 z.2)
  intro z hz hzv hzvLt hcore Br hvSource
  let x₀ : E := z.1
  let u₀ : E := z.2.1
  let v₀ : E := z.2.2
  let y₀ : E := F (x₀, u₀)
  let lu : Real := ell (x₀, u₀)
  let lv : Real := ell (x₀, v₀)
  let γu : Real → E :=
    intrinsicGeodesic (I := 𝓘(Real, E)) gExt hExt x₀ u₀
  have hx₀ : ‖x₀‖ ≤ a := hz.1
  have huvEnd : F (x₀, u₀) = F (x₀, v₀) := hz.2.2.1
  have huLe : lu ≤ L := hz.2.2.2.1
  have huv : u₀ ≠ v₀ := hz.2.2.2.2.2
  have hγu1 : γu 1 = y₀ := by
    rfl
  have hyvExp :
      y₀ =
        expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt x₀ v₀ := by
    simpa only [y₀, F] using huvEnd
  have hyDom : y₀ ∈ Br.dom := by
    have hyHom : y₀ = Br.hom v₀ :=
      hyvExp.trans (Br.hom_eq hvSource)
    rw [hyHom]
    exact Br.hom.map_source hvSource
  have hInvY : Br.inv y₀ = v₀ := by
    rw [hyvExp]
    exact Br.left_inv hvSource
  have hbrY :
      branchRadius (I := 𝓘(Real, E)) gExt Br y₀ = lv := by
    rw [hyvExp]
    simpa only [lv, ell] using
      branchRadius_exp (I := 𝓘(Real, E)) Br hvSource
  have hvPos : 0 < gExt.inner x₀ v₀ v₀ := gExt.pos x₀ v₀ hzv
  have hbrDiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (branchRadius gExt Br) y₀ := by
    rw [hyvExp]
    exact branchRadius_diff Br hvSource hvPos
  let η : ℝ → E := fun s => γu (1 - s)
  have hη0 : η 0 = y₀ := by simpa only [η, sub_zero] using hγu1
  have hηInf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ η := by
    convert (intrinsicGeodesic_contMDiff gExt hExt x₀ u₀).comp
      (contMDiff_const.sub contMDiff_id) using 1 <;> rfl
  have hηCont : ContinuousAt η 0 := hηInf.continuous.continuousAt
  have hdomEv : ∀ᶠ s in 𝓝 (0 : Real), η s ∈ Br.dom := by
    have hyTarget : y₀ ∈ Br.hom.target := by
      with_unfolding_all exact hyDom
    exact hηCont
      (Br.hom.open_target.mem_nhds (by simpa only [hη0] using hyTarget))
  have hbrCont :
      ContinuousAt
        (fun s : Real =>
          branchRadius (I := 𝓘(Real, E)) gExt Br (η s)) 0 :=
    (by
      have hbrDiffη :
          MDifferentiableAt 𝓘(Real, E) 𝓘(Real, Real)
            (branchRadius (I := 𝓘(Real, E)) gExt Br) (η 0) := by
        rw [hη0]
        exact hbrDiff
      exact hbrDiffη.continuousAt.comp hηCont)
  have hbrLtEv :
      ∀ᶠ s in 𝓝 (0 : Real),
        branchRadius (I := 𝓘(Real, E)) gExt Br (η s) < L := by
    exact hbrCont
      (Iio_mem_nhds (by simpa only [hη0, hbrY] using hzvLt))
  have hInvDiff :
      ContMDiffAt 𝓘(Real, E) 𝓘(Real, E) ∞ Br.inv y₀ :=
    Br.inv_contMDiffOn.contMDiffAt (Br.hom.open_target.mem_nhds hyDom)
  have hleftCont :
      ContinuousAt (fun s : Real => (1 - s) • u₀) 0 :=
    (continuousAt_const.sub continuousAt_id).smul continuousAt_const
  have hrightCont :
      ContinuousAt (fun s : Real => Br.inv (η s)) 0 :=
    (by
      have hInvDiffη :
          ContMDiffAt 𝓘(Real, E) 𝓘(Real, E) ∞ Br.inv (η 0) := by
        rw [hη0]
        exact hInvDiff
      exact hInvDiffη.continuousAt.comp hηCont)
  have hneEv :
      ∀ᶠ s in 𝓝 (0 : Real),
        (1 - s) • u₀ ≠ Br.inv (η s) := by
    apply (hleftCont.ne_iff_eventually_ne hrightCont).1
    simpa only [sub_zero, one_smul, hη0, hInvY] using huv
  have hbadEv :
      ∀ᶠ s in 𝓝[>] (0 : Real),
        (x₀, (1 - s) • u₀, Br.inv (η s)) ∈
          shortBigons F ell a L := by
    filter_upwards [
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hdomEv,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hbrLtEv,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hneEv,
      self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_lt_nhds (show (0 : Real) < 1 by norm_num))]
        with s hsDom hsBr hsNe hsPos hsOne
    change 0 < s at hsPos
    have hsIcc : 1 - s ∈ Set.Icc (0 : Real) 1 := by
      exact ⟨sub_nonneg.mpr hsOne.le, sub_le_self 1 hsPos.le⟩
    have hηCore : ‖η s‖ ≤ a := by
      exact hcore (1 - s) hsIcc
    have hfirst : F (x₀, (1 - s) • u₀) = η s := by
      change
        intrinsicGeodesic (I := 𝓘(Real, E)) gExt hExt
          x₀ ((1 - s) • u₀) 1 = γu (1 - s)
      exact intrinsicGeodesic_smul
        (I := 𝓘(Real, E)) gExt hExt x₀ u₀ (1 - s)
    have hsecond : F (x₀, Br.inv (η s)) = η s := by
      exact Br.right_inv hsDom
    have hellFirst :
        ell (x₀, (1 - s) • u₀) = (1 - s) * lu := by
      exact sqrt_gInner_smul_self
        (I := 𝓘(Real, E)) gExt x₀
          (sub_nonneg.mpr hsOne.le) u₀
    have hfirstLe : ell (x₀, (1 - s) • u₀) ≤ L := by
      rw [hellFirst]
      have hluNonneg : 0 ≤ lu := Real.sqrt_nonneg _
      have hscaleLe : (1 - s) * lu ≤ lu := by
        have hsle : 1 - s ≤ 1 := sub_le_self 1 hsPos.le
        exact mul_le_of_le_one_left hluNonneg hsle
      exact hscaleLe.trans huLe
    have hsecondLt : ell (x₀, Br.inv (η s)) < L := by
      with_unfolding_all exact hsBr
    change
      ‖x₀‖ ≤ a ∧
      ‖F (x₀, (1 - s) • u₀)‖ ≤ a ∧
      F (x₀, (1 - s) • u₀) = F (x₀, Br.inv (η s)) ∧
      ell (x₀, (1 - s) • u₀) ≤ L ∧
      ell (x₀, Br.inv (η s)) ≤ L ∧
      (1 - s) • u₀ ≠ Br.inv (η s)
    exact
      ⟨hx₀, by simpa only [hfirst] using hηCore,
        hfirst.trans hsecond.symm, hfirstLe, hsecondLt.le, hsNe⟩
  exact hbadEv

private theorem first_variation_nonneg
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {a L : ℝ} :
    let : RiemannianBundle
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.toRiemannianMetric⟩
    let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
      fun _ => inferInstance
    let : IsContinuousRiemannianBundle E
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
    let : EMetricSpace E :=
      EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
    let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
    let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
    let : CompleteSpace E :=
      hcomplete.complete
    let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
      fun z w =>
        tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := 𝓘(Real, E)) gExt z w
    let F : E × E → E := fun z =>
      expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt z.1 z.2
    let ell : E × E → Real := fun z =>
      Real.sqrt (gExt.inner z.1 z.2 z.2)
    let total : E × E × E → Real := fun z =>
      ell (z.1, z.2.1) + ell (z.1, z.2.2)
    ∀ z : E × E × E, z ∈ shortBigons F ell a L →
      IsMinOn total (shortBigons F ell a L) z →
      z.2.2 ≠ 0 → ell (z.1, z.2.2) < L →
      (∀ t ∈ Icc (0 : ℝ) 1,
        ‖intrinsicGeodesic gExt hExt z.1 z.2.1 t‖ ≤ a) →
      (¬ IsConjVec gExt hExt z.1 z.2.2) →
      0 ≤ -ell (z.1, z.2.1) +
        gExt.inner (intrinsicGeodesic gExt hExt z.1 z.2.1 1)
          ((ell (z.1, z.2.2))⁻¹ •
            mfderiv 𝓘(Real, Real) 𝓘(Real, E)
              (intrinsicGeodesic gExt hExt z.1 z.2.2) 1 (1 : Real))
          (-mfderiv 𝓘(Real, Real) 𝓘(Real, E)
            (intrinsicGeodesic gExt hExt z.1 z.2.1) 1 (1 : Real)) := by
  dsimp only
  let : RiemannianBundle
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.toRiemannianMetric⟩
  let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
  let : EMetricSpace E :=
    EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
  let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E :=
    hcomplete.complete
  let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
    fun z w =>
      tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := 𝓘(Real, E)) gExt z w
  let F : E × E → E := fun z =>
    expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt z.1 z.2
  let ell : E × E → Real := fun z =>
    Real.sqrt (gExt.inner z.1 z.2 z.2)
  let total : E × E × E → Real := fun z =>
    ell (z.1, z.2.1) + ell (z.1, z.2.2)
  intro z hz hzmin hzv hzvLt hcore hvNot
  let x₀ : E := z.1
  let u₀ : E := z.2.1
  let v₀ : E := z.2.2
  let y₀ : E := F (x₀, u₀)
  let lu : Real := ell (x₀, u₀)
  let lv : Real := ell (x₀, v₀)
  let γu : Real → E :=
    intrinsicGeodesic (I := 𝓘(Real, E)) gExt hExt x₀ u₀
  let U : E :=
    mfderiv 𝓘(Real, Real) 𝓘(Real, E) γu 1 (1 : Real)
  let V : E :=
    mfderiv 𝓘(Real, Real) 𝓘(Real, E)
      (intrinsicGeodesic gExt hExt x₀ v₀) 1 (1 : Real)
  have huvEnd : F (x₀, u₀) = F (x₀, v₀) := hz.2.2.1
  have hγu1 : γu 1 = y₀ := by
    rfl
  have hyvExp :
      y₀ =
        expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt x₀ v₀ := by
    simpa only [y₀, F] using huvEnd
  have hbranch : ∃ B : ExponentialInverseBranch gExt hExt x₀, v₀ ∈ B.hom.source := by
    with_unfolding_all
      exact branch_of_not_conj
        (I := 𝓘(Real, E)) gExt hExt (p := x₀) (u := v₀) hvNot
  obtain ⟨Br, hvSource⟩ := hbranch
  have hbrY :
      branchRadius (I := 𝓘(Real, E)) gExt Br y₀ = lv := by
    rw [hyvExp]
    simpa only [lv, ell] using
      branchRadius_exp (I := 𝓘(Real, E)) Br hvSource
  let η : ℝ → E := fun s => γu (1 - s)
  have hη0 : η 0 = y₀ := by simpa only [η, sub_zero] using hγu1
  have hbrDeriv : HasDerivAt (fun s : ℝ => branchRadius gExt Br (η s))
      (gExt.inner y₀ (lv⁻¹ • V) (-U)) 0 :=
    branch_radius_reverse_derivative gExt hcomplete x₀ u₀ v₀ Br hvSource hzv huvEnd
  have hbadEv : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (x₀, (1 - s) • u₀, Br.inv (η s)) ∈ shortBigons F ell a L :=
    eventual_competing_bigon gExt hcomplete z hz hzv hzvLt hcore Br hvSource
  let φ : Real → Real :=
    (fun s => (1 - s) * lu) +
      fun s => branchRadius (I := 𝓘(Real, E)) gExt Br (η s)
  have hφ0 : φ 0 = total z := by
    dsimp only [φ, total, x₀, u₀, v₀, lu, lv]
    change (1 - 0) * ell (z.1, z.2.1) +
        branchRadius (I := 𝓘(Real, E)) gExt Br (η 0) =
      ell (z.1, z.2.1) + ell (z.1, z.2.2)
    rw [hη0, hbrY]
    ring
  have hminEv : ∀ᶠ s in 𝓝[>] (0 : Real), φ 0 ≤ φ s := by
    filter_upwards [
      hbadEv,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_lt_nhds (show (0 : Real) < 1 by norm_num))]
        with s hsBad hsOne
    let zs : E × E × E :=
      (x₀, (1 - s) • u₀, Br.inv (η s))
    have hzsMin := (isMinOn_iff.mp hzmin) zs hsBad
    have hellFirst :
        ell (x₀, (1 - s) • u₀) = (1 - s) * lu := by
      exact sqrt_gInner_smul_self
        (I := 𝓘(Real, E)) gExt x₀
          (sub_nonneg.mpr hsOne.le) u₀
    calc
      φ 0 = total z := hφ0
      _ ≤ total zs := hzsMin
      _ = φ s := by
        dsimp only [total, zs, φ]
        rw [hellFirst]
        rfl
  have hlin :=
    (((hasDerivAt_const (x := (0 : Real)) (c := (1 : Real))).sub
      (hasDerivAt_id (x := (0 : Real)))).mul_const lu).congr_deriv
        (show (0 - 1) * lu = -lu by ring)
  have hφDeriv := hlin.add hbrDeriv
  have hslope :
      ∀ᶠ s in 𝓝[>] (0 : Real),
        0 ≤ s⁻¹ • (φ (0 + s) - φ 0) := by
    filter_upwards [hminEv, self_mem_nhdsWithin] with s hsMin hsPos
    simpa only [zero_add, smul_eq_mul] using
      mul_nonneg (inv_nonneg.mpr hsPos.le) (sub_nonneg.mpr hsMin)
  have hderNonneg :
      0 ≤ -lu + gExt.inner y₀ (lv⁻¹ • V) (-U) :=
    ge_of_tendsto hφDeriv.tendsto_slope_zero_right hslope
  exact hderNonneg

private theorem terminal_velocity_eq_neg_of_minimal_bigon
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {a L : ℝ} :
    let : RiemannianBundle
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.toRiemannianMetric⟩
    let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
      fun _ => inferInstance
    let : IsContinuousRiemannianBundle E
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
    let : EMetricSpace E :=
      EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
    let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
    let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
    let : CompleteSpace E :=
      hcomplete.complete
    let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
      fun z w =>
        tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := 𝓘(Real, E)) gExt z w
    let F : E × E → E := fun z =>
      expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt z.1 z.2
    let ell : E × E → Real := fun z =>
      Real.sqrt (gExt.inner z.1 z.2 z.2)
    let total : E × E × E → Real := fun z =>
      ell (z.1, z.2.1) + ell (z.1, z.2.2)
    ∀ z : E × E × E, z ∈ shortBigons F ell a L →
      IsMinOn total (shortBigons F ell a L) z →
      z.2.1 ≠ 0 → z.2.2 ≠ 0 → ell (z.1, z.2.2) < L →
      (∀ t ∈ Icc (0 : ℝ) 1,
        ‖intrinsicGeodesic gExt hExt z.1 z.2.1 t‖ ≤ a) →
      (¬ IsConjVec gExt hExt z.1 z.2.2) →
      (ell (z.1, z.2.1))⁻¹ •
          mfderiv 𝓘(Real, Real) 𝓘(Real, E)
            (intrinsicGeodesic
              (I := 𝓘(Real, E)) gExt hExt z.1 z.2.1) 1 (1 : Real) =
        -((ell (z.1, z.2.2))⁻¹ •
          mfderiv 𝓘(Real, Real) 𝓘(Real, E)
            (intrinsicGeodesic
              (I := 𝓘(Real, E)) gExt hExt z.1 z.2.2) 1
              (1 : Real)) := by
  dsimp only
  let : RiemannianBundle
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.toRiemannianMetric⟩
  let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
  let : EMetricSpace E :=
    EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
  let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E :=
    hcomplete.complete
  let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
    fun z w =>
      tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := 𝓘(Real, E)) gExt z w
  let F : E × E → E := fun z =>
    expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt z.1 z.2
  let ell : E × E → Real := fun z =>
    Real.sqrt (gExt.inner z.1 z.2 z.2)
  let total : E × E × E → Real := fun z =>
    ell (z.1, z.2.1) + ell (z.1, z.2.2)
  intro z hz hzmin hzu hzv hzvLt hcore hvNot
  let x₀ : E := z.1
  let u₀ : E := z.2.1
  let v₀ : E := z.2.2
  let y₀ : E := F (x₀, u₀)
  let lu : Real := ell (x₀, u₀)
  let lv : Real := ell (x₀, v₀)
  let γu : Real → E :=
    intrinsicGeodesic (I := 𝓘(Real, E)) gExt hExt x₀ u₀
  let γv : Real → E :=
    intrinsicGeodesic (I := 𝓘(Real, E)) gExt hExt x₀ v₀
  let U : E :=
    mfderiv 𝓘(Real, Real) 𝓘(Real, E) γu 1 (1 : Real)
  let V : E :=
    mfderiv 𝓘(Real, Real) 𝓘(Real, E) γv 1 (1 : Real)
  have huvEnd : F (x₀, u₀) = F (x₀, v₀) := hz.2.2.1
  have hluPos : 0 < lu := by
    exact Real.sqrt_pos.2 (gExt.pos x₀ u₀ hzu)
  have hlvPos : 0 < lv := by
    exact Real.sqrt_pos.2 (gExt.pos x₀ v₀ hzv)
  have hγu1 : γu 1 = y₀ := by
    rfl
  have hyvExp :
      y₀ =
        expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt x₀ v₀ := by
    simpa only [y₀, F] using huvEnd
  have hγv1 : γv 1 = y₀ := by
    dsimp only [γv]
    with_unfolding_all
      change expMapIntrinsic (I := 𝓘(Real, E))
        gExt hExt x₀ v₀ = y₀
      exact hyvExp.symm
  have hderNonneg :=
    first_variation_nonneg gExt hcomplete z hz hzmin hzv hzvLt hcore hvNot
  change 0 ≤ -lu + gExt.inner y₀ (lv⁻¹ • V) (-U) at hderNonneg
  have hUSpeed : gExt.inner y₀ U U = gExt.inner x₀ u₀ u₀ := by
    have hspeed := intrinsicGeodesic_speedSq_eq
      (I := 𝓘(Real, E)) gExt hExt x₀ u₀ 1
    change gExt.inner (γu 1) U U = gExt.inner x₀ u₀ u₀ at hspeed
    rw [hγu1] at hspeed
    exact hspeed
  have hVSpeed : gExt.inner y₀ V V = gExt.inner x₀ v₀ v₀ := by
    have hspeed :=
      intrinsicGeodesic_speedSq_eq
        (I := 𝓘(Real, E)) gExt hExt x₀ v₀ 1
    change gExt.inner (γv 1) V V = gExt.inner x₀ v₀ v₀ at hspeed
    rw [hγv1] at hspeed
    exact hspeed
  have hluSq : lu ^ 2 = gExt.inner x₀ u₀ u₀ := by
    exact Real.sq_sqrt (gInner_self_nonneg
      (I := 𝓘(Real, E)) gExt x₀ u₀)
  have hlvSq : lv ^ 2 = gExt.inner x₀ v₀ v₀ := by
    exact Real.sq_sqrt (gInner_self_nonneg
      (I := 𝓘(Real, E)) gExt x₀ v₀)
  have hUunit :
      gExt.inner y₀ (lu⁻¹ • U) (lu⁻¹ • U) = 1 := by
    calc
      gExt.inner y₀ (lu⁻¹ • U) (lu⁻¹ • U) =
          lu⁻¹ ^ 2 * gExt.inner y₀ U U :=
        gInner_smul_self
          (I := 𝓘(Real, E)) gExt y₀ lu⁻¹ U
      _ = 1 := by
        rw [hUSpeed, ← hluSq, inv_pow]
        exact inv_mul_cancel₀ (pow_ne_zero 2 hluPos.ne')
  have hVunit :
      gExt.inner y₀ (lv⁻¹ • V) (lv⁻¹ • V) = 1 := by
    calc
      gExt.inner y₀ (lv⁻¹ • V) (lv⁻¹ • V) =
          lv⁻¹ ^ 2 * gExt.inner y₀ V V :=
        gInner_smul_self
          (I := 𝓘(Real, E)) gExt y₀ lv⁻¹ V
      _ = 1 := by
        rw [hVSpeed, ← hlvSq, inv_pow]
        exact inv_mul_cancel₀ (pow_ne_zero 2 hlvPos.ne')
  have hpair :
      gExt.inner y₀ (lv⁻¹ • V) (-U) =
        -(lv⁻¹ * gExt.inner y₀ U V) := by
    have hsmul :
        gExt.inner y₀ (lv⁻¹ • V) (-U) =
          lv⁻¹ * gExt.inner y₀ V (-U) := by
      have h :=
        congrArg (fun A : E →L[Real] Real => A (-U))
          ((gExt.inner y₀).map_smul lv⁻¹ V)
      with_unfolding_all
        change gExt.inner y₀ (lv⁻¹ • V) (-U) =
          lv⁻¹ * gExt.inner y₀ V (-U) at h
        exact h
    have hneg :
        gExt.inner y₀ V (-U) = -gExt.inner y₀ V U :=
      (gExt.inner y₀ V).map_neg U
    rw [hsmul, hneg, gExt.symm y₀ V U]
    ring
  have hscaled : lv⁻¹ * gExt.inner y₀ U V ≤ -lu := by
    rw [hpair] at hderNonneg
    linarith only [hderNonneg]
  have hcrossForm :
      gExt.inner y₀ (lu⁻¹ • U) (lv⁻¹ • V) =
        lu⁻¹ * (lv⁻¹ * gExt.inner y₀ U V) := by
    have hout :
        gExt.inner y₀ (lu⁻¹ • U) (lv⁻¹ • V) =
          lu⁻¹ * gExt.inner y₀ U (lv⁻¹ • V) := by
      have h :=
        congrArg (fun A : E →L[Real] Real => A (lv⁻¹ • V))
          ((gExt.inner y₀).map_smul lu⁻¹ U)
      with_unfolding_all
        change gExt.inner y₀ (lu⁻¹ • U) (lv⁻¹ • V) =
          lu⁻¹ * gExt.inner y₀ U (lv⁻¹ • V) at h
        exact h
    have hin :
        gExt.inner y₀ U (lv⁻¹ • V) =
          lv⁻¹ * gExt.inner y₀ U V := by
      have h := (gExt.inner y₀ U).map_smul lv⁻¹ V
      with_unfolding_all
        exact h
    rw [hout, hin]
  have hcrossUpper :
      gExt.inner y₀ (lu⁻¹ • U) (lv⁻¹ • V) ≤ -1 := by
    calc
      gExt.inner y₀ (lu⁻¹ • U) (lv⁻¹ • V) =
          lu⁻¹ * (lv⁻¹ * gExt.inner y₀ U V) := hcrossForm
      _ ≤ lu⁻¹ * (-lu) :=
        mul_le_mul_of_nonneg_left hscaled (inv_nonneg.mpr hluPos.le)
      _ = -1 := by
        rw [mul_neg, inv_mul_cancel₀ hluPos.ne']
  let uN : TangentSpace 𝓘(Real, E) y₀ := lu⁻¹ • U
  let vN : TangentSpace 𝓘(Real, E) y₀ := lv⁻¹ • V
  have huNorm : ‖uN‖ = 1 := by
    have hi : inner Real uN uN = 1 := hUunit
    rw [real_inner_self_eq_norm_sq] at hi
    nlinarith [norm_nonneg uN]
  have hvNorm : ‖vN‖ = 1 := by
    have hi : inner Real vN vN = 1 := hVunit
    rw [real_inner_self_eq_norm_sq] at hi
    nlinarith [norm_nonneg vN]
  have hcross : inner Real uN vN = -1 := by
    have hcs := real_inner_le_norm (-uN) vN
    rw [inner_neg_left, norm_neg, huNorm, hvNorm, one_mul] at hcs
    have hle : inner Real uN vN ≤ -1 := hcrossUpper
    linarith
  have hunitOpp : uN = -vN :=
    (inner_eq_neg_one_iff_of_norm_eq_one huNorm hvNorm).mp hcross
  have hunitOpp' := congrArg
    (tangentSpaceModelContinuousLinearEquiv
      (I := 𝓘(Real, E)) (γu 1)).symm hunitOpp
  with_unfolding_all
    change
      (ell (z.1, z.2.1))⁻¹ •
          mfderiv 𝓘(Real, Real) 𝓘(Real, E)
            (intrinsicGeodesic
              (I := 𝓘(Real, E)) gExt hExt z.1 z.2.1) 1 (1 : Real) =
        -((ell (z.1, z.2.2))⁻¹ •
          mfderiv 𝓘(Real, Real) 𝓘(Real, E)
            (intrinsicGeodesic
              (I := 𝓘(Real, E)) gExt hExt z.1 z.2.2) 1
              (1 : Real)) at hunitOpp'
    exact hunitOpp'

private theorem exists_period_of_minimal_bigon
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {a L : ℝ} :
    let : RiemannianBundle
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.toRiemannianMetric⟩
    let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
      fun _ => inferInstance
    let : IsContinuousRiemannianBundle E
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
    let : EMetricSpace E :=
      EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
    let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
    let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
    let : CompleteSpace E :=
      hcomplete.complete
    let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
      fun z w =>
        tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := 𝓘(Real, E)) gExt z w
    (∀ x y q : E, ‖x‖ ≤ a → ‖y‖ ≤ a →
      Real.sqrt (gExt.inner x q q) ≤ L →
      intrinsicGeodesic gExt hExt x q 1 = y →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖intrinsicGeodesic gExt hExt x q t‖ ≤ a) →
    (∀ x q : E, ‖x‖ ≤ a → Real.sqrt (gExt.inner x q q) < L →
      ¬ IsConjVec gExt hExt x q) →
    let F : E × E → E := fun z =>
      expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt z.1 z.2
    let ell : E × E → Real := fun z =>
      Real.sqrt (gExt.inner z.1 z.2 z.2)
    let total : E × E × E → Real := fun z =>
      ell (z.1, z.2.1) + ell (z.1, z.2.2)
    ∀ z₁ : E × E × E,
      z₁ ∈ shortBigons F ell a L →
      IsMinOn total (shortBigons F ell a L) z₁ →
      z₁.2.1 ≠ 0 → z₁.2.2 ≠ 0 →
      (ell (z₁.1, z₁.2.1) < L ∨ ell (z₁.1, z₁.2.2) < L) →
      ∃ T : ℝ, 0 < T ∧
        (∀ s : ℝ,
          intrinsicGeodesic gExt hExt z₁.1 z₁.2.1 (s + T) =
            intrinsicGeodesic gExt hExt z₁.1 z₁.2.1 s) ∧
        ∀ t ∈ Ioo (0 : ℝ) (2 * T),
          ‖intrinsicGeodesic gExt hExt z₁.1 z₁.2.1 t‖ ≤ a := by
  dsimp only
  let : RiemannianBundle
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.toRiemannianMetric⟩
  let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
  let : EMetricSpace E :=
    EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
  let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E :=
    hcomplete.complete
  let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
    fun z w =>
      tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := 𝓘(Real, E)) gExt z w
  intro hcore hnot
  let F : E × E → E := fun z =>
    expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt z.1 z.2
  let ell : E × E → Real := fun z =>
    Real.sqrt (gExt.inner z.1 z.2 z.2)
  let total : E × E × E → Real := fun z =>
    ell (z.1, z.2.1) + ell (z.1, z.2.2)
  intro z₁ hz₁ hmin₁ hu₁ hv₁ hslack₁
  have terminal_opposite
      (z : E × E × E) (hz : z ∈ shortBigons F ell a L)
      (hzmin : IsMinOn total (shortBigons F ell a L) z)
      (hzu : z.2.1 ≠ 0) (hzv : z.2.2 ≠ 0)
      (hzvLt : ell (z.1, z.2.2) < L) :
      (ell (z.1, z.2.1))⁻¹ •
          mfderiv 𝓘(Real, Real) 𝓘(Real, E)
            (intrinsicGeodesic gExt hExt z.1 z.2.1) 1 (1 : Real) =
        -((ell (z.1, z.2.2))⁻¹ •
          mfderiv 𝓘(Real, Real) 𝓘(Real, E)
            (intrinsicGeodesic gExt hExt z.1 z.2.2) 1 (1 : Real)) := by
    exact terminal_velocity_eq_neg_of_minimal_bigon
      gExt hcomplete z hz hzmin hzu hzv hzvLt
      (hcore z.1 (F (z.1, z.2.1)) z.2.1 hz.1 hz.2.1 hz.2.2.2.1 rfl)
      (hnot z.1 z.2.2 hz.1 hzvLt)
  have corner_opposite
      (z : E × E × E) (hz : z ∈ shortBigons F ell a L)
      (hzmin : IsMinOn total (shortBigons F ell a L) z)
      (hzu : z.2.1 ≠ 0) (hzv : z.2.2 ≠ 0)
      (hzslack :
        ell (z.1, z.2.1) < L ∨ ell (z.1, z.2.2) < L) :
      (ell (z.1, z.2.1))⁻¹ •
          mfderiv 𝓘(Real, Real) 𝓘(Real, E)
            (intrinsicGeodesic
              (I := 𝓘(Real, E)) gExt hExt z.1 z.2.1) 1 (1 : Real) =
        -((ell (z.1, z.2.2))⁻¹ •
          mfderiv 𝓘(Real, Real) 𝓘(Real, E)
            (intrinsicGeodesic
              (I := 𝓘(Real, E)) gExt hExt z.1 z.2.2) 1
              (1 : Real)) := by
    rcases hzslack with huLt | hvLt
    · let zs : E × E × E := (z.1, z.2.2, z.2.1)
      have hzs : zs ∈ shortBigons F ell a L := by
        dsimp only [zs]
        exact
          ⟨hz.1, by rw [← hz.2.2.1]; exact hz.2.1,
            hz.2.2.1.symm, hz.2.2.2.2.1, hz.2.2.2.1,
            hz.2.2.2.2.2.symm⟩
      have htotal : total zs = total z := by
        dsimp only [total, zs]
        rw [add_comm]
      have hzsmin : IsMinOn total (shortBigons F ell a L) zs := by
        apply isMinOn_iff.mpr
        intro w hw
        rw [htotal]
        exact (isMinOn_iff.mp hzmin) w hw
      have hs :=
        terminal_opposite zs hzs hzsmin hzv hzu
          (by simpa only [zs] using huLt)
      dsimp only [zs] at hs
      have hneg := congrArg Neg.neg hs
      exact (neg_neg _).symm.trans hneg.symm
    · exact terminal_opposite z hz hzmin hzu hzv hvLt
  have hterm :=
    corner_opposite z₁ hz₁ hmin₁ hu₁ hv₁ hslack₁
  let x₁ : E := z₁.1
  let u₁ : E := z₁.2.1
  let v₁ : E := z₁.2.2
  let γu : Real → E :=
    intrinsicGeodesic (I := 𝓘(Real, E)) gExt hExt x₁ u₁
  let γv : Real → E :=
    intrinsicGeodesic (I := 𝓘(Real, E)) gExt hExt x₁ v₁
  let y₁ : E := γu 1
  let U : E :=
    mfderiv 𝓘(Real, Real) 𝓘(Real, E) γu 1 (1 : Real)
  let V : E :=
    mfderiv 𝓘(Real, Real) 𝓘(Real, E) γv 1 (1 : Real)
  let lu : Real := ell (x₁, u₁)
  let lv : Real := ell (x₁, v₁)
  have hx₁ : ‖x₁‖ ≤ a := hz₁.1
  have hγu1 : γu 1 = y₁ := rfl
  have hγv1 : γv 1 = y₁ := by
    with_unfolding_all exact hz₁.2.2.1.symm
  have hy₁ : ‖y₁‖ ≤ a := by
    with_unfolding_all exact hz₁.2.1
  have hluPos : 0 < lu := by
    exact Real.sqrt_pos.2 (gExt.pos x₁ u₁ hu₁)
  have hlvPos : 0 < lv := by
    exact Real.sqrt_pos.2 (gExt.pos x₁ v₁ hv₁)
  have hterm' : lu⁻¹ • U = -(lv⁻¹ • V) := by
    have htermModel := congrArg
      (tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(Real, E)) y₁) hterm
    with_unfolding_all
      change lu⁻¹ • U = -(lv⁻¹ • V) at htermModel
      exact htermModel
  have hUne : U ≠ 0 := by
    exact intrinsicGeo_velocity_ne
      (I := 𝓘(Real, E)) gExt hExt x₁ u₁ hu₁ 1
  have hVne : V ≠ 0 := by
    exact intrinsicGeo_velocity_ne
      (I := 𝓘(Real, E)) gExt hExt x₁ v₁ hv₁ 1
  have hUVne : U ≠ V := by
    intro hUV
    have hzero : (lu⁻¹ + lv⁻¹) • U = 0 := by
      rw [hUV] at hterm'
      rw [add_smul, hUV]
      rw [hterm']
      exact neg_add_cancel _
    have hcoef :
        lu⁻¹ + lv⁻¹ ≠ 0 :=
      (add_pos (inv_pos.mpr hluPos) (inv_pos.mpr hlvPos)).ne'
    exact hUne ((smul_eq_zero.mp hzero).resolve_left hcoef)
  have hUSpeed :
      gExt.inner y₁ U U = gExt.inner x₁ u₁ u₁ := by
    have hs := intrinsicGeodesic_speedSq_eq
      (I := 𝓘(Real, E)) gExt hExt x₁ u₁ 1
    change gExt.inner (γu 1) U U = gExt.inner x₁ u₁ u₁ at hs
    rw [hγu1] at hs
    exact hs
  have hVSpeed :
      gExt.inner y₁ V V = gExt.inner x₁ v₁ v₁ := by
    have hs :=
      intrinsicGeodesic_speedSq_eq
        (I := 𝓘(Real, E)) gExt hExt x₁ v₁ 1
    change gExt.inner (γv 1) V V = gExt.inner x₁ v₁ v₁ at hs
    rw [hγv1] at hs
    exact hs
  have hlenU : ell (y₁, -U) = lu := by
    have hneg :
        gExt.inner y₁ (-U) (-U) = gExt.inner y₁ U U := by
      have h := gInner_smul_self
        (I := 𝓘(Real, E)) gExt y₁ (-1 : Real) U
      rw [neg_one_smul (R := Real)] at h
      norm_num only [neg_one_sq, one_mul] at h
      with_unfolding_all exact h
    dsimp only [ell, lu]
    rw [hneg, hUSpeed]
  have hlenV : ell (y₁, -V) = lv := by
    have hneg :
        gExt.inner y₁ (-V) (-V) = gExt.inner y₁ V V := by
      have h := gInner_smul_self
        (I := 𝓘(Real, E)) gExt y₁ (-1 : Real) V
      have hnegV := neg_one_smul (R := Real)
        (show TangentSpace 𝓘(Real, E) y₁ from V)
      rw [hnegV] at h
      norm_num only [neg_one_sq, one_mul] at h
      with_unfolding_all exact h
    dsimp only [ell, lv]
    rw [hneg, hVSpeed]
  have hrevU :
      intrinsicGeodesic
          (I := 𝓘(Real, E)) gExt hExt y₁ (-U) =
        fun t => γu (1 - t) := by
    have hr := intrinsicGeo_reverse
      (I := 𝓘(Real, E)) gExt hExt x₁ u₁
    change
      intrinsicGeodesic
          (I := 𝓘(Real, E)) gExt hExt (γu 1) (-U) =
        fun t => γu (1 - t) at hr
    rw [hγu1] at hr
    exact hr
  have hrevV :
      intrinsicGeodesic
          (I := 𝓘(Real, E)) gExt hExt y₁ (-V) =
        fun t => γv (1 - t) := by
    have hr :=
      intrinsicGeo_reverse
        (I := 𝓘(Real, E)) gExt hExt x₁ v₁
    change
      intrinsicGeodesic
          (I := 𝓘(Real, E)) gExt hExt (γv 1) (-V) =
        fun t => γv (1 - t) at hr
    rw [hγv1] at hr
    exact hr
  have hrevUend :
      intrinsicGeodesic
          (I := 𝓘(Real, E)) gExt hExt y₁ (-U) 1 = x₁ := by
    rw [hrevU]
    norm_num only [sub_self]
    exact intrinsicGeodesic_zero
      (I := 𝓘(Real, E)) gExt hExt x₁ u₁
  have hrevVend :
      intrinsicGeodesic
          (I := 𝓘(Real, E)) gExt hExt y₁ (-V) 1 = x₁ := by
    rw [hrevV]
    norm_num only [sub_self]
    exact intrinsicGeodesic_zero
      (I := 𝓘(Real, E)) gExt hExt x₁ v₁
  let zr : E × E × E := (y₁, -U, -V)
  have hzr : zr ∈ shortBigons F ell a L := by
    have hFU : F (y₁, -U) = x₁ := by
      dsimp only [F]
      with_unfolding_all exact hrevUend
    have hFV : F (y₁, -V) = x₁ := by
      dsimp only [F]
      with_unfolding_all exact hrevVend
    dsimp only [zr]
    exact
      ⟨hy₁, by rw [hFU]; exact hx₁, hFU.trans hFV.symm,
        by rw [hlenU]; exact hz₁.2.2.2.1,
        by rw [hlenV]; exact hz₁.2.2.2.2.1,
        fun h => hUVne (neg_injective h)⟩
  have htotalr : total zr = total z₁ := by
    dsimp only [total, zr]
    rw [hlenU, hlenV]
  have hminr : IsMinOn total (shortBigons F ell a L) zr := by
    apply isMinOn_iff.mpr
    intro w hw
    rw [htotalr]
    exact (isMinOn_iff.mp hmin₁) w hw
  have hslackr :
      ell (zr.1, zr.2.1) < L ∨ ell (zr.1, zr.2.2) < L := by
    dsimp only [zr]
    simpa only [hlenU, hlenV] using hslack₁
  have hrevCorner :=
    corner_opposite zr hzr hminr
      (neg_ne_zero.mpr hUne) (neg_ne_zero.mpr hVne) hslackr
  dsimp only [zr] at hrevCorner
  have hrevVelocityU :
      mfderiv 𝓘(Real, Real) 𝓘(Real, E)
          (intrinsicGeodesic
            (I := 𝓘(Real, E)) gExt hExt y₁ (-U)) 1 (1 : Real) =
        -u₁ := by
    have hv := intrinsicGeo_rev_velocity
      (I := 𝓘(Real, E)) gExt hExt x₁ u₁
    apply (tangentSpaceModelContinuousLinearEquiv
      (I := 𝓘(Real, E))
        (intrinsicGeodesic
          (I := 𝓘(Real, E)) gExt hExt y₁ (-U) 1)).injective
    with_unfolding_all exact hv
  have hrevVelocityV :
      mfderiv 𝓘(Real, Real) 𝓘(Real, E)
          (intrinsicGeodesic
            (I := 𝓘(Real, E)) gExt hExt y₁ (-V)) 1 (1 : Real) =
        -v₁ := by
    have hv :=
      intrinsicGeo_rev_velocity
        (I := 𝓘(Real, E)) gExt hExt x₁ v₁
    change
      mfderiv 𝓘(Real, Real) 𝓘(Real, E)
          (intrinsicGeodesic
            (I := 𝓘(Real, E)) gExt hExt (γv 1) (-V)) 1 (1 : Real) =
        -v₁ at hv
    rw [hγv1] at hv
    exact hv
  rw [hlenU, hlenV, hrevVelocityU, hrevVelocityV] at hrevCorner
  have hinit : lu⁻¹ • u₁ = -(lv⁻¹ • v₁) := by
    have hleft :
        lu⁻¹ • (-u₁) = -(lu⁻¹ • u₁) :=
      smul_neg lu⁻¹ u₁
    have hright :
        -(lv⁻¹ • (-v₁)) = lv⁻¹ • v₁ := by
      calc
        -(lv⁻¹ • (-v₁)) = -(-(lv⁻¹ • v₁)) :=
          congrArg Neg.neg (smul_neg lv⁻¹ v₁)
        _ = lv⁻¹ • v₁ := neg_neg _
    have hneg :
        -(lu⁻¹ • u₁) = lv⁻¹ • v₁ :=
      hleft.symm.trans (hrevCorner.trans hright)
    have hn := congrArg Neg.neg hneg
    exact (neg_neg _).symm.trans hn
  let c : Real := lu / lv
  let d : Real := lv / lu
  let T : Real := 1 + d
  have hcPos : 0 < c := div_pos hluPos hlvPos
  have hdPos : 0 < d := div_pos hlvPos hluPos
  have hcd : c * d = 1 := by
    dsimp only [c, d]
    field_simp [hluPos.ne', hlvPos.ne']
  have hTPos : 0 < T := by
    dsimp only [T]
    exact add_pos zero_lt_one hdPos
  have unnormalize (a₀ b₀ : Real) (ha₀ : a₀ ≠ 0)
      (A B : E) (h : a₀⁻¹ • A = -(b₀⁻¹ • B)) :
      A = (a₀ / b₀) • (-B) := by
    calc
      A = a₀ • (a₀⁻¹ • A) := by
        rw [smul_smul, mul_inv_cancel₀ ha₀, one_smul]
      _ = a₀ • (-(b₀⁻¹ • B)) := congrArg (fun q : E => a₀ • q) h
      _ = -(a₀ • (b₀⁻¹ • B)) := smul_neg a₀ _
      _ = -((a₀ * b₀⁻¹) • B) := by rw [smul_smul]
      _ = (a₀ / b₀) • (-B) := by
        rw [div_eq_mul_inv, smul_neg]
  have hUscale : U = c • (-V) := by
    exact unnormalize lu lv hluPos.ne' U V hterm'
  have huscale : u₁ = c • (-v₁) := by
    exact unnormalize lu lv hluPos.ne' u₁ v₁ hinit
  have hjoin (s : Real) :
      γu (s + 1) = γv (1 - c * s) := by
    have hcont :=
      congrFun
        (intrinsicGeodesic_continuation
          (I := 𝓘(Real, E)) gExt hExt x₁ u₁ 1) s
    change
      γu (s + 1) =
        intrinsicGeodesic
          (I := 𝓘(Real, E)) gExt hExt (γu 1) U s at hcont
    rw [hγu1] at hcont
    calc
      γu (s + 1) =
          intrinsicGeodesic
            (I := 𝓘(Real, E)) gExt hExt y₁ U s := hcont
      _ = intrinsicGeodesic
            (I := 𝓘(Real, E)) gExt hExt y₁ (c • (-V)) s := by
          rw [hUscale]
      _ = intrinsicGeodesic
            (I := 𝓘(Real, E)) gExt hExt y₁ (-V) (c * s) :=
          intrinsicGeo_smul_apply
            (I := 𝓘(Real, E)) gExt hExt y₁ (-V) c s
      _ = γv (1 - c * s) := congrFun hrevV (c * s)
  have hbase (s : Real) : γu s = γv (-(c * s)) := by
    calc
      γu s =
          intrinsicGeodesic
            (I := 𝓘(Real, E)) gExt hExt x₁ (c • (-v₁)) s := by
        change
          intrinsicGeodesic
              (I := 𝓘(Real, E)) gExt hExt x₁ u₁ s =
            intrinsicGeodesic
              (I := 𝓘(Real, E)) gExt hExt x₁ (c • (-v₁)) s
        rw [huscale]
      _ = intrinsicGeodesic
            (I := 𝓘(Real, E)) gExt hExt x₁ (-v₁) (c * s) :=
          intrinsicGeo_smul_apply
            (I := 𝓘(Real, E)) gExt hExt x₁ (-v₁) c s
      _ = γv (-(c * s)) := by
        have hs :=
          intrinsicGeo_smul_apply
            (I := 𝓘(Real, E)) gExt hExt x₁ v₁ (-1) (c * s)
        have hnegV := neg_one_smul (R := Real)
          (show TangentSpace 𝓘(Real, E) x₁ from v₁)
        rw [hnegV] at hs
        norm_num only [neg_one_mul] at hs
        dsimp only [γv]
        with_unfolding_all exact hs
  have hperiod (s : Real) : γu (s + T) = γu s := by
    calc
      γu (s + T) = γu ((s + d) + 1) := by
        congr 1
        dsimp only [T]
        ring
      _ = γv (1 - c * (s + d)) := hjoin (s + d)
      _ = γv (-(c * s)) := by
        congr 1
        rw [mul_add, hcd]
        ring
      _ = γu s := (hbase s).symm
  have hcoreU : ∀ t ∈ Icc (0 : ℝ) 1, ‖γu t‖ ≤ a :=
    hcore x₁ y₁ u₁ hx₁ hy₁ hz₁.2.2.2.1 hγu1
  have hcoreV : ∀ t ∈ Icc (0 : ℝ) 1, ‖γv t‖ ≤ a :=
    hcore x₁ y₁ v₁ hx₁ hy₁ hz₁.2.2.2.2.1 hγv1
  refine ⟨T, hTPos, hperiod, ?_⟩
  exact periodic_core_bound (E := E) (γu := γu) (γv := γv)
    (a := a) (c := c) (d := d) (T := T) rfl hcPos hcd
    hjoin hperiod hcoreU hcoreV

private theorem short_geodesic_bigons_compact
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {a L : ℝ} :
    let : RiemannianBundle
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.toRiemannianMetric⟩
    let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
      fun _ => inferInstance
    let : IsContinuousRiemannianBundle E
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
    let : EMetricSpace E :=
      EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
    let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
    let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
    let : CompleteSpace E :=
      hcomplete.complete
    let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
      fun z w =>
        tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := 𝓘(Real, E)) gExt z w
    (∀ x q : E, ‖x‖ ≤ a → Real.sqrt (gExt.inner x q q) ≤ L →
      ¬ IsConjVec gExt hExt x q) →
    0 < L →
    let F : E × E → E := fun z =>
      expMapIntrinsic gExt hExt z.1 z.2
    let ell : E × E → ℝ := fun z => Real.sqrt (gExt.inner z.1 z.2 z.2)
    IsCompact (shortBigons F ell a L) ∧ Continuous ell := by
  dsimp only
  let : RiemannianBundle
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.toRiemannianMetric⟩
  let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
  let : EMetricSpace E :=
    EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
  let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E :=
    hcomplete.complete
  let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
    fun z w =>
      tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := 𝓘(Real, E)) gExt z w
  intro hshortNotConj hLpos
  let F : E × E → E := fun z =>
    expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt z.1 z.2
  let ell : E × E → Real := fun z =>
    Real.sqrt (gExt.inner z.1 z.2 z.2)
  have hlift :
      ContMDiff
        (𝓘(Real, E).prod 𝓘(Real, E))
        𝓘(Real, E).tangent ∞
        (fun z : E × E =>
          (⟨z.1, z.2⟩ : TangentBundle 𝓘(Real, E) E)) := by
    have h :=
      contMDiff_tangentBundleModelSpaceHomeomorph_symm
        (I := 𝓘(Real, E)) (n := (∞ : WithTop ℕ∞))
    unfold ModelProd at h
    rw [← chartedSpaceSelf_prod] at h
    convert h using 1
    all_goals rfl
  have hFmd :
      ContMDiff
        (𝓘(Real, E).prod 𝓘(Real, E))
        𝓘(Real, E) ∞ F := by
    convert
      (intrinsicExp_smooth (I := 𝓘(Real, E)) gExt hExt).comp hlift
        using 1
    all_goals rfl
  have hFcd : ContDiff Real ∞ F := by
    rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hFmd
  have hFcont : Continuous F := hFcd.continuous
  have hellCont : Continuous ell := by
    have hquad :=
      (metricQuad_cont (I := 𝓘(Real, E)) gExt).comp hlift.continuous
    convert Real.continuous_sqrt.comp hquad using 1
    all_goals rfl
  have hdiag :
      ∀ x₀ u₀ : E, ‖x₀‖ ≤ a → ell (x₀, u₀) ≤ L →
        ∃ U ∈ 𝓝 (x₀, u₀),
          Set.InjOn (fun z : E × E => (F z, z.1)) U := by
    intro x₀ u₀ hx₀ hu₀
    have hnot :
        ¬ IsConjVec
          (I := 𝓘(Real, E)) gExt hExt x₀ u₀ := by
      exact hshortNotConj x₀ u₀ hx₀ hu₀
    let f : E → E := fun w =>
      expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt x₀
        ((tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(Real, E)) x₀).symm w)
    have hfiber : (fun y : E => F (x₀, y)) = f := by
      funext y
      dsimp only [F, f]
      rw [tangentSpaceModelContinuousLinearEquiv_symm_apply]
    have hpairDiff : DifferentiableAt Real (fun y : E => (x₀, y)) u₀ :=
      (differentiableAt_const x₀).prodMk differentiableAt_id
    have hfiberDiff : DifferentiableAt Real (fun y : E => F (x₀, y)) u₀ :=
      ((hFcd.differentiable (by simp)).differentiableAt).comp u₀ hpairDiff
    have hpartial :
        Analysis.partialFDeriv₂ F x₀ u₀ =
          fderiv Real f u₀ := by
      have hp := Analysis.partialFDeriv₂_eq
        ((hFcd.differentiable (by simp)).differentiableAt)
        hfiberDiff.hasFDerivAt
      rw [hfiber] at hp
      exact hp
    have hinj :
        Function.Injective (Analysis.partialFDeriv₂ F x₀ u₀) := by
      rw [hpartial]
      have hnot' : Function.Injective fun w : E =>
          mfderiv 𝓘(Real, E) 𝓘(Real, E) f u₀
            ((tangentSpaceModelContinuousLinearEquiv
              (I := 𝓘(Real, E)) u₀).symm w) := by
        simpa only [IsConjVec, f, not_not] using hnot
      have hnotV : Function.Injective fun w : E =>
          mvfderiv 𝓘(Real, E) f u₀
            ((tangentSpaceModelContinuousLinearEquiv
              (I := 𝓘(Real, E)) u₀).symm w) := by
        intro v w hvw
        apply hnot'
        apply (NormedSpace.fromTangentSpace (f u₀)).injective
        with_unfolding_all exact hvw
      intro v w hvw
      apply hnotV
      simpa only [mvfderiv_model_apply_eq_fderiv,
        (tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(Real, E)) u₀).apply_symm_apply] using hvw
    exact pinned_inj_nhds F hFcd hinj
  let A : E → E →L[ℝ] E →L[ℝ] ℝ := fun x => gExt.inner x
  have hdiagCont (w : E) : Continuous (fun x : E => A x w w) := by
    convert (metricQuad_cont (I := 𝓘(ℝ, E)) gExt).comp
      (hlift.continuous.comp (continuous_id.prodMk continuous_const)) using 1
    all_goals rfl
  have hA : Continuous A := by
    apply continuous_clm_apply.mpr
    intro w
    apply continuous_clm_apply.mpr
    intro z
    have hpolar (x : E) :
        A x w z = (A x (w + z) (w + z) - A x w w - A x z z) / 2 := by
      have hsymm : A x z w = A x w z := gExt.symm x z w
      simp only [map_add, add_apply, hsymm]
      ring
    simp_rw [hpolar]
    exact (((hdiagCont (w + z)).sub (hdiagCont w)).sub (hdiagCont z)).div_const 2
  obtain ⟨c, hc, hlower⟩ := exists_pos_mul_norm_sq_le_bilinear_of_isCompact
    (isCompact_closedBall (0 : E) a) A hA.continuousOn
    (fun x _ w hw => gExt.pos x w hw)
  let B : Real := Real.sqrt (L ^ 2 / c)
  have hlaunchBound :
      ∀ x₀ : E, ‖x₀‖ ≤ a → ∀ w : E,
        ell (x₀, w) ≤ L → ‖w‖ ≤ B := by
    intro x₀ hx₀ w hw
    have hxBall : x₀ ∈ Metric.closedBall (0 : E) a := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx₀
    have hl := hlower x₀ hxBall w
    change c * ‖w‖ ^ 2 ≤ gExt.inner x₀ w w at hl
    have hinner : 0 ≤ gExt.inner x₀ w w :=
      gInner_self_nonneg (I := 𝓘(Real, E)) gExt x₀ w
    have hellSq : gExt.inner x₀ w w ≤ L ^ 2 := by
      have hsqrtSq :
          Real.sqrt (gExt.inner x₀ w w) ^ 2 =
            gExt.inner x₀ w w :=
        Real.sq_sqrt hinner
      rw [← hsqrtSq]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) hLpos.le).2
        (by simpa only [ell] using hw)
    have hwSq : ‖w‖ ^ 2 ≤ L ^ 2 / c :=
      (le_div_iff₀ hc).2 (by
        simpa only [mul_comm] using hl.trans hellSq)
    have hquot : 0 ≤ L ^ 2 / c :=
      div_nonneg (sq_nonneg L) hc.le
    have hBSq : B ^ 2 = L ^ 2 / c := by
      simpa only [B] using Real.sq_sqrt hquot
    exact
      (sq_le_sq₀ (norm_nonneg w) (Real.sqrt_nonneg _)).1
        (by simpa only [B, hBSq] using hwSq)
  have hbadCompact : IsCompact (shortBigons F ell a L) := by
    apply shortBigons_compact F ell a L B hFcont hellCont hdiag
    intro z hz
    exact ⟨
      hlaunchBound z.1 hz.1 z.2.1 hz.2.2.2.1,
      hlaunchBound z.1 hz.1 z.2.2 hz.2.2.2.2.1⟩
  exact ⟨hbadCompact, hellCont⟩

private theorem exists_nonzero_minimal_bigon
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {a L : ℝ} :
    let : RiemannianBundle
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.toRiemannianMetric⟩
    let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
      fun _ => inferInstance
    let : IsContinuousRiemannianBundle E
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
    let : EMetricSpace E :=
      EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
    let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
    let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
    let : CompleteSpace E :=
      hcomplete.complete
    let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
      fun z w =>
        tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := 𝓘(Real, E)) gExt z w
    (∀ x y q : E, ‖x‖ ≤ a → ‖y‖ ≤ a →
      Real.sqrt (gExt.inner x q q) ≤ L →
      intrinsicGeodesic gExt hExt x q 1 = y →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖intrinsicGeodesic gExt hExt x q t‖ ≤ a) →
    let F : E × E → E := fun z => expMapIntrinsic gExt hExt z.1 z.2
    let ell : E × E → ℝ := fun z => Real.sqrt (gExt.inner z.1 z.2 z.2)
    let total : E × E × E → ℝ := fun z => ell (z.1, z.2.1) + ell (z.1, z.2.2)
    ∀ z₀ : E × E × E, z₀ ∈ shortBigons F ell a L →
      IsMinOn total (shortBigons F ell a L) z₀ → total z₀ < 2 * L →
      ∃ z₁ : E × E × E,
        z₁ ∈ shortBigons F ell a L ∧
        IsMinOn total (shortBigons F ell a L) z₁ ∧
        z₁.2.1 ≠ 0 ∧ z₁.2.2 ≠ 0 ∧
        (ell (z₁.1, z₁.2.1) < L ∨ ell (z₁.1, z₁.2.2) < L) := by
  dsimp only
  let : RiemannianBundle
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.toRiemannianMetric⟩
  let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
  let : EMetricSpace E :=
    EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
  let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E :=
    hcomplete.complete
  let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
    fun z w =>
      tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := 𝓘(Real, E)) gExt z w
  intro hcore
  let F : E × E → E := fun z =>
    expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt z.1 z.2
  let ell : E × E → Real := fun z =>
    Real.sqrt (gExt.inner z.1 z.2 z.2)
  let total : E × E × E → ℝ := fun z => ell (z.1, z.2.1) + ell (z.1, z.2.2)
  intro z₀ hz₀ hmin htotalLt
  change z₀ ∈ shortBigons F ell a L at hz₀
  change IsMinOn total (shortBigons F ell a L) z₀ at hmin
  change total z₀ < 2 * L at htotalLt
  have hslack :
      ell (z₀.1, z₀.2.1) < L ∨
        ell (z₀.1, z₀.2.2) < L := by
    by_contra h
    push Not at h
    dsimp only [total] at htotalLt
    have htwo : 2 * L ≤ ell (z₀.1, z₀.2.1) + ell (z₀.1, z₀.2.2) := by
      calc
        2 * L = L + L := by ring
        _ ≤ ell (z₀.1, z₀.2.1) + ell (z₀.1, z₀.2.2) :=
          add_le_add h.1 h.2
    exact (not_lt_of_ge htwo) htotalLt
  have midpoint_min
      (x₀ q₀ : E) (hx₀ : ‖x₀‖ ≤ a)
      (hqL : ell (x₀, q₀) ≤ L) (hqne : q₀ ≠ 0)
      (hloop : F (x₀, q₀) = x₀)
      (htot : total z₀ = ell (x₀, q₀)) :
      ∃ z₁ : E × E × E,
        z₁ ∈ shortBigons F ell a L ∧
        IsMinOn total (shortBigons F ell a L) z₁ ∧
        z₁.2.1 ≠ 0 ∧ z₁.2.2 ≠ 0 ∧
        ell (z₁.1, z₁.2.1) < L ∧
        ell (z₁.1, z₁.2.2) < L :=
    exists_nonzero_minimizing_bigon_of_loop
      gExt hcomplete hcore z₀ hmin htotalLt x₀ q₀ hx₀ hqL hqne hloop htot
  have hnormalize :
      ∃ z₁ : E × E × E,
        z₁ ∈ shortBigons F ell a L ∧
        IsMinOn total (shortBigons F ell a L) z₁ ∧
        z₁.2.1 ≠ 0 ∧ z₁.2.2 ≠ 0 ∧
        (ell (z₁.1, z₁.2.1) < L ∨
          ell (z₁.1, z₁.2.2) < L) := by
    by_cases hu₀ : z₀.2.1 = 0
    · have hv₀ : z₀.2.2 ≠ 0 := by
        intro hv₀
        exact hz₀.2.2.2.2.2 (hu₀.trans hv₀.symm)
      have hFzero : F (z₀.1, 0) = z₀.1 := by
        dsimp only [F]
        with_unfolding_all
          exact expMapIntrinsic_zero
            (I := 𝓘(Real, E)) gExt hExt z₀.1
      have hloop : F (z₀.1, z₀.2.2) = z₀.1 := by
        rw [← hz₀.2.2.1, hu₀, hFzero]
      have htot :
          total z₀ = ell (z₀.1, z₀.2.2) := by
        have hell0 : ell (z₀.1, 0) = 0 := by
          have hzero :
              Real.sqrt (gExt.inner z₀.1
                ((tangentSpaceModelContinuousLinearEquiv
                  (I := 𝓘(Real, E)) z₀.1).symm (0 : E))
                ((tangentSpaceModelContinuousLinearEquiv
                  (I := 𝓘(Real, E)) z₀.1).symm (0 : E))) = 0 := by
            rw [map_zero, map_zero, Real.sqrt_zero]
          with_unfolding_all exact hzero
        dsimp only [total]
        rw [hu₀, hell0, zero_add]
      obtain ⟨z₁, hz₁, hmin₁, hu₁, hv₁, huLt, hvLt⟩ :=
        midpoint_min z₀.1 z₀.2.2 hz₀.1 hz₀.2.2.2.2.1
          hv₀ hloop htot
      exact ⟨z₁, hz₁, hmin₁, hu₁, hv₁, Or.inl huLt⟩
    · by_cases hv₀ : z₀.2.2 = 0
      · have hFzero : F (z₀.1, 0) = z₀.1 := by
          dsimp only [F]
          with_unfolding_all
            exact expMapIntrinsic_zero
              (I := 𝓘(Real, E)) gExt hExt z₀.1
        have hloop : F (z₀.1, z₀.2.1) = z₀.1 := by
          rw [hz₀.2.2.1, hv₀, hFzero]
        have htot :
            total z₀ = ell (z₀.1, z₀.2.1) := by
          have hell0 : ell (z₀.1, 0) = 0 := by
            have hzero :
                Real.sqrt (gExt.inner z₀.1
                  ((tangentSpaceModelContinuousLinearEquiv
                    (I := 𝓘(Real, E)) z₀.1).symm (0 : E))
                  ((tangentSpaceModelContinuousLinearEquiv
                    (I := 𝓘(Real, E)) z₀.1).symm (0 : E))) = 0 := by
              rw [map_zero, map_zero, Real.sqrt_zero]
            with_unfolding_all exact hzero
          dsimp only [total]
          rw [hv₀, hell0, add_zero]
        obtain ⟨z₁, hz₁, hmin₁, hu₁, hv₁, huLt, hvLt⟩ :=
          midpoint_min z₀.1 z₀.2.1 hz₀.1 hz₀.2.2.2.1
            hu₀ hloop htot
        exact ⟨z₁, hz₁, hmin₁, hu₁, hv₁, Or.inl huLt⟩
      · exact ⟨z₀, hz₀, hmin, hu₀, hv₀, hslack⟩
  exact hnormalize

theorem exists_periodic_geodesic_of_expMapIntrinsic_eq
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {a L : ℝ} :
    let : RiemannianBundle
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.toRiemannianMetric⟩
    let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
      fun _ => inferInstance
    let : IsContinuousRiemannianBundle E
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
    let : EMetricSpace E :=
      EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
    let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
    let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
    let : CompleteSpace E :=
      hcomplete.complete
    let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
      fun z w =>
        tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := 𝓘(Real, E)) gExt z w
    (∀ x y q : E, ‖x‖ ≤ a → ‖y‖ ≤ a →
      Real.sqrt (gExt.inner x q q) ≤ L →
      intrinsicGeodesic gExt hExt x q 1 = y →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖intrinsicGeodesic gExt hExt x q t‖ ≤ a) →
    (∀ x q : E, ‖x‖ ≤ a → Real.sqrt (gExt.inner x q q) ≤ L →
      ¬ IsConjVec gExt hExt x q) →
    ∀ x y u v : E, ‖x‖ ≤ a → ‖y‖ ≤ a →
      Real.sqrt (gExt.inner x u u) < L →
      Real.sqrt (gExt.inner x v v) < L →
      intrinsicGeodesic gExt hExt x u 1 = y →
      intrinsicGeodesic gExt hExt x v 1 = y → u ≠ v →
      ∃ x₁ u₁ : E, ‖x₁‖ ≤ a ∧ u₁ ≠ 0 ∧
        Real.sqrt (gExt.inner x₁ u₁ u₁) ≤ L ∧
        ∃ T : ℝ, 0 < T ∧
          (∀ s : ℝ, intrinsicGeodesic gExt hExt x₁ u₁ (s + T) =
            intrinsicGeodesic gExt hExt x₁ u₁ s) ∧
          ∀ t ∈ Ioo (0 : ℝ) (2 * T),
            ‖intrinsicGeodesic gExt hExt x₁ u₁ t‖ ≤ a := by
  dsimp only
  let : RiemannianBundle
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.toRiemannianMetric⟩
  let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
  let : EMetricSpace E :=
    EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
  let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E :=
    hcomplete.complete
  let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
    fun z w =>
      tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := 𝓘(Real, E)) gExt z w
  intro hcore hshortNotConj x y u v hx hy huL hvL huEnd hvEnd huv
  let F : E × E → E := fun z =>
    expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt z.1 z.2
  let ell : E × E → Real := fun z =>
    Real.sqrt (gExt.inner z.1 z.2 z.2)
  have hLpos : 0 < L := (Real.sqrt_nonneg _).trans_lt huL
  have hcompact : IsCompact (shortBigons F ell a L) ∧ Continuous ell := by
    with_unfolding_all
      exact short_geodesic_bigons_compact gExt hcomplete hshortNotConj hLpos
  obtain ⟨hbadCompact, hellCont⟩ := hcompact
  let zInitial : E × E × E := (x, u, v)
  have hzInitial : zInitial ∈ shortBigons F ell a L := by
    refine ⟨hx, ?_, ?_, huL.le, hvL.le, huv⟩
    · have hFu : F (x, u) = y := by
        with_unfolding_all
          change intrinsicGeodesic (I := 𝓘(Real, E))
            gExt hExt x u 1 = y
          exact huEnd
      simpa only [zInitial, hFu] using hy
    · have hFu : F (x, u) = y := by
        with_unfolding_all
          change intrinsicGeodesic (I := 𝓘(Real, E))
            gExt hExt x u 1 = y
          exact huEnd
      have hFv : F (x, v) = y := by
        with_unfolding_all
          change intrinsicGeodesic (I := 𝓘(Real, E))
            gExt hExt x v 1 = y
          exact hvEnd
      simp only [zInitial, hFu, hFv]
  have hbadNonempty : (shortBigons F ell a L).Nonempty :=
    ⟨zInitial, hzInitial⟩
  let total : E × E × E → Real := fun z =>
    ell (z.1, z.2.1) + ell (z.1, z.2.2)
  have htotal : Continuous total :=
    (hellCont.comp
      (continuous_fst.prodMk continuous_snd.fst)).add
      (hellCont.comp
        (continuous_fst.prodMk continuous_snd.snd))
  obtain ⟨z₀, hz₀, hmin⟩ :=
    hbadCompact.exists_isMinOn hbadNonempty htotal.continuousOn
  have hminInitial : total z₀ ≤ total zInitial :=
    (isMinOn_iff.mp hmin) zInitial hzInitial
  have htotalLt : total z₀ < 2 * L := by
    dsimp only [total, zInitial] at hminInitial ⊢
    exact hminInitial.trans_lt
      (by simpa only [ell, two_mul] using add_lt_add huL hvL)
  have hnormalized : ∃ z₁ : E × E × E,
      z₁ ∈ shortBigons F ell a L ∧ IsMinOn total (shortBigons F ell a L) z₁ ∧
      z₁.2.1 ≠ 0 ∧ z₁.2.2 ≠ 0 ∧
      (ell (z₁.1, z₁.2.1) < L ∨ ell (z₁.1, z₁.2.2) < L) := by
    with_unfolding_all
      exact exists_nonzero_minimal_bigon gExt hcomplete hcore z₀ hz₀ hmin htotalLt
  obtain ⟨z₁, hz₁, hmin₁, hu₁, hv₁, hslack₁⟩ := hnormalized
  have hperiodic : ∃ T : ℝ, 0 < T ∧
      (∀ s : ℝ, intrinsicGeodesic gExt hExt z₁.1 z₁.2.1 (s + T) =
        intrinsicGeodesic gExt hExt z₁.1 z₁.2.1 s) ∧
      ∀ t ∈ Ioo (0 : ℝ) (2 * T),
        ‖intrinsicGeodesic gExt hExt z₁.1 z₁.2.1 t‖ ≤ a := by
    with_unfolding_all
      exact exists_period_of_minimal_bigon
        gExt hcomplete hcore
        (fun x q hx hq => hshortNotConj x q hx hq.le)
        z₁ hz₁ hmin₁ hu₁ hv₁ hslack₁
  obtain ⟨T, hT, hperiod, hstay⟩ := hperiodic
  exact ⟨z₁.1, z₁.2.1, hz₁.1, hu₁, hz₁.2.2.2.1, T, hT, hperiod, hstay⟩

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/Injectivity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/MinimizingVector.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian

open Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

theorem tendsto_minimizingVec_of_unique
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {p q : M} {u : TangentSpace I p}
    (huniq : ∀ v : TangentSpace I p,
      expMapIntrinsic g hEnorm p v = q →
      Real.sqrt (g.inner p v v) = (riemannianEDist I p q).toReal → v = u) :
    Tendsto (minimizingVec g hEnorm p) (𝓝 q) (𝓝 u) := by
  let d : M → ℝ := fun z => (riemannianEDist I p z).toReal
  have hd : Continuous d := by
    have hed : Continuous (fun z : M => riemannianEDist I p z) :=
      (continuous_riemannianEDist_to (I := I) p).congr
        (fun _ => Manifold.riemannianEDist_comm)
    exact continuousOn_univ.mp (ENNReal.continuousOn_toReal.comp'
      hed.continuousOn (fun z _ => riemannianEDist_ne_top (I := I) p z))
  have hbound : ∀ᶠ z in 𝓝 q, d z < d q + 1 :=
    hd.continuousAt (Iio_mem_nhds (lt_add_one _))
  apply (gLenBall_isCompact g p (d q + 1)).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [hbound] with z hz
    change Real.sqrt (g.inner p (minimizingVec g hEnorm p z)
      (minimizingVec g hEnorm p z)) ≤ d q + 1
    rw [minimizingVec_len]
    exact hz.le
  · intro v _ hv
    apply huniq v
    · have hc := hv.continuousAt_comp
        (expMapIntrinsic_continuous g hEnorm p).continuousAt
      have heq : (expMapIntrinsic g hEnorm p) ∘ (minimizingVec g hEnorm p) = id :=
        funext (minimizingVec_exp g hEnorm p)
      rw [heq] at hc
      exact eq_of_nhds_neBot hc
    · have hc := hv.continuousAt_comp (continuous_sqrt_gInner_self g p).continuousAt
      have heq : (fun v : TangentSpace I p => Real.sqrt (g.inner p v v)) ∘
          (minimizingVec g hEnorm p) = d :=
        funext (minimizingVec_len g hEnorm p)
      rw [heq] at hc
      exact eq_of_nhds_neBot (hc.clusterPt.mono hd.continuousAt)

theorem Exponential.branchEnergy_min_germ
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {pt q : M} (B : ExponentialInverseBranch g hEnorm pt)
    (hmem : ∀ᶠ z in 𝓝 q, (minimizingVec g hEnorm pt z : E) ∈ B.hom.source) :
    branchEnergy g B =ᶠ[𝓝 q]
      (fun z => (1 / 2 : ℝ) * (riemannianEDist I pt z).toReal ^ 2) := by
  filter_upwards [hmem] with z hz
  let v : E := (minimizingVec g hEnorm pt z : E)
  have hvexp : expMapIntrinsic g hEnorm pt v = z := minimizingVec_exp g hEnorm pt z
  have henergy : branchEnergy g B z = (1 / 2 : ℝ) * g.inner pt v v := by
    rw [← hvexp]
    exact branchEnergy_exp B hz
  have hlen : Real.sqrt (g.inner pt v v) = (riemannianEDist I pt z).toReal :=
    minimizingVec_len g hEnorm pt z
  rw [henergy, ← hlen]
  congr 1
  exact (Real.sq_sqrt (metric_inner_self_nonneg g pt v)).symm


end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/MinimizingVector.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/NormalCoordinates/MetricExtension.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set TopologicalSpace Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential Geodesic

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem exists_subtype_curve_extension {n : ℕ∞} {γ : ℝ → M} {a b : ℝ}
    (U : Opens M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ)
    (hstay : MapsTo γ (uIcc a b) U) :
    ∃ Γ : ℝ → U, ContMDiff 𝓘(ℝ, ℝ) I n Γ ∧
      ∀ t ∈ uIcc a b, (Subtype.val ∘ Γ) =ᶠ[𝓝 t] γ := by
  classical
  let η : ℝ → U := fun t => if ht : γ t ∈ U then ⟨γ t, ht⟩
    else ⟨γ a, hstay left_mem_uIcc⟩
  have hV : IsOpen (γ ⁻¹' (U : Set M)) := U.isOpen.preimage hγ.continuous
  have hηEq (t : ℝ) (ht : γ t ∈ U) : (Subtype.val ∘ η) =ᶠ[𝓝 t] γ := by
    filter_upwards [hV.mem_nhds ht] with s hs
    change γ s ∈ U at hs
    simp only [η, Function.comp_apply, dite_eq_left hs]
  have hη : ContMDiffOn 𝓘(ℝ, ℝ) I n η (γ ⁻¹' (U : Set M)) := by
    intro t ht
    have hval : ContMDiffAt 𝓘(ℝ, ℝ) I n (Subtype.val ∘ η) t :=
      hγ.contMDiffAt.congr_of_eventuallyEq (hηEq t ht)
    have hsub : ContMDiffWithinAt 𝓘(ℝ, ℝ) I n η univ t := by
      exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
        (P := ContDiffWithinAtProp 𝓘(ℝ, ℝ) I (↑n)) η univ t).mp
          hval.contMDiffWithinAt
    exact (show ContMDiffAt 𝓘(ℝ, ℝ) I n η t from hsub).contMDiffWithinAt
  obtain ⟨Γ, hΓ, hEq⟩ := hη.exists_extension_uIcc hV hstay
  refine ⟨Γ, hΓ, ?_⟩
  intro t ht
  exact ((hEq t ht).fun_comp Subtype.val).trans (hηEq t (hstay ht))

end

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section PullbackBounds

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem mapsTo_ball_of_pathELength_lt_of_pullback_extension
    (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) {B a b : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    {γ : ℝ → E} (hab : a ≤ b) (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hlen : let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
        ⟨gExt.toRiemannianMetric⟩
      Manifold.pathELength 𝓘(ℝ, E) γ a b < ENNReal.ofReal (B - ‖γ a‖)) :
    MapsTo γ (Icc a b) (Metric.ball (0 : E) B) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  have hExt : ∀ (z : E) (v : TangentSpace 𝓘(ℝ, E) z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z v v)) := by
    intro z v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  apply Manifold.mapsTo_ball_of_pathELength_comp_lt_of_radial_bound
    gExt.toContinuousRiemannianMetric hExt id hab hγ (fun _ _ => contMDiffAt_id) ?_ hlen
  intro z hz v
  have hzNorm : ‖z‖ ≤ B := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hrad : inner ℝ z v ≤ ‖z‖ * Real.sqrt (gExt.inner z v v) := by
    rw [hmetric z hzNorm v v]
    exact (le_abs_self _).trans (framedExpMap_radial_lower_bound g p v (hdom hz))
  simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] using! hrad

theorem riemannianEDistOf_zero_le_norm_of_pullback_extension
    (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) {B : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    {z : E} (hz : ‖z‖ ≤ B) :
    riemannianEDistOf gExt (0 : E) z ≤ ENNReal.ofReal ‖z‖ := by
  let : T2Space (TangentBundle I M) := inferInstance
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let γ : ℝ → E := fun t => t • z
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ := contMDiff_id.smul contMDiff_const
  have hd (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1 = z := by
    rw [mfderiv_eq_fderiv]
    have hfd : HasFDerivAt γ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) z) t := by
      convert (hasFDerivAt_id t).smul_const z using 1
      all_goals rfl
    rw [hfd.fderiv]
    exact one_smul ℝ z
  have hinner (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      gExt.inner (γ t) z z = ‖z‖ ^ 2 := by
    have htz : ‖t • z‖ ≤ B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans hz
    have hdomt := hdom (by simpa only [Metric.mem_closedBall, dist_zero_right] using htz)
    change gExt.inner (t • z) z z = _
    rw [hmetric (t • z) htz z z, mfderiv_framedExpMap g p hdomt]
    change g.inner (expMap g p (normalFrame g p (t • z)))
      (mfderiv 𝓘(ℝ, E) I (fun v : E => expMap g p v)
        (normalFrame g p (t • z)) (normalFrame g p z))
      (mfderiv 𝓘(ℝ, E) I (fun v : E => expMap g p v)
        (normalFrame g p (t • z)) (normalFrame g p z)) = _
    rw [map_smul]
    have ht' : (show TangentSpace I p from t • normalFrame g p z) ∈ expDomain g p := by
      simpa only [map_smul] using hdomt
    with_unfolding_all
      exact (gauss_lemma_smul g p (normalFrame g p z) (normalFrame g p z) ht').trans
        ((normalFrame_inner g p z z).trans (real_inner_self_eq_norm_sq z))
  have hspd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ₑ = ENNReal.ofReal ‖z‖ := by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    change ENNReal.ofReal (Real.sqrt (gExt.inner (γ t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1))) = _
    rw [hd, hinner t ht, Real.sqrt_sq (norm_nonneg z)]
  calc
    _ ≤ Manifold.pathELength 𝓘(ℝ, E) γ 0 1 :=
      Manifold.riemannianEDist_le_pathELength
        (hγ.of_le (by decide)).contMDiffOn (by simp [γ]) (by simp [γ]) zero_le_one
    _ = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ‖z‖ := by
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
      exact setLIntegral_congr_fun measurableSet_Icc hspd
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc]
      norm_num

theorem riemannianEDistOf_le_norm_add_norm_of_pullback_extension
    (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) {B : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    {x y : E} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    riemannianEDistOf gExt x y ≤ ENNReal.ofReal (‖x‖ + ‖y‖) := by
  calc
    _ ≤ riemannianEDistOf gExt x 0 + riemannianEDistOf gExt 0 y :=
      riemannianEDistOf_triangle gExt x 0 y
    _ = riemannianEDistOf gExt 0 x + riemannianEDistOf gExt 0 y := by
      rw [riemannianEDistOf_comm gExt x 0]
    _ ≤ ENNReal.ofReal ‖x‖ + ENNReal.ofReal ‖y‖ := add_le_add
      (riemannianEDistOf_zero_le_norm_of_pullback_extension g p gExt hdom hmetric hx)
      (riemannianEDistOf_zero_le_norm_of_pullback_extension g p gExt hdom hmetric hy)
    _ = _ := (ENNReal.ofReal_add (norm_nonneg x) (norm_nonneg y)).symm


end PullbackBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

private theorem exists_geodesic_restriction
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (U : Opens V) (gU : SmoothRiemannianMetric 𝓘(ℝ, V) U)
    (gE : SmoothRiemannianMetric 𝓘(ℝ, V) V) {γ : ℝ → V}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ γ)
    (hgeo : IsGeodesic gE γ) {B : ℝ}
    (hball : Metric.closedBall (0 : V) B ⊆ (U : Set V))
    (hfence : MapsTo γ (Icc (0 : ℝ) 1) (Metric.ball (0 : V) B))
    (hmetric : ∀ z : U, ‖(z : V)‖ < B → ∀ v w : V,
      (gE.restrictOpen U).inner z v w = gU.inner z v w) :
    ∃ γU : ℝ → U, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ γU ∧
      IsGeodesicOn gU γU (Icc (0 : ℝ) 1) ∧
      EqOn (Subtype.val ∘ γU) γ (Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖(γU t : V)‖ < B := by
  have hstay : MapsTo γ (uIcc (0 : ℝ) 1) U := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => hball (Metric.ball_subset_closedBall (hfence ht))
  obtain ⟨γU, hγU, hGerm⟩ :=
    exists_subtype_curve_extension (I := 𝓘(ℝ, V))
      (n := (⊤ : ℕ∞)) U hγ hstay
  have hEq : EqOn (Subtype.val ∘ γU) γ (Icc (0 : ℝ) 1) :=
    fun t ht => (hGerm t (by rwa [uIcc_of_le zero_le_one])).eq_of_nhds
  have hfenceU (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(γU t : V)‖ < B := by
    have hm := hfence ht
    rw [Metric.mem_ball, dist_zero_right] at hm
    change ‖(Subtype.val ∘ γU) t‖ < B
    rw [hEq ht]
    exact hm
  have hgeoE : IsGeodesicOn gE (Subtype.val ∘ γU) (Icc (0 : ℝ) 1) := by
    intro t ht
    have heq := hGerm t (by rwa [uIcc_of_le zero_le_one])
    exact HasGeodesicEquationAt.congr_of_eventuallyEq_at heq.eq_of_nhds heq (hgeo t)
  refine ⟨γU, hγU, ?_, hEq, hfenceU⟩
  apply (isGeodesicOn_iff_of_metric_eventuallyEq (gE.restrictOpen U) gU ?_).mp
    ((geodesicOn_open_iff gE U γU (Icc (0 : ℝ) 1)).mpr hgeoE)
  intro t ht
  have hn : {z : U | ‖(z : V)‖ < B} ∈ 𝓝 (γU t) :=
    (isOpen_lt (continuous_subtype_val.norm) continuous_const).mem_nhds (hfenceU t ht)
  filter_upwards [hn] with z hz
  exact hmetric z hz

private theorem curve_fenced
    (g : SmoothRiemannianMetric I M) (p : M) (U : Opens E)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    {B : ℝ}
    (hball : Metric.closedBall (0 : E) B ⊆ (U : Set E))
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ (z : U), ‖(z : E)‖ ≤ B → ∀ v w : E,
      gExt.inner (z : E) v w =
        g.inner (framedExpMap g p z)
          (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) (z : E) v)
          (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) (z : E) w))
    {γ : ℝ → E} (hγ : ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1))
    (hlen : let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
        ⟨gExt.toRiemannianMetric⟩
      Manifold.pathELength 𝓘(ℝ, E) γ 0 1 < ENNReal.ofReal (B - ‖γ 0‖)) :
    MapsTo γ (Icc (0 : ℝ) 1) (Metric.ball (0 : E) B) := by
  let : T2Space M := gauss_t2Space_base I
  exact mapsTo_ball_of_pathELength_lt_of_pullback_extension g p gExt hdom
    (fun z hz => hmetric ⟨z, hball (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz)⟩ hz)
    zero_le_one hγ hlen

theorem exists_geodesic_restriction_of_pullback_extension
    (g : SmoothRiemannianMetric I M) (p : M) (U : Opens E)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (framedExpMap g p) U)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {B : ℝ}
    (hball : Metric.closedBall (0 : E) B ⊆ (U : Set E))
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ (z : U), ‖(z : E)‖ ≤ B → ∀ v w : E,
      gExt.inner (z : E) v w =
        g.inner (framedExpMap g p z)
          (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) (z : E) v)
          (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) (z : E) w))
    (x y : E)
    (hbudget : ENNReal.ofReal ‖(x : E)‖ + riemannianEDistOf gExt (x : E) (y : E) <
      ENNReal.ofReal B) :
    let gPull := localPullMetric g (fun z : U => framedExpMap g p z)
      (isLocalDiffeomorph_restrict_open U hloc)
    let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
      ⟨gExt.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
      ⟨gExt.inner, gExt.contMDiff.continuous, by intro z v w; rfl⟩
    let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
    let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
    let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
    let : CompleteSpace E := hcomplete.complete
    let hExt : ∀ (z : E) (v : TangentSpace 𝓘(ℝ, E) z),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z v v)) := by
      intro z v
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      rfl
    ∃ γU : ℝ → U, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γU ∧
      IsGeodesicOn gPull γU (Icc (0 : ℝ) 1) ∧ (γU 0 : E) = x ∧ (γU 1 : E) = y ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖(γU t : E)‖ < B) ∧
      Manifold.pathELength 𝓘(ℝ, E) (Subtype.val ∘ γU) 0 1 =
        riemannianEDistOf gExt (x : E) (y : E) ∧
      ∀ hdim : NeZero (Module.finrank ℝ E),
        letI := hdim
        EqOn (Subtype.val ∘ γU) (minJoin gExt hExt (x : E) (y : E)) (Icc (0 : ℝ) 1) := by
  dsimp only
  let gPull := localPullMetric g (fun z : U => framedExpMap g p z)
    (isLocalDiffeomorph_restrict_open U hloc)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro z v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : ∀ (z : E) (v : TangentSpace 𝓘(ℝ, E) z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z v v)) := by
    intro z v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  let d := riemannianEDistOf gExt (x : E) (y : E)
  have hxlt : ENNReal.ofReal ‖(x : E)‖ < ENNReal.ofReal B :=
    (le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤ d from bot_le)).trans_lt hbudget
  have hstart : ‖(x : E)‖ < B := (ENNReal.ofReal_lt_ofReal_iff'.mp hxlt).1
  have hB : 0 < B := (norm_nonneg (x : E)).trans_lt hstart
  have hdlt : d < ENNReal.ofReal B :=
    (le_add_of_nonneg_left (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal ‖(x : E)‖ from bot_le)).trans_lt
      hbudget
  have hfin : d ≠ ⊤ := ne_top_of_lt hdlt
  by_cases hdim : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hdim
    have hxy : x = y := Subsingleton.elim _ _
    let xU : U := ⟨x, hball (by simpa only [Metric.mem_closedBall, dist_zero_right] using hstart.le)⟩
    refine ⟨fun _ => xU, contMDiff_const, ?_, rfl, hxy, fun _ _ => hstart, ?_, ?_⟩
    · exact fun t _ => isGeodesic_const gPull xU t
    · change Manifold.pathELength 𝓘(ℝ, E) (fun _ : ℝ => (x : E)) 0 1 =
        riemannianEDistOf gExt (x : E) (y : E)
      rw [← hxy]
      change Manifold.pathELength 𝓘(ℝ, E) (fun _ : ℝ => (x : E)) 0 1 =
        Manifold.riemannianEDist 𝓘(ℝ, E) (x : E) (x : E)
      rw [Manifold.riemannianEDist_self]
      simp [Manifold.pathELength, mfderiv_const]
    · intro hdim'
      exact False.elim (hdim'.out hdim)
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    let γ := minJoin gExt hExt (x : E) (y : E)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ :=
      intrinsicGeodesic_contMDiff gExt hExt (x : E) (minimizingVec gExt hExt (x : E) (y : E))
    have hγ0 : γ 0 = (x : E) := minJoin_zero gExt hExt (x : E) (y : E)
    have hγ1 : γ 1 = (y : E) := minJoin_one gExt hExt (x : E) (y : E)
    have hgeo : IsGeodesic gExt γ :=
      intrinsicGeodesic_isGeodesic gExt hExt (x : E) (minimizingVec gExt hExt (x : E) (y : E))
    have hfull : Manifold.pathELength 𝓘(ℝ, E) γ 0 1 = d :=
      (minJoin_pathLen gExt hExt (x : E) (y : E)).trans (ENNReal.ofReal_toReal hfin)
    have hsum : ‖(x : E)‖ + d.toReal < B := by
      apply (ENNReal.ofReal_lt_ofReal_iff hB).mp
      rw [ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
      exact hbudget
    have hsmall : Manifold.pathELength 𝓘(ℝ, E) (id ∘ γ) 0 1 <
        ENNReal.ofReal (B - ‖γ 0‖) := by
      rw [Function.id_comp, hfull, hγ0, ← ENNReal.ofReal_toReal hfin]
      apply (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hstart)).mpr
      linarith
    have hfence : MapsTo γ (Icc (0 : ℝ) 1) (Metric.ball (0 : E) B) :=
      curve_fenced g p U gExt hball hdom hmetric
        (contMDiffOn_iff_contDiffOn.mp (hγ.of_le (by decide)).contMDiffOn)
        (by simpa only [Function.id_comp] using hsmall)
    have hmetricPull (z : U) (hz : ‖(z : E)‖ ≤ B) (v w : E) :
        (gExt.restrictOpen U).inner z v w = gPull.inner z v w := by
      have hD : mfderiv 𝓘(ℝ, E) I (fun z : U => framedExpMap g p z) z =
          mfderiv 𝓘(ℝ, E) I (framedExpMap g p) (z : E) :=
        mfderiv_restrict_open (framedExpMap g p) U z
      have hp := localPullMetric_inner g (fun z : U => framedExpMap g p z)
        (isLocalDiffeomorph_restrict_open U hloc) z
        (show TangentSpace 𝓘(ℝ, E) z from v) (show TangentSpace 𝓘(ℝ, E) z from w)
      rw [hD] at hp
      exact (hmetric z hz v w).trans hp.symm
    have hrestricted : ∃ γU : ℝ → U,
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γU ∧
        IsGeodesicOn gPull γU (Icc (0 : ℝ) 1) ∧
        EqOn (Subtype.val ∘ γU) γ (Icc (0 : ℝ) 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ‖(γU t : E)‖ < B := by
      exact exists_geodesic_restriction (V := E) (γ := γ) U gPull gExt
        hγ hgeo hball hfence (fun z hz v w => hmetricPull z hz.le v w)
    obtain ⟨γU, hγU, hgeoU, hEq, hfenceU⟩ := hrestricted
    refine ⟨γU, hγU, hgeoU, ?_, ?_, hfenceU, ?_, ?_⟩
    · exact (hEq (by norm_num : (0 : ℝ) ∈ Icc 0 1)).trans hγ0
    · exact (hEq (by norm_num : (1 : ℝ) ∈ Icc 0 1)).trans hγ1
    · exact (Manifold.pathELength_congr hEq).trans hfull
    · intro hdim'
      exact hEq

private theorem restriction_pathELength_eq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Opens V) (gU : SmoothRiemannianMetric 𝓘(ℝ, V) U)
    (gE : SmoothRiemannianMetric 𝓘(ℝ, V) V)
    {γ : ℝ → U} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V) 1 γ (Icc a b))
    (hmetric : ∀ t ∈ Ioo a b, ∀ v w : V,
      gE.inner (γ t : V) v w = gU.inner (γ t) v w) :
    let : RiemannianBundle (TangentSpace 𝓘(ℝ, V) : U → Type _) :=
      ⟨gU.toRiemannianMetric⟩
    let : RiemannianBundle (TangentSpace 𝓘(ℝ, V) : V → Type _) :=
      ⟨gE.toRiemannianMetric⟩
    Manifold.pathELength 𝓘(ℝ, V) (Subtype.val ∘ γ) a b =
      Manifold.pathELength 𝓘(ℝ, V) γ a b := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, V) : U → Type _) :=
    ⟨gU.toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, V) : V → Type _) :=
    ⟨gE.toRiemannianMetric⟩
  apply Manifold.pathELength_comp_eq_of_enorm_mfderiv_eq (Subtype.val : U → V)
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    exact ((hγ.mdifferentiableOn one_ne_zero) t (Ioo_subset_Icc_self ht)).mdifferentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  · exact Eventually.of_forall fun _ =>
      (contMDiff_subtype_val (I := 𝓘(ℝ, V)) (U := U) (n := (1 : ℕ∞ω))).mdifferentiableAt
        one_ne_zero
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    let v : TangentSpace 𝓘(ℝ, V) (γ t) := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ t 1
    have hnorm : ‖(show TangentSpace 𝓘(ℝ, V) (γ t : V) from v)‖ₑ = ‖v‖ₑ := by
      calc
        _ = ENNReal.ofReal (Real.sqrt (gE.inner (γ t : V) v v)) := by
          rw [← ofReal_norm, norm_eq_sqrt_real_inner]
          rfl
        _ = ENNReal.ofReal (Real.sqrt (gU.inner (γ t) v v)) :=
          congrArg ENNReal.ofReal (congrArg Real.sqrt (hmetric t ht v v))
        _ = ‖v‖ₑ := by
          rw [← ofReal_norm, norm_eq_sqrt_real_inner]
          rfl
    simpa only [mfderiv_subtype_val_apply] using! hnorm

private theorem pullback_curve_fenced
    (g : SmoothRiemannianMetric I M) (p : M) (U : Opens E)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (framedExpMap g p) U)
    {B : ℝ} (hball : Metric.closedBall (0 : E) B ⊆ (U : Set E))
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    {γ : ℝ → U} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc (0 : ℝ) 1))
    (hlen : let gPull := localPullMetric g (fun z : U => framedExpMap g p z)
              (isLocalDiffeomorph_restrict_open U hloc)
            let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : U → Type _) :=
        ⟨gPull.toRiemannianMetric⟩
            Manifold.pathELength 𝓘(ℝ, E) γ 0 1 < ENNReal.ofReal (B - ‖(γ 0 : E)‖)) :
    MapsTo (Subtype.val ∘ γ) (Icc (0 : ℝ) 1) (Metric.ball (0 : E) B) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hEnorm : ∀ (z : M) (v : TangentSpace I z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner z v v)) := by
    intro z v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  let gPull := localPullMetric g (fun z : U => framedExpMap g p z)
    (isLocalDiffeomorph_restrict_open U hloc)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : U → Type _) :=
    ⟨gPull.toRiemannianMetric⟩
  have hη : ContDiffOn ℝ 1 (Subtype.val ∘ γ) (Icc (0 : ℝ) 1) :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := U) (n := (1 : ℕ∞ω))).comp_contMDiffOn hγ)
  apply Manifold.mapsTo_ball_of_pathELength_comp_lt_of_radial_bound
    g.toContinuousRiemannianMetric hEnorm (framedExpMap g p) zero_le_one hη
    (fun z hz => ((hloc.contMDiffOn z (hball hz)).contMDiffAt
      (U.isOpen.mem_nhds (hball hz))).of_le (by decide))
    (fun z hz v => (le_abs_self _).trans (framedExpMap_radial_lower_bound g p v (hdom hz)))
  have heq := localPull_pathLen g hEnorm (fun z : U => framedExpMap g p z)
    (isLocalDiffeomorph_restrict_open U hloc) hγ
  exact heq.trans_lt hlen

theorem riemannianEDistOf_eq_of_pullback_extension
    (g : SmoothRiemannianMetric I M) (p : M) (U : Opens E)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (framedExpMap g p) U)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    {B : ℝ}
    (hball : Metric.closedBall (0 : E) B ⊆ (U : Set E))
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ (z : U), ‖(z : E)‖ ≤ B → ∀ v w : E,
      gExt.inner (z : E) v w =
        g.inner (framedExpMap g p z)
          (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) (z : E) v)
          (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) (z : E) w))
    (x y : U)
    (hbudget : ENNReal.ofReal ‖(x : E)‖ + riemannianEDistOf gExt (x : E) (y : E) <
      ENNReal.ofReal B) :
    riemannianEDistOf
        (localPullMetric g (fun z : U => framedExpMap g p z)
          (isLocalDiffeomorph_restrict_open U hloc)) x y =
      riemannianEDistOf gExt (x : E) (y : E) := by
  let gPull := localPullMetric g (fun z : U => framedExpMap g p z)
    (isLocalDiffeomorph_restrict_open U hloc)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : U → Type _) :=
    ⟨gPull.toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  have hmetricPull (z : U) (hz : ‖(z : E)‖ ≤ B) (v w : E) :
      gExt.inner (z : E) v w = gPull.inner z v w := by
    have hD : mfderiv 𝓘(ℝ, E) I (fun z : U => framedExpMap g p z) z =
        mfderiv 𝓘(ℝ, E) I (framedExpMap g p) (z : E) :=
      mfderiv_restrict_open (framedExpMap g p) U z
    have hp := localPullMetric_inner g (fun z : U => framedExpMap g p z)
      (isLocalDiffeomorph_restrict_open U hloc) z
      (show TangentSpace 𝓘(ℝ, E) z from v) (show TangentSpace 𝓘(ℝ, E) z from w)
    rw [hD] at hp
    exact (hmetric z hz v w).trans hp.symm
  let d := riemannianEDistOf gExt (x : E) (y : E)
  have hstart : ‖(x : E)‖ < B :=
    (ENNReal.ofReal_lt_ofReal_iff'.mp ((le_add_right
      (le_refl (ENNReal.ofReal ‖(x : E)‖))).trans_lt hbudget)).1
  have hB : 0 < B := (norm_nonneg _).trans_lt hstart
  have hfin : d ≠ ⊤ := ne_top_of_lt
    ((le_add_left (le_refl d)).trans_lt hbudget)
  have hsum : ‖(x : E)‖ + d.toReal < B := by
    apply (ENNReal.ofReal_lt_ofReal_iff hB).mp
    rw [ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfin]
    exact hbudget
  have hdsmall : d < ENNReal.ofReal (B - ‖(x : E)‖) := by
    rw [← ENNReal.ofReal_toReal hfin]
    apply (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hstart)).mpr
    linarith
  change Manifold.riemannianEDist 𝓘(ℝ, E) x y =
    Manifold.riemannianEDist 𝓘(ℝ, E) (x : E) (y : E)
  apply le_antisymm
  · by_contra hnot
    classical
    have hlt : d < Manifold.riemannianEDist 𝓘(ℝ, E) x y := lt_of_not_ge hnot
    obtain ⟨L, hdL, hL⟩ := exists_between (lt_min hlt hdsmall)
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt hdL
    have hfence : MapsTo γ (Icc (0 : ℝ) 1) (Metric.ball (0 : E) B) :=
      curve_fenced g p U gExt hball hdom hmetric (contMDiffOn_iff_contDiffOn.mp hγ)
        (by rw [hγ0]; exact hlen.trans (lt_min_iff.mp hL).2)
    let γU : ℝ → U := fun t => if ht : γ t ∈ U then ⟨γ t, ht⟩ else x
    have hEq : EqOn (Subtype.val ∘ γU) γ (Icc (0 : ℝ) 1) := by
      intro t ht
      have hm : γ t ∈ U := hball (Metric.ball_subset_closedBall (hfence ht))
      simp only [γU, Function.comp_apply, dite_eq_left hm]
    have hγU : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γU (Icc (0 : ℝ) 1) := by
      intro t ht
      apply (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
        (P := ContDiffWithinAtProp 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1) γU (Icc (0 : ℝ) 1) t).mp
      exact (hγ t ht).congr hEq (hEq ht)
    have hγU0 : γU 0 = x := Subtype.ext ((hEq (by norm_num)).trans hγ0)
    have hγU1 : γU 1 = y := Subtype.ext ((hEq (by norm_num)).trans hγ1)
    have hlenEq : Manifold.pathELength 𝓘(ℝ, E) (Subtype.val ∘ γU) 0 1 =
        Manifold.pathELength 𝓘(ℝ, E) γU 0 1 := by
      apply restriction_pathELength_eq U gPull gExt hγU
      intro t ht
      have hm := hfence (Ioo_subset_Icc_self ht)
      rw [Metric.mem_ball, dist_zero_right, ← hEq (Ioo_subset_Icc_self ht)] at hm
      exact hmetricPull (γU t) hm.le
    have hltU : Manifold.pathELength 𝓘(ℝ, E) γU 0 1 <
        Manifold.riemannianEDist 𝓘(ℝ, E) x y := by
      rw [← hlenEq, Manifold.pathELength_congr hEq]
      exact hlen.trans (lt_min_iff.mp hL).1
    exact (not_lt_of_ge
      (Manifold.riemannianEDist_le_pathELength hγU hγU0 hγU1 zero_le_one)) hltU
  · by_contra hnot
    have hlt : Manifold.riemannianEDist 𝓘(ℝ, E) x y <
        Manifold.riemannianEDist 𝓘(ℝ, E) (x : E) (y : E) := lt_of_not_ge hnot
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlt
    have hfence : MapsTo (Subtype.val ∘ γ) (Icc (0 : ℝ) 1)
        (Metric.ball (0 : E) B) :=
      pullback_curve_fenced g p U hloc hball hdom hγ
        (by rw [hγ0]; exact hlen.trans hdsmall)
    have hη : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (Subtype.val ∘ γ) (Icc (0 : ℝ) 1) :=
      (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := U) (n := (1 : ℕ∞ω))).comp_contMDiffOn hγ
    have hη0 : (Subtype.val ∘ γ) 0 = (x : E) := congrArg Subtype.val hγ0
    have hη1 : (Subtype.val ∘ γ) 1 = (y : E) := congrArg Subtype.val hγ1
    have hlenEq : Manifold.pathELength 𝓘(ℝ, E) (Subtype.val ∘ γ) 0 1 =
        Manifold.pathELength 𝓘(ℝ, E) γ 0 1 := by
      apply restriction_pathELength_eq U gPull gExt hγ
      intro t ht
      have hm := hfence (Ioo_subset_Icc_self ht)
      rw [Metric.mem_ball, dist_zero_right] at hm
      exact hmetricPull (γ t) hm.le
    exact (not_lt_of_ge
      ((Manifold.riemannianEDist_le_pathELength hη hη0 hη1 zero_le_one).trans_eq hlenEq)) hlen

section MinimizingVector

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NeZero (Module.finrank ℝ V)]
  {J : Type*} [TopologicalSpace J] {I' : ModelWithCorners ℝ V J} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace J N] [IsManifold I' ∞ N] [T2Space N]

theorem injective_mfderiv_expMap_minimizingVec_of_pullback_extension
    (g : SmoothRiemannianMetric I' N) (p : N)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, V) V)
    (hcomplete : RiemannianMetricComplete gExt) {B K : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : V) B) (expDomain g p))
    (hmetric : ∀ z : V, ‖z‖ ≤ B → ∀ v w : V,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, V) I' (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, V) I' (framedExpMap g p) z w))
    (x y : V)
    (hbudget : ENNReal.ofReal ‖x‖ + riemannianEDistOf gExt x y < ENNReal.ofReal B)
    (hsmall : K * (riemannianEDistOf gExt x y).toReal ^ 2 < (Real.pi / 2) ^ 2)
    (hcurv : ∀ z : V, ‖z‖ < B → ∀ v w : TangentSpace 𝓘(ℝ, V) z,
      gExt.inner z (Geometry.Curvature.riemannOp
        (Geometry.Connection.LeviCivita gExt) z v w w) v ≤
        K * gExt.inner z v v * gExt.inner z w w) :
    let : RiemannianBundle (TangentSpace 𝓘(ℝ, V) : V → Type _) :=
      ⟨gExt.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle V (TangentSpace 𝓘(ℝ, V) : V → Type _) :=
      ⟨gExt.inner, gExt.contMDiff.continuous, by intro z v w; rfl⟩
    let : EMetricSpace V := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, V) V
    let : IsRiemannianManifold 𝓘(ℝ, V) V := ⟨fun _ _ => rfl⟩
    let : UniformSpace V := PseudoEMetricSpace.toUniformSpace
    let : CompleteSpace V := hcomplete.complete
    let hExt : IsMetricNorm gExt :=
      fun z v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt z v
    Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
      (fun u : V => expMap gExt x (show TangentSpace 𝓘(ℝ, V) x from u))
      (minimizingVec gExt hExt x y : V)) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, V) : V → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle V (TangentSpace 𝓘(ℝ, V) : V → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro z v w; rfl⟩
  let : EMetricSpace V := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, V) V
  let : IsRiemannianManifold 𝓘(ℝ, V) V := ⟨fun _ _ => rfl⟩
  let : UniformSpace V := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace V := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun z v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt z v
  let u := minimizingVec gExt hExt x y
  let γ := minJoin gExt hExt x y
  have hγ : ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1) :=
    ((contMDiff_iff_contDiff.mp
      (intrinsicGeodesic_contMDiff gExt hExt x u)).of_le (by decide)).contDiffOn
  have hstart : γ 0 = x := minJoin_zero gExt hExt x y
  have hlen : Manifold.pathELength 𝓘(ℝ, V) γ 0 1 < ENNReal.ofReal (B - ‖γ 0‖) := by
    rw [hstart, minJoin_pathLen]
    change ENNReal.ofReal (riemannianEDistOf gExt x y).toReal < _
    apply lt_of_le_of_lt ENNReal.ofReal_toReal_le
    have hB : ‖x‖ < B := (ENNReal.ofReal_lt_ofReal_iff'.mp
      ((le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤ riemannianEDistOf gExt x y from bot_le)).trans_lt
        hbudget)).1
    have hb : ENNReal.ofReal ‖x‖ + ENNReal.ofReal (B - ‖x‖) = ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_add (norm_nonneg x) (sub_nonneg.mpr hB.le)]
      congr 1
      ring
    have h := hbudget
    rw [← hb] at h
    exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp h
  have hfence : MapsTo γ (Icc (0 : ℝ) 1) (Metric.ball (0 : V) B) :=
    curve_fenced g p (⊤ : Opens V) gExt (subset_univ _) hdom
      (fun z hz => hmetric z hz) hγ hlen
  have hradial : VolumeComparison.radialCurve gExt x (u : V) = γ :=
    radialCurve_eq_intrinsicGeodesic gExt hExt x u
  have huSq : gExt.inner x u u = (riemannianEDistOf gExt x y).toReal ^ 2 := by
    have huLen : Real.sqrt (gExt.inner x u u) = (riemannianEDistOf gExt x y).toReal := by
      simpa only [riemannianEDistOf, u] using minimizingVec_len gExt hExt x y
    rw [← huLen]
    exact (Real.sq_sqrt (metric_inner_self_nonneg gExt x u)).symm
  have hxdom : (show TangentSpace 𝓘(ℝ, V) x from (u : V)) ∈ expDomain gExt x := by
    rw [expDomain_eq_univ_of_completeSpace gExt hExt x]
    exact mem_univ _
  apply injective_mfderiv_expMap_of_curvature_upper_bound gExt x (u : V) hxdom hsmall
  intro t ht v
  rw [hradial]
  have hz : ‖γ t‖ < B := by
    simpa only [Metric.mem_ball, dist_zero_right] using hfence (Ioo_subset_Icc_self ht)
  have hspeed : gExt.inner (γ t)
      (Variation.curveVelocity γ t) (Variation.curveVelocity γ t) = gExt.inner x u u := by
    simpa only [γ, minJoin, Variation.curveVelocity] using!
      intrinsicGeodesic_speedSq_eq gExt hExt x u t
  calc
    _ ≤ K * gExt.inner (γ t) v v * gExt.inner (γ t)
        (Variation.curveVelocity γ t) (Variation.curveVelocity γ t) :=
      hcurv (γ t) hz v (Variation.curveVelocity γ t)
    _ = (K * (riemannianEDistOf gExt x y).toReal ^ 2) * gExt.inner (γ t) v v := by
      rw [hspeed, huSq]
      ring

end MinimizingVector

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem hasGeodesicEquationAt_smul_of_framedExpMap_pullback
    (g : SmoothRiemannianMetric I M) (p : M) (U : Opens E)
    (gE : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hmetric : ∀ x ∈ U, ∀ v w : E,
      gE.inner x v w = g.inner (framedExpMap g p x)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) x v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) x w))
    (z : E) (t : ℝ) (ht : t • z ∈ U)
    (hdom : normalFrame g p (t • z) ∈ expDomain g p) :
    HasGeodesicEquationAt (I := 𝓘(ℝ, E)) gE (fun s => s • z) t := by
  let V : Opens E := ⟨(U : Set E) ∩ (normalFrame g p) ⁻¹' expDomain g p,
    U.isOpen.inter ((isOpen_expDomain g p).preimage (normalFrame g p).continuous)⟩
  have htV : t • z ∈ V := ⟨ht, hdom⟩
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (framedExpMap g p) V := by
    apply isLocalDiffeomorphOn_framedExpMap g p V.isOpen (fun x hx => hx.2)
    intro x hx v w hvw
    by_contra hne
    have hpos := gE.pos x (v - w) (sub_ne_zero.mpr hne)
    have heq := hmetric x hx.1 (v - w) (v - w)
    have hD : mfderiv 𝓘(ℝ, E) I (framedExpMap g p) x (v - w) = 0 := by
      rw [map_sub, hvw, sub_self]
    rw [hD] at heq
    have hzero : gE.inner x (v - w) (v - w) = 0 := by simpa using heq
    exact (ne_of_gt hpos) hzero
  classical
  let fU : V → M := fun x => framedExpMap g p x
  have hfU : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ fU :=
    isLocalDiffeomorph_restrict_open V hloc
  let γt : V := ⟨t • z, htV⟩
  let γ : ℝ → V := fun s => if hs : s • z ∈ V then ⟨s • z, hs⟩ else γt
  have hmem : ∀ᶠ s in 𝓝 t, s • z ∈ V :=
    (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds (V.isOpen.mem_nhds htV)
  have hEq : (fun s => (γ s : E)) =ᶠ[𝓝 t] (fun s => s • z) := by
    filter_upwards [hmem] with s hs
    simp only [γ, dite_eq_left hs]
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ t := by
    have hval : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s => (γ s : E)) t :=
      (contMDiffAt_id.smul contMDiffAt_const).congr_of_eventuallyEq hEq
    simpa only [Subtype.coe_eta] using
      codRestr_contMDiffAt (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, E))
        (V := V) (f := fun s => (γ s : E)) (fun s => (γ s).property) hval
  have hmap : (fun s => fU (γ s)) =ᶠ[𝓝 t]
      (fun s => expMap g p (s • normalFrame g p z)) := by
    filter_upwards [hEq] with s hs
    change framedExpMap g p (γ s : E) = _
    rw [hs, framedExpMap_apply, map_smul]
  have hgeoMap : HasGeodesicEquationAt (I := I) g (fun s => fU (γ s)) t := by
    apply HasGeodesicEquationAt.congr_of_eventuallyEq_at hmap.eq_of_nhds hmap
    apply hasGeodesicEquationAt_expMap_smul
    simpa only [map_smul] using hdom
  have hgeoU : HasGeodesicEquationAt (I := 𝓘(ℝ, E)) (gE.restrictOpen V) γ t := by
    apply geoEq_of_map_localIso
      (gE.restrictOpen V) g hfU ?_ γ t hγ hgeoMap
    intro x v w
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    change gE.inner (x : E) v w = g.inner (fU x)
      (mfderiv 𝓘(ℝ, E) I fU x v) (mfderiv 𝓘(ℝ, E) I fU x w)
    have hdf : mfderiv 𝓘(ℝ, E) I fU x =
        mfderiv 𝓘(ℝ, E) I (framedExpMap g p) (x : E) :=
      mfderiv_restrict_open (framedExpMap g p) V x
    rw [hdf]
    exact hmetric x x.property.1 v w
  have hgeoOn : IsGeodesicOn (I := 𝓘(ℝ, E)) (gE.restrictOpen V) γ {t} := by
    intro s hs
    simpa only [mem_singleton_iff] using hs ▸ hgeoU
  have hgeoE := ((geodesicOn_open_iff gE V γ {t}).mp hgeoOn) t (mem_singleton t)
  exact HasGeodesicEquationAt.congr_of_eventuallyEq_at
    hEq.eq_of_nhds.symm hEq.symm hgeoE

variable [NeZero (Module.finrank ℝ E)]

theorem intrinsicGeodesic_zero_eq_smul_of_pullback_extension
    (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {B : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    {z : E} {t : ℝ} (ht : ‖t • z‖ < B) :
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  intrinsicGeodesic gExt hExt (0 : E) z t = t • z := by
  dsimp only
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  let U : TopologicalSpace.Opens E := ⟨Metric.ball (0 : E) B, Metric.isOpen_ball⟩
  let O : Set ℝ := (fun s : ℝ => s • z) ⁻¹' (U : Set E)
  have hO : IsOpen O := U.isOpen.preimage (continuous_id.smul continuous_const)
  have hOconv : Convex ℝ O := by
    let F : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) z
    exact (convex_ball (0 : E) B).linear_preimage F.toLinearMap
  have h0O : (0 : ℝ) ∈ O := by
    change (0 : ℝ) • z ∈ Metric.ball (0 : E) B
    simpa only [zero_smul, Metric.mem_ball, dist_self] using
      (norm_nonneg (t • z)).trans_lt ht
  have hline : IsGeodesicOn gExt (fun s : ℝ => s • z) O := by
    intro s hs
    apply hasGeodesicEquationAt_smul_of_framedExpMap_pullback g p U gExt
      (fun x hx => hmetric x (by
        change x ∈ Metric.ball (0 : E) B at hx
        exact (show ‖x‖ < B from by simpa only [Metric.mem_ball, dist_zero_right] using hx).le))
      z s hs
    exact hdom (Metric.ball_subset_closedBall hs)
  let Γ : ℝ → E := intrinsicGeodesic gExt hExt (0 : E) z
  have hΓ : IsGeodesicOn gExt Γ O := fun s _ =>
    intrinsicGeodesic_isGeodesic gExt hExt (0 : E) z s
  have hvel :
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) Γ 0 (1 : ℝ) : E) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => s • z) 0 (1 : ℝ) := by
    have hleft : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) Γ 0 (1 : ℝ) : E) = z :=
      intrinsicGeodesic_mfderiv_zero gExt hExt (0 : E) z
    have hright : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => s • z) 0 (1 : ℝ) = z := by
      rw [mfderiv_eq_fderiv]
      have hfd : HasFDerivAt (fun s : ℝ => s • z)
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) z) 0 := by
        convert (hasFDerivAt_id (0 : ℝ)).smul_const z using 1
        all_goals rfl
      rw [hfd.fderiv]
      exact one_smul ℝ z
    exact hleft.trans hright.symm
  have heq := geo_eqOn_of_initial gExt hO hOconv.isPreconnected h0O hΓ hline
    (intrinsicGeodesic_continuous gExt hExt (0 : E) z).continuousOn
    (continuous_id.smul continuous_const).continuousOn
    (by simpa only [Γ, zero_smul] using intrinsicGeodesic_zero gExt hExt (0 : E) z) hvel
  apply heq
  change t • z ∈ Metric.ball (0 : E) B
  simpa only [Metric.mem_ball, dist_zero_right] using ht

end Radial

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/NormalCoordinates/MetricExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/NormalCoordinates/Convexity.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential Geodesic
open DifferentialGeometry.Geometry.Operator

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private theorem extension_inner_zero
    (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) {B : ℝ} (hB : 0 ≤ B)
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    (v w : E) : gExt.inner (0 : E) v w = inner ℝ v w := by
  rw [hmetric 0 (by simpa only [norm_zero] using hB)]
  have h0 : normalFrame g p (0 : E) ∈ expDomain g p := by
    simpa only [map_zero] using zero_mem_expDomain g p
  have hF0 : framedExpMap g p (0 : E) = p := by
    rw [framedExpMap_apply, map_zero, expMap_zero]
  have hD0 : mfderiv 𝓘(ℝ, E) I (framedExpMap g p) (0 : E) =
      (normalFrame g p).toContinuousLinearMap := by
    rw [mfderiv_framedExpMap g p h0, map_zero]
    have hraw := mfderiv_expMap_at_zero g p
    have hcomp := congrArg
      (fun D : E →L[ℝ] E => D.comp (normalFrame g p).toContinuousLinearMap) hraw
    simpa only [ContinuousLinearMap.id_comp] using! hcomp
  rw [hF0, hD0]
  exact normalFrame_inner g p v w

end Radial

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem hess_half_norm_sq_pos_of_pullback_extension
    (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {B K : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    (hcurv : ∀ z : E, ‖z‖ < B → ∀ v w : TangentSpace 𝓘(ℝ, E) z,
      gExt.inner z
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita gExt) z) v w w) v ≤
        K * gExt.inner z v v * gExt.inner z w w)
    {z : E} (hz : ‖z‖ < B) (hsmall : K * ‖z‖ ^ 2 < (Real.pi / 2) ^ 2)
    (v : E) (hv : v ≠ 0) :
    0 < hessFun gExt (fun y : E => (1 / 2 : ℝ) * ‖y‖ ^ 2) z v v := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  let hom : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    { toPartialEquiv := PartialEquiv.ofSet (Metric.ball (0 : E) B)
      open_source := Metric.isOpen_ball
      open_target := Metric.isOpen_ball
      contMDiffOn_toFun := contMDiff_id.contMDiffOn
      contMDiffOn_invFun := contMDiff_id.contMDiffOn }
  let β : ExponentialInverseBranch gExt hExt (0 : E) :=
    { hom := hom
      hom_eq := by
        intro y hy
        have hy' : ‖y‖ < B := by
          simpa only [hom, PartialEquiv.ofSet_source, Metric.mem_ball, dist_zero_right] using hy
        change intrinsicGeodesic gExt hExt (0 : E) y 1 = y
        simpa only [one_smul] using!
          intrinsicGeodesic_zero_eq_smul_of_pullback_extension g p gExt hcomplete hdom hmetric
            (z := y) (t := 1) (by simpa only [one_smul] using hy') }
  have henergy : branchEnergy gExt β = fun y : E => (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    funext y
    change (1 / 2 : ℝ) * gExt.inner (0 : E) y y = (1 / 2 : ℝ) * ‖y‖ ^ 2
    rw [extension_inner_zero g p gExt ((norm_nonneg z).trans hz.le) hmetric,
      real_inner_self_eq_norm_sq]
  have hlaunch : expMapIntrinsic gExt hExt (0 : E) z = z := by
    change intrinsicGeodesic gExt hExt (0 : E) z 1 = z
    simpa only [one_smul] using!
      intrinsicGeodesic_zero_eq_smul_of_pullback_extension g p gExt hcomplete hdom hmetric
        (z := z) (t := 1) (by simpa only [one_smul] using hz)
  have hsrc : tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) (0 : E) z ∈
      β.hom.source := by
    change z ∈ Metric.ball (0 : E) B
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hpos := branchEnergy_hess_pos β hsrc hsmall (fun t ht w => ?_) v hv
  · rw [henergy, hlaunch] at hpos
    exact hpos
  let γ := intrinsicGeodesic gExt hExt (0 : E) z
  have hγt : γ t = t • z :=
    intrinsicGeodesic_zero_eq_smul_of_pullback_extension g p gExt hcomplete hdom hmetric
      (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg z) ht.2.le).trans_lt hz)
  have hfence : ‖γ t‖ < B := by
    rw [hγt, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2.le).trans_lt hz
  have hspeed : gExt.inner (γ t)
      (Variation.curveVelocity γ t) (Variation.curveVelocity γ t) = ‖z‖ ^ 2 := by
    rw [show gExt.inner (γ t) (Variation.curveVelocity γ t)
        (Variation.curveVelocity γ t) = gExt.inner (0 : E) z z from by
      simpa only [γ, Variation.curveVelocity] using!
        intrinsicGeodesic_speedSq_eq gExt hExt (0 : E) z t]
    rw [extension_inner_zero g p gExt ((norm_nonneg z).trans hz.le) hmetric,
      real_inner_self_eq_norm_sq]
  calc
    _ ≤ K * gExt.inner (γ t) w w *
        gExt.inner (γ t) (Variation.curveVelocity γ t) (Variation.curveVelocity γ t) :=
      hcurv (γ t) hfence w (Variation.curveVelocity γ t)
    _ = (K * ‖z‖ ^ 2) * gExt.inner (γ t) w w := by rw [hspeed]; ring

theorem strictConvexOn_half_norm_sq_of_pullback_extension
    (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {B K : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    (hcurv : ∀ z : E, ‖z‖ < B → ∀ v w : TangentSpace 𝓘(ℝ, E) z,
      gExt.inner z
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita gExt) z) v w w) v ≤
        K * gExt.inner z v v * gExt.inner z w w)
    {γ : ℝ → E} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ) {D : Set ℝ}
    (hgeo : IsGeodesicOn gExt γ (interior D)) (hD : Convex ℝ D)
    (hfence : ∀ t ∈ interior D, ‖γ t‖ < B)
    (hsmall : ∀ t ∈ interior D, K * ‖γ t‖ ^ 2 < (Real.pi / 2) ^ 2)
    (hvel : ∀ t ∈ interior D, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) : E) ≠ 0) :
    StrictConvexOn ℝ D ((fun y : E => (1 / 2 : ℝ) * ‖y‖ ^ 2) ∘ γ) := by
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun y : E => (1 / 2 : ℝ) * ‖y‖ ^ 2) :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contMDiff
  exact strictConvex_geo_on gExt isOpen_univ hf.contMDiffOn hγ hgeo hD
    (hf.continuous.comp hγ.continuous).continuousOn (fun _ _ => mem_univ _)
    (fun t ht => hess_half_norm_sq_pos_of_pullback_extension
      g p gExt hcomplete hdom hmetric hcurv (hfence t ht) (hsmall t ht) _ (hvel t ht))

end Hessian

section Fence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private theorem extension_norm_sub_le_of_speed
    (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) {B : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    {γ : ℝ → E} {s t c : ℝ} (hst : s ≤ t) (hc : 0 ≤ c)
    (hγ : ContDiffOn ℝ 1 γ (Icc s t))
    (hfence : ∀ u ∈ Ioo s t, ‖γ u‖ < B)
    (hspeed : ∀ u ∈ Ioo s t,
      Real.sqrt (gExt.inner (γ u) (deriv γ u) (deriv γ u)) ≤ c) :
    ‖γ t‖ - ‖γ s‖ ≤ c * (t - s) := by
  have h := hγ.norm_sub_le_integral_of_inner_deriv_le hst
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => c) volume s t)
    (fun _ _ => hc) (fun u hu => ?_)
  · simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
  have hrad : inner ℝ (γ u) (deriv γ u) ≤
      ‖γ u‖ * Real.sqrt (gExt.inner (γ u) (deriv γ u) (deriv γ u)) := by
    let w : E := deriv γ u
    change inner ℝ (γ u) w ≤ ‖γ u‖ * Real.sqrt (gExt.inner (γ u) w w)
    rw [hmetric (γ u) (hfence u hu).le w w]
    exact (le_abs_self _).trans (framedExpMap_radial_lower_bound g p w
      (hdom (by simpa only [Metric.mem_closedBall, dist_zero_right] using (hfence u hu).le)))
  exact hrad.trans (mul_le_mul_of_nonneg_left (hspeed u hu) (norm_nonneg _))

variable [NeZero (Module.finrank ℝ E)]

private theorem extension_launch_fenced
    (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {B : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    (x : E) (v : TangentSpace 𝓘(ℝ, E) x)
    (hbudget : ‖x‖ + Real.sqrt (gExt.inner x v v) < B) :
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  MapsTo (intrinsicGeodesic gExt hExt x v) (Icc (0 : ℝ) 1) (Metric.ball (0 : E) B) := by
  dsimp only
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  let γ := intrinsicGeodesic gExt hExt x v
  have hγ : ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1) :=
    ((contMDiff_iff_contDiff.mp
      (intrinsicGeodesic_contMDiff gExt hExt x v)).of_le (by decide)).contDiffOn
  apply mapsTo_ball_of_pathELength_lt_of_pullback_extension g p gExt hdom hmetric zero_le_one hγ
  have hlen : Manifold.pathELength 𝓘(ℝ, E) γ 0 1 ≤
      ENNReal.ofReal (Real.sqrt (gExt.inner x v v)) := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    calc
      _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (gExt.inner x v v)) := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t _
        exact intrinsicGeodesic_velocity_enorm_le gExt hExt x v t
      _ = ENNReal.ofReal (Real.sqrt (gExt.inner x v v)) := by
        rw [setLIntegral_const, Real.volume_Icc]
        norm_num
  apply hlen.trans_lt
  rw [show γ 0 = x from intrinsicGeodesic_zero gExt hExt x v]
  apply (ENNReal.ofReal_lt_ofReal_iff (by linarith [Real.sqrt_nonneg (gExt.inner x v v)])).mpr
  linarith

private theorem extension_launch_norm_bound
    (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {B : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  let γ := intrinsicGeodesic gExt hExt x v
  (∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ < B) →
  ∀ t ∈ Icc (0 : ℝ) 1,
    ‖γ t‖ ≤ min (‖x‖ + Real.sqrt (gExt.inner x v v) * t)
      (‖γ 1‖ + Real.sqrt (gExt.inner x v v) * (1 - t)) := by
  dsimp only
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  let γ := intrinsicGeodesic gExt hExt x v
  intro hfence t ht
  have hγ : ContDiff ℝ 1 γ :=
    (contMDiff_iff_contDiff.mp (intrinsicGeodesic_contMDiff gExt hExt x v)).of_le (by decide)
  have hspeed (s : ℝ) : gExt.inner (γ s) (deriv γ s) (deriv γ s) = gExt.inner x v v := by
    simpa only [γ, mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using!
      intrinsicGeodesic_speedSq_eq gExt hExt x v s
  have hpre := extension_norm_sub_le_of_speed g p gExt hdom hmetric ht.1
    (Real.sqrt_nonneg (gExt.inner x v v)) hγ.contDiffOn
    (fun s hs => hfence s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    (fun s _ => by rw [hspeed])
  rw [show γ 0 = x from intrinsicGeodesic_zero gExt hExt x v, sub_zero] at hpre
  let η : ℝ → E := fun s => γ (1 - s)
  have hη : ContDiff ℝ 1 η := hγ.comp (contDiff_const.sub contDiff_id)
  have hηd (s : ℝ) : deriv η s = -(deriv γ (1 - s)) := by
    have hd := (hγ.differentiable one_ne_zero (1 - s)).hasDerivAt.scomp s
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
    simpa only [η, Function.comp_def, zero_sub, one_smul, neg_smul] using! hd.deriv
  have hηspeed (s : ℝ) : gExt.inner (η s) (deriv η s) (deriv η s) = gExt.inner x v v := by
    let F : E →L[ℝ] E →L[ℝ] ℝ := gExt.inner (η s)
    have hneg (w : E) : F (-w) (-w) = F w w := by
      rw [map_neg F w]
      change -(F w (-w)) = F w w
      rw [map_neg (F w) w, neg_neg]
    change F (deriv η s) (deriv η s) = _
    rw [hηd]
    exact (hneg _).trans (hspeed (1 - s))
  have hsuf := extension_norm_sub_le_of_speed g p gExt hdom hmetric (sub_nonneg.mpr ht.2)
    (Real.sqrt_nonneg (gExt.inner x v v)) hη.contDiffOn
    (fun s hs => hfence (1 - s) ⟨by linarith [hs.2, ht.1], by linarith [hs.1]⟩)
    (fun s _ => by rw [hηspeed])
  have hη0 : η 0 = γ 1 := by simp only [η, sub_zero]
  have hηend : η (1 - t) = γ t := by simp only [η, sub_sub_cancel]
  rw [hη0, hηend, sub_zero] at hsuf
  exact le_min (by linarith) (by linarith)

end Fence

section Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem norm_intrinsicGeodesic_le_of_pullback_extension
    (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {B K a L : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    (hcurv : ∀ z : E, ‖z‖ < B → ∀ v w : TangentSpace 𝓘(ℝ, E) z,
      gExt.inner z
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita gExt) z) v w w) v ≤
        K * gExt.inner z v v * gExt.inner z w w)
    (hbudget : a + L < B)
    (hsmall : K * (a + L / 2) ^ 2 < (Real.pi / 2) ^ 2)
    {x y : E} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a)
    (v : TangentSpace 𝓘(ℝ, E) x)
    (hv : Real.sqrt (gExt.inner x v v) ≤ L) :
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  intrinsicGeodesic gExt hExt x v 1 = y →
  ∀ t ∈ Icc (0 : ℝ) 1, ‖intrinsicGeodesic gExt hExt x v t‖ ≤ a := by
  dsimp only
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  let γ := intrinsicGeodesic gExt hExt x v
  intro hend t ht
  have hγ0 : γ 0 = x := intrinsicGeodesic_zero gExt hExt x v
  have hγ1 : γ 1 = y := hend
  have ha : 0 ≤ a := (norm_nonneg x).trans hx
  have hL : 0 ≤ L := (Real.sqrt_nonneg _).trans hv
  by_cases hv0 : v = 0
  · have hdist := intrinsicGeodesic_riemannianEDist_le gExt hExt x v (s := 0) (t := t) ht.1
    have hspeed0 : Real.sqrt (gExt.inner x v v) = 0 := by rw [hv0]; simp
    rw [hspeed0, zero_mul, ENNReal.ofReal_zero] at hdist
    have heq : γ 0 = γ t := riemannianEDist_eq_zero_imp_eq (γ 0) (γ t)
      (le_antisymm (by simpa only [γ, sub_zero] using hdist) bot_le)
    rw [hγ0] at heq
    simpa only [γ, ← heq] using hx
  have hfence : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ < B := by
    have hf := extension_launch_fenced g p gExt hcomplete hdom hmetric x v
      (by linarith : ‖x‖ + Real.sqrt (gExt.inner x v v) < B)
    simpa only [MapsTo, Metric.mem_ball, dist_zero_right, γ] using! hf
  have hscale : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ ≤ a + L / 2 := by
    intro s hs
    have hboth := extension_launch_norm_bound g p gExt hcomplete hdom hmetric x v hfence s hs
    change ‖γ s‖ ≤ min _ _ at hboth
    have hpre := hboth.trans (min_le_left _ _)
    have hsuf := hboth.trans (min_le_right _ _)
    change ‖γ s‖ ≤ ‖γ 1‖ + Real.sqrt (gExt.inner x v v) * (1 - s) at hsuf
    rw [hγ1] at hsuf
    nlinarith
  have hstrict : StrictConvexOn ℝ (Icc (0 : ℝ) 1)
      ((fun z : E => (1 / 2 : ℝ) * ‖z‖ ^ 2) ∘ γ) :=
    strictConvexOn_half_norm_sq_of_pullback_extension g p gExt hcomplete hdom hmetric hcurv
      (intrinsicGeodesic_contMDiff gExt hExt x v)
      (by simpa only [interior_Icc] using
        (intrinsicGeodesic_isGeodesic gExt hExt x v).isGeodesicOn (Ioo (0 : ℝ) 1))
      (convex_Icc (0 : ℝ) 1)
      (fun s hs => hfence s (Ioo_subset_Icc_self (by simpa only [interior_Icc] using hs)))
      (fun s hs => by
        have hs' : s ∈ Icc (0 : ℝ) 1 :=
          Ioo_subset_Icc_self (by simpa only [interior_Icc] using hs)
        by_cases hK : 0 ≤ K
        · apply lt_of_le_of_lt ?_ hsmall
          exact mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hscale s hs')) hK
        · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hK) (sq_nonneg _)).trans_lt
            (sq_pos_of_pos (div_pos Real.pi_pos (by norm_num))))
      (fun s _ => intrinsicGeo_velocity_ne gExt hExt x v hv0 s)
  have hjensen := hstrict.convexOn.2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) (sub_nonneg.mpr ht.2) ht.1
    (by ring : (1 - t) + t = 1)
  have henergy : (1 / 2 : ℝ) * ‖γ t‖ ^ 2 ≤
      (1 - t) * ((1 / 2 : ℝ) * ‖γ 0‖ ^ 2) + t * ((1 / 2 : ℝ) * ‖γ 1‖ ^ 2) := by
    simpa only [Function.comp_apply, smul_eq_mul, mul_zero, zero_add, mul_one] using hjensen
  rw [hγ0, hγ1] at henergy
  have hxSq := (sq_le_sq₀ (norm_nonneg x) ha).mpr hx
  have hySq := (sq_le_sq₀ (norm_nonneg y) ha).mpr hy
  have hxt := mul_le_mul_of_nonneg_left hxSq (sub_nonneg.mpr ht.2)
  have hyt := mul_le_mul_of_nonneg_left hySq ht.1
  exact (sq_le_sq₀ (norm_nonneg (γ t)) ha).mp (by nlinarith)

end Core

section Injectivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]

private theorem extension_launch_derivative_injective
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {B K : ℝ}
    (hcurv : ∀ z : E, ‖z‖ < B → ∀ v w : TangentSpace 𝓘(ℝ, E) z,
      gExt.inner z
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita gExt) z) v w w) v ≤
        K * gExt.inner z v v * gExt.inner z w w)
    (x u : E) (hsmall : K * gExt.inner x u u < (Real.pi / 2) ^ 2) :
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  (∀ t ∈ Icc (0 : ℝ) 1, ‖intrinsicGeodesic gExt hExt x u t‖ < B) →
  Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
    (fun b : E => expMap gExt x (show TangentSpace 𝓘(ℝ, E) x from b)) u) := by
  dsimp only
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  intro hfence
  let γ := intrinsicGeodesic gExt hExt x u
  have hradial : VolumeComparison.radialCurve gExt x u = γ :=
    radialCurve_eq_intrinsicGeodesic gExt hExt x u
  have hxdom : (show TangentSpace 𝓘(ℝ, E) x from u) ∈ expDomain gExt x := by
    rw [expDomain_eq_univ_of_completeSpace gExt hExt x]
    exact mem_univ _
  have hinj := injective_mfderiv_expMap_of_curvature_upper_bound gExt x u hxdom hsmall (by
    rw [hradial]
    intro t ht v
    have hspeed : gExt.inner (γ t) (Variation.curveVelocity γ t)
        (Variation.curveVelocity γ t) = gExt.inner x u u := by
      simpa only [γ, Variation.curveVelocity] using! intrinsicGeodesic_speedSq_eq gExt hExt x u t
    calc
      _ ≤ K * gExt.inner (γ t) v v *
          gExt.inner (γ t) (Variation.curveVelocity γ t) (Variation.curveVelocity γ t) :=
        hcurv (γ t) (hfence t (Ioo_subset_Icc_self ht)) v (Variation.curveVelocity γ t)
      _ = (K * gExt.inner x u u) * gExt.inner (γ t) v v := by rw [hspeed]; ring)
  exact hinj

private theorem extension_launch_not_conj
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {B K : ℝ}
    (hcurv : ∀ z : E, ‖z‖ < B → ∀ v w : TangentSpace 𝓘(ℝ, E) z,
      gExt.inner z
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita gExt) z) v w w) v ≤
        K * gExt.inner z v v * gExt.inner z w w)
    (x u : E) (hsmall : K * gExt.inner x u u < (Real.pi / 2) ^ 2) :
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  (∀ t ∈ Icc (0 : ℝ) 1, ‖intrinsicGeodesic gExt hExt x u t‖ < B) →
  ¬ IsConjVec gExt hExt x u := by
  dsimp only
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  intro hfence
  have hinj := extension_launch_derivative_injective gExt hcomplete hcurv x u hsmall hfence
  have heq : (fun b : E => expMapIntrinsic gExt hExt x
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm b)) =
      (fun b : E => expMap gExt x (show TangentSpace 𝓘(ℝ, E) x from b)) := by
    funext b
    rw [tangentSpaceModelContinuousLinearEquiv_symm_apply, expMap_eq_expMapIntrinsic gExt hExt x]
  have hinj' : Function.Injective
      (fderiv ℝ (fun b : E => expMap gExt x (show TangentSpace 𝓘(ℝ, E) x from b)) u) := by
    simpa only [mfderiv_eq_fderiv] using! hinj
  have hintr : Function.Injective
      (fderiv ℝ (fun b : E => expMapIntrinsic gExt hExt x
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm b)) u) := by
    rw [heq]
    exact hinj'
  intro hnot
  apply hnot
  simpa only [mfderiv_eq_fderiv, tangentSpaceModelContinuousLinearEquiv_symm_apply] using! hintr

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem intrinsicGeodesic_initial_velocity_eq_of_pullback_extension
    (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {B K a L : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    (hcurv : ∀ z : E, ‖z‖ < B → ∀ v w : TangentSpace 𝓘(ℝ, E) z,
      gExt.inner z
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita gExt) z) v w w) v ≤
        K * gExt.inner z v v * gExt.inner z w w)
    (hbudget : a + L < B) (h2aL : 2 * a < L)
    (hsmall : K * L ^ 2 < (Real.pi / 2) ^ 2) :
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  ∀ x y u v : E, ‖x‖ ≤ a → ‖y‖ ≤ a →
    Real.sqrt (gExt.inner x u u) < L → Real.sqrt (gExt.inner x v v) < L →
    intrinsicGeodesic gExt hExt x u 1 = y →
    intrinsicGeodesic gExt hExt x v 1 = y → u = v := by
  dsimp only
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  intro x y u v hx hy huL hvL huEnd hvEnd
  have ha : 0 ≤ a := (norm_nonneg x).trans hx
  have hLpos : 0 < L := (Real.sqrt_nonneg _).trans_lt huL
  have hsmaller {r : ℝ} (hr : 0 ≤ r) (hrL : r ≤ L ^ 2) :
      K * r < (Real.pi / 2) ^ 2 := by
    by_cases hK : 0 ≤ K
    · exact (mul_le_mul_of_nonneg_left hrL hK).trans_lt hsmall
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hK) hr).trans_lt
        (sq_pos_of_pos (div_pos Real.pi_pos (by norm_num)))
  have hcore : ∀ x₀ y₀ q : E, ‖x₀‖ ≤ a → ‖y₀‖ ≤ a →
      Real.sqrt (gExt.inner x₀ q q) ≤ L → intrinsicGeodesic gExt hExt x₀ q 1 = y₀ →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖intrinsicGeodesic gExt hExt x₀ q t‖ ≤ a := by
    intro x₀ y₀ q hx₀ hy₀ hq hend
    exact norm_intrinsicGeodesic_le_of_pullback_extension g p gExt hcomplete hdom hmetric hcurv
      hbudget (hsmaller (sq_nonneg _) ((sq_le_sq₀ (by positivity) hLpos.le).mpr (by linarith)))
      hx₀ hy₀ q hq hend
  have hnot : ∀ x₀ q : E, ‖x₀‖ ≤ a → Real.sqrt (gExt.inner x₀ q q) ≤ L →
      ¬ IsConjVec gExt hExt x₀ q := by
    intro x₀ q hx₀ hq
    have hqnn := metric_inner_self_nonneg gExt x₀ q
    have hqSq : gExt.inner x₀ q q ≤ L ^ 2 := by
      nlinarith [Real.sq_sqrt hqnn, Real.sqrt_nonneg (gExt.inner x₀ q q)]
    apply extension_launch_not_conj gExt hcomplete hcurv x₀ q (hsmaller hqnn hqSq)
    have hf := extension_launch_fenced g p gExt hcomplete hdom hmetric x₀ q (by linarith)
    simpa only [MapsTo, Metric.mem_ball, dist_zero_right] using! hf
  by_contra huv
  obtain ⟨x₁, u₁, _, hu₁, _, T, hT, hperiod, hstay⟩ :=
    exists_periodic_geodesic_of_expMapIntrinsic_eq gExt hcomplete hcore hnot x y u v
      hx hy huL hvL huEnd hvEnd huv
  let γ := intrinsicGeodesic gExt hExt x₁ u₁
  have hstrict : StrictConvexOn ℝ (Icc (0 : ℝ) (2 * T))
      ((fun z : E => (1 / 2 : ℝ) * ‖z‖ ^ 2) ∘ γ) :=
    strictConvexOn_half_norm_sq_of_pullback_extension g p gExt hcomplete hdom hmetric hcurv
      (intrinsicGeodesic_contMDiff gExt hExt x₁ u₁)
      (by simpa only [interior_Icc] using
        (intrinsicGeodesic_isGeodesic gExt hExt x₁ u₁).isGeodesicOn (Ioo (0 : ℝ) (2 * T)))
      (convex_Icc (0 : ℝ) (2 * T))
      (fun t ht => (hstay t (by simpa only [interior_Icc] using ht)).trans_lt (by linarith))
      (fun t ht => hsmaller (sq_nonneg _)
        ((sq_le_sq₀ (norm_nonneg _) hLpos.le).mpr
          ((hstay t (by simpa only [interior_Icc] using ht)).trans (by linarith))))
      (fun t _ => intrinsicGeo_velocity_ne gExt hExt x₁ u₁ hu₁ t)
  have h2T : 0 < 2 * T := mul_pos (by norm_num) hT
  have hlt := hstrict.2 ⟨le_rfl, h2T.le⟩ ⟨h2T.le, le_rfl⟩
    (ne_of_lt h2T) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 * T) = T := by
    simp only [smul_eq_mul]; ring
  rw [hmid] at hlt
  have h0T : γ 0 = γ T := by simpa only [zero_add] using (hperiod 0).symm
  have hT2 : γ T = γ (2 * T) := by simpa only [← two_mul] using (hperiod T).symm
  simp only [Function.comp_apply, smul_eq_mul] at hlt
  rw [h0T, ← hT2] at hlt
  linarith

end Injectivity

section Germ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem exists_branchEnergy_riemannianEDistOf_germ_of_pullback_extension
    (g : SmoothRiemannianMetric I M) (p : M) (U : TopologicalSpace.Opens E)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (framedExpMap g p) U)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {B K a L : ℝ}
    (hball : Metric.closedBall (0 : E) B ⊆ (U : Set E))
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    (hcurv : ∀ z : E, ‖z‖ < B → ∀ v w : TangentSpace 𝓘(ℝ, E) z,
      gExt.inner z
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita gExt) z) v w w) v ≤
        K * gExt.inner z v v * gExt.inner z w w)
    (hbudget : a + L < B) (h2aL : 2 * a < L)
    (hsmall : K * L ^ 2 < (Real.pi / 2) ^ 2)
    (pt q : U) (hpt : ‖(pt : E)‖ ≤ a) (hq : ‖(q : E)‖ ≤ a) :
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  let gPull := localPullMetric g (fun z : U => framedExpMap g p z)
    (isLocalDiffeomorph_restrict_open U hloc)
  let u := minimizingVec gExt hExt (pt : E) (q : E)
  ∃ β : ExponentialInverseBranch gExt hExt (pt : E),
    (u : E) ∈ β.hom.source ∧
    (fun z : U => branchEnergy gExt β (z : E)) =ᶠ[𝓝 q]
      (fun z : U => (1 / 2 : ℝ) * (riemannianEDistOf gPull pt z).toReal ^ 2) := by
  dsimp only
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  let gPull := localPullMetric g (fun z : U => framedExpMap g p z)
    (isLocalDiffeomorph_restrict_open U hloc)
  let u := minimizingVec gExt hExt (pt : E) (q : E)
  have ha : 0 ≤ a := (norm_nonneg (pt : E)).trans hpt
  have hLpos : 0 < L := by linarith
  have haB : a < B := by linarith
  have hdist : riemannianEDistOf gExt (pt : E) (q : E) ≤ ENNReal.ofReal (2 * a) :=
    (riemannianEDistOf_le_norm_add_norm_of_pullback_extension
      g p gExt hdom hmetric (hpt.trans haB.le) (hq.trans haB.le)).trans
        (ENNReal.ofReal_le_ofReal (by linarith))
  have hdistReal : (riemannianEDistOf gExt (pt : E) (q : E)).toReal ≤ 2 * a :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hdist
  have huLen : Real.sqrt (gExt.inner (pt : E) u u) =
      (riemannianEDistOf gExt (pt : E) (q : E)).toReal :=
    minimizingVec_len gExt hExt (pt : E) (q : E)
  have huL : Real.sqrt (gExt.inner (pt : E) u u) < L := by
    rw [huLen]
    exact hdistReal.trans_lt h2aL
  have hnot : ¬ IsConjVec gExt hExt (pt : E) (u : E) := by
    have hunn := metric_inner_self_nonneg gExt (pt : E) u
    have huSq : gExt.inner (pt : E) u u ≤ L ^ 2 := by
      nlinarith [Real.sq_sqrt hunn, Real.sqrt_nonneg (gExt.inner (pt : E) u u)]
    have hsmallu : K * gExt.inner (pt : E) u u < (Real.pi / 2) ^ 2 := by
      by_cases hK : 0 ≤ K
      · exact (mul_le_mul_of_nonneg_left huSq hK).trans_lt hsmall
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hK) hunn).trans_lt
          (sq_pos_of_pos (div_pos Real.pi_pos (by norm_num)))
    apply extension_launch_not_conj gExt hcomplete hcurv (pt : E) (u : E) hsmallu
    have hfence := extension_launch_fenced g p gExt hcomplete hdom hmetric (pt : E) u
      (by linarith : ‖(pt : E)‖ + Real.sqrt (gExt.inner (pt : E) u u) < B)
    simpa only [MapsTo, Metric.mem_ball, dist_zero_right] using! hfence
  have hbranch : ∃ β : ExponentialInverseBranch gExt hExt (pt : E), (u : E) ∈ β.hom.source := by
    with_unfolding_all
      exact branch_of_not_conj gExt hExt (p := (pt : E)) (u := (u : E)) hnot
  obtain ⟨β, huβ⟩ := hbranch
  have huniq : ∀ v : TangentSpace 𝓘(ℝ, E) (pt : E),
      expMapIntrinsic gExt hExt (pt : E) v = (q : E) →
      Real.sqrt (gExt.inner (pt : E) v v) =
        (riemannianEDist 𝓘(ℝ, E) (pt : E) (q : E)).toReal → v = u := by
    intro v hv hlen
    have hvL : Real.sqrt (gExt.inner (pt : E) v v) < L := by
      rw [hlen]
      exact hdistReal.trans_lt h2aL
    exact intrinsicGeodesic_initial_velocity_eq_of_pullback_extension
      g p gExt hcomplete hdom hmetric hcurv hbudget h2aL hsmall
      (pt : E) (q : E) (v : E) (u : E) hpt hq hvL huL hv
      (minimizingVec_exp gExt hExt (pt : E) (q : E))
  have hmem : ∀ᶠ z in 𝓝 (q : E), (minimizingVec gExt hExt (pt : E) z : E) ∈ β.hom.source :=
    tendsto_minimizingVec_of_unique gExt hExt huniq (β.hom.open_source.mem_nhds huβ)
  have hgerm := Exponential.branchEnergy_min_germ gExt hExt β hmem
  have hgermSub : (fun z : U => branchEnergy gExt β (z : E)) =ᶠ[𝓝 q]
      (fun z : U => (1 / 2 : ℝ) * (riemannianEDistOf gExt (pt : E) (z : E)).toReal ^ 2) := by
    exact hgerm.comp_tendsto (continuous_subtype_val.tendsto q)
  have hbudget0 : ENNReal.ofReal ‖(pt : E)‖ + riemannianEDistOf gExt (pt : E) (q : E) <
      ENNReal.ofReal B := by
    apply (add_le_add (ENNReal.ofReal_le_ofReal hpt) hdist).trans_lt
    rw [← ENNReal.ofReal_add ha (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hed : Continuous (fun z : E => riemannianEDistOf gExt (pt : E) z) := by
    exact (continuous_riemannianEDist_to (I := 𝓘(ℝ, E)) (pt : E)).congr
      (fun _ => Manifold.riemannianEDist_comm)
  have hc : Continuous (fun z : U =>
      ENNReal.ofReal ‖(pt : E)‖ + riemannianEDistOf gExt (pt : E) (z : E)) :=
    continuous_const.add (hed.comp continuous_subtype_val)
  have hnear : ∀ᶠ (z : U) in 𝓝 q,
      ENNReal.ofReal ‖(pt : E)‖ + riemannianEDistOf gExt (pt : E) (z : E) <
        ENNReal.ofReal B := hc.continuousAt (Iio_mem_nhds hbudget0)
  refine ⟨β, huβ, ?_⟩
  filter_upwards [hgermSub, hnear] with z hz hbudgetz
  rw [riemannianEDistOf_eq_of_pullback_extension g p U hloc gExt hball hdom
    (fun z hz => hmetric z hz) pt z hbudgetz]
  exact hz

end Germ

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/NormalCoordinates/Convexity.lean ======
