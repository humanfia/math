-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/DiskVariationCurvature.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauAreaVariationBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/TransportedAreaVariation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ConformalAreaDensity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.PiL2
import Submission.DG.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Geometry.Curvature.Components.RicciIdentity
import Submission.DG.Geometry.Curvature.DiskSectionalDensity
import Submission.DG.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi
import Submission.DG.Geometry.Curvature.Naturality.Pullback.LocalCross
import Submission.DG.Geometry.Curvature.Riemann.SectionalCurvature
import Submission.DG.Geometry.MinimalSurface.Variation.DiskMetricVariation
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.DiskVariationBoundaryFlux
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.DiskBoundaryIntegral
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.PlateauUpperComparisonReduction
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.AreaTransport
import Submission.DG.Geometry.Measure.Area.Manifold
import Submission.DG.Geometry.MinimalSurface.Plateau.ConformalEnergy
import Submission.DG.Geometry.MinimalSurface.Plateau.SmoothExtension

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/DiskVariationCurvature.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M]

variable {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {t : ℝ} {U : ℂ → M} {z : ℂ}

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem diskMapMetricVariationDensity_eq_neg_ricciTrace_of_hasDerivAt
    {Ric : M → E → E → ℝ}
    (h : ∀ X Y : E, HasDerivAt (fun r : ℝ => (G r).inner (U z) X Y)
      (-2 * Ric (U z) X Y) t) :
    diskMapMetricVariationDensity G t U z =
      -(Ric (U z) (diskMapPartial U z 1) (diskMapPartial U z 1) +
        Ric (U z) (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I)) := by
  have h1 := (h (diskMapPartial U z 1) (diskMapPartial U z 1)).deriv
  have h2 := (h (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I)).deriv
  rw [diskMapMetricVariationDensity, h1, h2]
  ring

namespace Curvature

private theorem ricciTensor_smul_smul (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (s : ℝ) (X Y : TangentSpace 𝓘(ℝ, E) x) :
    ricciTensor (I := 𝓘(ℝ, E)) g x (s • X) (s • Y) =
      s * s * ricciTensor (I := 𝓘(ℝ, E)) g x X Y := by
  rw [map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem inner_smul_smul (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (s : ℝ) (X Y : TangentSpace 𝓘(ℝ, E) x) :
    g.inner x (s • X) (s • Y) = s * s * g.inner x X Y := by
  rw [map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul]
  ring

omit [T2Space M] in
private theorem exists_orthonormalBasis_fin_three_of_orthonormal_pair
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (v w : TangentSpace 𝓘(ℝ, E) x)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1) (hvw : g.inner x v w = 0) :
    ∃ B : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E) x),
      B 0 = v ∧ B 1 = w ∧
        ∀ i j : Fin 3, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
  let D := (Tensor0SBundle.tangentMetricData (I := 𝓘(ℝ, E)) g x).metric
  let _ : InnerProductSpace.Core ℝ (TangentSpace 𝓘(ℝ, E) x) := D.toCore
  let _ : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace 𝓘(ℝ, E) x) _ _ _ D.toCore
  let _ : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace 𝓘(ℝ, E) x) _ _ _ D.toCore.toCore
  have hg : ∀ a b : TangentSpace 𝓘(ℝ, E) x, g.inner x a b = Inner.inner ℝ a b := by
    intro a b
    rw [← Tensor0SBundle.TangentMetricData.inner_eq
      (Tensor0SBundle.tangentMetricData (I := 𝓘(ℝ, E)) g x) a b]
    change D.inner a b = Inner.inner ℝ a b
    exact (Tensor0SBundle.MetricFiberData.toCore_inner D a b).symm
  have hcard : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = Fintype.card (Fin 3) := by
    rw [Fintype.card_fin]
    exact hdim
  let vv : Fin 3 → TangentSpace 𝓘(ℝ, E) x := ![v, w, 0]
  let s : Set (Fin 3) := {0, 1}
  have hv0 : vv 0 = v := rfl
  have hv1 : vv 1 = w := rfl
  have hvON : Orthonormal ℝ (s.domRestrict vv) := by
    refine ⟨?_, ?_⟩
    · intro ⟨i, hi⟩
      simp only [Set.domRestrict_apply]
      rcases hi with h | h
      · subst h
        rw [hv0, norm_eq_sqrt_real_inner, ← hg v v, hv, Real.sqrt_one]
      · subst h
        rw [hv1, norm_eq_sqrt_real_inner, ← hg w w, hw, Real.sqrt_one]
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [Set.domRestrict_apply]
      rcases hi with h | h <;> rcases hj with h' | h' <;> subst h <;> subst h'
      · exact absurd rfl hij
      · rw [hv0, hv1, ← hg v w, hvw]
      · rw [hv0, hv1, ← hg w v, g.symm x w v, hvw]
      · exact absurd rfl hij
  obtain ⟨b, hb⟩ :=
    Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) hcard hvON
  refine ⟨b.toBasis, ?_, ?_, ?_⟩
  · have h := hb 0 (by decide)
    rw [hv0] at h
    rw [← h]
    rfl
  · have h := hb 1 (by decide)
    rw [hv1] at h
    rw [← h]
    rfl
  · intro i j
    have h1 : b.toBasis i = b i := rfl
    have h2 : b.toBasis j = b j := rfl
    rw [h1, h2, hg (b i) (b j), b.inner_eq_ite i j]

theorem ricciTensor_add_eq_sectionalCurvature_add_half_metricScalarAt_of_orthonormalBasis
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j : Fin 3, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0) :
    ricciTensor (I := 𝓘(ℝ, E)) g x (basis 0) (basis 0) +
        ricciTensor (I := 𝓘(ℝ, E)) g x (basis 1) (basis 1) =
      sectionalCurvature (I := 𝓘(ℝ, E)) g x (basis 0) (basis 1) +
        metricScalarAt (I := 𝓘(ℝ, E)) g x / 2 := by
  let Rm : TangentSpace 𝓘(ℝ, E) x → TangentSpace 𝓘(ℝ, E) x →
      TangentSpace 𝓘(ℝ, E) x → TangentSpace 𝓘(ℝ, E) x → ℝ :=
    fun X Y Z W => metricRm04StandardAt (I := 𝓘(ℝ, E)) (M := M) g x X Y Z W
  have hinput : ∀ X Y Z W : TangentSpace 𝓘(ℝ, E) x, Rm Y X Z W = -Rm X Y Z W := by
    intro X Y Z W
    simpa [Rm, metricRm04StandardAt_apply, metricRm04_apply] using
      (rm04InputSkewAt_of_leviCivita_realizes (I := 𝓘(ℝ, E)) g
        (metricRm04 (I := 𝓘(ℝ, E)) (M := M) g)
        (metricCurvatureSections (I := 𝓘(ℝ, E)) (M := M) g).rm04Realizes X Y Z W)
  have hpair : ∀ X Y Z W : TangentSpace 𝓘(ℝ, E) x, Rm X Y Z W = Rm Z W X Y := by
    intro X Y Z W
    simpa [Rm, metricRm04StandardAt_apply, metricRm04_apply] using
      (rm04PairSymmAt_of_leviCivita_realizes (I := 𝓘(ℝ, E)) g
        (metricRm04 (I := 𝓘(ℝ, E)) (M := M) g)
        (metricCurvatureSections (I := 𝓘(ℝ, E)) (M := M) g).rm04Realizes X Y Z W)
  have hzero (i : Fin 3) : Rm (basis i) (basis i) (basis i) (basis i) = 0 := by
    have h := hinput (basis i) (basis i) (basis i) (basis i)
    linarith
  have hsec (i j : Fin 3) (hij : i ≠ j) :
      Rm (basis i) (basis j) (basis j) (basis i) =
        sectionalCurvature (I := 𝓘(ℝ, E)) g x (basis i) (basis j) :=
    (sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal (I := 𝓘(ℝ, E)) g x
      (basis i) (basis j) (by simpa using hON i i) (by simpa using hON j j)
      (by simpa [hij] using hON i j)).symm
  have hscal : metricScalarAt (I := 𝓘(ℝ, E)) g x =
      ∑ i : Fin 3, ricciTensor (I := 𝓘(ℝ, E)) g x (basis i) (basis i) :=
    DifferentialGeometry.Geometry.Curvature.metricScalarAt_eq_orthonormal_trace
      (I := 𝓘(ℝ, E)) g x basis hON
  have hdiag (i : Fin 3) : ricciTensor (I := 𝓘(ℝ, E)) g x (basis i) (basis i) =
      ∑ a : Fin 3, Rm (basis a) (basis i) (basis i) (basis a) := by
    have h := ricci_diag_eq_sum_rm04_diag_of_orthonormal (I := 𝓘(ℝ, E)) (M := M)
      (Idx := Fin 3) g basis
      (metricRicci (I := 𝓘(ℝ, E)) (M := M) g)
      (metricRm13 (I := 𝓘(ℝ, E)) (M := M) g)
      (metricRm04 (I := 𝓘(ℝ, E)) (M := M) g)
      (metricCurvatureSections (I := 𝓘(ℝ, E)) (M := M) g).ricciRealizes
      (rm04LowersRm13At_of_realizes (I := 𝓘(ℝ, E)) g (metricCov (I := 𝓘(ℝ, E)) (M := M) g)
        (metricRm13 (I := 𝓘(ℝ, E)) (M := M) g)
        (metricRm04 (I := 𝓘(ℝ, E)) (M := M) g)
        (metricCurvatureSections (I := 𝓘(ℝ, E)) (M := M) g).rm13Realizes
        (metricCurvatureSections (I := 𝓘(ℝ, E)) (M := M) g).rm04Realizes x)
      hON i i
    rw [metricRicci_apply,
      DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor (I := 𝓘(ℝ, E)) g x
        (basis i) (basis i)] at h
    simpa only [metricRm04_apply, metricRm04StandardAt_apply, Rm] using h
  have hR0 : ricciTensor (I := 𝓘(ℝ, E)) g x (basis 0) (basis 0) =
      sectionalCurvature (I := 𝓘(ℝ, E)) g x (basis 0) (basis 1) +
        sectionalCurvature (I := 𝓘(ℝ, E)) g x (basis 0) (basis 2) := by
    rw [hdiag 0, Fin.sum_univ_three, hzero 0, zero_add,
      hpair (basis 1) (basis 0) (basis 0) (basis 1), hpair (basis 2) (basis 0) (basis 0) (basis 2),
      hsec 0 1 (by decide), hsec 0 2 (by decide)]
  have hR1 : ricciTensor (I := 𝓘(ℝ, E)) g x (basis 1) (basis 1) =
      sectionalCurvature (I := 𝓘(ℝ, E)) g x (basis 0) (basis 1) +
        sectionalCurvature (I := 𝓘(ℝ, E)) g x (basis 1) (basis 2) := by
    rw [hdiag 1, Fin.sum_univ_three, hzero 1, hsec 0 1 (by decide),
      ← hpair (basis 1) (basis 2) (basis 2) (basis 1), hsec 1 2 (by decide)]
    ring
  have hR2 : ricciTensor (I := 𝓘(ℝ, E)) g x (basis 2) (basis 2) =
      sectionalCurvature (I := 𝓘(ℝ, E)) g x (basis 0) (basis 2) +
        sectionalCurvature (I := 𝓘(ℝ, E)) g x (basis 1) (basis 2) := by
    rw [hdiag 2, Fin.sum_univ_three, hzero 2, hsec 0 2 (by decide), hsec 1 2 (by decide)]
    ring
  have hsc := hscal
  rw [Fin.sum_univ_three, hR0, hR1, hR2] at hsc
  linarith

theorem ricciTensor_add_eq_sectionalCurvature_add_half_metricScalarAt_of_orthonormal
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (v w : TangentSpace 𝓘(ℝ, E) x)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1) (hvw : g.inner x v w = 0) :
    ricciTensor (I := 𝓘(ℝ, E)) g x v v + ricciTensor (I := 𝓘(ℝ, E)) g x w w =
      sectionalCurvature (I := 𝓘(ℝ, E)) g x v w +
        metricScalarAt (I := 𝓘(ℝ, E)) g x / 2 := by
  obtain ⟨B, hB0, hB1, hBON⟩ :=
    exists_orthonormalBasis_fin_three_of_orthonormal_pair g x hdim v w hv hw hvw
  rw [← hB0, ← hB1]
  exact ricciTensor_add_eq_sectionalCurvature_add_half_metricScalarAt_of_orthonormalBasis
    g x B hBON

private theorem neg_ricciTrace_eq_neg_sectional_and_half_scalar
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (v w : TangentSpace 𝓘(ℝ, E) x)
    (hvw : g.inner x v w = 0) (heq : g.inner x v v = g.inner x w w) :
    -(ricciTensor (I := 𝓘(ℝ, E)) g x v v + ricciTensor (I := 𝓘(ℝ, E)) g x w w) =
      -(sectionalCurvature (I := 𝓘(ℝ, E)) g x v w * g.inner x v v +
        metricScalarAt (I := 𝓘(ℝ, E)) g x * g.inner x v v / 2) := by
  have hnonneg : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · have hv : v = 0 := by
      by_contra hv
      have hp := g.pos x v hv
      rw [← hzero] at hp
      exact absurd hp (lt_irrefl 0)
    have hw : w = 0 := by
      by_contra hw
      have hp := g.pos x w hw
      rw [← heq, ← hzero] at hp
      exact absurd hp (lt_irrefl 0)
    rw [hv, hw]
    simp
  · let c := Real.sqrt (g.inner x v v)
    have hc : c ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
    have hcc : c * c = g.inner x v v := by
      rw [← pow_two, Real.sq_sqrt hpos.le]
    let e1 := c⁻¹ • v
    let e2 := c⁻¹ • w
    have hv_eq : c • e1 = v := by
      rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hw_eq : c • e2 = w := by
      rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    have he1 : g.inner x e1 e1 = 1 := by
      rw [inner_smul_smul, ← hcc]
      field_simp
    have he2 : g.inner x e2 e2 = 1 := by
      rw [inner_smul_smul, ← heq, ← hcc]
      field_simp
    have he12 : g.inner x e1 e2 = 0 := by
      rw [inner_smul_smul, hvw, mul_zero]
    have hpair := ricciTensor_add_eq_sectionalCurvature_add_half_metricScalarAt_of_orthonormal
      g x hdim e1 e2 he1 he2 he12
    have hK : sectionalCurvature (I := 𝓘(ℝ, E)) g x v w =
        sectionalCurvature (I := 𝓘(ℝ, E)) g x e1 e2 := by
      rw [← hv_eq, ← hw_eq]
      exact sectionalCurvature_smul_smul (I := 𝓘(ℝ, E)) g x hc hc e1 e2
    have hRv : ricciTensor (I := 𝓘(ℝ, E)) g x v v =
        g.inner x v v * ricciTensor (I := 𝓘(ℝ, E)) g x e1 e1 := by
      conv_lhs => rw [← hv_eq]
      rw [ricciTensor_smul_smul, hcc]
    have hRw : ricciTensor (I := 𝓘(ℝ, E)) g x w w =
        g.inner x v v * ricciTensor (I := 𝓘(ℝ, E)) g x e2 e2 := by
      conv_lhs => rw [← hw_eq]
      rw [ricciTensor_smul_smul, hcc]
    have hRic : ricciTensor (I := 𝓘(ℝ, E)) g x v v +
          ricciTensor (I := 𝓘(ℝ, E)) g x w w =
        g.inner x v v * (ricciTensor (I := 𝓘(ℝ, E)) g x e1 e1 +
          ricciTensor (I := 𝓘(ℝ, E)) g x e2 e2) := by
      rw [hRv, hRw]
      ring
    rw [hRic, hK, hpair]
    ring

end Curvature

theorem diskMapMetricVariationDensity_eq_neg_sectionalDensity_and_half_scalar_mul
    (hdim : Module.finrank ℝ E = 3)
    (hconf : DiskMapConformalAt (G t) U z)
    (hderiv : ∀ X Y : E, HasDerivAt (fun r : ℝ => (G r).inner (U z) X Y)
      (-2 * ricciTensor (I := 𝓘(ℝ, E)) (G t) (U z) X Y) t) :
    diskMapMetricVariationDensity G t U z =
      -(diskMapSectionalDensity (G t) U z +
        metricScalarAt (I := 𝓘(ℝ, E)) (G t) (U z) *
          diskMapConformalCoefficient (G t) U z / 2) := by
  rw [diskMapMetricVariationDensity_eq_neg_ricciTrace_of_hasDerivAt
    (Ric := fun y X Y => ricciTensor (I := 𝓘(ℝ, E)) (G t) y X Y) hderiv]
  rw [Curvature.neg_ricciTrace_eq_neg_sectional_and_half_scalar (G t) (U z) hdim _ _
    hconf.1 hconf.2]
  rw [diskMapSectionalDensity, diskMapConformalCoefficient]

open DifferentialGeometry.PDE.RicciFlow (SolutionOn IsSolutionOn metricDerivAt) in
theorem diskMapMetricVariationDensity_eq_neg_ricciTrace_of_isSolutionOn
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    (hS : IsSolutionOn (I := 𝓘(ℝ, E)) S)
    (t : RealTimeInterval.RegularTime D) (U : ℂ → M) (z : ℂ) :
    diskMapMetricVariationDensity S.family.metric (t : ℝ) U z =
      -((S.ricciAt (t : ℝ) (U z)) (vec2 (diskMapPartial U z 1) (diskMapPartial U z 1)) +
        (S.ricciAt (t : ℝ) (U z))
          (vec2 (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I))) :=
  diskMapMetricVariationDensity_eq_neg_ricciTrace_of_hasDerivAt
    (Ric := fun y X Y => (S.ricciAt (t : ℝ) y) (vec2 X Y))
    (fun X Y => metricDerivAt (I := 𝓘(ℝ, E)) S hS t (U z) X Y)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/DiskVariationCurvature.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauAreaVariationBound.lean ======
section


noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]

theorem neg_inner_le_sqrt_inner_sub_smul_self_of_inner_eq_zero_and_inner_self_eq_one
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    (W T ν : TangentSpace 𝓘(ℝ, E) p) (a : ℝ)
    (hνT : g.inner p ν T = 0) (hνν : g.inner p ν ν = 1) :
    -(g.inner p W ν) ≤ Real.sqrt (g.inner p (W - a • T) (W - a • T)) := by
  have h := inner_le_sqrt_inner_sub_smul_self_of_inner_eq_zero_and_inner_self_eq_one
    g p (-W) T ν (-a) hνT hνν
  have harg : (-W) - (-a) • T = -(W - a • T) := by
    rw [neg_smul]
    abel
  simpa only [map_neg, neg_apply, harg, neg_neg] using h

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold (𝓘(ℝ, E)) ∞ Q]

theorem SmoothDisk.boundaryCurvatureDensity_sub_boundaryFluxDensity_le
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (gamma : RegularLoop 𝓘(ℝ, E) Q) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop (sigma.map theta))
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U)
    (V : ∀ z : Disk, TangentSpace 𝓘(ℝ, E) (u.map z)) (x : ℝ)
    (hconf : DiskMapConformalAt g U (circleMap 0 1 (2 * Real.pi * x))) :
    u.boundaryCurvatureDensity g gamma sigma htrace x - u.boundaryFluxDensity g V x ≤
      Real.sqrt (g.inner (u.map (diskBoundary (x : Surgery.Topology.Circle)))
        (u.boundaryNormalVelocityError g gamma sigma htrace V x)
        (u.boundaryNormalVelocityError g gamma sigma htrace V x)) * u.boundarySpeed g x := by
  set z : Disk := diskBoundary (x : Surgery.Topology.Circle) with hzdef
  have hz : (z : ℂ) = circleMap 0 1 (2 * Real.pi * x) := by
    have h := diskBoundary_angle (2 * Real.pi * x)
    have hθ : 2 * Real.pi * x / (2 * Real.pi) = x := by field_simp
    rw [hθ] at h
    exact h
  have hconfz : DiskMapConformalAt g U (z : ℂ) := by rw [hz]; exact hconf
  have hpt : U (z : ℂ) = u.map z := hU.1 z
  have hco : (u.inwardConormal g z : E) = (diskMapInwardConormal g U (z : ℂ) : E) :=
    SmoothDisk.inwardConormal_eq_diskMapInwardConormal u g hU z
  rw [← neg_sub (u.boundaryFluxDensity g V x)
    (u.boundaryCurvatureDensity g gamma sigma htrace x)]
  rw [SmoothDisk.boundaryFluxDensity_sub_boundaryCurvatureDensity]
  by_cases hpos : 0 < diskMapConformalCoefficient g U (z : ℂ)
  · have hz1 : ‖(z : ℂ)‖ = 1 := by rw [hz, circleMap]; simp [Complex.norm_exp]
    have hνν : g.inner (u.map z) (u.inwardConormal g z) (u.inwardConormal g z) = 1 := by
      have h := hconfz.inwardConormal_unit hz1 hpos
      rw [← hpt, hco]
      exact h
    have hνT : g.inner (u.map z) (u.inwardConormal g z) (u.boundaryTangent z) = 0 := by
      have hO := hconfz.inwardConormal_orthogonal
      have hT : u.boundaryTangent z =
          (2 * Real.pi : ℝ) • diskMapPartial (E := E) U (z : ℂ) (Complex.I * (z : ℂ)) := by
        rw [SmoothDisk.boundaryTangent, SmoothDisk.differential_eq_diskMapPartial u hU z,
          diskMapPartial]
        exact map_smul _ _ _
      rw [hT, ← hpt, hco,
        g.symm (U (z : ℂ)) (diskMapInwardConormal g U (z : ℂ))
          ((2 * Real.pi : ℝ) • diskMapPartial U (z : ℂ) (Complex.I * (z : ℂ))),
        map_smul, smul_apply, smul_eq_mul, hO, mul_zero]
    have hmain := neg_inner_le_sqrt_inner_sub_smul_self_of_inner_eq_zero_and_inner_self_eq_one
      g (u.map z) (u.boundaryNormalVelocity g gamma sigma htrace V x) (u.boundaryTangent z)
      (u.inwardConormal g z)
      (g.inner (u.map z) (u.boundaryNormalVelocity g gamma sigma htrace V x)
        (u.boundaryTangent z) / g.inner (u.map z) (u.boundaryTangent z)
        (u.boundaryTangent z)) hνT hνν
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right hmain (Real.sqrt_nonneg _)
  · have hz0 : diskMapConformalCoefficient g U (z : ℂ) = 0 :=
      le_antisymm (not_lt.mp hpos) (diskMapConformalCoefficient_nonneg g U (z : ℂ))
    have hsp : u.boundarySpeed g x = 0 := by
      rw [SmoothDisk.boundarySpeed_eq_diskMapConformalCoefficient u g hU x hconf, ← hz, hz0,
        Real.sqrt_zero, mul_zero]
    rw [hsp]
    simp

theorem SmoothDisk.integral_boundaryCurvatureDensity_sub_boundaryFlux_le_areaError
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (gamma : RegularLoop 𝓘(ℝ, E) Q) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop (sigma.map theta))
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U)
    (hconf : ∀ x ∈ Icc (0 : ℝ) 1, DiskMapConformalAt g U (circleMap 0 1 (2 * Real.pi * x)))
    (V : ∀ z : Disk, TangentSpace 𝓘(ℝ, E) (u.map z))
    (hintFlux : IntervalIntegrable (u.boundaryFluxDensity g V) volume (0 : ℝ) 1)
    (hintCurv : IntervalIntegrable (u.boundaryCurvatureDensity g gamma sigma htrace)
      volume (0 : ℝ) 1)
    (hintError : IntervalIntegrable (fun x => Real.sqrt
      (g.inner (u.map (diskBoundary (x : Surgery.Topology.Circle)))
        (u.boundaryNormalVelocityError g gamma sigma htrace V x)
        (u.boundaryNormalVelocityError g gamma sigma htrace V x)) * u.boundarySpeed g x)
      volume (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, u.boundaryCurvatureDensity g gamma sigma htrace x) -
        u.boundaryFlux g V ≤ u.boundaryAreaError g gamma sigma htrace V := by
  rw [SmoothDisk.boundaryFlux, ← intervalIntegral.integral_sub hintCurv hintFlux,
    SmoothDisk.boundaryAreaError]
  exact intervalIntegral.integral_mono_on (by norm_num) (hintCurv.sub hintFlux) hintError
    (fun x hx => SmoothDisk.boundaryCurvatureDensity_sub_boundaryFluxDensity_le
      u g gamma sigma htrace hU V x (hconf x hx))

theorem variation_le_of_curvatureFlux {B C D F Err S A Mv : ℝ}
    (hMv : Mv = -2 * B - C) (hcurv : 2 * Real.pi ≤ B + D)
    (hflux : -Err ≤ F - D) (hscal : S * A ≤ C) :
    (1 / 2 : ℝ) * Mv - F ≤ -2 * Real.pi - S * A / 2 + Err := by
  rw [hMv]
  linarith

theorem not_variation_le_of_curvatureFlux_of_reversed_flux :
    ¬ (∀ B C D F Err S A Mv : ℝ, Mv = -2 * B - C → 2 * Real.pi ≤ B + D →
      F - D ≤ Err → S * A ≤ C →
      (1 / 2 : ℝ) * Mv - F ≤ -2 * Real.pi - S * A / 2 + Err) := by
  intro h
  have hc := h (-1) 1 (2 * Real.pi + 1) 0 0 1 1 1 (by norm_num)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by norm_num)
  linarith [Real.pi_pos]


theorem SmoothDisk.transportedAreaVariation_le
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (gamma : RegularLoop 𝓘(ℝ, E) Q) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop (sigma.map theta))
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U)
    (hconf : ∀ x ∈ Icc (0 : ℝ) 1, DiskMapConformalAt g U (circleMap 0 1 (2 * Real.pi * x)))
    (V : ∀ z : Disk, TangentSpace 𝓘(ℝ, E) (u.map z))
    (hintFlux : IntervalIntegrable (u.boundaryFluxDensity g V) volume (0 : ℝ) 1)
    (hintCurv : IntervalIntegrable (u.boundaryCurvatureDensity g gamma sigma htrace)
      volume (0 : ℝ) 1)
    (hintError : IntervalIntegrable (fun x => Real.sqrt
      (g.inner (u.map (diskBoundary (x : Surgery.Topology.Circle)))
        (u.boundaryNormalVelocityError g gamma sigma htrace V x)
        (u.boundaryNormalVelocityError g gamma sigma htrace V x)) * u.boundarySpeed g x)
      volume (0 : ℝ) 1)
    (C S Mv : ℝ)
    (hMv : Mv = -2 *
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskExtension (u.sectionalDensity g) z) - C)
    (hcurv : 2 * Real.pi ≤
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskExtension (u.sectionalDensity g) z) +
        ∫ x in (0 : ℝ)..1, u.boundaryCurvatureDensity g gamma sigma htrace x)
    (hscal : S * diskArea g u.map ≤ C) :
    (1 / 2 : ℝ) * Mv - u.boundaryFlux g V ≤
      -2 * Real.pi - S * diskArea g u.map / 2 +
        u.boundaryAreaError g gamma sigma htrace V := by
  have hflux := SmoothDisk.integral_boundaryCurvatureDensity_sub_boundaryFlux_le_areaError
    u g gamma sigma htrace hU hconf V hintFlux hintCurv hintError
  have hflux' : -u.boundaryAreaError g gamma sigma htrace V ≤
      u.boundaryFlux g V -
        ∫ x in (0 : ℝ)..1, u.boundaryCurvatureDensity g gamma sigma htrace x := by
    linarith
  exact variation_le_of_curvatureFlux hMv hcurv hflux' hscal

theorem exists_variation_le_of_curvatureFlux_tight :
    ∃ B C D F Err S A Mv : ℝ, Mv = -2 * B - C ∧ 2 * Real.pi ≤ B + D ∧
      -Err ≤ F - D ∧ S * A ≤ C ∧
      (1 / 2 : ℝ) * Mv - F = -2 * Real.pi - S * A / 2 + Err :=
  ⟨0, 0, 2 * Real.pi, 2 * Real.pi, 0, 0, 1, 0, by norm_num, by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], by norm_num, by ring⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauAreaVariationBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/TransportedAreaVariation.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [FiniteDimensional ℝ E] in
theorem SmoothDisk.conformalFactor_nonneg (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (z : Disk) : 0 ≤ u.conformalFactor g z := by
  rw [SmoothDisk.conformalFactor]
  by_cases h : u.differential z 1 = 0
  · rw [h]
    simp
  · exact (g.pos (u.map z) (u.differential z 1) h).le

omit [FiniteDimensional ℝ E] in
theorem SmoothDisk.conformalFactor_eq_diskMapConformalCoefficient
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U) (z : Disk) :
    u.conformalFactor g z = diskMapConformalCoefficient g U (z : ℂ) := by
  unfold SmoothDisk.conformalFactor diskMapConformalCoefficient
  rw [← hU.1 z, SmoothDisk.differential_eq_diskMapPartial u hU z 1]

theorem SmoothDisk.sectionalDensity_eq_diskMapSectionalDensity
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U) (z : Disk) :
    u.sectionalDensity g z = diskMapSectionalDensity g U (z : ℂ) := by
  have hcoef := SmoothDisk.conformalFactor_eq_diskMapConformalCoefficient u g hU z
  have hd1 := SmoothDisk.differential_eq_diskMapPartial u hU z 1
  have hdI := SmoothDisk.differential_eq_diskMapPartial u hU z Complex.I
  unfold SmoothDisk.sectionalDensity diskMapSectionalDensity
  by_cases h : 0 < u.conformalFactor g z
  · rw [ite_eq_left h, ← hcoef, ← hU.1 z, ← hd1, ← hdI]
  · rw [ite_eq_right h]
    have h0 : u.conformalFactor g z = 0 :=
      le_antisymm (not_lt.mp h) (SmoothDisk.conformalFactor_nonneg u g z)
    rw [← hcoef, h0, mul_zero]

end Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [T2Space Q] [CompactSpace Q]

omit [CompactSpace Q] in
theorem SmoothDisk.metricVariationDensity_eq_neg_two_mul_sectionalDensity_sub_scalar_mul
    (hdim : Module.finrank ℝ E = 3)
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Q} {J : Set ℝ} {t : ℝ} (ht : J ∈ 𝓝 t)
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U)
    (hderiv : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ X Y : E,
      HasDerivAt (fun r : ℝ => (G r).inner (U z) X Y)
        (-2 * ricciTensor (I := 𝓘(ℝ, E)) (G t) (U z) X Y) t)
    (hconf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt (G t) U z) :
    ∀ z : Disk,
      u.metricVariationDensity G J t z =
        -(2 * u.sectionalDensity (G t) z +
          metricScalarAt (I := 𝓘(ℝ, E)) (G t) (u.map z) * u.conformalFactor (G t) z) := by
  intro z
  have hz : (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := z.property
  have hd1 : derivWithin (fun r : ℝ =>
        (G r).inner (u.map z) (u.differential z 1) (u.differential z 1)) J t =
      deriv (fun r : ℝ => (G r).inner (U (z : ℂ))
        (diskMapPartial U (z : ℂ) 1) (diskMapPartial U (z : ℂ) 1)) t := by
    rw [derivWithin_of_mem_nhds ht]
    congr 1
    funext r
    rw [← hU.1 z, SmoothDisk.differential_eq_diskMapPartial u hU z 1]
  have hd2 : derivWithin (fun r : ℝ =>
        (G r).inner (u.map z) (u.differential z Complex.I) (u.differential z Complex.I)) J t =
      deriv (fun r : ℝ => (G r).inner (U (z : ℂ))
        (diskMapPartial U (z : ℂ) Complex.I) (diskMapPartial U (z : ℂ) Complex.I)) t := by
    rw [derivWithin_of_mem_nhds ht]
    congr 1
    funext r
    rw [← hU.1 z, SmoothDisk.differential_eq_diskMapPartial u hU z Complex.I]
  have hmain := diskMapMetricVariationDensity_eq_neg_sectionalDensity_and_half_scalar_mul
    (E := E) (M := Q) hdim (hconf z hz) (hderiv z hz)
  rw [diskMapMetricVariationDensity, ← hd1, ← hd2] at hmain
  have hsum : derivWithin (fun r : ℝ =>
        (G r).inner (u.map z) (u.differential z 1) (u.differential z 1)) J t +
      derivWithin (fun r : ℝ =>
        (G r).inner (u.map z) (u.differential z Complex.I) (u.differential z Complex.I)) J t =
      -(2 * u.sectionalDensity (G t) z +
        metricScalarAt (I := 𝓘(ℝ, E)) (G t) (u.map z) * u.conformalFactor (G t) z) := by
    rw [← SmoothDisk.sectionalDensity_eq_diskMapSectionalDensity u (G t) hU z,
      ← SmoothDisk.conformalFactor_eq_diskMapConformalCoefficient u (G t) hU z,
      hU.1 z] at hmain
    linarith
  rw [SmoothDisk.metricVariationDensity]
  by_cases hpos : 0 < u.conformalFactor (G t) z
  · rw [ite_eq_left hpos]
    exact hsum
  · rw [ite_eq_right hpos]
    have h0 : u.conformalFactor (G t) z = 0 :=
      le_antisymm (not_lt.mp hpos) (SmoothDisk.conformalFactor_nonneg u (G t) z)
    unfold SmoothDisk.sectionalDensity
    rw [ite_eq_right hpos, h0, mul_zero, mul_zero, add_zero, neg_zero]

omit [CompactSpace Q] in
theorem SmoothDisk.integral_metricVariationDensity_eq_neg_two_mul_sectionalDensity_sub_scalar
    (hdim : Module.finrank ℝ E = 3)
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Q} {J : Set ℝ} {t : ℝ} (ht : J ∈ 𝓝 t)
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U)
    (hderiv : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ X Y : E,
      HasDerivAt (fun r : ℝ => (G r).inner (U z) X Y)
        (-2 * ricciTensor (I := 𝓘(ℝ, E)) (G t) (U z) X Y) t)
    (hconf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt (G t) U z)
    (hintSectional : IntegrableOn (diskExtension (u.sectionalDensity (G t)))
      (Metric.closedBall (0 : ℂ) 1))
    (hintScalar : IntegrableOn (diskExtension (fun z : Disk =>
      metricScalarAt (I := 𝓘(ℝ, E)) (G t) (u.map z) * u.conformalFactor (G t) z))
      (Metric.closedBall (0 : ℂ) 1)) :
    (∫ z in Metric.closedBall (0 : ℂ) 1,
        diskExtension (u.metricVariationDensity G J t) z) =
      -2 * (∫ z in Metric.closedBall (0 : ℂ) 1,
          diskExtension (u.sectionalDensity (G t)) z) -
        (∫ z in Metric.closedBall (0 : ℂ) 1,
          diskExtension (fun z : Disk =>
            metricScalarAt (I := 𝓘(ℝ, E)) (G t) (u.map z) *
              u.conformalFactor (G t) z) z) := by
  have hpt := SmoothDisk.metricVariationDensity_eq_neg_two_mul_sectionalDensity_sub_scalar_mul
    hdim u ht hU hderiv hconf
  have hae : (fun z => diskExtension (u.metricVariationDensity G J t) z) =ᵐ[
      volume.restrict (Metric.closedBall (0 : ℂ) 1)]
      (fun z => -(2 * diskExtension (u.sectionalDensity (G t)) z +
        diskExtension (fun w : Disk => metricScalarAt (I := 𝓘(ℝ, E)) (G t) (u.map w) *
          u.conformalFactor (G t) w) z)) := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    rw [show diskExtension (u.metricVariationDensity G J t) z =
        u.metricVariationDensity G J t ⟨z, hz⟩ from dite_eq_left hz,
      show diskExtension (u.sectionalDensity (G t)) z =
        u.sectionalDensity (G t) ⟨z, hz⟩ from dite_eq_left hz,
      show diskExtension (fun w : Disk => metricScalarAt (I := 𝓘(ℝ, E)) (G t) (u.map w) *
          u.conformalFactor (G t) w) z =
        metricScalarAt (I := 𝓘(ℝ, E)) (G t) (u.map ⟨z, hz⟩) *
          u.conformalFactor (G t) ⟨z, hz⟩ from dite_eq_left hz]
    exact hpt ⟨z, hz⟩
  rw [integral_congr_ae hae]
  have h2 : IntegrableOn (fun z => 2 * diskExtension (u.sectionalDensity (G t)) z)
      (Metric.closedBall (0 : ℂ) 1) := hintSectional.const_mul 2
  rw [integral_neg, integral_add h2 hintScalar, integral_const_mul]
  ring

section ScalarMinimum

variable [SigmaCompactSpace Q] [Nonempty Q]
  {F : SolutionFamily (I := 𝓘(ℝ, E)) (M := Q)} {t : ℝ}

omit [T2Space Q] [CompactSpace Q] [SigmaCompactSpace Q] [Nonempty Q] in
theorem scalarMinimum_le_scalar (hbdd : BddBelow (Set.range (F.scalar t))) (x : Q) :
    CurveShortening.scalarMinimum F t ≤ F.scalar t x :=
  csInf_le hbdd (Set.mem_range_self x)

omit [T2Space Q] [CompactSpace Q] [SigmaCompactSpace Q] [Nonempty Q] in
theorem scalarMinimum_mul_diskArea_le_integral_scalar_mul
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (hbdd : BddBelow (Set.range (F.scalar t)))
    (hintA : IntegrableOn (diskExtension (u.conformalFactor (F.metric t)))
      (Metric.closedBall (0 : ℂ) 1))
    (harea : (∫ z in Metric.closedBall (0 : ℂ) 1,
        diskExtension (u.conformalFactor (F.metric t)) z) = diskArea (F.metric t) u.map)
    (hintScalar : IntegrableOn (diskExtension (fun z : Disk =>
      metricScalarAt (I := 𝓘(ℝ, E)) (F.metric t) (u.map z) *
        u.conformalFactor (F.metric t) z)) (Metric.closedBall (0 : ℂ) 1)) :
    CurveShortening.scalarMinimum F t * diskArea (F.metric t) u.map ≤
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskExtension (fun z : Disk =>
        metricScalarAt (I := 𝓘(ℝ, E)) (F.metric t) (u.map z) *
          u.conformalFactor (F.metric t) z) z) := by
  have hpt (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
      CurveShortening.scalarMinimum F t *
        diskExtension (u.conformalFactor (F.metric t)) z ≤
      diskExtension (fun w : Disk => metricScalarAt (I := 𝓘(ℝ, E)) (F.metric t)
        (u.map w) * u.conformalFactor (F.metric t) w) z := by
    rw [show diskExtension (u.conformalFactor (F.metric t)) z =
        u.conformalFactor (F.metric t) ⟨z, hz⟩ from dite_eq_left hz,
      show diskExtension (fun w : Disk => metricScalarAt (I := 𝓘(ℝ, E)) (F.metric t)
          (u.map w) * u.conformalFactor (F.metric t) w) z =
        metricScalarAt (I := 𝓘(ℝ, E)) (F.metric t) (u.map ⟨z, hz⟩) *
          u.conformalFactor (F.metric t) ⟨z, hz⟩ from dite_eq_left hz]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [SolutionFamily.scalar] using
        scalarMinimum_le_scalar (F := F) hbdd (u.map ⟨z, hz⟩))
      (SmoothDisk.conformalFactor_nonneg u (F.metric t) ⟨z, hz⟩)
  have h2 : IntegrableOn (fun z => CurveShortening.scalarMinimum F t *
      diskExtension (u.conformalFactor (F.metric t)) z) (Metric.closedBall (0 : ℂ) 1) :=
    hintA.const_mul _
  calc CurveShortening.scalarMinimum F t * diskArea (F.metric t) u.map
      = CurveShortening.scalarMinimum F t *
          (∫ z in Metric.closedBall (0 : ℂ) 1,
            diskExtension (u.conformalFactor (F.metric t)) z) := by rw [harea]
    _ = ∫ z in Metric.closedBall (0 : ℂ) 1, CurveShortening.scalarMinimum F t *
          diskExtension (u.conformalFactor (F.metric t)) z :=
        (integral_const_mul _ _).symm
    _ ≤ _ := integral_mono_ae h2 hintScalar (by
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      exact hpt z hz)

end ScalarMinimum

section ConformalAreaDensity

omit [FiniteDimensional ℝ E] [T2Space Q] [CompactSpace Q] in
def SmoothDisk.HasConformalAreaDensity (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) : Prop :=
  IntegrableOn (diskExtension (u.conformalFactor g)) (Metric.closedBall (0 : ℂ) 1) ∧
    (∫ z in Metric.closedBall (0 : ℂ) 1, diskExtension (u.conformalFactor g) z) =
      diskArea g u.map

omit [FiniteDimensional ℝ E] [T2Space Q] [CompactSpace Q] in
theorem SmoothDisk.hasConformalAreaDensity_const (q : Q)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) :
    (SmoothDisk.const (I := 𝓘(ℝ, E)) (Q := Q) q).HasConformalAreaDensity g := by
  have hU : SmoothDiskExtension (E := E)
      (SmoothDisk.const (I := 𝓘(ℝ, E)) (Q := Q) q).map (fun _ : ℂ => q) := by
    refine ⟨fun z => rfl, Set.univ, isOpen_univ, fun z _ => Set.mem_univ z, ?_⟩
    exact contMDiffOn_const
  have hmap : diskExtension (⇑(SmoothDisk.const (I := 𝓘(ℝ, E)) (Q := Q) q).map) =
      fun _ => q := by
    funext w
    rw [diskExtension]
    split_ifs <;> rfl
  have hzero (z : Disk) :
      (SmoothDisk.const (I := 𝓘(ℝ, E)) (Q := Q) q).conformalFactor g z = 0 := by
    rw [SmoothDisk.conformalFactor]
    have hd : (SmoothDisk.const (I := 𝓘(ℝ, E)) (Q := Q) q).differential z 1 = 0 := by
      rw [SmoothDisk.differential, hmap]
      exact congrArg (fun (L : ℂ →L[ℝ] TangentSpace 𝓘(ℝ, E) q) => L (1 : ℂ))
        (mfderivWithin_const (𝕜 := ℝ) (I := 𝓘(ℝ, ℂ)) (M := ℂ)
          (I' := 𝓘(ℝ, E)) (M' := Q) (s := Metric.closedBall (0 : ℂ) 1)
          (x := (z : ℂ)) (c := q))
    rw [hd]
    simp
  have hfun : (fun z : ℂ => diskExtension (fun w : Disk =>
      (SmoothDisk.const (I := 𝓘(ℝ, E)) (Q := Q) q).conformalFactor g w) z) =
      fun _ => (0 : ℝ) := by
    funext z
    rw [diskExtension]
    split_ifs with hz
    · exact hzero ⟨z, hz⟩
    · exact hzero diskCenter
  have hmap2 : (⇑(SmoothDisk.const (I := 𝓘(ℝ, E)) (Q := Q) q).map : Disk → Q) =
      fun _ => q := rfl
  refine ⟨?_, ?_⟩
  · have hInt : IntegrableOn (fun z : ℂ => diskExtension (fun w : Disk =>
        (SmoothDisk.const (I := 𝓘(ℝ, E)) (Q := Q) q).conformalFactor g w) z)
        (Metric.closedBall (0 : ℂ) 1) := by
      rw [hfun]
      exact integrableOn_zero
    exact hInt
  · rw [integral_congr_ae (Filter.EventuallyEq.of_eq hfun), integral_zero, hmap2, diskArea_const]

end ConformalAreaDensity

section Assembly

variable [SigmaCompactSpace Q] [Nonempty Q]

omit [CompactSpace Q] [SigmaCompactSpace Q] [Nonempty Q] in
theorem SmoothDisk.transportedAreaVariation_le_of_metricDerivative
    (hdim : Module.finrank ℝ E = 3)
    (F : SolutionFamily (I := 𝓘(ℝ, E)) (M := Q))
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) {J : Set ℝ} {t : ℝ} (ht : J ∈ 𝓝 t)
    (gamma : RegularLoop 𝓘(ℝ, E) Q) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop (sigma.map theta))
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U)
    (hderiv : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ X Y : E,
      HasDerivAt (fun r : ℝ => (F.metric r).inner (U z) X Y)
        (-2 * ricciTensor (I := 𝓘(ℝ, E)) (F.metric t) (U z) X Y) t)
    (hconf : ∀ x ∈ Icc (0 : ℝ) 1,
      DiskMapConformalAt (F.metric t) U (circleMap 0 1 (2 * Real.pi * x)))
    (hconfBall : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt (F.metric t) U z)
    (V : ∀ z : Disk, TangentSpace 𝓘(ℝ, E) (u.map z))
    (hintFlux : IntervalIntegrable (u.boundaryFluxDensity (F.metric t) V) volume (0 : ℝ) 1)
    (hintCurv : IntervalIntegrable
      (u.boundaryCurvatureDensity (F.metric t) gamma sigma htrace) volume (0 : ℝ) 1)
    (hintError : IntervalIntegrable (fun x : ℝ => Real.sqrt
      ((F.metric t).inner (u.map (diskBoundary (x : Surgery.Topology.Circle)))
        (u.boundaryNormalVelocityError (F.metric t) gamma sigma htrace V x)
        (u.boundaryNormalVelocityError (F.metric t) gamma sigma htrace V x)) *
        u.boundarySpeed (F.metric t) x) volume (0 : ℝ) 1)
    (hintSectional : IntegrableOn (diskExtension (u.sectionalDensity (F.metric t)))
      (Metric.closedBall (0 : ℂ) 1))
    (hintScalar : IntegrableOn (diskExtension (fun z : Disk =>
      metricScalarAt (I := 𝓘(ℝ, E)) (F.metric t) (u.map z) *
        u.conformalFactor (F.metric t) z)) (Metric.closedBall (0 : ℂ) 1))
    (hbdd : BddBelow (Set.range (F.scalar t)))
    (hintArea : IntegrableOn (diskExtension (u.conformalFactor (F.metric t)))
      (Metric.closedBall (0 : ℂ) 1))
    (harea : (∫ z in Metric.closedBall (0 : ℂ) 1,
        diskExtension (u.conformalFactor (F.metric t)) z) = diskArea (F.metric t) u.map)
    (hcurv : 2 * Real.pi ≤
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskExtension (u.sectionalDensity (F.metric t)) z) +
        ∫ x in (0 : ℝ)..1, u.boundaryCurvatureDensity (F.metric t) gamma sigma htrace x) :
    (1 / 2 : ℝ) * (∫ z in Metric.closedBall (0 : ℂ) 1,
        diskExtension (u.metricVariationDensity F.metric J t) z) -
        u.boundaryFlux (F.metric t) V ≤
      -2 * Real.pi -
        CurveShortening.scalarMinimum F t * diskArea (F.metric t) u.map / 2 +
        u.boundaryAreaError (F.metric t) gamma sigma htrace V := by
  have hMv := SmoothDisk.integral_metricVariationDensity_eq_neg_two_mul_sectionalDensity_sub_scalar
    (Q := Q) hdim u ht hU hderiv hconfBall hintSectional hintScalar
  have hscal := scalarMinimum_mul_diskArea_le_integral_scalar_mul (F := F) u hbdd
    hintArea harea hintScalar
  exact SmoothDisk.transportedAreaVariation_le u (F.metric t) gamma sigma htrace hU hconf V
    hintFlux hintCurv hintError
    (∫ z in Metric.closedBall (0 : ℂ) 1, diskExtension (fun z : Disk =>
      metricScalarAt (I := 𝓘(ℝ, E)) (F.metric t) (u.map z) *
        u.conformalFactor (F.metric t) z) z)
    (CurveShortening.scalarMinimum F t)
    (∫ z in Metric.closedBall (0 : ℂ) 1,
      diskExtension (u.metricVariationDensity F.metric J t) z)
    hMv hcurv hscal

end Assembly

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/TransportedAreaVariation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ConformalAreaDensity.lean ======
section


section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature (ricciTensor metricScalarAt)

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem SmoothDiskExtension.eqOn_diskExtension {u : C(Disk, Q)} {U : ℂ → Q}
    (hU : SmoothDiskExtension (E := E) u U) :
    EqOn (diskExtension u) U (Metric.closedBall (0 : ℂ) 1) := fun w hw =>
  (diskExtension_coe u ⟨w, hw⟩).trans (hU.1 ⟨w, hw⟩).symm

theorem diskJacobian_eq_diskExtension_conformalFactor (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) {U : ℂ → Q}
    (hU : SmoothDiskExtension (E := E) u.map U)
    (hball : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g U z) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diskJacobian g u.map z = diskExtension (u.conformalFactor g) z := by
  have hzcb : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz
  have h1 : diskJacobian g u.map z =
      parametricJacobian g U (Metric.closedBall (0 : ℂ) 1) z := by
    simp only [diskJacobian]
    exact parametricJacobian_congr_on g (SmoothDiskExtension.eqOn_diskExtension hU) hzcb
  refine h1.trans ((parametricJacobian_eq_riemannianAreaDensity g U z hz).trans ?_)
  calc riemannianAreaDensity g U z
      = diskMapEnergyDensity g U z := (hball z hz).areaDensity_eq_energy
    _ = diskMapConformalCoefficient g U z := (hball z hz).coefficient_eq_energy.symm
    _ = u.conformalFactor g ⟨z, hzcb⟩ :=
        (SmoothDisk.conformalFactor_eq_diskMapConformalCoefficient u g hU ⟨z, hzcb⟩).symm
    _ = diskExtension (u.conformalFactor g) z :=
        (diskExtension_coe (u.conformalFactor g) ⟨z, hzcb⟩).symm

theorem diskExtension_conformalFactor_ae_eq_riemannianAreaDensity
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U)
    (hball : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g U z) :
    (fun z => diskExtension (u.conformalFactor g) z) =ᵐ[volume.restrict
      (Metric.closedBall (0 : ℂ) 1)] fun z => riemannianAreaDensity g U z := by
  filter_upwards [ae_disk_interior] with z hz
  refine (diskJacobian_eq_diskExtension_conformalFactor u g hU hball hz).symm.trans ?_
  simp only [diskJacobian]
  refine (parametricJacobian_congr_on g (SmoothDiskExtension.eqOn_diskExtension hU)
    (Metric.ball_subset_closedBall hz)).trans (parametricJacobian_eq_riemannianAreaDensity g U z hz)

theorem integrableOn_diskExtension_conformalFactor (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) {U : ℂ → Q}
    (hU : SmoothDiskExtension (E := E) u.map U)
    (hball : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g U z) :
    IntegrableOn (diskExtension (u.conformalFactor g)) (Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨heq, N, hN, hDN, hUN⟩ := hU
  refine (integrableOn_riemannianAreaDensity_of_contMDiffOn g hN (hUN.of_le (by norm_num))
    (isCompact_closedBall (0 : ℂ) 1) hDN).congr_fun_ae ?_
  exact (diskExtension_conformalFactor_ae_eq_riemannianAreaDensity u g ⟨heq, N, hN, hDN, hUN⟩
    hball).symm

theorem integral_diskExtension_conformalFactor_eq_diskArea
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q}
    (hU : SmoothDiskExtension (E := E) u.map U)
    (hball : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g U z) :
    (∫ z in Metric.closedBall (0 : ℂ) 1, diskExtension (u.conformalFactor g) z) =
      diskArea g u.map := by
  rw [diskArea]
  refine (integral_congr_ae ?_).symm
  filter_upwards [ae_disk_interior] with z hz
  exact diskJacobian_eq_diskExtension_conformalFactor u g hU hball hz

theorem SmoothDisk.hasConformalAreaDensity (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) {U : ℂ → Q}
    (hU : SmoothDiskExtension (E := E) u.map U)
    (hball : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g U z) :
    u.HasConformalAreaDensity g :=
  ⟨integrableOn_diskExtension_conformalFactor u g hU hball,
    integral_diskExtension_conformalFactor_eq_diskArea u g hU hball⟩

section Curvature

variable [FiniteDimensional ℝ E] [T2Space Q] [CompactSpace Q]

theorem SmoothDisk.transportedAreaVariation_le_of_isConformal_isHarmonic
    (hdim : Module.finrank ℝ E = 3)
    (F : SolutionFamily (I := 𝓘(ℝ, E)) (M := Q))
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) {J : Set ℝ} {t : ℝ} (ht : J ∈ 𝓝 t)
    (gamma : RegularLoop 𝓘(ℝ, E) Q) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma (sigma.map theta))
    (hnonconstant : ¬ ∃ q : Q, ∀ z : Disk, u.map z = q)
    (hconformal : u.IsConformal (F.metric t)) (hharmonic : u.IsHarmonic (F.metric t))
    (hgamma : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (loopLift gamma.toContinuousLoop))
    (himm : ∀ x, loopVelocity (I := 𝓘(ℝ, E)) gamma.toContinuousLoop x ≠ 0)
    (hderiv : ∀ z : Disk, ∀ X Y : E,
      HasDerivAt (fun r : ℝ => (F.metric r).inner (u.map z) X Y)
        (-2 * ricciTensor (I := 𝓘(ℝ, E)) (F.metric t) (u.map z) X Y) t)
    (V : ∀ z : Disk, TangentSpace 𝓘(ℝ, E) (u.map z))
    (hintFlux : IntervalIntegrable (u.boundaryFluxDensity (F.metric t) V) volume (0 : ℝ) 1)
    (hintError : IntervalIntegrable (fun x : ℝ => Real.sqrt
      ((F.metric t).inner (u.map (diskBoundary (x : Surgery.Topology.Circle)))
        (u.boundaryNormalVelocityError (F.metric t) gamma sigma htrace V x)
        (u.boundaryNormalVelocityError (F.metric t) gamma sigma htrace V x)) *
        u.boundarySpeed (F.metric t) x) volume (0 : ℝ) 1)
    (hintScalar : IntegrableOn (diskExtension (fun z : Disk =>
      metricScalarAt (I := 𝓘(ℝ, E)) (F.metric t) (u.map z) *
        u.conformalFactor (F.metric t) z)) (Metric.closedBall (0 : ℂ) 1))
    (hbdd : BddBelow (Set.range (F.scalar t))) :
    (1 / 2 : ℝ) * (∫ z in Metric.closedBall (0 : ℂ) 1,
        diskExtension (u.metricVariationDensity F.metric J t) z) -
        u.boundaryFlux (F.metric t) V ≤
      -2 * Real.pi -
        CurveShortening.scalarMinimum F t * diskArea (F.metric t) u.map / 2 +
        u.boundaryAreaError (F.metric t) gamma sigma htrace V := by
  obtain ⟨U, hU⟩ := SmoothDisk.exists_smoothDiskExtension u
  have hconfBall : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt (F.metric t) U z :=
    (SmoothDisk.isConformal_iff_diskMapConformalAt u (F.metric t) hU).mp hconformal
  have hdensity := SmoothDisk.hasConformalAreaDensity u (F.metric t) hU
    fun z hz => hconfBall z (Metric.ball_subset_closedBall hz)
  have hcurv := SmoothDisk.curvature_inequality_standardModel (F.metric t) u hnonconstant
    hconformal hharmonic gamma hgamma himm sigma htrace
  have hderivU : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ X Y : E,
      HasDerivAt (fun r : ℝ => (F.metric r).inner (U z) X Y)
        (-2 * ricciTensor (I := 𝓘(ℝ, E)) (F.metric t) (U z) X Y) t :=
    fun z hz X Y => by
      rw [show U z = u.map ⟨z, hz⟩ from hU.1 ⟨z, hz⟩]
      exact hderiv ⟨z, hz⟩ X Y
  exact SmoothDisk.transportedAreaVariation_le_of_metricDerivative hdim F u ht gamma sigma htrace
    hU hderivU (fun x _ => hconfBall _ (circleMap_mem_closedBall 0 (by norm_num) _)) hconfBall V
    hintFlux hcurv.2.1 hintError hcurv.1 hintScalar hbdd hdensity.1 hdensity.2 hcurv.2.2

end Curvature

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width

end

end

section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [T2Space Q] [CompactSpace Q]

theorem SmoothDisk.transportedAreaVariation_le_of_isConformal_isHarmonic_of_uniqueDiffWithinAt
    (hdim : Module.finrank ℝ E = 3)
    (F : SolutionFamily (I := 𝓘(ℝ, E)) (M := Q))
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) {J : Set ℝ} {t : ℝ} (hJ : UniqueDiffWithinAt ℝ J t)
    (gamma : RegularLoop 𝓘(ℝ, E) Q) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma (sigma.map theta))
    (hnonconstant : ¬ ∃ q : Q, ∀ z : Disk, u.map z = q)
    (hconformal : u.IsConformal (F.metric t)) (hharmonic : u.IsHarmonic (F.metric t))
    (hgamma : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (loopLift gamma.toContinuousLoop))
    (himm : ∀ x, loopVelocity (I := 𝓘(ℝ, E)) gamma.toContinuousLoop x ≠ 0)
    (hderiv : ∀ z : Disk, ∀ X Y : E,
      HasDerivAt (fun r : ℝ => (F.metric r).inner (u.map z) X Y)
        (-2 * ricciTensor (I := 𝓘(ℝ, E)) (F.metric t) (u.map z) X Y) t)
    (V : ∀ z : Disk, TangentSpace 𝓘(ℝ, E) (u.map z))
    (hintFlux : IntervalIntegrable (u.boundaryFluxDensity (F.metric t) V) volume (0 : ℝ) 1)
    (hintError : IntervalIntegrable (fun x : ℝ => Real.sqrt
      ((F.metric t).inner (u.map (diskBoundary (x : Surgery.Topology.Circle)))
        (u.boundaryNormalVelocityError (F.metric t) gamma sigma htrace V x)
        (u.boundaryNormalVelocityError (F.metric t) gamma sigma htrace V x)) *
        u.boundarySpeed (F.metric t) x) volume (0 : ℝ) 1)
    (hintScalar : IntegrableOn (diskExtension (fun z : Disk =>
      metricScalarAt (I := 𝓘(ℝ, E)) (F.metric t) (u.map z) *
        u.conformalFactor (F.metric t) z)) (Metric.closedBall (0 : ℂ) 1))
    (hbdd : BddBelow (Set.range (F.scalar t))) :
    (1 / 2 : ℝ) * (∫ z in Metric.closedBall (0 : ℂ) 1,
        diskExtension (u.metricVariationDensity F.metric J t) z) -
        u.boundaryFlux (F.metric t) V ≤
      -2 * Real.pi -
        CurveShortening.scalarMinimum F t * diskArea (F.metric t) u.map / 2 +
        u.boundaryAreaError (F.metric t) gamma sigma htrace V := by
  have he : u.metricVariationDensity F.metric J t = u.metricVariationDensity F.metric univ t := by
    funext z
    have hdiff (v : ℂ) : DifferentiableAt ℝ (fun r : ℝ =>
        (F.metric r).inner (u.map z) (u.differential z v) (u.differential z v)) t :=
      (hderiv z (u.differential z v) (u.differential z v)).differentiableAt
    simp only [SmoothDisk.metricVariationDensity]
    split_ifs
    · rw [(hdiff 1).hasDerivAt.hasDerivWithinAt.derivWithin hJ,
        (hdiff Complex.I).hasDerivAt.hasDerivWithinAt.derivWithin hJ,
        derivWithin_univ, derivWithin_univ]
    · rfl
  rw [he]
  exact SmoothDisk.transportedAreaVariation_le_of_isConformal_isHarmonic hdim F u univ_mem
    gamma sigma htrace hnonconstant hconformal hharmonic hgamma himm hderiv V hintFlux
    hintError hintScalar hbdd

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ConformalAreaDensity.lean ======
