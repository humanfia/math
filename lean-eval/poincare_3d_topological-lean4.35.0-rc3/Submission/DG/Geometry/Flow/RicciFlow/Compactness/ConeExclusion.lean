-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/Diffeomorph/Preimage.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RicciTerminalDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalRicciRHS.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ConeTerminalExclusion.lean, DifferentialGeometry/Geometry/Metric/ConeChart/Construction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/ConeExclusion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.Diffeomorph
import Submission.DG.Topology.Manifold.ContMDiff.OpenSubtype
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Slope
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Equation.Lichnerowicz
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalRicciHessian
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Metric.InverseSmooth
import Submission.DG.Geometry.Metric.ConeChart.Coordinates
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import Submission.DG.Geometry.Comparison.BonnetMyers.SectionalRicci
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Submission.DG.Geometry.Connection.ParallelLineSplitting
import Submission.DG.Bundle.Frame
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization
import Submission.DG.Geometry.Metric.ConeRadialCurve
import Submission.DG.Geometry.Metric.ConeDistance
import Submission.DG.Geometry.Metric.InfinitesimalDistance
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens
import Submission.DG.Topology.Manifold.ULift
import Submission.DG.Geometry.Metric.Pullback.Immersion
import Submission.DG.Geometry.Metric.Scaling
import Submission.DG.Geometry.Metric.ConeChart.Defs
import Submission.DG.Geometry.Metric.Distance.Topology
import Submission.DG.Geometry.Comparison.Toponogov.PuncturedConeConvergence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/Diffeomorph/Preimage.lean ======
section


set_option autoImplicit false
open Set Function Manifold TopologicalSpace
open scoped ContDiff Topology
noncomputable section
namespace DifferentialGeometry.Manifold.Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {n : ℕ∞ω}

def preimage (e : Diffeomorph I J M N n) (U : Opens N) :
    Diffeomorph I J (⟨e ⁻¹' U, U.isOpen.preimage e.continuous⟩ : Opens M) U n := by
  let S : Opens M := ⟨e ⁻¹' U, U.isOpen.preimage e.continuous⟩
  let h : S ≃ₜ U := e.toHomeomorph.subtype (fun _ => Iff.rfl)
  have hf : ContMDiff I J n h := by
    apply (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff U h).mp
    exact e.contMDiff.comp contMDiff_subtype_val
  have hg : ContMDiff J I n h.symm := by
    apply (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff S h.symm).mp
    exact e.symm.contMDiff.comp contMDiff_subtype_val
  exact ⟨h.toEquiv, hf, hg⟩


theorem preimage_apply (e : Diffeomorph I J M N n) (U : Opens N)
    (x : (⟨e ⁻¹' U, U.isOpen.preimage e.continuous⟩ : Opens M)) :
    (preimage e U x : N) = e x.val := rfl


theorem preimage_symm_apply (e : Diffeomorph I J M N n) (U : Opens N) (y : U) :
    ((preimage e U).symm y : M) = e.symm y.val := rfl

end DifferentialGeometry.Manifold.Diffeomorph
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Diffeomorph/Preimage.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RicciTerminalDerivative.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

local instance ricciTerminalC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

theorem ricciPair_hasDerivWithinAt_terminal_of_rhsContinuous
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b : ℝ} (hab : a < b)
    (hslab : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular)
    (x : M) (v w : TangentSpace I x)
    (hrhs : ContinuousWithinAt (fun s => ricciPairRHS S s x v w) (Set.Iio b) b) :
    HasDerivWithinAt (fun s => S.ricci s x (vec2 v w))
      (ricciPairRHS S b x v w) (Set.Iic b) b := by
  have hint (t : ℝ) (ht : t ∈ Set.Ioo a b) :
      HasDerivAt (fun s => S.ricci s x (vec2 v w)) (ricciPairRHS S t x v w) t :=
    (ricciPairCoord S hS x ⟨t, hreg ht⟩ v w).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
        (Set.Ioo_subset_Icc_self.trans hslab))
  have hcont : ContinuousOn (fun s => S.ricci s x (vec2 v w)) D.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hS.ricciCont.eval_continuous (P := {s : ℝ // s ∈ D.carrier})
      (τ := Subtype.val) (b := fun _ => x) continuous_subtype_val
      (fun s => s.2) continuous_const (v := fun i _ => vec2 v w i)
      (fun _ => continuous_const)
  refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Set.Ioo a b)
    (fun t ht => (hint t ht).differentiableAt.differentiableWithinAt)
    ((hcont b (hslab ⟨hab.le, le_rfl⟩)).mono
      (Set.Ioo_subset_Icc_self.trans hslab)) (Ioo_mem_nhdsLT hab) ?_
  exact hrhs.tendsto.congr'
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hab) fun t ht => (hint t ht).deriv).symm

theorem ricciPair_terminal_nonpos_of_nonnegative_of_rhsContinuous
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b : ℝ} (hab : a < b)
    (hslab : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular)
    (x : M) (v : TangentSpace I x)
    (hrhs : ContinuousWithinAt (fun s => ricciPairRHS S s x v v) (Set.Iio b) b)
    (hnonneg : ∀ s ∈ Set.Icc a b, 0 ≤ S.ricci s x (vec2 v v))
    (hzero : S.ricci b x (vec2 v v) = 0) :
    ricciPairRHS S b x v v ≤ 0 := by
  have hd := ricciPair_hasDerivWithinAt_terminal_of_rhsContinuous
    S hS hab hslab hreg x v v hrhs
  have hlim : Tendsto (slope (fun s => S.ricci s x (vec2 v v)) b)
      (𝓝[<] b) (𝓝 (ricciPairRHS S b x v v)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : b ∉ Set.Iio b)).mp
      (hd.mono Set.Iio_subset_Iic_self)
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT hab] with s hs
  rw [slope_def_field, hzero, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hnonneg s ⟨hs.1.le, hs.2.le⟩)
    (sub_nonpos.mpr hs.2.le)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RicciTerminalDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalRicciRHS.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

local instance terminalRHSC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

theorem solution_ricciPairRHS_continuousWithinAt_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (x : M) (v w : TangentSpace I x) :
    ContinuousWithinAt (fun t => ricciPairRHS S t x v w) (Set.Iio b) b := by
  classical
  let frame := coordinateFrameAt (I := I) x
  have hb : b ∈ D.carrier := hslab ⟨hab.le, le_rfl⟩
  have hnear : D.carrier ∈ 𝓝[<] b :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hab) (Set.Ioo_subset_Icc_self.trans hslab)
  have hInv (i j : CoordinateIdx (𝕜 := ℝ) E) :
      ContinuousWithinAt (fun t => coordInv S x t x i j) (Set.Iio b) b := by
    have hmap : ContinuousOn (fun t : ℝ => (t, x)) D.carrier :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hc := (coordInvContOn S hS x i j).comp hmap
      (fun t ht => ⟨ht, coordinateFrameAt_mem (I := I) x⟩)
    simpa only [Function.comp_def] using (hc b hb).mono_of_mem_nhdsWithin hnear
  have hRic (i j : CoordinateIdx (𝕜 := ℝ) E) :
      ContinuousWithinAt (fun t => ricciCompInFrame S frame t x i j) (Set.Iio b) b := by
    have hc : ContinuousOn (fun t => S.ricci t x (vec2 (frame i x) (frame j x))) D.carrier := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hS.ricciCont.eval_continuous (P := {t : ℝ // t ∈ D.carrier})
        (τ := Subtype.val) (b := fun _ => x) continuous_subtype_val
        (fun t => t.2) continuous_const
        (v := fun k _ => vec2 (frame i x) (frame j x) k) (fun _ => continuous_const)
    exact (hc b hb).mono_of_mem_nhdsWithin hnear
  have hRm (i k j l : CoordinateIdx (𝕜 := ℝ) E) :
      ContinuousWithinAt (fun t => rm04Comp (S.base.rm04 t) frame x i k j l) (Set.Iio b) b := by
    have hc : ContinuousOn (fun t => S.base.rm04 t x
        (vec4 (frame i x) (frame k x) (frame j x) (frame l x))) D.carrier := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hS.rm04Cont.eval_continuous (P := {t : ℝ // t ∈ D.carrier})
        (τ := Subtype.val) (b := fun _ => x) continuous_subtype_val
        (fun t => t.2) continuous_const
        (v := fun q _ => vec4 (frame i x) (frame k x) (frame j x) (frame l x) q)
        (fun _ => continuous_const)
    exact (hc b hb).mono_of_mem_nhdsWithin hnear
  have hN (c d i j : CoordinateIdx (𝕜 := ℝ) E) :
      ContinuousWithinAt (fun t => coordNab2Ric S x t x c d i j) (Set.Iio b) b := by
    simp only [coordNab2Ric_eq_metricNabla2Ric]
    exact solution_metricNabla2Ric_eval_continuousWithinAt_terminal S hS hab hslab hreg x _
  have hL (i j : CoordinateIdx (𝕜 := ℝ) E) : ContinuousWithinAt
      (fun t => coordRoughRic S x (coordNab2Ric S x) t x i j) (Set.Iio b) b := by
    exact tendsto_finsetSum Finset.univ fun c _ =>
      tendsto_finsetSum Finset.univ fun d _ => (hInv c d).mul (hN c d i j)
  have hRaised (i j : CoordinateIdx (𝕜 := ℝ) E) : ContinuousWithinAt
      (fun t => raisedRicciCompInFrame S (coordInv S x) frame t x i j) (Set.Iio b) b := by
    exact tendsto_finsetSum Finset.univ fun c _ =>
      tendsto_finsetSum Finset.univ fun d _ => ((hInv i c).mul (hInv j d)).mul (hRic c d)
  have hOne (i k : CoordinateIdx (𝕜 := ℝ) E) : ContinuousWithinAt
      (fun t => ricciOneUpCompInFrame S (coordInv S x) frame t x i k) (Set.Iio b) b := by
    exact tendsto_finsetSum Finset.univ fun c _ => (hInv k c).mul (hRic i c)
  have hR (i j : CoordinateIdx (𝕜 := ℝ) E) : ContinuousWithinAt
      (fun t => rmRicciContractionCompInFrame S S.base.rm04 (coordInv S x) frame t x i j)
      (Set.Iio b) b := by
    exact tendsto_finsetSum Finset.univ fun k _ =>
      tendsto_finsetSum Finset.univ fun l _ => (hRm i k j l).mul (hRaised k l)
  have hQ (i j : CoordinateIdx (𝕜 := ℝ) E) : ContinuousWithinAt
      (fun t => ricciQuadraticCompInFrame S (coordInv S x) frame t x i j) (Set.Iio b) b := by
    exact tendsto_finsetSum Finset.univ fun k _ => (hOne i k).mul (hRic k j)
  exact tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    continuousWithinAt_const.mul
      (((hL i j).sub (continuousWithinAt_const.mul (hR i j))).sub
        (continuousWithinAt_const.mul (hQ i j)))

theorem solution_ricciPair_hasDerivWithinAt_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun t => S.ricci t x (vec2 v w))
      (ricciPairRHS S b x v w) (Set.Iic b) b :=
  ricciPair_hasDerivWithinAt_terminal_of_rhsContinuous S hS hab hslab hreg x v w
    (solution_ricciPairRHS_continuousWithinAt_terminal S hS hab hslab hreg x v w)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalRicciRHS.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ConeTerminalExclusion.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
private theorem ricci_nonnegative_of_secLower {g : SmoothRiemannianMetric I3 M}
    {U : Set M} (hsec : SecLower g 0 U) {x : M} (hx : x ∈ U)
    (v : TangentSpace I3 x) : 0 ≤ metricRicciAt g x (vec2 v v) := by
  rw [metricRicciAt_apply_eq_ricciTensor]
  apply DifferentialGeometry.Geometry.Riemannian.BonnetMyers.ricci_nonneg_of_sec g x
  apply (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff g x).mpr
  intro u w
  have hslots : (fun i => ![u, w, w, u] i) = vec4 u w w u := by
    funext i
    fin_cases i <;> rfl
  simpa only [zero_mul, metricRm04StandardAt_apply, hslots] using hsec x hx u w

omit [SigmaCompactSpace M] in
private theorem scalar_nonnegative_of_secLower {g : SmoothRiemannianMetric I3 M}
    {U : Set M} (hsec : SecLower g 0 U) {x : M} (hx : x ∈ U) :
    0 ≤ metricScalarAt g x := by
  classical
  obtain ⟨β, hβ⟩ := exists_orthonormal_basis g x
  have hinv := metricInverseInBasis_of_orthonormal g β hβ
  have htrace : metricScalarAt g x = ∑ i, metricRicciAt g x (vec2 (β i) (β i)) := by
    rw [metricScalarAt_def, metricTracePair0SAt_eq_sum_basis g β _ hinv]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [identityInvMetric_apply_self, one_mul]
    · intro j _ hji
      rw [show identityInvMetric i j = 0 from
        diagonalInvMetric_eq_zero_of_ne hji.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [htrace]
  exact Finset.sum_nonneg fun i _ => ricci_nonnegative_of_secLower hsec hx (β i)

local instance coneTerminalC1 : IsManifold I3 1 M :=
  IsManifold.of_le (I := I3) (M := M) (n := ∞) (by decide)

theorem solution_cone_terminal_exclusion
    {D : RealTimeInterval} (S : SolutionOn (I := I3) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular)
    (U : Set M) (cone : DifferentialGeometry.Geometry.Riemannian.ConeChart.{u, 0, 0, v} 2
      (S.base.metric b) U)
    (hsec : ∀ t ∈ Set.Icc a b, SecLower (S.base.metric t) 0 U)
    (hnonflat : ∃ x ∈ U, metricScalarAt (S.base.metric b) x ≠ 0) : False := by
  have : NeZero (Module.finrank ℝ ThreeSpace) := by
    change NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))
    rw [finrank_euclideanSpace_fin]
    infer_instance
  obtain ⟨x, hxU, hxne⟩ := hnonflat
  obtain ⟨W, hxW, _hWU, Z, hZ⟩ :=
    DifferentialGeometry.Geometry.Riemannian.ConeChart.exists_concurrent_field cone hxU
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 W.isOpen)
  let : IsManifold I3 1 W := IsManifold.of_le (I := I3) (M := W) (n := ∞) (by decide)
  let SW := solutionOnRestrictOpen S W
  have hSW : IsSolutionOn SW := isSolutionOn_restrictOpen S hS W
  let y : W := ⟨x, hxW⟩
  have hconcurrent : ∀ᶠ z in 𝓝 y, ∀ v : TangentSpace I3 z,
      metricCov (SW.base.metric b) Z z v = v := Filter.Eventually.of_forall hZ
  have hzero : SW.ricci b y (vec2 (Z y) (Z y)) = 0 :=
    metricRicci_concurrent_eq_zero (SW.base.metric b) Z hconcurrent (Z y)
  have hnonneg (t : ℝ) (ht : t ∈ Set.Icc a b) :
      0 ≤ SW.ricci t y (vec2 (Z y) (Z y)) := by
    change 0 ≤ metricRicciAt ((S.base.metric t).restrictOpen W) y (vec2 (Z y) (Z y))
    rw [← metricRicci_apply, metricRicci_restrictOpen_eval, metricRicci_apply]
    have hslots : (fun q => mfderiv I3 I3 (Subtype.val : W → M) y (vec2 (Z y) (Z y) q)) =
        vec2 (mfderiv I3 I3 (Subtype.val : W → M) y (Z y))
          (mfderiv I3 I3 (Subtype.val : W → M) y (Z y)) := by
      funext q
      fin_cases q <;> rfl
    rw [hslots]
    exact ricci_nonnegative_of_secLower (hsec t ht) hxU _
  have hnonpos := ricciPair_terminal_nonpos_of_nonnegative_of_rhsContinuous
    SW hSW hab hslab hreg y (Z y)
    (solution_ricciPairRHS_continuousWithinAt_terminal SW hSW hab hslab hreg y (Z y) (Z y))
    hnonneg hzero
  rw [ricciPairRHS_concurrent SW b Z hconcurrent] at hnonpos
  change 2 * metricScalarAt ((S.base.metric b).restrictOpen W) y ≤ 0 at hnonpos
  rw [metricScalarAt_restrictOpen] at hnonpos
  have hscalar := scalar_nonnegative_of_secLower (hsec b ⟨hab.le, le_rfl⟩) hxU
  apply hxne
  change 2 * metricScalarAt (S.base.metric b) x ≤ 0 at hnonpos
  linarith

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ConeTerminalExclusion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ConeChart/Construction.lean ======
section


section

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

variable {E H M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PseudoMetricSpace Y]

attribute [local instance] DifferentialGeometry.seminormedAddCommGroupTangentSpace
  DifferentialGeometry.normedAddCommGroupTangentSpace DifferentialGeometry.normedSpaceTangentSpace

private theorem bilinear_form_prod_eq_of_radial_pairing
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (g : B →L[ℝ] B →L[ℝ] ℝ) (D : A × ℝ →L[ℝ] B) (Q : A → A → ℝ)
    (hsym : ∀ z w, g z w = g w z)
    (hradial : ∀ u a b, g (D (0, a)) (D (u, b)) = a * b)
    (hangular : ∀ u v, g (D (u, 0)) (D (v, 0)) = Q u v)
    (u v : A) (a b : ℝ) : g (D (u, a)) (D (v, b)) = Q u v + a * b := by
  have hsplit (w : A) (c : ℝ) : D (w, c) = D (w, 0) + D (0, c) := by
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using (map_add D (w, 0) (0, c))
  have hleft : g (D (0, a)) (D (v, 0)) = 0 := by
    simpa only [mul_zero] using hradial v a 0
  have hright : g (D (u, 0)) (D (0, b)) = 0 := by
    have h := hradial u b 0
    simpa only [mul_zero] using (hsym (D (u, 0)) (D (0, b))).trans h
  have hrr : g (D (0, a)) (D (0, b)) = a * b := hradial 0 a b
  rw [hsplit u a, hsplit v b]
  simp only [map_add, add_apply, hangular u v, hleft, hright, hrr, add_zero, zero_add]


omit [SigmaCompactSpace M] in
private theorem inner_angular_of_distance_cone_coordinates
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (g : SmoothRiemannianMetric I M) (e : OpenPartialHomeomorph M (ℝ × Y))
    (hdist : ∀ y ∈ e.source, ∀ z ∈ e.source,
      (riemannianEDistOf g y z).toReal = Metric.coneDistance (e y) (e z))
    (phi : PartialDiffeomorph (𝓘(ℝ, A).prod 𝓘(ℝ, ℝ)) I (A × ℝ) M ∞)
    {K : Set A} {J : Set ℝ} (hK : IsOpen K) (h0J : (0 : ℝ) ∈ J)
    (hsource : phi.source = K ×ˢ J) (htarget : phi.target ⊆ e.source)
    (r0 : ℝ) (hr0 : 0 < r0) (hpos : ∀ t ∈ J, 0 < r0 + t)
    (hecurve : ∀ k ∈ K, ∀ t ∈ J, e (phi (k, t)) = (r0 + t, (e (phi (k, 0))).2))
    {k : A} (hk : k ∈ K) {t : ℝ} (ht : t ∈ J) (u v : A) :
    g.inner (phi (k, t))
      (mfderiv (𝓘(ℝ, A).prod 𝓘(ℝ, ℝ)) I phi (k, t) (u, 0))
      (mfderiv (𝓘(ℝ, A).prod 𝓘(ℝ, ℝ)) I phi (k, t) (v, 0)) =
      ((r0 + t) / r0) ^ 2 * g.inner (phi (k, 0))
        (mfderiv (𝓘(ℝ, A).prod 𝓘(ℝ, ℝ)) I phi (k, 0) (u, 0))
        (mfderiv (𝓘(ℝ, A).prod 𝓘(ℝ, ℝ)) I phi (k, 0) (v, 0)) := by
  have hmem (l : A) (hl : l ∈ K) (q : ℝ) (hq : q ∈ J) : phi (l, q) ∈ e.source :=
    htarget (phi.map_source (hsource.symm ▸ ⟨hl, hq⟩))
  have hmd (q : ℝ) (hq : q ∈ J) : MDifferentiableAt 𝓘(ℝ, A) I (fun l => phi (l, q)) k :=
    (phi.mdifferentiableAt (by simp) (hsource.symm ▸ ⟨hk, hq⟩)).comp k
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hslice (q : ℝ) (hq : q ∈ J) (w : A) :
      mfderiv 𝓘(ℝ, A) I (fun l => phi (l, q)) k w =
        mfderiv (𝓘(ℝ, A).prod 𝓘(ℝ, ℝ)) I phi (k, q) (w, 0) := by
    have h := mfderiv_comp k (phi.mdifferentiableAt (by simp) (hsource.symm ▸ ⟨hk, hq⟩))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const :
        MDifferentiableAt 𝓘(ℝ, A) (𝓘(ℝ, A).prod 𝓘(ℝ, ℝ)) (fun l => (l, q)) k)
    simp only [id_eq] at h
    rw [mfderiv_prod_left] at h
    exact congrArg (fun D : A →L[ℝ] E => D w) h
  let c := (r0 + t) / r0
  have hc : 0 < c := div_pos (hpos t ht) hr0
  have hscale (l : A) (hl : l ∈ K) : e (phi (l, t)) =
      (c * (e (phi (l, 0))).1, (e (phi (l, 0))).2) := by
    have hr : (e (phi (l, 0))).1 = r0 := by
      simpa only [add_zero] using congrArg Prod.fst (hecurve l hl 0 h0J)
    rw [hecurve l hl t ht, hr]
    change (r0 + t, _) = ((r0 + t) / r0 * r0, _)
    rw [div_mul_cancel₀ _ hr0.ne']
  have hdist' : ∀ᶠ l in 𝓝 k, (riemannianEDistOf g (phi (k, t)) (phi (l, t))).toReal =
      c * (riemannianEDistOf g (phi (k, 0)) (phi (l, 0))).toReal := by
    filter_upwards [hK.mem_nhds hk] with l hl
    rw [hdist _ (hmem k hk t ht) _ (hmem l hl t ht), hscale k hk, hscale l hl,
      Metric.coneDistance_radial_mul, abs_of_pos hc, hdist _ (hmem k hk 0 h0J) _ (hmem l hl 0 h0J)]
  have h := Geometry.inner_mfderiv_eq_of_local_distance_scaling g g (hmd 0 h0J) (hmd t ht) c hdist'
    u v
  rw [hslice t ht u, hslice t ht v, hslice 0 h0J u, hslice 0 h0J v] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_cone_metric_coordinates_of_local_riemannian_distance_cone
    (g : SmoothRiemannianMetric I M) (e : OpenPartialHomeomorph M (ℝ × Y))
    (hpos : ∀ y ∈ e.source, 0 < (e y).1)
    (hdist : ∀ y ∈ e.source, ∀ z ∈ e.source,
      (riemannianEDistOf g y z).toReal = Metric.coneDistance (e y) (e z))
    {x : M} (hx : x ∈ e.source) :
    ∃ s : Cₛ^∞⟮I; E, TangentSpace I⟯,
      g.inner x (s x) (s x) = 1 ∧
      ∃ (K : Set (perpSpace g x (s x))) (J : Set ℝ)
        (phi : PartialDiffeomorph ((perpModel g x (s x)).prod 𝓘(ℝ, ℝ)) I
          (perpSpace g x (s x) × ℝ) M ∞),
        IsOpen K ∧ (0 : perpSpace g x (s x)) ∈ K ∧ IsOpen J ∧ (0 : ℝ) ∈ J ∧
        phi.source = K ×ˢ J ∧ phi (0, 0) = x ∧ phi.target ⊆ e.source ∧
        (∀ t ∈ J, 0 < (e x).1 + t) ∧
        ∀ k ∈ K, ∀ t ∈ J, ∀ (u v : perpSpace g x (s x)) (a b : ℝ),
          g.inner (phi (k, t))
            (mfderiv ((perpModel g x (s x)).prod 𝓘(ℝ, ℝ)) I phi (k, t) (u, a))
            (mfderiv ((perpModel g x (s x)).prod 𝓘(ℝ, ℝ)) I phi (k, t) (v, b)) =
            (((e x).1 + t) / (e x).1) ^ 2 * g.inner (phi (k, 0))
              (mfderiv ((perpModel g x (s x)).prod 𝓘(ℝ, ℝ)) I phi (k, 0) (u, 0))
              (mfderiv ((perpModel g x (s x)).prod 𝓘(ℝ, ℝ)) I phi (k, 0) (v, 0)) + a * b := by
  let r : M → ℝ := fun y => (e y).1
  have hr : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ r e.source :=
    contMDiffOn_radius_of_riemannianEDistOf_cone g e hpos hdist
  have hgrad : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (T% fun y => gradientFun g r y) e.source := by
    intro y hy
    exact (gradientFun_contMDiffAt g ((hr y hy).contMDiffAt
      (e.open_source.mem_nhds hy))).contMDiffWithinAt
  obtain ⟨sections, hsections⟩ := exists_contMDiffSection_eqOn_nhd (ι := Unit)
    (s := fun _ y => gradientFun g r y) (fun _ => hgrad) e.open_source hx
  let s := sections ()
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds hx) (hsections.mono fun _ hy => hy ()))
  have hUe : U ⊆ e.source := fun y hy => (hUsub hy).1
  have hs : ∀ y ∈ U, s y = gradientFun g r y := fun y hy => (hUsub hy).2
  have hunit : ∀ y ∈ U, g.inner y (s y) (s y) = 1 := by
    intro y hy
    rw [hs y hy]
    exact gradient_radius_normSq_eq_one_of_riemannianEDistOf_cone g e hpos hdist (hUe hy)
  have hsne : s x ≠ 0 := by
    intro hz
    have h := hunit x hxU
    simp only [hz, map_zero] at h
    exact zero_ne_one h
  let _ : NeZero (Module.finrank ℝ E) :=
    ⟨ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨s x, hsne⟩)⟩
  let f : M → ℝ := fun y => r y - r x
  have hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U := (hr.mono hUe).sub contMDiffOn_const
  have hdf : ∀ y ∈ U, ∀ v : TangentSpace I y, mvfderiv I f y v = g.inner y (s y) v := by
    intro y hy v
    change mvfderiv I (r - fun _ => r x) y v = _
    rw [mvfderiv_sub (((hr y (hUe hy)).contMDiffAt
      (e.open_source.mem_nhds (hUe hy))).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const, sub_zero, hs y hy, inner_gradientFun]
  obtain ⟨K, J, phi, hK, h0K, hJ, h0J, hsource, hcenter, htarget, hconn,
      hfphi, hrad, _⟩ := exists_local_flow_coordinates_of_unit_gradient g x hU hxU s hunit f
        (sub_self _) hf hdf
  let A := perpSpace g x (s x)
  let L := perpModel g x (s x)
  have hmem (k : A) (hk : k ∈ K) (t : ℝ) (ht : t ∈ J) : phi (k, t) ∈ U :=
    htarget (phi.map_source (hsource.symm ▸ ⟨hk, ht⟩))
  have hradius (k : A) (hk : k ∈ K) (t : ℝ) (ht : t ∈ J) : r (phi (k, t)) = r x + t := by
    have h := hfphi k hk t ht
    change r (phi (k, t)) - r x = t at h
    linarith
  have hcurve (k : A) (hk : k ∈ K) : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun t => phi (k, t)) J := by
    intro t ht
    have hkt : (k, t) ∈ phi.source := hsource.symm ▸ ⟨hk, ht⟩
    have hpt := (phi.contMDiffOn_toFun _ hkt).contMDiffAt
      (phi.open_source.mem_nhds hkt)
    exact ((hpt.comp t (contMDiffAt_const.prodMk contMDiffAt_id)).of_le (by simp)).contMDiffWithinAt
  have hvelocity (k : A) (hk : k ∈ K) (t : ℝ) (ht : t ∈ J) :
      mfderiv 𝓘(ℝ, ℝ) I (fun q => phi (k, q)) t 1 = gradientFun g r (phi (k, t)) := by
    have h := mfderiv_comp t (phi.mdifferentiableAt (by simp) (hsource.symm ▸ ⟨hk, ht⟩))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id :
        MDifferentiableAt 𝓘(ℝ, ℝ) (L.prod 𝓘(ℝ, ℝ)) (fun q => (k, q)) t)
    rw [mfderiv_prod_right] at h
    have hh := congrArg (fun D : ℝ →L[ℝ] E => D 1) h
    change mfderiv 𝓘(ℝ, ℝ) I (fun q => phi (k, q)) t 1 =
      mfderiv (L.prod 𝓘(ℝ, ℝ)) I phi (k, t) (0, 1) at hh
    rw [hh, hrad k hk t ht 1, one_smul, hs _ (hmem k hk t ht)]
  have hecurve (k : A) (hk : k ∈ K) (t : ℝ) (ht : t ∈ J) :
      e (phi (k, t)) = (r x + t, (e (phi (k, 0))).2) := by
    have h := radial_image_of_gradient_curve_of_riemannianEDistOf_cone
      g e hpos hdist hJ hconn (hcurve k hk) (fun t ht => hUe (hmem k hk t ht))
      (hvelocity k hk) h0J ht
    change e (phi (k, t)) = (r (phi (k, 0)) + (t - 0), _) at h
    simpa only [sub_zero, hradius k hk 0 h0J, add_zero] using h
  have hrpos (t : ℝ) (ht : t ∈ J) : 0 < r x + t := by
    rw [← hradius 0 h0K t ht]
    exact hpos _ (hUe (hmem 0 h0K t ht))
  have hang (k : A) (hk : k ∈ K) (t : ℝ) (ht : t ∈ J) (u v : A) :=
    inner_angular_of_distance_cone_coordinates g e hdist phi hK h0J hsource
      (htarget.trans hUe) (r x) (hpos x hx) hrpos hecurve hk ht u v
  have hmixed (k : A) (hk : k ∈ K) (t : ℝ) (ht : t ∈ J) (u : A) (a b : ℝ) :
      g.inner (phi (k, t))
        (mfderiv (L.prod 𝓘(ℝ, ℝ)) I phi (k, t) (0, a))
        (mfderiv (L.prod 𝓘(ℝ, ℝ)) I phi (k, t) (u, b)) = a * b :=
    inner_mfderiv_radial_of_gradient_coordinate g s f phi hK hJ (by rw [hsource])
      ((hf.mdifferentiableOn (by simp)).mono htarget) (fun y hy => hdf y (htarget hy)) hfphi hrad
        hk ht u a b
  refine ⟨s, hunit x hxU, K, J, phi, hK, h0K, hJ, h0J, hsource, hcenter, htarget.trans hUe, ?_, ?_⟩
  · intro t ht
    exact hrpos t ht
  · intro k hk t ht u v a b
    exact bilinear_form_prod_eq_of_radial_pairing (g.inner (phi (k, t)))
      (mfderiv (L.prod 𝓘(ℝ, ℝ)) I phi (k, t)) _ (g.symm _) (hmixed k hk t ht) (hang k hk t ht) u v
        a b

end DifferentialGeometry.Geometry.Riemannian

end

end

section


noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

private def radialSliceTarget (K : TopologicalSpace.Opens P) :
    TopologicalSpace.Opens (P × ℝ) :=
  ⟨(K : Set P) ×ˢ Set.univ, K.isOpen.prod isOpen_univ⟩

private def radialSliceCoordinate (K : TopologicalSpace.Opens P)
    (f : Diffeomorph J 𝓘(ℝ, P) S K ∞) (r0 : ℝ) :
    Diffeomorph (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ))
      (ℝ × S) (radialSliceTarget K) ∞ where
  toFun z := ⟨((f z.2).1, z.1 - r0), (f z.2).2, Set.mem_univ _⟩
  invFun z := (r0 + z.1.2, f.symm ⟨z.1.1, z.2.1⟩)
  left_inv z := by
    apply Prod.ext
    · change r0 + (z.1 - r0) = z.1
      ring
    · change f.symm (f z.2) = z.2
      exact f.symm_apply_apply z.2
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change (f (f.symm ⟨z.1.1, z.2.1⟩)).1 = z.1.1
      exact congrArg Subtype.val (f.apply_symm_apply ⟨z.1.1, z.2.1⟩)
    · change r0 + z.1.2 - r0 = z.1.2
      ring
  contMDiff_toFun := by
    intro z
    change ContMDiffAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × S =>
        (⟨((f q.2).1, q.1 - r0), (f q.2).2, Set.mem_univ _⟩ : radialSliceTarget K)) z
    have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, P) ∞
        (fun q : ℝ × S => (f q.2).1) z :=
      ((contMDiff_subtype_val (I := 𝓘(ℝ, P)) (U := K)).contMDiffAt).comp z
        (f.contMDiffAt.comp z contMDiffAt_snd)
    exact codRestr_contMDiffAt (V := radialSliceTarget K)
      (fun q : ℝ × S => ⟨(f q.2).2, Set.mem_univ _⟩)
      (hf.prodMk (contMDiffAt_fst.sub contMDiffAt_const))
  contMDiff_invFun := by
    intro z
    have hv : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ))
        (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) ∞
        (Subtype.val : radialSliceTarget K → P × ℝ) z :=
      (contMDiff_subtype_val
        (I := 𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) (U := radialSliceTarget K)).contMDiffAt
    have hp : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, P) ∞
        (fun q : radialSliceTarget K => (⟨q.1.1, q.2.1⟩ : K)) z :=
      codRestr_contMDiffAt (fun q : radialSliceTarget K => q.2.1)
        (contMDiffAt_fst.comp z hv)
    have ht : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : radialSliceTarget K => q.1.2) z :=
      contMDiffAt_snd.comp z hv
    exact (contMDiffAt_const.add ht).prodMk (f.symm.contMDiffAt.comp z hp)

private def radialSlicePartialCoordinate
    (r0 : ℝ) (K : TopologicalSpace.Opens P) [Nonempty K]
    (f : Diffeomorph J 𝓘(ℝ, P) S K ∞) :
    PartialDiffeomorph (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ))
      (ℝ × S) (P × ℝ) ∞ := by
  let k : K := Classical.choice inferInstance
  let : Nonempty (radialSliceTarget K) :=
    ⟨⟨(k.1, 0), k.2, Set.mem_univ _⟩⟩
  exact PartialDiffeomorph.liftTargetOpen
    (radialSliceCoordinate K f r0).toPartialDiffeomorph rfl

end DifferentialGeometry

namespace DifferentialGeometry.Geometry.Riemannian

open TopologicalSpace Set

universe u uE uH v

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {m : ℕ} {S : Type v} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [IsManifold (𝓡 m) ∞ S]
  [T2Space S] [SigmaCompactSpace S]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem cone_chart_of_rectangular_metric_of_surface_diffeomorph
    (g : SmoothRiemannianMetric I M) (K : Opens P) [Nonempty K]
    (f : Diffeomorph (𝓡 m) 𝓘(ℝ, P) S K ∞) (J : Opens ℝ) (hJ : 0 ∈ J)
    (r0 : ℝ) (hr0 : 0 < r0) (hpos : ∀ t ∈ J, 0 < r0 + t)
    (phi : PartialDiffeomorph (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I (P × ℝ) M ∞)
    (hsource : phi.source = (K : Set P) ×ˢ (J : Set ℝ))
    (hmetric : ∀ k ∈ K, ∀ t ∈ J, ∀ (u v : P) (a b : ℝ),
      g.inner (phi (k, t))
        (mfderiv (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I phi (k, t) (u, a))
        (mfderiv (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I phi (k, t) (v, b)) =
      ((r0 + t) / r0) ^ 2 *
        g.inner (phi (k, 0))
          (mfderiv (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I phi (k, 0) (u, 0))
          (mfderiv (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I phi (k, 0) (v, 0)) + a * b) :
    Nonempty (ConeChart.{u, uE, uH, v} m g phi.target) := by
  let q : S → P := fun s => (f s).1
  have hq : ContMDiff (𝓡 m) 𝓘(ℝ, P) ∞ q :=
    contMDiff_subtype_val.comp f.contMDiff
  have hqder (s : S) : mfderiv (𝓡 m) 𝓘(ℝ, P) q s = mfderiv (𝓡 m) 𝓘(ℝ, P) f s := by
    have hd := mfderiv_comp s
      ((contMDiff_subtype_val (I := 𝓘(ℝ, P)) (U := K)).contMDiffAt.mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0))
      (f.mdifferentiable (by decide) s)
    rw [mfderiv_subtype_val] at hd
    exact hd
  have hqinj (s : S) : Function.Injective (mfderiv (𝓡 m) 𝓘(ℝ, P) q s) := by
    rw [hqder, ← f.mfderivToContinuousLinearEquiv_coe (by decide)]
    exact (f.mfderivToContinuousLinearEquiv (by decide) s).injective
  have hs0 (s : S) : (q s, (0 : ℝ)) ∈ phi.source := by
    rw [hsource]
    exact ⟨(f s).2, hJ⟩
  let Y : S → M := fun s => phi (q s, 0)
  have hY : ContMDiff (𝓡 m) I ∞ Y := by
    intro s
    exact (phi.contMDiffOn.contMDiffAt (phi.open_source.mem_nhds (hs0 s))).comp s
      ((hq.prodMk contMDiff_const).contMDiffAt)
  have hYder (s : S) (v : TangentSpace (𝓡 m) s) :
      mfderiv (𝓡 m) I Y s v =
        mfderiv (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I phi (q s, 0)
          (mfderiv (𝓡 m) 𝓘(ℝ, P) q s v, 0) := by
    change mfderiv (𝓡 m) I (phi ∘ (fun s => (q s, (0 : ℝ)))) s v = _
    rw [mfderiv_comp s (phi.mdifferentiableAt (by decide) (hs0 s))
      ((hq.mdifferentiable (by decide) s).prodMk mdifferentiableAt_const),
      mfderiv_prodMk (hq.mdifferentiable (by decide) s) mdifferentiableAt_const,
      mfderiv_const]
    rfl
  have himm (s : S) : Function.Injective (mfderiv (𝓡 m) I Y s) := by
    intro v w hvw
    rw [hYder, hYder] at hvw
    have hlocal := phi.isLocalDiffeomorphAt _ _ _ (hs0 s)
    have hi : Function.Injective
        (mfderiv (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I phi (q s, 0)) := by
      rw [← hlocal.mfderivToContinuousLinearEquiv_coe (by decide)]
      exact (hlocal.mfderivToContinuousLinearEquiv (by decide)).injective
    exact hqinj s (congrArg Prod.fst (hi hvw))
  let h : SmoothRiemannianMetric (𝓡 m) S :=
    scaleMetric ((r0 ^ 2)⁻¹) (inv_pos.mpr (sq_pos_of_pos hr0)) (g.pullback Y hY himm)
  let A := DifferentialGeometry.radialSlicePartialCoordinate r0 K f
  have hAsource : A.source = Set.univ := rfl
  have hAder (z : ℝ × S) (v : ℝ × EuclideanSpace ℝ (Fin m)) :
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) A z v =
        (mfderiv (𝓡 m) 𝓘(ℝ, P) q z.2 v.2, v.1) := by
    change mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ))
      (fun z : ℝ × S => (q z.2, z.1 - r0)) z v = _
    erw [mfderiv_prodMk (f := fun z : ℝ × S => q z.2)
      (g := fun z : ℝ × S => z.1 - r0)
      ((hq.mdifferentiable (by decide) z.2).comp z mdifferentiableAt_snd)
      (mdifferentiableAt_fst.sub mdifferentiableAt_const)]
    erw [mfderiv_comp z (hq.mdifferentiable (by decide) z.2) mdifferentiableAt_snd]
    change ((mfderiv (𝓡 m) 𝓘(ℝ, P) q z.2).comp
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 m) Prod.snd z) v,
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ)
        (Prod.fst - fun _ : ℝ × S => r0) z v) = _
    erw [mfderiv_snd, mfderiv_sub mdifferentiableAt_fst mdifferentiableAt_const,
      mfderiv_fst, mfderiv_const, sub_zero]
    rfl
  let psi := A.trans phi
  have hpsisource (z : ℝ × S) : z ∈ psi.source ↔ (q z.2, z.1 - r0) ∈ phi.source := by
    change (z ∈ A.source ∧ A z ∈ phi.source) ↔ _
    rw [hAsource]
    exact and_iff_right (Set.mem_univ z)
  have hpsitarget : psi.target = phi.target := by
    change phi.target ∩ phi.symm ⁻¹' A.target = phi.target
    apply Set.inter_eq_left.mpr
    intro y hy
    have hs := phi.map_target' hy
    rw [hsource] at hs
    exact ⟨hs.1, Set.mem_univ _⟩
  have hpsider (z : ℝ × S) (hz : z ∈ psi.source)
      (v : ℝ × EuclideanSpace ℝ (Fin m)) :
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) I psi z v =
        mfderiv (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I phi (q z.2, z.1 - r0)
          (mfderiv (𝓡 m) 𝓘(ℝ, P) q z.2 v.2, v.1) := by
    change mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) I (phi ∘ A) z v = _
    have ha : z ∈ A.source := by rw [hAsource]; exact Set.mem_univ z
    have hphiAt : MDifferentiableAt (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I phi (A z) :=
      phi.mdifferentiableAt (by decide) hz.2
    erw [mfderiv_comp (f := (A : ℝ × S → P × ℝ)) (g := (phi : P × ℝ → M))
      z hphiAt (A.mdifferentiableAt (by decide) ha), ContinuousLinearMap.comp_apply, hAder]
    rfl
  refine ⟨{ surface := S
            metric := h
            map := psi
            positive_radius := ?_
            target_eq := hpsitarget
            radial_metric := ?_ }⟩
  · intro z hz
    have hs := (hpsisource z).mp hz
    rw [hsource] at hs
    have hp := hpos (z.1 - r0) hs.2
    linarith
  · intro z hz v w
    change ℝ × EuclideanSpace ℝ (Fin m) at v w
    rw [hpsider z hz v, hpsider z hz w]
    change g.inner (phi (q z.2, z.1 - r0)) _ _ = _
    have hs := (hpsisource z).mp hz
    rw [hsource] at hs
    erw [hmetric (q z.2) hs.1 (z.1 - r0) hs.2
      (mfderiv (𝓡 m) 𝓘(ℝ, P) q z.2 v.2) (mfderiv (𝓡 m) 𝓘(ℝ, P) q z.2 w.2) v.1 w.1]
    dsimp only [h]
    erw [scaleMetric_inner (I := (𝓡 m)) ((r0 ^ 2)⁻¹)
      (inv_pos.mpr (sq_pos_of_pos hr0)) (g.pullback Y hY himm) z.2 v.2 w.2]
    erw [SmoothRiemannianMetric.pullback_inner (I := (𝓡 m)) (J := I)
      g Y hY himm z.2 v.2 w.2]
    erw [hYder z.2 v.2, hYder z.2 w.2]
    change ((r0 + (z.1 - r0)) / r0) ^ 2 *
        g.inner (phi (q z.2, 0)) _ _ + v.1 * w.1 =
      v.1 * w.1 + z.1 ^ 2 * ((r0 ^ 2)⁻¹ * g.inner (phi (q z.2, 0)) _ _)
    field_simp [ne_of_gt hr0]
    ring

theorem cone_chart_of_rectangular_metric
    [FiniteDimensional ℝ P] (hdim : Module.finrank ℝ P = m)
    (g : SmoothRiemannianMetric I M) (K : Opens P) [Nonempty K]
    (J : Opens ℝ) (hJ : 0 ∈ J)
    (r0 : ℝ) (hr0 : 0 < r0) (hpos : ∀ t ∈ J, 0 < r0 + t)
    (phi : PartialDiffeomorph (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I (P × ℝ) M ∞)
    (hsource : phi.source = (K : Set P) ×ˢ (J : Set ℝ))
    (hmetric : ∀ k ∈ K, ∀ t ∈ J, ∀ (u v : P) (a b : ℝ),
      g.inner (phi (k, t))
        (mfderiv (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I phi (k, t) (u, a))
        (mfderiv (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I phi (k, t) (v, b)) =
      ((r0 + t) / r0) ^ 2 *
        g.inner (phi (k, 0))
          (mfderiv (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I phi (k, 0) (u, 0))
          (mfderiv (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) I phi (k, 0) (v, 0)) + a * b) :
    Nonempty (ConeChart.{u, uE, uH, v} m g phi.target) := by
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hdim])
  let K' : Opens (EuclideanSpace ℝ (Fin m)) :=
    ⟨e ⁻¹' (K : Set P), K.isOpen.preimage e.continuous⟩
  let S := ULift.{v} K'
  let : ChartedSpace (EuclideanSpace ℝ (Fin m)) S :=
    DifferentialGeometry.Topology.uliftChartedSpace (EuclideanSpace ℝ (Fin m)) K'
  let : IsManifold (𝓡 m) ∞ S := DifferentialGeometry.Topology.isManifold_ulift (𝓡 m) K'
  let : LocallyCompactSpace K' := K'.isOpen.locallyCompactSpace
  let : SigmaCompactSpace K' := inferInstance
  let f : Diffeomorph (𝓡 m) 𝓘(ℝ, P) S K ∞ :=
    (DifferentialGeometry.Topology.uliftDiffeomorph (𝓡 m) K').symm.trans
      (DifferentialGeometry.Manifold.Diffeomorph.preimage e.toDiffeomorph K)
  exact cone_chart_of_rectangular_metric_of_surface_diffeomorph g K f J hJ r0 hr0 hpos phi hsource
    hmetric

end DifferentialGeometry.Geometry.Riemannian

end

end

section

noncomputable section
open Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

universe u uE uH v

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {Y : Type*} [PseudoMetricSpace Y] {m : ℕ}

theorem exists_cone_chart_of_riemannianEDistOf_cone
    (g : SmoothRiemannianMetric I M) (e : OpenPartialHomeomorph M (ℝ × Y))
    (hpos : ∀ y ∈ e.source, 0 < (e y).1)
    (hdist : ∀ y ∈ e.source, ∀ z ∈ e.source,
      (riemannianEDistOf g y z).toReal = Metric.coneDistance (e y) (e z))
    (hdim : Module.finrank ℝ E = m + 1) {x : M} (hx : x ∈ e.source) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ e.source ∧ Nonempty (ConeChart.{u, uE, uH, v} m g V) := by
  obtain ⟨s, hunit, K, J, phi, hK, h0K, hJ, h0J, hsource, hcenter, htarget, hpositive, hmetric⟩ :=
    exists_cone_metric_coordinates_of_local_riemannian_distance_cone g e hpos hdist hx
  have hsne : s x ≠ 0 := by
    intro hz
    simp only [hz, map_zero] at hunit
    exact zero_ne_one hunit
  have hperp : Module.finrank ℝ (perpSpace g x (s x)) = m := by
    rw [finrank_perpSpace g x (s x) hsne, hdim]
    omega
  let Kopen : TopologicalSpace.Opens (perpSpace g x (s x)) := ⟨K, hK⟩
  let : Nonempty Kopen := ⟨⟨0, h0K⟩⟩
  refine ⟨phi.target, phi.open_target, ?_, htarget, ?_⟩
  · have hm : phi (0, 0) ∈ phi.target := phi.map_source (hsource.symm ▸ ⟨h0K, h0J⟩)
    rwa [hcenter] at hm
  · exact cone_chart_of_rectangular_metric hperp g Kopen ⟨J, hJ⟩ h0J
      (e x).1 (hpos x hx) hpositive phi hsource hmetric

end DifferentialGeometry.Geometry.Riemannian

end

end

noncomputable section
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] {Y : Type*} [PseudoMetricSpace Y] {m : ℕ}

theorem exists_cone_chart_of_coneDistance
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (e : OpenPartialHomeomorph M (ℝ × Y))
    (hpositive : ∀ z ∈ e.target, 0 < z.1)
    (hdist : ∀ x ∈ e.source, ∀ y ∈ e.source,
      dist x y = Metric.coneDistance (e x) (e y))
    (hdim : Module.finrank ℝ E = m + 1) {p : M} (hp : p ∈ e.source) :
    ∃ U : Set M, p ∈ U ∧ U ⊆ e.source ∧ Nonempty (ConeChart.{_, _, _, 0} m g U) := by
  obtain ⟨U, _, hpU, hsource, hchart⟩ :=
    exists_cone_chart_of_riemannianEDistOf_cone g e
      (fun x hx => hpositive (e x) (e.map_source hx)) (fun x hx y hy => by
        simpa only [← hmetric, edist_dist, ENNReal.toReal_ofReal dist_nonneg] using
          hdist x hx y hy) hdim hp
  exact ⟨U, hpU, hsource, hchart⟩

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ConeChart/Construction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/ConeExclusion.lean ======
section


noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {M : Type*} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  [SigmaCompactSpace M] {W : Type*} [MetricSpace W]

theorem solution_not_rescaled_cone_limit
    {tau : ℝ} (htau : 0 < tau)
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closed (-tau) 0 (by linarith)))
    (hS : IsSolutionOn S)
    (hmetric : ∀ a b : M, edist a b = riemannianEDistOf (S.base.metric 0) a b)
    (hsec : ∀ t ∈ Icc (-tau) 0, SecLower (S.base.metric t) 0 univ)
    (p : M) (hscalar : metricScalarAt (S.base.metric 0) p ≠ 0)
    {q : UniformSpace.Completion W} {d : ℝ}
    (cone : DifferentialGeometry.Toponogov.PuncturedConeApproximation q d)
    (x : ℕ → W) (f : ℕ → M → W) (rho : ℕ → ℝ)
    (hrho : ∀ i, 0 < rho i) (hrho0 : Tendsto rho atTop (𝓝 0))
    (hbase : ∀ i, f i p = x i)
    {R lower B : ℝ} (hR : 0 < R) (hlower : 0 < lower)
    (hcompact : IsCompact (Metric.closedBall p R))
    (hcenter : ∀ᶠ i in atTop, dist (x i : UniformSpace.Completion W) q / rho i ∈ Icc lower B)
    (hcover : ∀ᶠ i in atTop, Metric.closedBall (x i) (R / 4 * rho i) ⊆ f i '' Metric.closedBall p R)
    (hdist : ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
      ∀ a ∈ Metric.closedBall p R, ∀ b ∈ Metric.closedBall p R,
        |dist (f i a) (f i b) / rho i - dist a b| < eps) : False := by
  let _ := cone.angles.metricSpace
  obtain ⟨e, hp, hpositive, he⟩ := cone.exists_cone_coordinates_of_rescaled_convergence
    p x f rho hrho hrho0 hbase hR hlower hcompact hcenter hcover hdist
  obtain ⟨U, hpU, _, ⟨chart⟩⟩ := DifferentialGeometry.Geometry.Riemannian.exists_cone_chart_of_coneDistance
    (S.base.metric 0) hmetric e hpositive he (m := 2) (by simp [ThreeSpace]) hp
  exact solution_cone_terminal_exclusion S hS (show -tau < 0 by linarith)
    (subset_refl _) (subset_refl _) U chart
    (fun t ht a _ v w => hsec t ht a (mem_univ _) v w)
    ⟨p, hpU, hscalar⟩

private theorem actual_curvature_scale_bounds
    (Q A d : ℕ → ℝ) (hA : ∀ i, 0 < A i) (hd : ∀ i, 0 ≤ d i)
    (hQ : Tendsto Q atTop atTop)
    (hratio : Tendsto (fun i => A i / Q i) atTop (𝓝 1))
    {c : ℝ} (hc : 0 < c)
    (hlower : ∀ᶠ i in atTop, c ≤ Q i * d i ^ 2)
    (hupper : ∃ B : ℝ, ∀ᶠ i in atTop, Q i * d i ^ 2 ≤ B) :
    Tendsto A atTop atTop ∧ ∃ B : ℝ,
      ∀ᶠ i in atTop, d i / (1 / Real.sqrt (A i)) ∈ Icc (Real.sqrt (c / 2)) B := by
  have hratio' : ∀ᶠ i in atTop, A i / Q i ∈ Ioo (1 / 2) 2 :=
    hratio.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hcompare : ∀ᶠ i in atTop, Q i / 2 ≤ A i ∧ A i ≤ 2 * Q i := by
    filter_upwards [hratio', hQ.eventually_gt_atTop 0] with i hi hQi
    have hl := (lt_div_iff₀ hQi).mp hi.1
    have hu := (div_lt_iff₀ hQi).mp hi.2
    exact ⟨by linarith only [hl], hu.le⟩
  refine ⟨tendsto_atTop_mono' atTop (hcompare.mono fun _ hi => hi.1)
    (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hQ), ?_⟩
  obtain ⟨B, hB⟩ := hupper
  refine ⟨Real.sqrt (max 1 (2 * B)) + 1, ?_⟩
  filter_upwards [hcompare, hlower, hB] with i hi hlow hup
  let z := d i / (1 / Real.sqrt (A i))
  have hz : 0 ≤ z := div_nonneg (hd i) (one_div_nonneg.mpr (Real.sqrt_nonneg _))
  have hzsq : z ^ 2 = A i * d i ^ 2 := by
    dsimp [z]
    rw [one_div, div_inv_eq_mul, mul_pow, Real.sq_sqrt (hA i).le]
    ring
  have hc0 : 0 ≤ c := hc.le
  have hlo : c / 2 ≤ z ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hi.1 (sq_nonneg (d i))
    rw [hzsq]
    nlinarith only [hh, hlow, hc0]
  have hup' : z ^ 2 ≤ 2 * B := by
    have hh := mul_le_mul_of_nonneg_right hi.2 (sq_nonneg (d i))
    rw [hzsq]
    nlinarith only [hh, hup]
  have hroot : z ≤ Real.sqrt (max 1 (2 * B)) :=
    Real.le_sqrt_of_sq_le (hup'.trans (le_max_right _ _))
  change z ∈ Icc (Real.sqrt (c / 2)) (Real.sqrt (max 1 (2 * B)) + 1)
  exact ⟨(Real.sqrt_le_iff).mpr ⟨hz, hlo⟩, by linarith only [hroot]⟩

private local instance pointedLimitRegular (L : PointedRiemannianManifold.{u, 0, 0} I3) :
    RegularSpace L.M := by
  let _ : LocallyCompactSpace L.M := ChartedSpace.locallyCompactSpace ThreeSpace L.M
  infer_instance

theorem riemannian_rescaled_cone_solution_exclusion
    [ChartedSpace ThreeSpace W] [IsManifold I3 ∞ W]
    (gW : SmoothRiemannianMetric I3 W)
    (hWmetric : ∀ a b : W, edist a b = riemannianEDistOf gW a b)
    {q0 : UniformSpace.Completion W} {d : ℝ}
    (cone : DifferentialGeometry.Toponogov.PuncturedConeApproximation q0 d)
    (x : ℕ → W) (A : ℕ → ℝ) (hA : ∀ n, 0 < A n)
    (hAtop : Tendsto A atTop atTop) (lower B : ℝ) (hlower : 0 < lower)
    (hcenter : ∀ᶠ n in atTop, dist (x n : UniformSpace.Completion W) q0 /
      (1 / Real.sqrt (A n)) ∈ Icc lower B)
    (P : PointedRiemannianManifold.{0, 0, 0} I3) (hpath : PathConnectedSpace P.M)
    (tau : ℝ) (htau : 0 < tau)
    (S : SolutionOn (I := I3) (M := P.M) (RealTimeInterval.closed (-tau) 0 (by linarith)))
    (C : ℕ → P.M → W) (hS : IsSolutionOn S) (hterminal : S.base.metric 0 = P.metric)
    (hsec : ∀ t ∈ Icc (-tau) 0, SecLower (S.base.metric t) 0 univ)
    (hscalar : metricScalarAt P.metric P.basepoint ≠ 0)
    (hbase : ∀ n, C n P.basepoint = x n)
    (r : ℝ) (hr : 0 < r) (hK : IsCompact (riemannianClosedBallOf P.metric P.basepoint r))
    (hcapture : ∀ᶠ n in atTop,
      riemannianClosedBallOf (scaleMetric (A n) (hA n) gW) (x n) (r / 4) ⊆
        (C n) '' riemannianClosedBallOf P.metric P.basepoint r)
    (hdist : ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
      ∀ a ∈ riemannianClosedBallOf P.metric P.basepoint r,
      ∀ b ∈ riemannianClosedBallOf P.metric P.basepoint r,
        |metricDistance (scaleMetric (A n) (hA n) gW) (C n a) (C n b) -
          metricDistance P.metric a b| < eta) : False := by
  let H := fun n => scaleMetric (A n) (hA n) gW
  let _ : PathConnectedSpace P.M := hpath
  let _ : PseudoMetricSpace P.M := P.metric.toPseudoMetricSpace
  let _ : MetricSpace P.M := MetricSpace.ofT0PseudoMetricSpace P.M
  have hPmetric : ∀ a b : P.M, edist a b = riemannianEDistOf P.metric a b := fun _ _ => rfl
  let rho := fun n => 1 / Real.sqrt (A n)
  have hrho (n : ℕ) : 0 < rho n := one_div_pos.mpr (Real.sqrt_pos.mpr (hA n))
  have hrho0 : Tendsto rho atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hAtop)
  have hballP : riemannianClosedBallOf P.metric P.basepoint r = Metric.closedBall P.basepoint r := by
    ext y
    change riemannianEDistOf P.metric P.basepoint y ≤ ENNReal.ofReal r ↔ dist y P.basepoint ≤ r
    rw [← hPmetric, edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le, dist_comm]
  have hballH (n : ℕ) : riemannianClosedBallOf (H n) (x n) (r / 4) =
      Metric.closedBall (x n) (r / 4 * rho n) := by
    have hscale : r / 4 = Real.sqrt (A n) * (r / 4 * rho n) := by
      dsimp [rho]
      field_simp [(Real.sqrt_pos.mpr (hA n)).ne']
    dsimp only [H]
    conv_lhs => rw [hscale]
    rw [riemannianClosedBallOf_scaleMetric]
    ext y
    change riemannianEDistOf gW (x n) y ≤ ENNReal.ofReal (r / 4 * rho n) ↔
      dist y (x n) ≤ r / 4 * rho n
    rw [← hWmetric, edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity), dist_comm]
  have hdistP (a b : P.M) : metricDistance P.metric a b = dist a b := by
    rw [metricDistance, ← hPmetric, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hdistH (n : ℕ) (a b : W) : metricDistance (H n) a b = dist a b / rho n := by
    rw [metricDistance, edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ← hWmetric, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
    dsimp [rho]
    rw [one_div, div_inv_eq_mul, mul_comm]
  apply solution_not_rescaled_cone_limit htau S hS
    (fun a b => by rw [hterminal]; exact hPmetric a b) hsec P.basepoint
    (by rw [hterminal]; exact hscalar) cone
    x C rho hrho hrho0 hbase hr hlower
    (by rwa [← hballP]) hcenter
  · filter_upwards [hcapture] with n hn
    have hc := hn
    change riemannianClosedBallOf (H n) (x n) (r / 4) ⊆
      (C n) '' riemannianClosedBallOf P.metric P.basepoint r at hc
    rwa [hballH, hballP] at hc
  · intro eta heta
    filter_upwards [hdist eta heta] with n hn
    intro a ha b hb
    have hh := hn a (hballP.symm ▸ ha) b (hballP.symm ▸ hb)
    change |metricDistance (H n) (C n a) (C n b) - metricDistance P.metric a b| < eta at hh
    rwa [hdistH, hdistP] at hh

theorem rescaled_end_cone_exclusion
    [ChartedSpace ThreeSpace W] [IsManifold I3 ∞ W]
    (gW : SmoothRiemannianMetric I3 W)
    (hWmetric : ∀ a b : W, edist a b = riemannianEDistOf gW a b)
    {q0 : UniformSpace.Completion W} {d : ℝ}
    (cone : DifferentialGeometry.Toponogov.PuncturedConeApproximation q0 d)
    (x : ℕ → W) (j : ℕ → ℕ) (hj : StrictMono j) (A : ℕ → ℝ) (hA : ∀ n, 0 < A n)
    (Q : ℕ → ℝ) (hQ : Tendsto Q atTop atTop)
    (hratio : Tendsto (fun n => A n / Q (j n)) atTop (𝓝 1))
    {c : ℝ} (hc : 0 < c)
    (hlower : ∀ᶠ n in atTop, c ≤ Q n * dist (x n : UniformSpace.Completion W) q0 ^ 2)
    (hupper : ∃ B : ℝ, ∀ᶠ n in atTop, Q n * dist (x n : UniformSpace.Completion W) q0 ^ 2 ≤ B)
    (P : PointedRiemannianManifold.{0, 0, 0} I3) (hpath : PathConnectedSpace P.M)
    (tau : ℝ) (htau : 0 < tau)
    (S : SolutionOn (I := I3) (M := P.M) (RealTimeInterval.closed (-tau) 0 (by linarith)))
    (C : ℕ → P.M → W) (hS : IsSolutionOn S) (hterminal : S.base.metric 0 = P.metric)
    (hsec : ∀ t ∈ Icc (-tau) 0, SecLower (S.base.metric t) 0 univ)
    (hscalar : metricScalarAt P.metric P.basepoint ≠ 0)
    (hbase : ∀ n, C n P.basepoint = x (j n))
    (r : ℝ) (hr : 0 < r) (hK : IsCompact (riemannianClosedBallOf P.metric P.basepoint r))
    (hcapture : ∀ᶠ n in atTop,
      riemannianClosedBallOf (scaleMetric (A n) (hA n) gW) (x (j n)) (r / 4) ⊆
        (C n) '' riemannianClosedBallOf P.metric P.basepoint r)
    (hdist : ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
      ∀ a ∈ riemannianClosedBallOf P.metric P.basepoint r,
      ∀ b ∈ riemannianClosedBallOf P.metric P.basepoint r,
        |metricDistance (scaleMetric (A n) (hA n) gW) (C n a) (C n b) -
          metricDistance P.metric a b| < eta) : False := by
  have hupper' : ∃ B : ℝ, ∀ᶠ n in atTop,
      Q (j n) * dist (x (j n) : UniformSpace.Completion W) q0 ^ 2 ≤ B := by
    obtain ⟨B, hB⟩ := hupper
    exact ⟨B, hj.tendsto_atTop hB⟩
  obtain ⟨hAtop, B, hcenter⟩ := actual_curvature_scale_bounds (fun n => Q (j n)) A
    (fun n => dist (x (j n) : UniformSpace.Completion W) q0) hA (fun _ => dist_nonneg)
    (hQ.comp hj.tendsto_atTop) hratio hc (hj.tendsto_atTop hlower) hupper'
  exact riemannian_rescaled_cone_solution_exclusion gW hWmetric cone (fun n => x (j n)) A hA hAtop (Real.sqrt (c / 2)) B
    (Real.sqrt_pos.mpr (half_pos hc)) hcenter
    P hpath tau htau S C hS hterminal hsec hscalar hbase r hr hK hcapture hdist

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/ConeExclusion.lean ======
