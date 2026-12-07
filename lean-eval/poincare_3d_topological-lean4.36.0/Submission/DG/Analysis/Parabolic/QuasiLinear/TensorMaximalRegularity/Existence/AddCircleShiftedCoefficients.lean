-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/IteratedDerivative/PiLp.lean, DifferentialGeometry/Analysis/Calculus/IteratedDerivative/ScalarJets.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Duhamel/AddCircleBaselineDependence.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Duhamel/AddCircleDriftBounds.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Duhamel/AddCircleIteratedDerivativeSource.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Duhamel/AddCircleSecondDerivativeSource.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Duhamel/AddCircleSourceContinuity.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Existence/AddCircleContractionRadius.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Existence/AddCircleResidualContinuity.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Existence/AddCircleDerivativeForcingLift.lean, DifferentialGeometry/Analysis/Spectral/Tensor/ChartTensor/Inner/OpenSubtype.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Solution/PointwiseEquation.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Solution/AddCircleDerivativeContinuity.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleParameterNorm.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Embedding/LpInclusion.lean, DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Bochner/PairedSmallness.lean, DifferentialGeometry/Analysis/Parabolic/TimeSobolev/H1/Classical.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Solution/ClassicalEquation.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Existence/AddCircleShiftedCoefficients.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.AddCircleLinearizedBaseline
import Submission.DG.Analysis.FunctionalAnalysis.PiLpOperators
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.AddCircleLinearizedOperators
import Submission.DG.Analysis.Parabolic.TimeSobolev.Bochner.AffineMajorant
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleIteratedMultiplication
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleMultiplication
import Submission.DG.Analysis.Parabolic.TimeSobolev.Bochner.L2
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Submission.DG.Analysis.Integration.Lp.PiLp
import Submission.DG.Analysis.Integration.Lp.BoundedConvergence
import Submission.DG.Analysis.Integration.Lp.ContinuousOn
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.LinearTimeDependentStability
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.AddCircleLinearizedLift
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.HeatTraceLift
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.AddCircleIteratedDerivativeContinuity
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.AddCircleForcingContinuity
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.Inner.InnerBridge
import Submission.DG.Topology.Manifold.OpenSubtypeModel
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleClassicalDerivative
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Basic
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Scalar.Multiplication
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleDerivativeLift
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.AddCircleDifferentiation
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.Inclusion
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.ContinuousRepresentative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleLaplacianNorm
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Parametric.ScalarComposition
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion
import Submission.DG.Analysis.FunctionalAnalysis.PiLpMap
import Mathlib.Analysis.Calculus.MeanValue
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.FiniteProduct
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Embedding.ScalarContinuousInjective
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Module
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Submission.DG.Topology.ContinuousMap.CompactRange
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Parametric.AddCircleTimeCompositionContinuity
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Approximation.Slice
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.Local
import Submission.DG.Analysis.Parabolic.TimeSobolev.TimeH1Multiplication
import Submission.DG.Topology.Compactness.TimeInterval
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Parametric.TranslatedComposition
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.ShiftedTimeDependent
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleIteratedDerivative
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.ShiftedCoefficients
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.AddCircleForcing
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Parametric.AddCircleLpCompositionContinuity
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleLaplacian
import Submission.DG.Topology.Manifold.AddCircle
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleDerivative
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Embedding.ScalarContinuous
import Submission.DG.Analysis.Sobolev.TensorHilbert.OperatorField.Parametric.ScalarSmulJet

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/IteratedDerivative/PiLp.lean ======
section


open scoped ENNReal

namespace PiLp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
variable {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] [∀ i, NormedSpace 𝕜 (β i)]
variable {f g : 𝕜 → PiLp p β} {m : ℕ} {x : 𝕜}

theorem iteratedDeriv_apply (hf : ContDiffAt 𝕜 m f x) (i : ι) :
    iteratedDeriv m (fun y => f y i) x = (iteratedDeriv m f x) i := by
  let L : PiLp p β →L[𝕜] β i := PiLp.proj p β i
  change iteratedDeriv m (L ∘ f) x = L (iteratedDeriv m f x)
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hf le_rfl]
  rfl

theorem norm_iteratedDeriv_apply_sub_le
    (hf : ContDiffAt 𝕜 m f x) (hg : ContDiffAt 𝕜 m g x) (i : ι) :
    ‖iteratedDeriv m (fun y => f y i) x - iteratedDeriv m (fun y => g y i) x‖ ≤
      ‖iteratedDeriv m f x - iteratedDeriv m g x‖ := by
  rw [iteratedDeriv_apply hf, iteratedDeriv_apply hg]
  exact PiLp.norm_apply_le (iteratedDeriv m f x - iteratedDeriv m g x) i

end PiLp
end
-- ====== end DifferentialGeometry/Analysis/Calculus/IteratedDerivative/PiLp.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/IteratedDerivative/ScalarJets.lean ======
section


noncomputable section
open Set
open scoped ContDiff Topology
namespace DifferentialGeometry.Analysis

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def scalarJetProjection {m k : ℕ} (h : m ≤ k) :
    (ℝ × ℝ × (Fin k → F)) →L[ℝ] (ℝ × ℝ × (Fin m → F)) :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin k → F))).prod
    (((ContinuousLinearMap.fst ℝ ℝ (Fin k → F)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin k → F)))).prod
      (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (Fin.castLE h i)).comp
        ((ContinuousLinearMap.snd ℝ ℝ (Fin k → F)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin k → F))))))

@[simp]
theorem scalarJetProjection_apply {m k : ℕ} (h : m ≤ k)
    (p : ℝ × ℝ × (Fin k → F)) :
    scalarJetProjection h p = (p.1, p.2.1, fun i => p.2.2 (Fin.castLE h i)) := rfl

private def scalarJetTangent (k : ℕ) (p : ℝ × ℝ × (Fin (k + 1) → F)) :
    ℝ × ℝ × (Fin k → F) := (0, 1, fun i => p.2.2 i.succ)

def scalarJetProlongation {m : ℕ} (Φ : ℝ × ℝ × (Fin m → F) → G) :
    (n : ℕ) → (ℝ × ℝ × (Fin (m + n) → F)) → G
  | 0 => Φ
  | n + 1 => fun p => fderiv ℝ (scalarJetProlongation Φ n)
      (scalarJetProjection (Nat.le_succ (m + n)) p) (scalarJetTangent (m + n) p)

@[simp]
theorem scalarJetProlongation_zero {m : ℕ} (Φ : ℝ × ℝ × (Fin m → F) → G) :
    scalarJetProlongation Φ 0 = Φ := rfl

private theorem contDiff_scalarJetTangent (k : ℕ) :
    ContDiff ℝ ∞ (scalarJetTangent (F := F) k) := by
  apply ContDiff.prodMk contDiff_const
  apply ContDiff.prodMk contDiff_const
  exact contDiff_pi.mpr fun i =>
    (contDiff_apply ℝ (fun _ => F) i.succ).comp (contDiff_snd.comp contDiff_snd)

theorem contDiffOn_scalarJetProlongation {m : ℕ}
    {Φ : ℝ × ℝ × (Fin m → F) → G} {U : Set (ℝ × ℝ × (Fin m → F))}
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) (n : ℕ) :
    ContDiffOn ℝ ∞ (scalarJetProlongation Φ n)
      (scalarJetProjection (Nat.le_add_right m n) ⁻¹' U) := by
  induction n with
  | zero =>
    have hset : scalarJetProjection (F := F) (Nat.le_add_right m 0) ⁻¹' U = U := by
      ext p
      rfl
    rw [hset]
    exact hΦ
  | succ n ih =>
    have hopen : IsOpen (scalarJetProjection (F := F) (Nat.le_add_right m n) ⁻¹' U) :=
      hU.preimage (scalarJetProjection _).continuous
    have hd := ih.fderiv_of_isOpen hopen (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    have hcomp := hd.comp
      (s := scalarJetProjection (F := F) (Nat.le_succ (m + n)) ⁻¹'
        (scalarJetProjection (F := F) (Nat.le_add_right m n) ⁻¹' U))
      ((scalarJetProjection (F := F) (Nat.le_succ (m + n))).contDiff.contDiffOn)
      (fun p hp => hp)
    exact hcomp.clm_apply (contDiff_scalarJetTangent (F := F) (m + n)).contDiffOn

theorem hasDerivAt_scalarJetTuple_of_contDiffOn {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) {V : Set ℝ} (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V)
    (m : ℕ) (t : ℝ) {x : ℝ} (hx : x ∈ V) :
    HasDerivAt (fun y => (t, y, fun i : Fin m => iteratedDeriv i.val g y))
      (0, 1, fun i : Fin m => iteratedDeriv (i.val + 1) g x) x := by
  have hpi : HasDerivAt (fun y => fun i : Fin m => iteratedDeriv i.val g y)
      (fun i : Fin m => iteratedDeriv (i.val + 1) g x) x := by
    apply hasDerivAt_pi.mpr
    intro i
    have hi := hg.differentiableOn_iteratedDerivWithin
      (m := i.val) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top i.val)) hV.uniqueDiffOn
    have hd : DifferentiableAt ℝ (iteratedDerivWithin i.val g V) x :=
      (hi x hx).differentiableAt (hV.mem_nhds hx)
    have heq : iteratedDeriv i.val g =ᶠ[𝓝 x] iteratedDerivWithin i.val g V := by
      filter_upwards [hV.mem_nhds hx] with y hy
      exact (iteratedDerivWithin_of_isOpen hV hy).symm
    have hdi := hd.congr_of_eventuallyEq heq
    convert hdi.hasDerivAt using 1
    rw [iteratedDeriv_succ]
  exact (hasDerivAt_const (x := x) t).prodMk ((hasDerivAt_id x).prodMk hpi)

theorem hasDerivAt_scalarJetTuple {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) (hg : ContDiff ℝ ∞ g) (m : ℕ) (t x : ℝ) :
    HasDerivAt (fun y => (t, y, fun i : Fin m => iteratedDeriv i.val g y))
      (0, 1, fun i : Fin m => iteratedDeriv (i.val + 1) g x) x := by
  exact hasDerivAt_scalarJetTuple_of_contDiffOn g isOpen_univ hg.contDiffOn m t (mem_univ x)

theorem iteratedDeriv_eq_scalarJetProlongation_of_contDiffOn {m : ℕ}
    {Φ : ℝ × ℝ × (Fin m → F) → G} {U : Set (ℝ × ℝ × (Fin m → F))}
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) {g : ℝ → F} {V : Set ℝ}
    (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V) (t : ℝ)
    (hmap : ∀ x ∈ V, (t, x, fun i : Fin m => iteratedDeriv i.val g x) ∈ U)
    (n : ℕ) {x : ℝ} (hx : x ∈ V) :
    iteratedDeriv n (fun y => Φ (t, y, fun i : Fin m => iteratedDeriv i.val g y)) x =
      scalarJetProlongation Φ n (t, x, fun i : Fin (m + n) => iteratedDeriv i.val g x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : (fun y => iteratedDeriv n
        (fun z => Φ (t, z, fun i : Fin m => iteratedDeriv i.val g z)) y) =ᶠ[𝓝 x]
        (fun y => scalarJetProlongation Φ n
          (t, y, fun i : Fin (m + n) => iteratedDeriv i.val g y)) := by
      filter_upwards [hV.mem_nhds hx] with y hy
      exact ih hy
    rw [heq.deriv_eq]
    have hdn := contDiffOn_scalarJetProlongation hU hΦ n
    have hopen : IsOpen (scalarJetProjection (F := F) (Nat.le_add_right m n) ⁻¹' U) :=
      hU.preimage (scalarJetProjection _).continuous
    have hmem : (t, x, fun i : Fin (m + n) => iteratedDeriv i.val g x) ∈
        scalarJetProjection (F := F) (Nat.le_add_right m n) ⁻¹' U := hmap x hx
    have hdiff := (hdn.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_scalarJetTuple_of_contDiffOn g hV hg (m + n) t hx)).deriv

theorem iteratedDeriv_eq_scalarJetProlongation {m : ℕ}
    {Φ : ℝ × ℝ × (Fin m → F) → G} {U : Set (ℝ × ℝ × (Fin m → F))}
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) {g : ℝ → F}
    (hg : ContDiff ℝ ∞ g) (t : ℝ)
    (hmap : ∀ x : ℝ, (t, x, fun i : Fin m => iteratedDeriv i.val g x) ∈ U)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y => Φ (t, y, fun i : Fin m => iteratedDeriv i.val g y)) x =
      scalarJetProlongation Φ n (t, x, fun i : Fin (m + n) => iteratedDeriv i.val g x) := by
  exact iteratedDeriv_eq_scalarJetProlongation_of_contDiffOn hU hΦ isOpen_univ hg.contDiffOn t
    (fun x _ => hmap x) n (mem_univ x)

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/IteratedDerivative/ScalarJets.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Duhamel/AddCircleBaselineDependence.lean ======
section


noncomputable section

open Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private def parameterDerivativeBaselineCoefficientL
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2)) →L[ℝ]
      TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ]
        PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)) :=
  let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
  let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((2 : ℕ) : ℝ))
  let D := parameterDerivativeHs g 1
  let Q := K.comp (parameterSecondDerivativeHs g 2)
  let m := scalarHsMul g 1 (by norm_num)
  ContinuousLinearMap.flip
    ((ContinuousLinearMap.piLpMapL 2).comp
      (ContinuousLinearMap.pi fun _ : ι =>
        ((D.comp Q).precomp _).comp (m.comp J) +
          ((J.comp Q).precomp _).comp (m.comp D)))

theorem tendsto_parameterDerivativeBaselineForcingLp
    {Ω X ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2)))
    (f0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2)))
    (a : X → Lp (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) p μ)
    (a0 : Lp (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) p μ)
    (b : X → Lp (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) p μ)
    (b0 : Lp (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) p μ)
    (hf : Tendsto f l (𝓝 f0)) (ha : Tendsto a l (𝓝 a0)) (hb : Tendsto b l (𝓝 b0)) :
    Tendsto (fun x => parameterDerivativeBaselineForcingLp g (f x) (a x) (b x)) l
      (𝓝 (parameterDerivativeBaselineForcingLp g f0 a0 b0)) := by
  let A := parameterDerivativeBaselineCoefficientL (ι := ι) g
  let D := ContinuousLinearMap.piLpMap 2 (fun _ : ι => parameterDerivativeHs g 1)
  have heq (f' : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2)))
      (a' : Lp (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) p μ)
      (b' : Lp (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) p μ) :
      parameterDerivativeBaselineForcingLp g f' a' b' =
        A.compLpL₂ p μ f' a' + D.compLpL p μ b' := by
    apply Lp.ext
    filter_upwards [parameterDerivativeBaselineForcingLp_ae g f' a' b',
      Lp.coeFn_add (A.compLpL₂ p μ f' a') (D.compLpL p μ b'),
      (A f').coeFn_compLp a', D.coeFn_compLpL b'] with t ht hadd hA hD
    change A.compLpL₂ p μ f' a' t = A f' (a' t) at hA
    rw [ht, hadd, Pi.add_apply, hA, hD]
    apply PiLp.ext
    intro i
    rfl
  have hA := ((A.compLpL₂ p μ).continuous₂.tendsto _).comp (hf.prodMk_nhds ha)
  have hD := (D.compLpL p μ).continuous.tendsto b0 |>.comp hb
  have h := hA.add hD
  change Tendsto (fun x => A.compLpL₂ p μ (f x) (a x) + D.compLpL p μ (b x)) l
    (𝓝 (A.compLpL₂ p μ f0 a0 + D.compLpL p μ b0)) at h
  simpa only [heq] using h

end AddCircle

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Duhamel/AddCircleBaselineDependence.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Duhamel/AddCircleDriftBounds.lean ======
section


noncomputable section

open MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

variable {ι : Type*} [Fintype ι]

theorem norm_parameterDriftOperatorHsPi_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a : TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) :
    let D : TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ] TensorHs g 0 0 ((1 : ℕ) : ℝ) := parameterDerivativeHs g 1
    let m : TensorHs g 0 0 ((1 : ℕ) : ℝ) →L[ℝ] TensorHs g 0 0 ((1 : ℕ) : ℝ) →L[ℝ] TensorHs g 0 0 ((1 : ℕ) : ℝ) := scalarHsMul g 1 (by norm_num)
    let d : TensorHs g 0 0 ((1 : ℕ) : ℝ) := ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianDriftCoefficient g))
    ‖parameterDriftOperatorHsPi (ι := ι) g a‖ ≤
      (‖m‖ * ‖D‖ ^ 2) * ‖a‖ + ‖m‖ * ‖d‖ * ‖D‖ := by
  intro D m d
  have hbase : ‖parameterDriftOperatorHsPi (ι := ι) g a‖ ≤
      ‖m‖ * ‖D a - d‖ * ‖D‖ := by
    apply ContinuousLinearMap.norm_piLpMap_le _ (by positivity)
    intro i
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (m.le_opNorm _) (norm_nonneg _))
  calc
    _ ≤ ‖m‖ * ‖D a - d‖ * ‖D‖ := hbase
    _ ≤ ‖m‖ * (‖D‖ * ‖a‖ + ‖d‖) * ‖D‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_sub_le (D a) d).trans (add_le_add (D.le_opNorm a) le_rfl)
    _ = _ := by ring

theorem norm_parameterDriftOperatorH0Pi_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a : TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) :
    let C := (scalarH1ToContinuous g).comp (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
    let D : TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ] TensorHs g 0 0 ((1 : ℕ) : ℝ) := parameterDerivativeHs g 1
    let D₀ := Z.comp (parameterDerivativeHs g 0)
    let m := scalarH0ContinuousMul g
    let d : TensorHs g 0 0 ((1 : ℕ) : ℝ) := ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianDriftCoefficient g))
    ‖parameterDriftOperatorH0Pi (ι := ι) g a‖ ≤
      (‖m‖ * ‖C‖ * ‖D‖ * ‖D₀‖) * ‖a‖ + ‖m‖ * ‖C‖ * ‖d‖ * ‖D₀‖ := by
  intro C Z D D₀ m d
  have hbase : ‖parameterDriftOperatorH0Pi (ι := ι) g a‖ ≤
      ‖m‖ * (‖C‖ * ‖D a - d‖) * ‖D₀‖ := by
    apply ContinuousLinearMap.norm_piLpMap_le _ (by positivity)
    intro i
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (m.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (C.le_opNorm _) (norm_nonneg _))
  calc
    _ ≤ ‖m‖ * (‖C‖ * ‖D a - d‖) * ‖D₀‖ := hbase
    _ ≤ ‖m‖ * (‖C‖ * (‖D‖ * ‖a‖ + ‖d‖)) * ‖D₀‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_sub_le (D a) d).trans (add_le_add (D.le_opNorm a) le_rfl)
    _ = _ := by ring

theorem norm_toLp_parameterDriftOperatorHsPi_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (a : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T) :
    let D : TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ] TensorHs g 0 0 ((1 : ℕ) : ℝ) := parameterDerivativeHs g 1
    let m : TensorHs g 0 0 ((1 : ℕ) : ℝ) →L[ℝ] TensorHs g 0 0 ((1 : ℕ) : ℝ) →L[ℝ] TensorHs g 0 0 ((1 : ℕ) : ℝ) := scalarHsMul g 1 (by norm_num)
    let d : TensorHs g 0 0 ((1 : ℕ) : ℝ) := ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianDriftCoefficient g))
    let h := memLp_parameterDriftOperatorHsPi (ι := ι) g (Lp.memLp a)
    ‖h.toLp (fun t => parameterDriftOperatorHsPi (ι := ι) g (a t))‖ ≤
      (‖m‖ * ‖D‖ ^ 2) * ‖a‖ + Real.sqrt T * (‖m‖ * ‖d‖ * ‖D‖) := by
  intro D m d h
  apply timeL2_norm_le_of_ae_affine_bound _ a (by positivity) (by positivity)
  filter_upwards [h.coeFn_toLp] with t ht
  rw [ht]
  exact norm_parameterDriftOperatorHsPi_le g (a t)

theorem norm_toLp_parameterDriftOperatorH0Pi_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (a : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T) :
    let C := (scalarH1ToContinuous g).comp (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
    let D : TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ] TensorHs g 0 0 ((1 : ℕ) : ℝ) := parameterDerivativeHs g 1
    let D₀ := Z.comp (parameterDerivativeHs g 0)
    let m := scalarH0ContinuousMul g
    let d : TensorHs g 0 0 ((1 : ℕ) : ℝ) := ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianDriftCoefficient g))
    let h := memLp_parameterDriftOperatorH0Pi (ι := ι) g (Lp.memLp a)
    ‖h.toLp (fun t => parameterDriftOperatorH0Pi (ι := ι) g (a t))‖ ≤
      (‖m‖ * ‖C‖ * ‖D‖ * ‖D₀‖) * ‖a‖ +
        Real.sqrt T * (‖m‖ * ‖C‖ * ‖d‖ * ‖D₀‖) := by
  intro C Z D D₀ m d h
  apply timeL2_norm_le_of_ae_affine_bound _ a (by positivity) (by positivity)
  filter_upwards [h.coeFn_toLp] with t ht
  rw [ht]
  exact norm_parameterDriftOperatorH0Pi_le g (a t)

end AddCircle
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Duhamel/AddCircleDriftBounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Duhamel/AddCircleIteratedDerivativeSource.lean ======
section


noncomputable section
open MeasureTheory Set
open scoped Manifold ContDiff ENNReal
namespace AddCircle
open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

def iteratedParameterDerivativeSourceHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (f₀ : TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2))
    (a b : TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))
    (v : TensorHs g 0 0 ((1 + k : ℕ) : ℝ)) : TensorHs g 0 0 ((1 : ℕ) : ℝ) :=
  let Ra := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by push_cast; linarith : ((1 + k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
  let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by exact_mod_cast (show 1 ≤ k + 3 by omega) : ((1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
  let A₁ := (iteratedParameterDerivativeHs g 1 1).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 + 1 ≤ k + 3 by omega) :
        ((1 + 1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)))
  let D := (iteratedParameterDerivativeHs g 1 (k + 2)).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((1 + (k + 2) : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)))
  let P := (iteratedParameterDerivativeHs g 1 (k + 1)).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 + (k + 1) ≤ k + 3 by omega) :
        ((1 + (k + 1) : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)))
  let q₀ := parameterSecondDerivativeHs g (k + 3) f₀
  let M := scalarHsMul g 1 (by norm_num)
  iteratedParameterDerivativeMulRemainderHs g 1 (by omega) k (Ra a) v +
    M (A a) (D q₀) + ((k + 2 : ℕ) : ℝ) • M (A₁ a) (P q₀) + D b

theorem memLp_iteratedParameterDerivativeSourceHs_of_continuousOn
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (f₀ : TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2)) {T : ℝ}
    (a b : timeL2 (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) T)
    {v : ℝ → TensorHs g 0 0 ((1 + k : ℕ) : ℝ)} (hv : ContinuousOn v (Icc 0 T)) :
    MemLp (fun t => iteratedParameterDerivativeSourceHs g k f₀ (a t) (b t) (v t))
      2 (timeMeasure T) := by
  let Ra := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by push_cast; linarith : ((1 + k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
  let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by exact_mod_cast (show 1 ≤ k + 3 by omega) : ((1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
  let A₁ := (iteratedParameterDerivativeHs g 1 1).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 + 1 ≤ k + 3 by omega) :
        ((1 + 1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)))
  let D := (iteratedParameterDerivativeHs g 1 (k + 2)).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((1 + (k + 2) : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)))
  let P := (iteratedParameterDerivativeHs g 1 (k + 1)).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 + (k + 1) ≤ k + 3 by omega) :
        ((1 + (k + 1) : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)))
  let q₀ := parameterSecondDerivativeHs g (k + 3) f₀
  let M := scalarHsMul g 1 (by norm_num)
  let R := iteratedParameterDerivativeMulRemainderHs g 1 (by omega) k
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hvm : AEStronglyMeasurable v (timeMeasure T) :=
    hv.aestronglyMeasurable measurableSet_Icc
  have hvb : ∀ᵐ t ∂timeMeasure T, ‖v t‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    exact hC t ht
  have hR := R.memLp_of_bilin 2 ((Lp.memLp a).continuousLinearMap_comp Ra)
    (memLp_top_of_bound hvm C hvb)
  have hA := (Lp.memLp a).continuousLinearMap_comp ((M.flip (D q₀)).comp A)
  have hD := ((Lp.memLp a).continuousLinearMap_comp
    ((M.flip (P q₀)).comp A₁)).const_smul ((k + 2 : ℕ) : ℝ)
  have hb := (Lp.memLp b).continuousLinearMap_comp D
  exact ((hR.add hA).add hD).add hb

end AddCircle

end

noncomputable section

open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

theorem tensorHsInclusion_iteratedParameterDerivativeSourceHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (f₀ : TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2))
    (a b : TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))
    (v : TensorHs g 0 0 ((1 + k : ℕ) : ℝ)) :
    let f := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith :
        ((k + 2 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ) + 2) f₀
    let B := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show k + 2 ≤ k + 3 by omega) :
        ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let E₀ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
    let D := E₀.comp ((iteratedParameterDerivativeHs g 0 (k + 2)).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith :
          ((0 + (k + 2) : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ))))
    let W₁ := (iteratedParameterDerivativeHs g 1 (k + 1)).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith :
          ((1 + (k + 1) : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ)))
    let Q := parameterSecondDerivativeHs g (k + 2)
    let Ra := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith :
        ((1 + k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 ≤ k + 3 by omega) :
        ((1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let A₁ := (iteratedParameterDerivativeHs g 1 1).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by exact_mod_cast (show 1 + 1 ≤ k + 3 by omega) :
          ((1 + 1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)))
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
    let C := (scalarH1ToContinuous g).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let m₀ := scalarH0ContinuousMul g
    Z (iteratedParameterDerivativeSourceHs g k f₀ a b v) =
      Z (iteratedParameterDerivativeMulRemainderHs g 1 (by omega) k (Ra a) v) +
        m₀ (C (A a)) (D (Q f)) +
        ((k + 2 : ℕ) : ℝ) • m₀ (C (A₁ a)) (Z (W₁ (Q f))) + D (B b) := by
  intro f B E₀ D W₁ Q Ra A A₁ Z C m₀
  let D₁ := (iteratedParameterDerivativeHs g 1 (k + 2)).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith :
        ((1 + (k + 2) : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)))
  let P₁ := (iteratedParameterDerivativeHs g 1 (k + 1)).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 + (k + 1) ≤ k + 3 by omega) :
        ((1 + (k + 1) : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)))
  let q₀ := parameterSecondDerivativeHs g (k + 3) f₀
  let M := scalarHsMul g 1 (by norm_num)
  have hQ : Q f = B q₀ := by
    exact parameterSecondDerivativeHs_tensorHsInclusion g
      (show k + 2 ≤ k + 3 by omega) f₀
  have hD (w : TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) : Z (D₁ w) = D (B w) := by
    have h := iteratedParameterDerivativeHs_tensorHsInclusion g
      (show 0 ≤ 1 by omega) (k + 2)
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith :
          ((1 + (k + 2) : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)) w)
    have hh := congrArg E₀ h
    simpa only [E₀, Z, D₁, D, B, ContinuousLinearMap.comp_apply,
      ← tensorHsInclusion_trans_apply] using hh.symm
  have hP (w : TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) : P₁ w = W₁ (B w) := by
    simp only [P₁, W₁, B, ContinuousLinearMap.comp_apply,
      ← tensorHsInclusion_trans_apply]
  have hM (x y : TensorHs g 0 0 ((1 : ℕ) : ℝ)) :
      Z (M x y) = m₀ (C x) (Z y) := by
    exact tensorHsInclusion_scalarHsMul_zero g x y
  have hDq : Z (D₁ q₀) = D (Q f) := by
    rw [hD, hQ]
  have hPq : P₁ q₀ = W₁ (Q f) := by
    rw [hQ, hP]
  change Z (iteratedParameterDerivativeMulRemainderHs g 1 (by omega) k (Ra a) v +
      M (A a) (D₁ q₀) + ((k + 2 : ℕ) : ℝ) • M (A₁ a) (P₁ q₀) + D₁ b) = _
  simp only [map_add, map_smul, hM]
  rw [hDq, hPq, hD]

end AddCircle

end

noncomputable section
open MeasureTheory Set
open scoped Manifold ContDiff ENNReal
namespace AddCircle
open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

theorem exists_timeL2_iteratedParameterDerivativeSourceHs_of_continuousOn
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2))) {T : ℝ}
    (a : timeL2 (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) T)
    (b : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))) T)
    (W : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)))
    (hW : ContinuousOn W (Icc 0 T)) :
    let B := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let Q := (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((1 + k : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ))).comp
        ((parameterSecondDerivativeHs g (k + 1)).comp
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ))))
    ∃ S : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T,
      ∀ᵐ t ∂timeMeasure T, ∀ i,
        S t i = iteratedParameterDerivativeSourceHs g k (f₀ i) (a t) (b t i)
          (Q (B (f₀ i) + W t i)) := by
  intro B Q
  let R := fun t => WithLp.toLp 2 (fun i =>
    iteratedParameterDerivativeSourceHs g k (f₀ i) (a t) (b t i)
      (Q (B (f₀ i) + W t i)))
  have hR : MemLp R 2 (timeMeasure T) := by
    apply MemLp.of_eval_piLp
    intro i
    have hbi : MemLp (fun t => b t i) 2 (timeMeasure T) := (Lp.memLp b).eval_piLp i
    have hvi : ContinuousOn (fun t => Q (B (f₀ i) + W t i)) (Icc 0 T) :=
      Q.continuous.comp_continuousOn
        (continuousOn_const.add ((PiLp.continuous_apply 2 _ i).comp_continuousOn hW))
    have hs := memLp_iteratedParameterDerivativeSourceHs_of_continuousOn
      g k (f₀ i) a (hbi.toLp (fun t => b t i)) hvi
    apply hs.ae_eq
    filter_upwards [hbi.coeFn_toLp] with t ht
    change iteratedParameterDerivativeSourceHs g k (f₀ i) (a t)
        ((hbi.toLp (fun t => b t i)) t) (Q (B (f₀ i) + W t i)) = _
    rw [ht]
  refine ⟨hR.toLp R, ?_⟩
  filter_upwards [hR.coeFn_toLp] with t ht
  intro i
  exact congrArg (fun z => z i) ht

end AddCircle

end

noncomputable section
open MeasureTheory Set
open scoped Manifold ContDiff ENNReal
namespace AddCircle
open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

theorem tensorHsInclusion_iteratedParameterDerivativeSourceHs_ae_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (f₀ : TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2)) {T : ℝ}
    (a bHigh : ℝ → TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))
    (b : ℝ → TensorHs g 0 0 ((k + 2 : ℕ) : ℝ))
    (W : ℝ → TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))
    (U : ℝ → TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 2)) :
    let B := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let P := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith :
        ((k + 2 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 2)
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show k + 2 ≤ k + 3 by omega) :
        ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let Qlow := (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((1 + k : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ))).comp
        ((parameterSecondDerivativeHs g (k + 1)).comp
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ))))
    let Qh := parameterSecondDerivativeHs g (k + 2)
    let Rw := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 + k ≤ k + 2 by omega) :
        ((1 + k : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ))
    let Ra := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((1 + k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 ≤ k + 3 by omega) :
        ((1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let A₁ := (iteratedParameterDerivativeHs g 1 1).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by exact_mod_cast (show 1 + 1 ≤ k + 3 by omega) :
          ((1 + 1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)))
    let E₀ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
    let D := E₀.comp ((iteratedParameterDerivativeHs g 0 (k + 2)).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith : ((0 + (k + 2) : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ))))
    let W₁ := (iteratedParameterDerivativeHs g 1 (k + 1)).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith : ((1 + (k + 1) : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ)))
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
    let C := (scalarH1ToContinuous g).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let m := scalarH0ContinuousMul g
    (fun t => J (bHigh t)) =ᵐ[timeMeasure T] b →
    W =ᵐ[timeMeasure T] (fun t => K (U t)) →
    ∀ᵐ t ∂timeMeasure T,
      Z (iteratedParameterDerivativeSourceHs g k f₀ (a t) (bHigh t)
        (Qlow (B f₀ + W t))) =
      Z (iteratedParameterDerivativeMulRemainderHs g 1 (by omega) k
        (Ra (a t)) (Rw (Qh (P f₀ + U t)))) +
        m (C (A (a t))) (D (Qh (P f₀))) +
          ((k + 2 : ℕ) : ℝ) • m (C (A₁ (a t))) (Z (W₁ (Qh (P f₀)))) + D (b t) := by
  intro B P K J Qlow Qh Rw Ra A A₁ E₀ D W₁ Z C m hb hW
  filter_upwards [hb, hW] with t hbt hWt
  have hbase : B f₀ = K (P f₀) := tensorHsInclusion_trans_apply _ _ f₀
  have hv : Qlow (B f₀ + W t) = Rw (Qh (P f₀ + U t)) := by
    rw [hbase, hWt, ← K.map_add]
    have hh := parameterSecondDerivativeHs_tensorHsInclusion g
      (show k + 1 ≤ k + 2 by omega) (P f₀ + U t)
    change Qlow (K (P f₀ + U t)) = _
    simp only [Qlow, K, Qh, ContinuousLinearMap.comp_apply,
      ← tensorHsInclusion_trans_apply]
    rw [hh]
    exact (tensorHsInclusion_trans_apply _ _ _).symm
  have h := tensorHsInclusion_iteratedParameterDerivativeSourceHs
    g k f₀ (a t) (bHigh t) (Qlow (B f₀ + W t))
  change Z (iteratedParameterDerivativeSourceHs g k f₀ (a t) (bHigh t)
      (Qlow (B f₀ + W t))) =
    Z (iteratedParameterDerivativeMulRemainderHs g 1 (by omega) k
      (Ra (a t)) (Qlow (B f₀ + W t))) +
      m (C (A (a t))) (D (Qh (P f₀))) +
        ((k + 2 : ℕ) : ℝ) • m (C (A₁ (a t))) (Z (W₁ (Qh (P f₀)))) +
          D (J (bHigh t)) at h
  simpa only [hbt, hv] using h

end AddCircle

end

noncomputable section
open MeasureTheory Set
open scoped Manifold ContDiff ENNReal
namespace AddCircle
open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

theorem exists_timeL2_tensorHsInclusion_eq_iteratedParameterDerivativeSource
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2))) {T : ℝ}
    (a : timeL2 (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) T)
    (bHigh : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))) T)
    (b : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 2 : ℕ) : ℝ)))
    (W : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)))
    (hWc : ContinuousOn W (Icc 0 T))
    (U : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 2))) :
    let P := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith :
        ((k + 2 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 2)
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show k + 2 ≤ k + 3 by omega) :
        ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let Qh := parameterSecondDerivativeHs g (k + 2)
    let Rw := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 + k ≤ k + 2 by omega) :
        ((1 + k : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ))
    let Ra := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((1 + k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 ≤ k + 3 by omega) :
        ((1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let A₁ := (iteratedParameterDerivativeHs g 1 1).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by exact_mod_cast (show 1 + 1 ≤ k + 3 by omega) :
          ((1 + 1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)))
    let E₀ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
    let D := E₀.comp ((iteratedParameterDerivativeHs g 0 (k + 2)).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith : ((0 + (k + 2) : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ))))
    let W₁ := (iteratedParameterDerivativeHs g 1 (k + 1)).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith : ((1 + (k + 1) : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ)))
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
    let C := (scalarH1ToContinuous g).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let m := scalarH0ContinuousMul g
    (∀ᵐ t ∂timeMeasure T, ∀ i, J (bHigh t i) = b t i) →
    (∀ᵐ t ∂timeMeasure T, ∀ i, W t i = K (U t i)) →
    ∃ S : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T,
      ∀ᵐ t ∂timeMeasure T, ∀ i, Z (S t i) =
      Z (iteratedParameterDerivativeMulRemainderHs g 1 (by omega) k
        (Ra (a t)) (Rw (Qh (P (f₀ i) + U t i)))) +
        m (C (A (a t))) (D (Qh (P (f₀ i)))) +
          ((k + 2 : ℕ) : ℝ) • m (C (A₁ (a t))) (Z (W₁ (Qh (P (f₀ i))))) + D (b t i) := by
  intro P K J Qh Rw Ra A A₁ E₀ D W₁ Z C m hb hW
  let B := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) + 2)
  let Qlow := (tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by push_cast; linarith : ((1 + k : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ))).comp
      ((parameterSecondDerivativeHs g (k + 1)).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ))))
  obtain ⟨S, hS⟩ := exists_timeL2_iteratedParameterDerivativeSourceHs_of_continuousOn
    g k f₀ a bHigh W hWc
  refine ⟨S, ?_⟩
  have hcoordinate : ∀ i, ∀ᵐ t ∂timeMeasure T,
      Z (iteratedParameterDerivativeSourceHs g k (f₀ i) (a t) (bHigh t i)
        (Qlow (B (f₀ i) + W t i))) =
      Z (iteratedParameterDerivativeMulRemainderHs g 1 (by omega) k
        (Ra (a t)) (Rw (Qh (P (f₀ i) + U t i)))) +
        m (C (A (a t))) (D (Qh (P (f₀ i)))) +
          ((k + 2 : ℕ) : ℝ) • m (C (A₁ (a t))) (Z (W₁ (Qh (P (f₀ i))))) + D (b t i) := by
    intro i
    apply tensorHsInclusion_iteratedParameterDerivativeSourceHs_ae_eq
      g k (f₀ i) a (fun t => bHigh t i) (fun t => b t i)
        (fun t => W t i) (fun t => U t i)
    · filter_upwards [hb] with t ht
      exact ht i
    · filter_upwards [hW] with t ht
      exact ht i
  have hall := ae_all_iff.mpr hcoordinate
  filter_upwards [hS, hall] with t ht hh
  intro i
  rw [ht i]
  exact hh i

end AddCircle

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Duhamel/AddCircleIteratedDerivativeSource.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Duhamel/AddCircleSecondDerivativeSource.lean ======
section


noncomputable section

open MeasureTheory Set
open scoped Manifold ContDiff ENNReal

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem memLp_bilinear_of_continuousOn_right
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →L[ℝ] Y →L[ℝ] Z) {T : ℝ} {f : ℝ → X} {w : ℝ → Y}
    (hf : MemLp f 2 (timeMeasure T)) (hw : ContinuousOn w (Icc 0 T)) :
    MemLp (fun t => B (f t) (w t)) 2 (timeMeasure T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hwm : AEStronglyMeasurable w (timeMeasure T) :=
    hw.aestronglyMeasurable measurableSet_Icc
  have hwb : ∀ᵐ t ∂timeMeasure T, ‖w t‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    exact hC t ht
  exact B.memLp_of_bilin 2 hf (memLp_top_of_bound hwm C hwb)

def parameterSecondDerivativeSourceHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f₀ : TensorHs g 0 0 (((3 : ℕ) : ℝ) + 2))
    (a b : TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))
    (v : TensorHs g 0 0 ((1 : ℕ) : ℝ)) : TensorHs g 0 0 ((1 : ℕ) : ℝ) :=
  let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))
  let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)
  let Q := parameterSecondDerivativeHs g 1
  let D := J.comp ((parameterDerivativeHs g 2).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)))
  let q₀ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((3 : ℕ) : ℝ))
      (parameterSecondDerivativeHs g 3 f₀)
  let m := scalarHsMul g 1 (by norm_num)
  m (Q a) v + (2 : ℝ) • m (D a) (D q₀) + m (K a) (Q q₀) + Q b

theorem memLp_parameterSecondDerivativeSourceHs_of_continuousOn
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f₀ : TensorHs g 0 0 (((3 : ℕ) : ℝ) + 2)) {T : ℝ}
    (a b : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) T)
    {v : ℝ → TensorHs g 0 0 ((1 : ℕ) : ℝ)} (hv : ContinuousOn v (Icc 0 T)) :
    MemLp (fun t => parameterSecondDerivativeSourceHs g f₀ (a t) (b t) (v t))
      2 (timeMeasure T) := by
  let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))
  let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)
  let Q := parameterSecondDerivativeHs g 1
  let D := J.comp ((parameterDerivativeHs g 2).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)))
  let q₀ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((3 : ℕ) : ℝ))
      (parameterSecondDerivativeHs g 3 f₀)
  let m := scalarHsMul g 1 (by norm_num)
  have h₁ := memLp_bilinear_of_continuousOn_right m
    ((Lp.memLp a).continuousLinearMap_comp Q) hv
  have h₂ := ((Lp.memLp a).continuousLinearMap_comp
    ((m.flip (D q₀)).comp D)).const_smul (2 : ℝ)
  have h₃ := (Lp.memLp a).continuousLinearMap_comp ((m.flip (Q q₀)).comp K)
  have h₄ := (Lp.memLp b).continuousLinearMap_comp Q
  exact ((h₁.add h₂).add h₃).add h₄

section

open Filter

theorem tensorHsInclusion_parameterSecondDerivativeSourceHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f₀ : TensorHs g 0 0 (((3 : ℕ) : ℝ) + 2))
    (a b : TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))
    (v : TensorHs g 0 0 ((1 : ℕ) : ℝ)) :
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)
    let P := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) + 2 ≤ ((3 : ℕ) : ℝ) + 2)
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
    let C := (scalarH1ToContinuous g).comp (tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let D := (parameterDerivativeHs g 1).comp (tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((2 : ℕ) : ℝ)))
    let Q := (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))).comp
        ((parameterSecondDerivativeHs g 0).comp (tensorHsInclusion
          (g := g) (r := 0) (s := 0)
            (by norm_num : ((0 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ))))
    let Q₂ := parameterSecondDerivativeHs g 2
    let m := scalarH0ContinuousMul g
    Z (parameterSecondDerivativeSourceHs g f₀ a b v) =
      m (C v) (Q (A a)) + m (C (J (A a))) (Q (Q₂ (P f₀))) +
        (2 : ℝ) • m (C (D (A a))) (Z (D (Q₂ (P f₀)))) + Q (A b) := by
  intro A P J Z C D Q Q₂ m
  let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)
  let Dh := J.comp ((parameterDerivativeHs g 2).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)))
  let q₀ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((3 : ℕ) : ℝ))
      (parameterSecondDerivativeHs g 3 f₀)
  have hK (w : TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) : K w = J (A w) :=
    tensorHsInclusion_trans_apply _ _ w
  have hD (w : TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) : Dh w = D (A w) := by
    have h := parameterDerivativeHs_tensorHsInclusion g (by omega : 1 ≤ 2)
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : ((2 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2) w)
    simpa only [Dh, D, A, J, ContinuousLinearMap.comp_apply,
      ← tensorHsInclusion_trans_apply] using h.symm
  have hQ (w : TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) :
      Z (parameterSecondDerivativeHs g 1 w) = Q (A w) := by
    have h := congrArg (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ)))
        (parameterSecondDerivativeHs_tensorHsInclusion g (by omega : 0 ≤ 1) w).symm
    simpa only [Z, Q, A, ContinuousLinearMap.comp_apply,
      ← tensorHsInclusion_trans_apply] using h
  have hbase : A q₀ = Q₂ (P f₀) := by
    have h := parameterSecondDerivativeHs_tensorHsInclusion g (by omega : 2 ≤ 3) f₀
    simpa only [A, q₀, Q₂, P, ← tensorHsInclusion_trans_apply] using h.symm
  change Z (scalarHsMul g 1 (by norm_num) (parameterSecondDerivativeHs g 1 a) v +
    (2 : ℝ) • scalarHsMul g 1 (by norm_num) (Dh a) (Dh q₀) +
      scalarHsMul g 1 (by norm_num) (K a) (parameterSecondDerivativeHs g 1 q₀) +
        parameterSecondDerivativeHs g 1 b) = _
  simp only [map_add, map_smul]
  rw [tensorHsInclusion_scalarHsMul_zero, tensorHsInclusion_scalarHsMul_zero,
    tensorHsInclusion_scalarHsMul_zero]
  rw [scalarH0ContinuousMul_scalarH1ToContinuous_comm g
    (parameterSecondDerivativeHs g 1 a) v]
  change m (C v) (Z (parameterSecondDerivativeHs g 1 a)) +
    (2 : ℝ) • m (C (Dh a)) (Z (Dh q₀)) +
      m (C (K a)) (Z (parameterSecondDerivativeHs g 1 q₀)) +
        Z (parameterSecondDerivativeHs g 1 b) = _
  simp only [hK, hD, hQ, hbase]
  abel

theorem tensorHsInclusion_parameterSecondDerivativeSourceHs_ae_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f₀ : TensorHs g 0 0 (((3 : ℕ) : ℝ) + 2)) {T : ℝ}
    (aHigh bHigh : ℝ → TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))
    (a b : ℝ → TensorHs g 0 0 ((2 : ℕ) : ℝ))
    (W : ℝ → TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))
    (U : ℝ → TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2)) :
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)
    let P := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) + 2 ≤ ((3 : ℕ) : ℝ) + 2)
    let B := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((3 : ℕ) : ℝ) + 2)
    let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
    let C := (scalarH1ToContinuous g).comp (tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let D := (parameterDerivativeHs g 1).comp (tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((2 : ℕ) : ℝ)))
    let Q := (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))).comp
        ((parameterSecondDerivativeHs g 0).comp (tensorHsInclusion
          (g := g) (r := 0) (s := 0)
            (by norm_num : ((0 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ))))
    let Q₁ := parameterSecondDerivativeHs g 1
    let Q₂ := parameterSecondDerivativeHs g 2
    let m := scalarH0ContinuousMul g
    (fun t => A (aHigh t)) =ᵐ[timeMeasure T] a →
    (fun t => A (bHigh t)) =ᵐ[timeMeasure T] b →
    W =ᵐ[timeMeasure T] (fun t => K (U t)) →
    ∀ᵐ t ∂timeMeasure T,
      Z (parameterSecondDerivativeSourceHs g f₀ (aHigh t) (bHigh t)
        (Q₁ (B f₀ + W t))) =
      m (C (J (Q₂ (P f₀ + U t)))) (Q (a t)) +
        m (C (J (a t))) (Q (Q₂ (P f₀))) +
          (2 : ℝ) • m (C (D (a t))) (Z (D (Q₂ (P f₀)))) + Q (b t) := by
  intro A P B K J Z C D Q Q₁ Q₂ m ha hb hW
  filter_upwards [ha, hb, hW] with t hat hbt hWt
  have hbase : B f₀ = K (P f₀) := tensorHsInclusion_trans_apply _ _ f₀
  have hv : Q₁ (B f₀ + W t) = J (Q₂ (P f₀ + U t)) := by
    rw [hbase, hWt, ← K.map_add]
    exact parameterSecondDerivativeHs_tensorHsInclusion g (by omega : 1 ≤ 2) _
  have h := tensorHsInclusion_parameterSecondDerivativeSourceHs g f₀
    (aHigh t) (bHigh t) (Q₁ (B f₀ + W t))
  change Z (parameterSecondDerivativeSourceHs g f₀ (aHigh t) (bHigh t)
      (Q₁ (B f₀ + W t))) =
    m (C (Q₁ (B f₀ + W t))) (Q (A (aHigh t))) +
      m (C (J (A (aHigh t)))) (Q (Q₂ (P f₀))) +
        (2 : ℝ) • m (C (D (A (aHigh t)))) (Z (D (Q₂ (P f₀)))) +
          Q (A (bHigh t)) at h
  simpa only [hat, hbt, hv] using h

end

theorem memLp_parameterSecondDerivativeSourceHs_piLp_of_continuousOn
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((3 : ℕ) : ℝ) + 2))) {T : ℝ}
    (a : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) T)
    (b : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) T)
    {v : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))}
    (hv : ContinuousOn v (Icc 0 T)) :
    MemLp (fun t => WithLp.toLp 2 (fun i =>
      parameterSecondDerivativeSourceHs g (f₀ i) (a t) (b t i) (v t i)))
        2 (timeMeasure T) := by
  apply MemLp.of_eval_piLp
  intro i
  have hbi : MemLp (fun t => b t i) 2 (timeMeasure T) := (Lp.memLp b).eval_piLp i
  have hvi : ContinuousOn (fun t => v t i) (Icc 0 T) :=
    (PiLp.continuous_apply 2 _ i).comp_continuousOn hv
  have hsource := memLp_parameterSecondDerivativeSourceHs_of_continuousOn
    g (f₀ i) a (hbi.toLp (fun t => b t i)) hvi
  apply hsource.ae_eq
  filter_upwards [hbi.coeFn_toLp] with t ht
  change parameterSecondDerivativeSourceHs g (f₀ i) (a t)
      ((hbi.toLp (fun t => b t i)) t) (v t i) =
    parameterSecondDerivativeSourceHs g (f₀ i) (a t) (b t i) (v t i)
  rw [ht]

def parameterSecondDerivativeSourceTimeL2
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((3 : ℕ) : ℝ) + 2))) {T : ℝ}
    (a : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) T)
    (b : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) T)
    {v : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))}
    (hv : ContinuousOn v (Icc 0 T)) :
    timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T :=
  (memLp_parameterSecondDerivativeSourceHs_piLp_of_continuousOn g f₀ a b hv).toLp
    (fun t => WithLp.toLp 2 (fun i =>
      parameterSecondDerivativeSourceHs g (f₀ i) (a t) (b t i) (v t i)))

theorem parameterSecondDerivativeSourceTimeL2_coe
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((3 : ℕ) : ℝ) + 2))) {T : ℝ}
    (a : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) T)
    (b : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) T)
    {v : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))}
    (hv : ContinuousOn v (Icc 0 T)) :
    ∀ᵐ t ∂timeMeasure T, ∀ i,
      parameterSecondDerivativeSourceTimeL2 g f₀ a b hv t i =
        parameterSecondDerivativeSourceHs g (f₀ i) (a t) (b t i) (v t i) := by
  have h := (memLp_parameterSecondDerivativeSourceHs_piLp_of_continuousOn
    g f₀ a b hv).coeFn_toLp
  filter_upwards [h] with t ht
  intro i
  exact congrArg (fun w => w i) ht

theorem tensorHsInclusion_parameterSecondDerivativeSourceTimeL2_ae_eq
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((3 : ℕ) : ℝ) + 2))) {T : ℝ}
    (aHigh : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) T)
    (bHigh : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) T)
    {v : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))}
    (hv : ContinuousOn v (Icc 0 T))
    (a : ℝ → TensorHs g 0 0 ((2 : ℕ) : ℝ))
    (b : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((2 : ℕ) : ℝ)))
    (W : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    (U : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2))) :
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)
    let P := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) + 2 ≤ ((3 : ℕ) : ℝ) + 2)
    let B := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((3 : ℕ) : ℝ) + 2)
    let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
    let C := (scalarH1ToContinuous g).comp (tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let D := (parameterDerivativeHs g 1).comp (tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((2 : ℕ) : ℝ)))
    let Q := (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))).comp
        ((parameterSecondDerivativeHs g 0).comp (tensorHsInclusion
          (g := g) (r := 0) (s := 0)
            (by norm_num : ((0 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ))))
    let Q₁ := parameterSecondDerivativeHs g 1
    let Q₂ := parameterSecondDerivativeHs g 2
    let m := scalarH0ContinuousMul g
    (fun t => A (aHigh t)) =ᵐ[timeMeasure T] a →
    (∀ᵐ t ∂timeMeasure T, ∀ i, A (bHigh t i) = b t i) →
    (∀ᵐ t ∂timeMeasure T, ∀ i, W t i = K (U t i)) →
    (∀ᵐ t ∂timeMeasure T, ∀ i, v t i = Q₁ (B (f₀ i) + W t i)) →
    ∀ᵐ t ∂timeMeasure T, ∀ i,
      Z (parameterSecondDerivativeSourceTimeL2 g f₀ aHigh bHigh hv t i) =
        m (C (J (Q₂ (P (f₀ i) + U t i)))) (Q (a t)) +
          m (C (J (a t))) (Q (Q₂ (P (f₀ i)))) +
            (2 : ℝ) • m (C (D (a t))) (Z (D (Q₂ (P (f₀ i))))) + Q (b t i) := by
  intro A P B K J Z C D Q Q₁ Q₂ m ha hb hW hV
  have hcoordinate : ∀ i, ∀ᵐ t ∂timeMeasure T,
      Z (parameterSecondDerivativeSourceHs g (f₀ i) (aHigh t) (bHigh t i)
        (Q₁ (B (f₀ i) + W t i))) =
        m (C (J (Q₂ (P (f₀ i) + U t i)))) (Q (a t)) +
          m (C (J (a t))) (Q (Q₂ (P (f₀ i)))) +
            (2 : ℝ) • m (C (D (a t))) (Z (D (Q₂ (P (f₀ i))))) + Q (b t i) := by
    intro i
    apply tensorHsInclusion_parameterSecondDerivativeSourceHs_ae_eq
      g (f₀ i) aHigh (fun t => bHigh t i) a (fun t => b t i)
        (fun t => W t i) (fun t => U t i) ha
    · filter_upwards [hb] with t ht
      exact ht i
    · filter_upwards [hW] with t ht
      exact ht i
  have hall : ∀ᵐ t ∂timeMeasure T, ∀ i,
      Z (parameterSecondDerivativeSourceHs g (f₀ i) (aHigh t) (bHigh t i)
        (Q₁ (B (f₀ i) + W t i))) =
        m (C (J (Q₂ (P (f₀ i) + U t i)))) (Q (a t)) +
          m (C (J (a t))) (Q (Q₂ (P (f₀ i)))) +
            (2 : ℝ) • m (C (D (a t))) (Z (D (Q₂ (P (f₀ i))))) + Q (b t i) :=
    ae_all_iff.mpr hcoordinate
  filter_upwards [parameterSecondDerivativeSourceTimeL2_coe g f₀ aHigh bHigh hv,
    hall, hV] with t ht hcompat hvt
  intro i
  rw [ht i, hvt i]
  exact hcompat i

end AddCircle
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Duhamel/AddCircleSecondDerivativeSource.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Duhamel/AddCircleSourceContinuity.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

theorem tendsto_lp_iteratedParameterDerivativeSourceHs
    {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (f : X → TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2))
    (f0 : TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2))
    (a b : X → Lp (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) p μ)
    (a0 b0 : Lp (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) p μ)
    (v : X → Lp (TensorHs g 0 0 ((1 + k : ℕ) : ℝ)) (⊤ : ℝ≥0∞) μ)
    (v0 : Lp (TensorHs g 0 0 ((1 + k : ℕ) : ℝ)) (⊤ : ℝ≥0∞) μ)
    (S : X → Lp (TensorHs g 0 0 ((1 : ℕ) : ℝ)) p μ)
    (S0 : Lp (TensorHs g 0 0 ((1 : ℕ) : ℝ)) p μ)
    (hf : Tendsto f l (𝓝 f0)) (ha : Tendsto a l (𝓝 a0))
    (hb : Tendsto b l (𝓝 b0)) (hv : Tendsto v l (𝓝 v0))
    (hS : ∀ x, ∀ᵐ t ∂μ,
      S x t = iteratedParameterDerivativeSourceHs g k (f x) (a x t) (b x t) (v x t))
    (hS0 : ∀ᵐ t ∂μ,
      S0 t = iteratedParameterDerivativeSourceHs g k f0 (a0 t) (b0 t) (v0 t)) :
    Tendsto S l (𝓝 S0) := by
  let Ra := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by push_cast; linarith : ((1 + k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
  let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by exact_mod_cast (show 1 ≤ k + 3 by omega) : ((1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
  let A₁ := (iteratedParameterDerivativeHs g 1 1).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 + 1 ≤ k + 3 by omega) :
        ((1 + 1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)))
  let D := (iteratedParameterDerivativeHs g 1 (k + 2)).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((1 + (k + 2) : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)))
  let P := (iteratedParameterDerivativeHs g 1 (k + 1)).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 + (k + 1) ≤ k + 3 by omega) :
        ((1 + (k + 1) : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)))
  let M := scalarHsMul g 1 (by norm_num)
  let Q := parameterSecondDerivativeHs g (k + 3)
  let R := iteratedParameterDerivativeMulRemainderHs g 1 (by omega) k
  let Src := fun f' a' b' v' =>
    R.holderL μ p (⊤ : ℝ≥0∞) p (Ra.compLpL p μ a') v' +
      M.flip.compLpL₂ p μ (D (Q f')) (A.compLpL p μ a') +
      ((k + 2 : ℕ) : ℝ) • M.flip.compLpL₂ p μ (P (Q f')) (A₁.compLpL p μ a') +
      D.compLpL p μ b'
  have hSrc (f' : TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2))
      (a' b' : Lp (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) p μ)
      (v' : Lp (TensorHs g 0 0 ((1 + k : ℕ) : ℝ)) (⊤ : ℝ≥0∞) μ) :
      Src f' a' b' v' =ᵐ[μ] fun t =>
        iteratedParameterDerivativeSourceHs g k f' (a' t) (b' t) (v' t) := by
    let r := R.holderL μ p (⊤ : ℝ≥0∞) p (Ra.compLpL p μ a') v'
    let s := M.flip.compLpL₂ p μ (D (Q f')) (A.compLpL p μ a')
    let z := M.flip.compLpL₂ p μ (P (Q f')) (A₁.compLpL p μ a')
    filter_upwards [Lp.coeFn_add (r + s + ((k + 2 : ℕ) : ℝ) • z) (D.compLpL p μ b'),
      Lp.coeFn_add (r + s) (((k + 2 : ℕ) : ℝ) • z), Lp.coeFn_add r s,
      Lp.coeFn_smul (((k + 2 : ℕ) : ℝ)) z,
      R.coeFn_holder (r := p) (Ra.compLpL p μ a') v', Ra.coeFn_compLpL a',
      (M.flip (D (Q f'))).coeFn_compLp (A.compLpL p μ a'), A.coeFn_compLpL a',
      (M.flip (P (Q f'))).coeFn_compLp (A₁.compLpL p μ a'), A₁.coeFn_compLpL a',
      D.coeFn_compLpL b'] with t h1 h2 h3 h4 hr hra hs hsa hz hza hd
    change (r + s + ((k + 2 : ℕ) : ℝ) • z + D.compLpL p μ b') t = _
    change r t = R ((Ra.compLpL p μ a') t) (v' t) at hr
    change s t = M ((A.compLpL p μ a') t) (D (Q f')) at hs
    change z t = M ((A₁.compLpL p μ a') t) (P (Q f')) at hz
    simp only [Pi.add_apply, Pi.smul_apply] at h1 h2 h3 h4
    rw [h1, h2, h3, h4, hr, hra, hs, hsa, hz, hza, hd]
    rfl
  have hSa (x : X) : S x = Src (f x) (a x) (b x) (v x) :=
    Lp.ext (Filter.EventuallyEq.trans (hS x) (hSrc (f x) (a x) (b x) (v x)).symm)
  have hS0a : S0 = Src f0 a0 b0 v0 := Lp.ext (Filter.EventuallyEq.trans hS0 (hSrc f0 a0 b0 v0).symm)
  have hRa := (Ra.compLpL p μ).continuous.tendsto (a0) |>.comp ha
  have hR := ((R.holderL μ p (⊤ : ℝ≥0∞) p).continuous₂.tendsto _).comp (hRa.prodMk_nhds hv)
  have hDQ := D.continuous.tendsto (Q f0) |>.comp (Q.continuous.tendsto f0 |>.comp hf)
  have hPQ := P.continuous.tendsto (Q f0) |>.comp (Q.continuous.tendsto f0 |>.comp hf)
  have hAa := (A.compLpL p μ).continuous.tendsto a0 |>.comp ha
  have hA₁a := (A₁.compLpL p μ).continuous.tendsto a0 |>.comp ha
  have hM := ((M.flip.compLpL₂ p μ).continuous₂.tendsto _).comp (hDQ.prodMk_nhds hAa)
  have hM₁ := ((M.flip.compLpL₂ p μ).continuous₂.tendsto _).comp (hPQ.prodMk_nhds hA₁a)
  have hDb := (D.compLpL p μ).continuous.tendsto b0 |>.comp hb
  have h := ((hR.add hM).add (hM₁.const_smul (((k + 2 : ℕ) : ℝ)))).add hDb
  change Tendsto (fun x => Src (f x) (a x) (b x) (v x)) l (𝓝 (Src f0 a0 b0 v0)) at h
  simpa only [← hSa, ← hS0a] using h

private theorem iterated_source_coordinate_ae
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (f : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2)))
    (a : Lp (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) 2 μ)
    (b : Lp (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))) 2 μ)
    (v : Lp (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 + k : ℕ) : ℝ))) (⊤ : ℝ≥0∞) μ)
    (S : Lp (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) 2 μ)
    (hS : ∀ᵐ t ∂μ, ∀ i,
      S t i = iteratedParameterDerivativeSourceHs g k (f i) (a t) (b t i) (v t i))
    (i : ι) :
    let B := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) i).compLpL 2 μ
    let V := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => TensorHs g 0 0 ((1 + k : ℕ) : ℝ)) i).compLpL (⊤ : ℝ≥0∞) μ
    let Z := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)) i).compLpL 2 μ
    ∀ᵐ t ∂μ, Z S t = iteratedParameterDerivativeSourceHs g k (f i) (a t) (B b t) (V v t) := by
  intro B V Z
  filter_upwards [hS,
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) i).coeFn_compLpL b,
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => TensorHs g 0 0 ((1 + k : ℕ) : ℝ)) i).coeFn_compLpL v,
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)) i).coeFn_compLpL S]
      with t ht hbt hvt hst
  change B b t = b t i at hbt
  change V v t = v t i at hvt
  change Z S t = S t i at hst
  rw [hst, hbt, hvt]
  exact ht i

theorem tendsto_lp_iteratedParameterDerivativeSourceHs_piLp
    {Ω X ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2)))
    (f0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2)))
    (a : X → Lp (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) 2 μ)
    (a0 : Lp (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) 2 μ)
    (b : X → Lp (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))) 2 μ)
    (b0 : Lp (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))) 2 μ)
    (v : X → Lp (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 + k : ℕ) : ℝ))) (⊤ : ℝ≥0∞) μ)
    (v0 : Lp (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 + k : ℕ) : ℝ))) (⊤ : ℝ≥0∞) μ)
    (S : X → Lp (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) 2 μ)
    (S0 : Lp (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) 2 μ)
    (hf : Tendsto f l (𝓝 f0)) (ha : Tendsto a l (𝓝 a0))
    (hb : Tendsto b l (𝓝 b0)) (hv : Tendsto v l (𝓝 v0))
    (hS : ∀ x, ∀ᵐ t ∂μ, ∀ i,
      S x t i = iteratedParameterDerivativeSourceHs g k (f x i) (a x t) (b x t i) (v x t i))
    (hS0 : ∀ᵐ t ∂μ, ∀ i,
      S0 t i = iteratedParameterDerivativeSourceHs g k (f0 i) (a0 t) (b0 t i) (v0 t i)) :
    Tendsto S l (𝓝 S0) := by
  let B i := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) i).compLpL 2 μ
  let V i := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => TensorHs g 0 0 ((1 + k : ℕ) : ℝ)) i).compLpL (⊤ : ℝ≥0∞) μ
  let Z i := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)) i).compLpL 2 μ
  apply (Lp.tendsto_piLp_iff (𝕜 := ℝ) μ).mpr
  intro i
  change Tendsto (fun x => Z i (S x)) l (𝓝 (Z i S0))
  apply tendsto_lp_iteratedParameterDerivativeSourceHs μ g k
    (fun x => f x i) (f0 i) a (fun x => B i (b x)) a0 (B i b0)
    (fun x => V i (v x)) (V i v0) (fun x => Z i (S x)) (Z i S0)
    ((PiLp.continuous_apply 2 _ i).tendsto f0 |>.comp hf) ha
    ((B i).continuous.tendsto b0 |>.comp hb)
    ((V i).continuous.tendsto v0 |>.comp hv)
  · intro x
    exact iterated_source_coordinate_ae μ g k (f x) (a x) (b x) (v x) (S x) (hS x) i
  · exact iterated_source_coordinate_ae μ g k f0 a0 b0 v0 S0 hS0 i

theorem tendsto_timeL2_iteratedParameterDerivativeSourceHs_of_tendstoUniformlyOn
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) (T : ℝ)
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2)))
    (f0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2)))
    (a : X → timeL2 (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) T)
    (a0 : timeL2 (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) T)
    (b : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))) T)
    (b0 : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))) T)
    (W : X → ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)))
    (W0 : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)))
    (S : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (S0 : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (hf : Tendsto f l (𝓝 f0)) (ha : Tendsto a l (𝓝 a0)) (hb : Tendsto b l (𝓝 b0))
    (hWc : ∀ x, ContinuousOn (W x) (Icc 0 T)) (hW0c : ContinuousOn W0 (Icc 0 T))
    (hW : TendstoUniformlyOn W W0 l (Icc 0 T)) :
    let B := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let Q := (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((1 + k : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ))).comp
        ((parameterSecondDerivativeHs g (k + 1)).comp
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ))))
    (∀ x, ∀ᵐ t ∂timeMeasure T, ∀ i,
      S x t i = iteratedParameterDerivativeSourceHs g k (f x i) (a x t) (b x t i)
        (Q (B (f x i) + W x t i))) →
    (∀ᵐ t ∂timeMeasure T, ∀ i,
      S0 t i = iteratedParameterDerivativeSourceHs g k (f0 i) (a0 t) (b0 t i)
        (Q (B (f0 i) + W0 t i))) →
    Tendsto S l (𝓝 S0) := by
  intro B Q hS hS0
  let Bp := ContinuousLinearMap.piLpMap 2 (fun _ : ι => B)
  let Qp := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Q)
  let w := fun x t => Qp (Bp (f x) + W x t)
  let w0 := fun t => Qp (Bp f0 + W0 t)
  have hwc (x : X) : ContinuousOn (w x) (Icc 0 T) :=
    Qp.continuous.comp_continuousOn (continuousOn_const.add (hWc x))
  have hw0c : ContinuousOn w0 (Icc 0 T) :=
    Qp.continuous.comp_continuousOn (continuousOn_const.add hW0c)
  have hwm (x : X) : MemLp (w x) (⊤ : ℝ≥0∞) (timeMeasure T) :=
    (hwc x).memLp_top_of_isCompact isCompact_Icc measurableSet_Icc
  have hw0m : MemLp w0 (⊤ : ℝ≥0∞) (timeMeasure T) :=
    hw0c.memLp_top_of_isCompact isCompact_Icc measurableSet_Icc
  let v x := (hwm x).toLp (w x)
  let v0 := hw0m.toLp w0
  have hwt : TendstoUniformlyOn w w0 l (Icc 0 T) :=
    Qp.uniformContinuous.comp_tendstoUniformlyOn
      ((((Bp.continuous.tendsto f0).comp hf).tendstoUniformlyOn_const (Icc 0 T)).add hW)
  have hvt : Tendsto v l (𝓝 v0) :=
    Lp.tendsto_top_of_tendstoUniformlyOn
      (ae_restrict_mem (μ := volume) measurableSet_Icc) v v0 w w0
      (fun x => (hwm x).coeFn_toLp) hw0m.coeFn_toLp hwt
  apply tendsto_lp_iteratedParameterDerivativeSourceHs_piLp (timeMeasure T) g k
    f f0 a a0 b b0 v v0 S S0 hf ha hb hvt
  · intro x
    filter_upwards [hS x, (hwm x).coeFn_toLp] with t ht hvt
    intro i
    change v x t = w x t at hvt
    rw [hvt]
    exact ht i
  · filter_upwards [hS0, hw0m.coeFn_toLp] with t ht hvt
    intro i
    change v0 t = w0 t at hvt
    rw [hvt]
    exact ht i

theorem iteratedParameterDerivativeSourceHs_ae_eq_of_projection
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2))) {T : ℝ}
    (a : timeL2 (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) T)
    (bHigh : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))) T)
    (b : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 2 : ℕ) : ℝ)))
    (W : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)))
    (U : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 2)))
    (S : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T) :
    let P := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith :
        ((k + 2 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 2)
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show k + 2 ≤ k + 3 by omega) :
        ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let Qh := parameterSecondDerivativeHs g (k + 2)
    let Rw := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 + k ≤ k + 2 by omega) :
        ((1 + k : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ))
    let Ra := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((1 + k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 ≤ k + 3 by omega) :
        ((1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let A₁ := (iteratedParameterDerivativeHs g 1 1).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by exact_mod_cast (show 1 + 1 ≤ k + 3 by omega) :
          ((1 + 1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)))
    let E₀ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
    let D := E₀.comp ((iteratedParameterDerivativeHs g 0 (k + 2)).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith : ((0 + (k + 2) : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ))))
    let W₁ := (iteratedParameterDerivativeHs g 1 (k + 1)).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith : ((1 + (k + 1) : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ)))
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
    let C := (scalarH1ToContinuous g).comp
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let m := scalarH0ContinuousMul g
    (∀ᵐ t ∂timeMeasure T, ∀ i, J (bHigh t i) = b t i) →
    (∀ᵐ t ∂timeMeasure T, ∀ i, W t i = K (U t i)) →
    (∀ᵐ t ∂timeMeasure T, ∀ i, Z (S t i) =
      Z (iteratedParameterDerivativeMulRemainderHs g 1 (by omega) k
        (Ra (a t)) (Rw (Qh (P (f₀ i) + U t i)))) +
        m (C (A (a t))) (D (Qh (P (f₀ i)))) +
          ((k + 2 : ℕ) : ℝ) • m (C (A₁ (a t))) (Z (W₁ (Qh (P (f₀ i))))) + D (b t i)) →
    let B := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let Qlow := (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((1 + k : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ))).comp
        ((parameterSecondDerivativeHs g (k + 1)).comp
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ))))
    ∀ᵐ t ∂timeMeasure T, ∀ i,
      S t i = iteratedParameterDerivativeSourceHs g k (f₀ i) (a t) (bHigh t i)
        (Qlow (B (f₀ i) + W t i)) := by
  intro P K J Qh Rw Ra A A₁ E₀ D W₁ Z C m hb hW hS B Qlow
  have hcoordinate : ∀ i, ∀ᵐ t ∂timeMeasure T,
      Z (iteratedParameterDerivativeSourceHs g k (f₀ i) (a t) (bHigh t i)
        (Qlow (B (f₀ i) + W t i))) =
      Z (iteratedParameterDerivativeMulRemainderHs g 1 (by omega) k
        (Ra (a t)) (Rw (Qh (P (f₀ i) + U t i)))) +
        m (C (A (a t))) (D (Qh (P (f₀ i)))) +
          ((k + 2 : ℕ) : ℝ) • m (C (A₁ (a t))) (Z (W₁ (Qh (P (f₀ i))))) + D (b t i) := by
    intro i
    apply tensorHsInclusion_iteratedParameterDerivativeSourceHs_ae_eq
      g k (f₀ i) a (fun t => bHigh t i) (fun t => b t i)
        (fun t => W t i) (fun t => U t i)
    · filter_upwards [hb] with t ht
      exact ht i
    · filter_upwards [hW] with t ht
      exact ht i
  filter_upwards [hS, ae_all_iff.mpr hcoordinate] with t ht hct
  intro i
  apply tensorHsInclusion_injective (g := g) (r := 0) (s := 0)
    (by norm_num : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
  exact (ht i).trans (hct i).symm

theorem iteratedParameterDerivativeSourceHs_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f₀ : TensorHs g 0 0 (((3 : ℕ) : ℝ) + 2))
    (a b : TensorHs g 0 0 ((3 : ℕ) : ℝ))
    (v : TensorHs g 0 0 ((1 : ℕ) : ℝ)) :
    let E := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((3 : ℕ) : ℝ))
    iteratedParameterDerivativeSourceHs g 0 f₀ a b v =
      parameterSecondDerivativeSourceHs g f₀ (E a) (E b) v := by
  intro E
  let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))
  let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)
  let Q := parameterSecondDerivativeHs g 1
  let D := J.comp ((parameterDerivativeHs g 2).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)))
  let q₀ := parameterSecondDerivativeHs g 3 f₀
  let M := scalarHsMul g 1 (by norm_num)
  have hQ (w : TensorHs g 0 0 ((3 : ℕ) : ℝ)) :
      iteratedParameterDerivativeHs g 1 2 w = Q (E w) := by
    have h := parameterSecondDerivativeHs_iteratedParameterDerivativeHs g 1 0 w
    simpa only [iteratedParameterDerivativeHs_zero, ContinuousLinearMap.id_apply,
      ← tensorHsInclusion_trans_apply, Q, E] using h.symm
  have hP (w : TensorHs g 0 0 ((3 : ℕ) : ℝ)) :
      iteratedParameterDerivativeHs g 1 1
        (tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : ((2 : ℕ) : ℝ) ≤ ((3 : ℕ) : ℝ)) w) = D (E w) := by
    have h := parameterDerivativeHs_tensorHsInclusion g (by omega : 1 ≤ 2)
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : ((2 : ℕ) : ℝ) + 1 ≤ ((3 : ℕ) : ℝ)) w)
    simpa only [iteratedParameterDerivativeHs_succ_apply, iteratedParameterDerivativeHs_zero,
      ContinuousLinearMap.id_apply, D, J, E, ContinuousLinearMap.comp_apply,
      ← tensorHsInclusion_trans_apply] using h
  have hA (w : TensorHs g 0 0 ((3 : ℕ) : ℝ)) :
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) ≤ ((3 : ℕ) : ℝ)) w = K (E w) := by
    simp only [K, E, ← tensorHsInclusion_trans_apply]
  change iteratedParameterDerivativeMulRemainderHs g 1 (by omega) 0
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : ((3 : ℕ) : ℝ) ≤ ((3 : ℕ) : ℝ)) a) v +
    M (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((3 : ℕ) : ℝ)) a)
      (iteratedParameterDerivativeHs g 1 2
        (tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : ((3 : ℕ) : ℝ) ≤ ((3 : ℕ) : ℝ)) q₀)) +
    (2 : ℝ) • M (iteratedParameterDerivativeHs g 1 1
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : ((2 : ℕ) : ℝ) ≤ ((3 : ℕ) : ℝ)) a))
      (iteratedParameterDerivativeHs g 1 1
        (tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : ((2 : ℕ) : ℝ) ≤ ((3 : ℕ) : ℝ)) q₀)) +
    iteratedParameterDerivativeHs g 1 2
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : ((3 : ℕ) : ℝ) ≤ ((3 : ℕ) : ℝ)) b) =
    M (Q (E a)) v + (2 : ℝ) • M (D (E a)) (D (E q₀)) +
      M (K (E a)) (Q (E q₀)) + Q (E b)
  simp only [tensorHsInclusion_refl_apply,
    iteratedParameterDerivativeMulRemainderHs_zero_apply, hQ, hP, hA]
  abel

end AddCircle

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem second_derivative_source_ae_iterated
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T : ℝ)
    (f : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((3 : ℕ) : ℝ) + 2)))
    (a : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) T)
    (b : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) T)
    (v : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (hv : ContinuousOn v (Icc 0 T))
    (V : Lp (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) ∞ (timeMeasure T))
    (hV : V =ᵐ[timeMeasure T] v) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((3 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)
    let A := J.compLpL 2 (timeMeasure T)
    let B := (ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)).compLpL 2 (timeMeasure T)
    ∀ᵐ t ∂timeMeasure T, ∀ i,
      parameterSecondDerivativeSourceTimeL2 g f a b hv t i =
        iteratedParameterDerivativeSourceHs g 0 (f i) (A a t) (B b t i) (V t i) := by
  intro J A B
  filter_upwards [parameterSecondDerivativeSourceTimeL2_coe g f a b hv,
    J.coeFn_compLpL a, (ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)).coeFn_compLpL b, hV]
      with t ht hat hbt hvt
  intro i
  change A a t = J (a t) at hat
  change B b t = ContinuousLinearMap.piLpMap 2 (fun _ : ι => J) (b t) at hbt
  rw [ht i, hat, hbt, hvt, ContinuousLinearMap.piLpMap_apply,
    iteratedParameterDerivativeSourceHs_zero]
  simp only [J, ← tensorHsInclusion_trans_apply, tensorHsInclusion_refl_apply]

theorem tendsto_parameterSecondDerivativeSourceTimeL2
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T : ℝ)
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((3 : ℕ) : ℝ) + 2)))
    (f0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((3 : ℕ) : ℝ) + 2)))
    (a : X → timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) T)
    (a0 : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) T)
    (b : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) T)
    (b0 : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) T)
    (v : X → ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (v0 : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (hv : ∀ x, ContinuousOn (v x) (Icc 0 T)) (hv0 : ContinuousOn v0 (Icc 0 T))
    (hf : Tendsto f l (𝓝 f0)) (ha : Tendsto a l (𝓝 a0)) (hb : Tendsto b l (𝓝 b0))
    (hvu : TendstoUniformlyOn v v0 l (Icc 0 T)) :
    Tendsto (fun x => parameterSecondDerivativeSourceTimeL2 g (f x) (a x) (b x) (hv x)) l
      (𝓝 (parameterSecondDerivativeSourceTimeL2 g f0 a0 b0 hv0)) := by
  let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((3 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)
  let A := J.compLpL 2 (timeMeasure T)
  let B := (ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)).compLpL 2 (timeMeasure T)
  have hvm (x : X) : MemLp (v x) ∞ (timeMeasure T) :=
    (hv x).memLp_top_of_isCompact isCompact_Icc measurableSet_Icc
  have hv0m : MemLp v0 ∞ (timeMeasure T) :=
    hv0.memLp_top_of_isCompact isCompact_Icc measurableSet_Icc
  let V x := (hvm x).toLp (v x)
  let V0 := hv0m.toLp v0
  have hV : Tendsto V l (𝓝 V0) :=
    Lp.tendsto_top_of_tendstoUniformlyOn
      (ae_restrict_mem (μ := volume) measurableSet_Icc) V V0 v v0
      (fun x => (hvm x).coeFn_toLp) hv0m.coeFn_toLp hvu
  apply tendsto_lp_iteratedParameterDerivativeSourceHs_piLp (timeMeasure T) g 0
    f f0 (fun x => A (a x)) (A a0) (fun x => B (b x)) (B b0) V V0
    (fun x => parameterSecondDerivativeSourceTimeL2 g (f x) (a x) (b x) (hv x))
    (parameterSecondDerivativeSourceTimeL2 g f0 a0 b0 hv0)
    hf (A.continuous.tendsto a0 |>.comp ha) (B.continuous.tendsto b0 |>.comp hb) hV
  · intro x
    exact second_derivative_source_ae_iterated g T (f x) (a x) (b x) (v x) (hv x)
      (V x) (hvm x).coeFn_toLp
  · exact second_derivative_source_ae_iterated g T f0 a0 b0 v0 hv0 V0 hv0m.coeFn_toLp

end AddCircle

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

theorem tendsto_parameterSecondDerivativeSourceTimeL2_of_tendstoUniformlyOn
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (T : ℝ)
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((3 : ℕ) : ℝ) + 2)))
    (f0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((3 : ℕ) : ℝ) + 2)))
    (a : X → timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) T)
    (a0 : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) T)
    (b : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) T)
    (b0 : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) T)
    (W : X → ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    (W0 : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    (hWc : ∀ x, ContinuousOn (W x) (Icc 0 T)) (hW0c : ContinuousOn W0 (Icc 0 T))
    (hf : Tendsto f l (𝓝 f0)) (ha : Tendsto a l (𝓝 a0)) (hb : Tendsto b l (𝓝 b0))
    (hW : TendstoUniformlyOn W W0 l (Icc 0 T)) :
    let B := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((3 : ℕ) : ℝ) + 2)
    let Bp := ContinuousLinearMap.piLpMap 2 (fun _ : ι => B)
    let Qp := parameterSecondDerivativeHsPi (ι := ι) g 1
    let v := fun x t => Qp (Bp (f x) + W x t)
    let v0 := fun t => Qp (Bp f0 + W0 t)
    let hv := fun x => Qp.continuous.comp_continuousOn (continuousOn_const.add (hWc x))
    let hv0 := Qp.continuous.comp_continuousOn (continuousOn_const.add hW0c)
    Tendsto (fun x => parameterSecondDerivativeSourceTimeL2 g (f x) (a x) (b x)
      (v := v x) (hv x)) l
      (𝓝 (parameterSecondDerivativeSourceTimeL2 g f0 a0 b0 (v := v0) hv0)) := by
  intro B Bp Qp v v0 hv hv0
  apply tendsto_parameterSecondDerivativeSourceTimeL2 g T f f0 a a0 b b0 v v0 hv hv0 hf ha hb
  exact Qp.uniformContinuous.comp_tendstoUniformlyOn
    ((((Bp.continuous.tendsto f0).comp hf).tendstoUniformlyOn_const (Icc 0 T)).add hW)

end AddCircle
end
end
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Duhamel/AddCircleSourceContinuity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Existence/AddCircleContractionRadius.lean ======
section


noncomputable section

open MeasureTheory Filter
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem exists_pos_contraction_radius
    (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {R : ℝ} (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ δ ≤ 1 ∧ ∀ {r T : ℝ},
      0 ≤ T → T ≤ r → r ≤ δ →
      A * r * (1 + T) + Real.sqrt (1 + T) *
        (B * (Real.sqrt T + (1 + T) * r / 4) + C * Real.sqrt T) < 1 := by
  let f : ℝ → ℝ := fun r => A * r * (1 + r) + Real.sqrt (1 + r) *
    (B * (Real.sqrt r + (1 + r) * r / 4) + C * Real.sqrt r)
  have hf : ContinuousAt f 0 := by fun_prop
  have hf0 : f 0 = 0 := by simp [f]
  have hevent : ∀ᶠ r in 𝓝 (0 : ℝ), f r < 1 :=
    hf.eventually_lt_const (by rw [hf0]; norm_num)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hevent
  let δ := min R (min 1 (ε / 2))
  have hδ : 0 < δ := lt_min hR (lt_min zero_lt_one (by positivity))
  refine ⟨δ, hδ, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro r T hT hTr hrδ
  have hr : 0 ≤ r := hT.trans hTr
  have hrε : r < ε := lt_of_le_of_lt
    (hrδ.trans ((min_le_right _ _).trans (min_le_right _ _))) (by linarith)
  have hfr : f r < 1 := he (by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hr] using hrε)
  refine lt_of_le_of_lt ?_ hfr
  dsimp only [f]
  gcongr

variable {ι : Type*} [Fintype ι]

private theorem drift_high_memLp
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (a : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T) :
    MemLp (fun t => parameterDriftOperatorHsPi (ι := ι) g (a t)) 2 (timeMeasure T) :=
  memLp_parameterDriftOperatorHsPi (ι := ι) g (Lp.memLp a)

private theorem drift_low_memLp
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (a : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T) :
    MemLp (fun t => parameterDriftOperatorH0Pi (ι := ι) g (a t)) 2 (timeMeasure T) :=
  memLp_parameterDriftOperatorH0Pi (ι := ι) g (Lp.memLp a)

theorem exists_pos_parameterDerivativeHsPi_contraction_radius
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (Cα C : ℝ≥0) {R : ℝ} (hR : 0 < R) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let q := ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianPrincipalCoefficient g))
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ δ ≤ 1 ∧ ∀ {r T : ℝ},
      0 < T → T ≤ r → r ≤ δ →
      ∀ a₂ : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T,
      (∀ᵐ t ∂timeMeasure T, ‖J (a₂ t) - q‖ ≤ Cα * r) →
      ‖a₂‖ ≤ C * (Real.sqrt T + (1 + T) * r / 4) →
      let hh := drift_high_memLp (ι := ι) g a₂
      ∃ C2 : ℝ≥0,
        (∀ᵐ t ∂timeMeasure T, ‖parameterPrincipalOperatorHsPi (ι := ι) g (J (a₂ t))‖ ≤ C2) ∧
        (C2 : ℝ) * (1 + T) + Real.sqrt (1 + T) *
          ‖hh.toLp (fun t => parameterDriftOperatorHsPi (ι := ι) g (a₂ t))‖ < 1 := by
  intro J q
  let D : TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ] TensorHs g 0 0 ((1 : ℕ) : ℝ) := parameterDerivativeHs g 1
  let m : TensorHs g 0 0 ((1 : ℕ) : ℝ) →L[ℝ] TensorHs g 0 0 ((1 : ℕ) : ℝ) →L[ℝ] TensorHs g 0 0 ((1 : ℕ) : ℝ) := scalarHsMul g 1 (by norm_num)
  let d : TensorHs g 0 0 ((1 : ℕ) : ℝ) := ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianDriftCoefficient g))
  let A : ℝ≥0 := ‖m‖₊ * ‖parameterSecondDerivativeHs g 1‖₊ * Cα
  let K := ‖m‖ * ‖D‖ ^ 2
  let B := ‖m‖ * ‖d‖ * ‖D‖
  obtain ⟨δ, hδ, hδR, hδ1, hsmall⟩ := exists_pos_contraction_radius
    A (K * C) B A.coe_nonneg (by positivity) (by positivity) hR
  refine ⟨δ, hδ, hδR, hδ1, ?_⟩
  intro r T hT hTr hrδ a₂ hclose hnorm hh
  have hr : 0 ≤ r := hT.le.trans hTr
  let C2 : ℝ≥0 := A * ⟨r, hr⟩
  have hbound : ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorHsPi (ι := ι) g (J (a₂ t))‖ ≤ C2 := by
    filter_upwards [hclose] with t ht
    calc
      _ ≤ ‖m‖ * ‖J (a₂ t) - q‖ * ‖parameterSecondDerivativeHs g 1‖ :=
        norm_parameterPrincipalOperatorHsPi_le g (J (a₂ t))
      _ ≤ ‖m‖ * (Cα * r) * ‖parameterSecondDerivativeHs g 1‖ := by gcongr
      _ = C2 := by
        change ‖m‖ * (Cα * r) * ‖parameterSecondDerivativeHs g 1‖ =
          (‖m‖ * ‖parameterSecondDerivativeHs g 1‖ * Cα) * r
        ring
  refine ⟨C2, hbound, ?_⟩
  have hn : ‖hh.toLp (fun t => parameterDriftOperatorHsPi (ι := ι) g (a₂ t))‖ ≤
      K * ‖a₂‖ + Real.sqrt T * B := norm_toLp_parameterDriftOperatorHsPi_le g a₂
  apply lt_of_le_of_lt _ (hsmall hT.le hTr hrδ)
  change (A : ℝ) * r * (1 + T) + _ ≤ _
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ K * ‖a₂‖ + Real.sqrt T * B := hn
    _ ≤ K * (C * (Real.sqrt T + (1 + T) * r / 4)) + Real.sqrt T * B := by gcongr
    _ = _ := by ring

theorem exists_pos_parameterDerivativeH0Pi_contraction_radius
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (Cα C : ℝ≥0) {R : ℝ} (hR : 0 < R) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let q := ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianPrincipalCoefficient g))
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ δ ≤ 1 ∧ ∀ {r T : ℝ},
      0 < T → T ≤ r → r ≤ δ →
      ∀ a₂ : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T,
      (∀ᵐ t ∂timeMeasure T, ‖J (a₂ t) - q‖ ≤ Cα * r) →
      ‖a₂‖ ≤ C * (Real.sqrt T + (1 + T) * r / 4) →
      let hl := drift_low_memLp (ι := ι) g a₂
      ∃ C2 : ℝ≥0,
        (∀ᵐ t ∂timeMeasure T, ‖parameterPrincipalOperatorH0Pi (ι := ι) g (J (a₂ t))‖ ≤ C2) ∧
        (C2 : ℝ) * (1 + T) + Real.sqrt (1 + T) *
          ‖hl.toLp (fun t => parameterDriftOperatorH0Pi (ι := ι) g (a₂ t))‖ < 1 := by
  intro J q
  let D : TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1) →L[ℝ] TensorHs g 0 0 ((1 : ℕ) : ℝ) := parameterDerivativeHs g 1
  let d : TensorHs g 0 0 ((1 : ℕ) : ℝ) := ccTensorToHs g 0 ((1 : ℕ) : ℝ) (scalarCc g (laplacianDriftCoefficient g))
  let c : TensorHs g 0 0 ((1 : ℕ) : ℝ) →L[ℝ] C(AddCircle (1 : ℝ), ℝ) := (scalarH1ToContinuous g).comp (tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
  let Z : TensorHs g 0 0 ((0 : ℕ) : ℝ) →L[ℝ] TensorHs g 0 0 (0 : ℝ) := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
  let D₀ : TensorHs g 0 0 (((0 : ℕ) : ℝ) + 1) →L[ℝ] TensorHs g 0 0 (0 : ℝ) := Z.comp (parameterDerivativeHs g 0)
  let M : C(AddCircle (1 : ℝ), ℝ) →L[ℝ] TensorHs g 0 0 (0 : ℝ) →L[ℝ] TensorHs g 0 0 (0 : ℝ) := scalarH0ContinuousMul g
  let A : ℝ≥0 := ‖M‖₊ * ‖c‖₊ * ‖Z.comp (parameterSecondDerivativeHs g 0)‖₊ * Cα
  let K := ‖M‖ * ‖c‖ * ‖D‖ * ‖D₀‖
  let B := ‖M‖ * ‖c‖ * ‖d‖ * ‖D₀‖
  obtain ⟨δ, hδ, hδR, hδ1, hsmall⟩ := exists_pos_contraction_radius
    A (K * C) B A.coe_nonneg (by positivity) (by positivity) hR
  refine ⟨δ, hδ, hδR, hδ1, ?_⟩
  intro r T hT hTr hrδ a₂ hclose hnorm hl
  have hr : 0 ≤ r := hT.le.trans hTr
  let C2 : ℝ≥0 := A * ⟨r, hr⟩
  have hbound : ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorH0Pi (ι := ι) g (J (a₂ t))‖ ≤ C2 := by
    filter_upwards [hclose] with t ht
    calc
      _ ≤ ‖M‖ * (‖c‖ * ‖J (a₂ t) - q‖) * ‖Z.comp (parameterSecondDerivativeHs g 0)‖ :=
        norm_parameterPrincipalOperatorH0Pi_le g (J (a₂ t))
      _ ≤ ‖M‖ * (‖c‖ * (Cα * r)) * ‖Z.comp (parameterSecondDerivativeHs g 0)‖ := by gcongr
      _ = C2 := by
        change ‖M‖ * (‖c‖ * (Cα * r)) * ‖Z.comp (parameterSecondDerivativeHs g 0)‖ =
          (‖M‖ * ‖c‖ * ‖Z.comp (parameterSecondDerivativeHs g 0)‖ * Cα) * r
        ring
  refine ⟨C2, hbound, ?_⟩
  have hn : ‖hl.toLp (fun t => parameterDriftOperatorH0Pi (ι := ι) g (a₂ t))‖ ≤
      K * ‖a₂‖ + Real.sqrt T * B := norm_toLp_parameterDriftOperatorH0Pi_le g a₂
  apply lt_of_le_of_lt _ (hsmall hT.le hTr hrδ)
  change (A : ℝ) * r * (1 + T) + _ ≤ _
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ K * ‖a₂‖ + Real.sqrt T * B := hn
    _ ≤ K * (C * (Real.sqrt T + (1 + T) * r / 4)) + Real.sqrt T * B := by gcongr
    _ = _ := by ring

end AddCircle
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Existence/AddCircleContractionRadius.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Existence/AddCircleResidualContinuity.lean ======
section


noncomputable section

open Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TimeSobolev

open private vectorTensorHsNormedSpace from
  Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.LinearTimeDependentStability

attribute [local instance] vectorTensorHsNormedSpace

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem principal_memLp
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (a : Lp (TensorHs g 0 0 ((1 : ℕ) : ℝ)) ∞ (timeMeasure T)) :
    MemLp (fun t => AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (a t))
      ∞ (timeMeasure T) :=
  AddCircle.memLp_parameterPrincipalOperatorHsPi g (Lp.memLp a)

private theorem drift_memLp
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (b : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T) :
    MemLp (fun t => AddCircle.parameterDriftOperatorHsPi (ι := ι) g (b t))
      2 (timeMeasure T) :=
  AddCircle.memLp_parameterDriftOperatorHsPi g (Lp.memLp b)

private abbrev circleHeatVectorForcingResidualCore
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ} :=
  @heatVectorForcingResidualL ι (by infer_instance)
      ℝ Real.normedAddCommGroup (@InnerProductSpace.toNormedSpace ℝ ℝ Real.instRCLike
        (@NonUnitalSeminormedRing.toSeminormedAddCommGroup ℝ
          (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing ℝ
            (@SeminormedCommRing.toNonUnitalSeminormedCommRing ℝ
              (@NormedCommRing.toSeminormedCommRing ℝ Real.normedCommRing))))
        (@RCLike.toInnerProductSpaceReal ℝ Real.instRCLike))
      (@FiniteDimensional.rclike_to_real ℝ Real.instRCLike) (by infer_instance)
      ℝ (@UniformSpace.toTopologicalSpace ℝ
        (@PseudoMetricSpace.toUniformSpace ℝ Real.pseudoMetricSpace))
      (𝓘(ℝ, ℝ)) (AddCircle (1 : ℝ))
      (@QuotientAddGroup.instTopologicalSpace ℝ
        (@UniformSpace.toTopologicalSpace ℝ
          (@PseudoMetricSpace.toUniformSpace ℝ Real.pseudoMetricSpace))
        Real.instAddGroup
        (@AddSubgroup.zmultiples ℝ
          Real.instAddGroup (1 : ℝ)))
      (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
      (by infer_instance) (by infer_instance) g 0 0 ((1 : ℕ) : ℝ) T

section CircleResidualOperator

variable {ι : Type*} [Fintype ι]

variable (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T)

variable (A2 : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) →L[ℝ]
    PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)))

variable (hA2 : AEStronglyMeasurable A2 (timeMeasure T))

variable (C2 : ℝ≥0) (hC2 : ∀ᵐ t ∂timeMeasure T, ‖A2 t‖ ≤ C2)

variable (A1 : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) →L[ℝ]
    PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)))

variable (hA1 : MemLp A1 2 (timeMeasure T))

private abbrev circleHeatVectorForcingResidualL :=
  circleHeatVectorForcingResidualCore (ι := ι) g hT A2 hA2 C2 hC2 A1 hA1

end CircleResidualOperator

private def parameterResidualL
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ} (hT : 0 < T)
    (a : Lp (TensorHs g 0 0 ((1 : ℕ) : ℝ)) ∞ (timeMeasure T))
    (b : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (C : ℝ≥0)
    (hC : ∀ᵐ t ∂timeMeasure T,
      ‖AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (a t)‖ ≤ C) :=
  circleHeatVectorForcingResidualL (ι := ι) g hT
    (fun t => AddCircle.parameterPrincipalOperatorHsPi g (a t))
    (principal_memLp (ι := ι) g a).aestronglyMeasurable C hC
    (fun t => AddCircle.parameterDriftOperatorHsPi g (b t))
    (drift_memLp (ι := ι) g b)

private abbrev circleResidualNormBound
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ} (hT : 0 < T) :=
  @heatVectorForcingResidualL_sub_norm_le ι (by infer_instance)
      ℝ Real.normedAddCommGroup (@InnerProductSpace.toNormedSpace ℝ ℝ Real.instRCLike
        (@NonUnitalSeminormedRing.toSeminormedAddCommGroup ℝ
          (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing ℝ
            (@SeminormedCommRing.toNonUnitalSeminormedCommRing ℝ
              (@NormedCommRing.toSeminormedCommRing ℝ Real.normedCommRing))))
        (@RCLike.toInnerProductSpaceReal ℝ Real.instRCLike))
      (@FiniteDimensional.rclike_to_real ℝ Real.instRCLike) (by infer_instance)
      ℝ (@UniformSpace.toTopologicalSpace ℝ
        (@PseudoMetricSpace.toUniformSpace ℝ Real.pseudoMetricSpace))
      (𝓘(ℝ, ℝ)) (AddCircle (1 : ℝ))
      (@QuotientAddGroup.instTopologicalSpace ℝ
        (@UniformSpace.toTopologicalSpace ℝ
          (@PseudoMetricSpace.toUniformSpace ℝ Real.pseudoMetricSpace))
        Real.instAddGroup
        (@AddSubgroup.zmultiples ℝ
          Real.instAddGroup (1 : ℝ)))
      (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
      (by infer_instance) (by infer_instance) g 0 0 ((1 : ℕ) : ℝ) T hT

private abbrev principalCoefficientConstant
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :=
  ‖scalarHsMul g 1 (by norm_num)‖₊ * ‖AddCircle.parameterSecondDerivativeHs g 1‖₊

private abbrev driftCoefficientConstant
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :=
  ‖scalarHsMul g 1 (by norm_num)‖₊ * ‖AddCircle.parameterDerivativeHs g 1‖₊ ^ 2

private theorem principal_ae_sub_norm_le
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (a a0 : Lp (TensorHs g 0 0 ((1 : ℕ) : ℝ)) ∞ (timeMeasure T)) :
    ∀ᵐ t ∂timeMeasure T,
      ‖AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (a t) -
        AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (a0 t)‖ ≤
          (principalCoefficientConstant g : ℝ) * ‖a - a0‖ := by
  have hnorm : ∀ᵐ t ∂timeMeasure T, ‖(a - a0) t‖ ≤ ‖a - a0‖ := by
    simpa only [← toReal_eLpNorm, Lp.norm_def] using
      ae_le_lpNorm_exponent_top (Lp.memLp (a - a0))
  filter_upwards [hnorm, Lp.coeFn_sub a a0] with t ht hsub
  have hsmall : ‖a t - a0 t‖ ≤ ‖a - a0‖ := by
    simpa only [hsub, Pi.sub_apply] using ht
  exact ((AddCircle.lipschitzWith_parameterPrincipalOperatorHsPi (ι := ι) g).norm_sub_le
    (a t) (a0 t)).trans (mul_le_mul_of_nonneg_left hsmall
      (principalCoefficientConstant g).coe_nonneg)

private theorem lp_norm_sub_le_of_lipschitzWith
    {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure Ω} {p : ℝ≥0∞}
    {c : ℝ≥0} {f : E → F} (hf : LipschitzWith c f)
    (u u0 : Lp E p μ) (v v0 : Lp F p μ)
    (hv : v =ᵐ[μ] fun t => f (u t)) (hv0 : v0 =ᵐ[μ] fun t => f (u0 t)) :
    ‖v - v0‖ ≤ (c : ℝ) * ‖u - u0‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hv, hv0, Lp.coeFn_sub v v0, Lp.coeFn_sub u u0]
    with t hvt hv0t hvsub husub
  rw [hvsub, husub, Pi.sub_apply, Pi.sub_apply, hvt, hv0t]
  exact hf.norm_sub_le _ _

private theorem drift_lp_sub_norm_le
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (b b0 : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T) :
    ‖(drift_memLp (ι := ι) g b).toLp
        (fun t => AddCircle.parameterDriftOperatorHsPi (ι := ι) g (b t)) -
      (drift_memLp (ι := ι) g b0).toLp
        (fun t => AddCircle.parameterDriftOperatorHsPi (ι := ι) g (b0 t))‖ ≤
          (driftCoefficientConstant g : ℝ) * ‖b - b0‖ := by
  exact lp_norm_sub_le_of_lipschitzWith
    (AddCircle.lipschitzWith_parameterDriftOperatorHsPi (ι := ι) g) b b0 _ _
    (drift_memLp (ι := ι) g b).coeFn_toLp (drift_memLp (ι := ι) g b0).coeFn_toLp

section ParameterBound

variable {ι : Type*} [Fintype ι]

variable (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ} (hT : 0 < T)

variable (a a0 : Lp (TensorHs g 0 0 ((1 : ℕ) : ℝ)) ∞ (timeMeasure T))

variable (b b0 : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)

variable (C C0 : ℝ≥0)

variable (hC : ∀ᵐ t ∂timeMeasure T,
    ‖AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (a t)‖ ≤ C)

variable (hC0 : ∀ᵐ t ∂timeMeasure T,
    ‖AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (a0 t)‖ ≤ C0)

private abbrev parameterResidualDifferenceNorm :=
  ‖parameterResidualL g hT a b C hC - parameterResidualL g hT a0 b0 C0 hC0‖

private theorem principal_ae_sub_nnnorm_le :
    ∀ᵐ t ∂timeMeasure T,
      ‖AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (a t) -
        AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (a0 t)‖ ≤
          ((principalCoefficientConstant g * ‖a - a0‖₊ : ℝ≥0) : ℝ) := by
  simpa only [NNReal.coe_mul, coe_nnnorm] using principal_ae_sub_norm_le (ι := ι) g a a0

private abbrev parameterPrincipalResidualNormBound :=
  circleResidualNormBound (ι := ι) g hT
    (fun t => AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (a t))
    (fun t => AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (a0 t))
    (principal_memLp (ι := ι) g a).aestronglyMeasurable
    (principal_memLp (ι := ι) g a0).aestronglyMeasurable
    C C0 (principalCoefficientConstant g * ‖a - a0‖₊) hC hC0
    (principal_ae_sub_nnnorm_le (ι := ι) g a a0)

private abbrev parameterResidualNormBound :
    parameterResidualDifferenceNorm g hT a a0 b b0 C C0 hC hC0 ≤
      ((principalCoefficientConstant g * ‖a - a0‖₊ : ℝ≥0) : ℝ) * (1 + T) +
        Real.sqrt (1 + T) *
          ‖(drift_memLp (ι := ι) g b).toLp
              (fun t => AddCircle.parameterDriftOperatorHsPi (ι := ι) g (b t)) -
            (drift_memLp (ι := ι) g b0).toLp
              (fun t => AddCircle.parameterDriftOperatorHsPi (ι := ι) g (b0 t))‖ := by
  dsimp only [parameterResidualDifferenceNorm, parameterResidualL,
    circleHeatVectorForcingResidualL, circleHeatVectorForcingResidualCore]
  with_reducible_and_instances
    exact parameterPrincipalResidualNormBound g hT a a0 C C0 hC hC0
      (fun t => AddCircle.parameterDriftOperatorHsPi (ι := ι) g (b t))
      (fun t => AddCircle.parameterDriftOperatorHsPi (ι := ι) g (b0 t))
      (drift_memLp (ι := ι) g b) (drift_memLp (ι := ι) g b0)

private abbrev parameterResidualCoefficientNormBound :=
  (parameterResidualNormBound g hT a a0 b b0 C C0 hC hC0).trans
    (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left (drift_lp_sub_norm_le (ι := ι) g b b0)
        (Real.sqrt_nonneg (1 + T))))

private theorem parameter_residual_sub_norm_le :
    parameterResidualDifferenceNorm g hT a a0 b b0 C C0 hC hC0 ≤
      (principalCoefficientConstant g : ℝ) * ‖a - a0‖ * (1 + T) +
        Real.sqrt (1 + T) * ((driftCoefficientConstant g : ℝ) * ‖b - b0‖) := by
  simpa only [parameterResidualDifferenceNorm, parameterResidualL,
    circleHeatVectorForcingResidualL, circleHeatVectorForcingResidualCore,
    NNReal.coe_mul, coe_nnnorm] using
    parameterResidualCoefficientNormBound g hT a a0 b b0 C C0 hC hC0

end ParameterBound

section ParameterOperators

variable
    {X ι : Type*} [Fintype ι] {l : Filter X}

variable
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ} (hT : 0 < T)

variable
    (a : X → Lp (TensorHs g 0 0 ((1 : ℕ) : ℝ)) ∞ (timeMeasure T))

variable
    (a0 : Lp (TensorHs g 0 0 ((1 : ℕ) : ℝ)) ∞ (timeMeasure T))

variable
    (b : X → timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)

variable
    (b0 : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)

variable
    (ha : Tendsto a l (𝓝 a0)) (hb : Tendsto b l (𝓝 b0))

variable
    (C : X → ℝ≥0) (C0 : ℝ≥0)

variable
    (hC : ∀ x, ∀ᵐ t ∂timeMeasure T,
      ‖AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (a x t)‖ ≤ C x)

variable
    (hC0 : ∀ᵐ t ∂timeMeasure T,
      ‖AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (a0 t)‖ ≤ C0)

include ha hb in
private theorem parameter_coefficient_norm_bound_tendsto :
    Tendsto (fun x =>
      (principalCoefficientConstant g : ℝ) * ‖a x - a0‖ * (1 + T) +
        Real.sqrt (1 + T) * ((driftCoefficientConstant g : ℝ) * ‖b x - b0‖)) l (𝓝 0) := by
  have ha0 := tendsto_iff_norm_sub_tendsto_zero.mp ha
  have hb0 := tendsto_iff_norm_sub_tendsto_zero.mp hb
  simpa only [mul_zero, zero_mul, add_zero] using
    ((ha0.const_mul (principalCoefficientConstant g : ℝ)).mul_const (1 + T)).add
      ((hb0.const_mul (driftCoefficientConstant g : ℝ)).const_mul (Real.sqrt (1 + T)))

include ha hb in
private theorem parameter_residual_norm_tendsto :
    Tendsto (fun x => parameterResidualDifferenceNorm g hT
      (a x) a0 (b x) b0 (C x) C0 (hC x) hC0) l (𝓝 0) := by
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun x =>
      parameter_residual_sub_norm_le g hT (a x) a0 (b x) b0 (C x) C0 (hC x) hC0)
    (parameter_coefficient_norm_bound_tendsto g a a0 b b0 ha hb)

include ha hb in
private theorem parameter_residual_tendsto :
    Tendsto (fun x => parameterResidualL g hT (a x) (b x) (C x) (hC x)) l
      (𝓝 (parameterResidualL g hT a0 b0 C0 hC0)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact parameter_residual_norm_tendsto g hT a a0 b b0 ha hb C C0 hC hC0

include ha hb in
theorem tendsto_heatVectorForcingResidualL_parameterOperators :
    Tendsto (fun x => circleHeatVectorForcingResidualL (ι := ι) g hT
      (fun t => AddCircle.parameterPrincipalOperatorHsPi g (a x t))
      (principal_memLp (ι := ι) g (a x)).aestronglyMeasurable (C x) (hC x)
      (fun t => AddCircle.parameterDriftOperatorHsPi g (b x t))
      (drift_memLp (ι := ι) g (b x))) l
      (𝓝 (circleHeatVectorForcingResidualL (ι := ι) g hT
        (fun t => AddCircle.parameterPrincipalOperatorHsPi g (a0 t))
        (principal_memLp (ι := ι) g a0).aestronglyMeasurable C0 hC0
        (fun t => AddCircle.parameterDriftOperatorHsPi g (b0 t))
        (drift_memLp (ι := ι) g b0))) := by
  exact parameter_residual_tendsto g hT a a0 b b0 ha hb C C0 hC hC0

end ParameterOperators


end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Existence/AddCircleResidualContinuity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Existence/AddCircleDerivativeForcingLift.lean ======
section


open private vectorTensorHsNormedSpace from
  Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.LinearTimeDependentStability

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open TensorHeatEquation TensorSpectral TimeSobolev MaximalRegularity
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open AddCircle

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private def scalarH0ToNatZeroPi
    {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    PiLp 2 (fun _ : ι => TensorHs g 0 0 (0 : ℝ)) →L[ℝ]
      PiLp 2 (fun _ : ι => TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
  ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) ≤ (0 : ℝ)))

private theorem norm_scalarH0ToNatZeroPi_le_one
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    ‖scalarH0ToNatZeroPi (ι := ι) g‖ ≤ 1 := by
  exact ContinuousLinearMap.norm_piLpMap_le _ zero_le_one
    (fun _ => tensorHsInclusion_opNorm_le_one _)

private def normalizedPrincipalOperator
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a : TensorHs g 0 0 ((1 : ℕ) : ℝ)) :
    PiLp 2 (fun _ : ι => TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
  (scalarH0ToNatZeroPi g).comp (parameterPrincipalOperatorH0Pi (ι := ι) g a)

private def normalizedDriftOperator
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a : TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) :
    PiLp 2 (fun _ : ι => TensorHs g 0 0 (((0 : ℕ) : ℝ) + 1)) →L[ℝ]
      PiLp 2 (fun _ : ι => TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
  (scalarH0ToNatZeroPi g).comp (parameterDriftOperatorH0Pi (ι := ι) g a)

private theorem memLp_normalizedPrincipalOperator
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    {a : ℝ → TensorHs g 0 0 ((1 : ℕ) : ℝ)}
    (ha : MemLp a 2 (timeMeasure T)) :
    MemLp (fun t => normalizedPrincipalOperator (ι := ι) g (a t)) 2 (timeMeasure T) := by
  have hraw : MemLp (fun t => parameterPrincipalOperatorH0Pi (ι := ι) g (a t))
      2 (timeMeasure T) := memLp_parameterPrincipalOperatorH0Pi g ha
  let L :
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2)) →L[ℝ]
        PiLp 2 (fun _ : ι => TensorHs g 0 0 (0 : ℝ))) →L[ℝ]
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2)) →L[ℝ]
        PiLp 2 (fun _ : ι => TensorHs g 0 0 ((0 : ℕ) : ℝ))) :=
    (scalarH0ToNatZeroPi (ι := ι) g).postcomp
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2)))
  exact hraw.continuousLinearMap_comp L

private theorem memLp_normalizedDriftOperator
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    {a : ℝ → TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)}
    (ha : MemLp a 2 (timeMeasure T)) :
    MemLp (fun t => normalizedDriftOperator (ι := ι) g (a t)) 2 (timeMeasure T) := by
  have hraw : MemLp (fun t => parameterDriftOperatorH0Pi (ι := ι) g (a t))
      2 (timeMeasure T) := memLp_parameterDriftOperatorH0Pi g ha
  let L :
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((0 : ℕ) : ℝ) + 1)) →L[ℝ]
        PiLp 2 (fun _ : ι => TensorHs g 0 0 (0 : ℝ))) →L[ℝ]
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((0 : ℕ) : ℝ) + 1)) →L[ℝ]
        PiLp 2 (fun _ : ι => TensorHs g 0 0 ((0 : ℕ) : ℝ))) :=
    (scalarH0ToNatZeroPi (ι := ι) g).postcomp
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((0 : ℕ) : ℝ) + 1)))
  exact hraw.continuousLinearMap_comp L

private theorem norm_normalizedPrincipalOperator_le
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a : TensorHs g 0 0 ((1 : ℕ) : ℝ)) :
    ‖normalizedPrincipalOperator (ι := ι) g a‖ ≤
      ‖parameterPrincipalOperatorH0Pi (ι := ι) g a‖ := by
  calc
    ‖normalizedPrincipalOperator (ι := ι) g a‖ ≤
        ‖scalarH0ToNatZeroPi (ι := ι) g‖ *
          ‖parameterPrincipalOperatorH0Pi (ι := ι) g a‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖parameterPrincipalOperatorH0Pi (ι := ι) g a‖ :=
      mul_le_mul_of_nonneg_right (norm_scalarH0ToNatZeroPi_le_one g) (norm_nonneg _)
    _ = ‖parameterPrincipalOperatorH0Pi (ι := ι) g a‖ := one_mul _

private theorem tensorHsInclusion_parameterPrincipalOperatorHsPi_normalized
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a : TensorHs g 0 0 ((1 : ℕ) : ℝ))
    (v : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) :
    (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))))
        (parameterPrincipalOperatorHsPi g a v) =
      normalizedPrincipalOperator g a
        ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := 0) (s := 0)
            (by norm_num : ((0 : ℕ) : ℝ) + 2 ≤ ((1 : ℕ) : ℝ) + 2))) v) := by
  apply PiLp.ext
  intro i
  apply tensorHsInclusion_injective (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
  have h := congrArg (fun w => w i)
    (tensorHsInclusion_parameterPrincipalOperatorHsPi g a v)
  simpa only [normalizedPrincipalOperator, scalarH0ToNatZeroPi,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.piLpMap_apply,
    ← tensorHsInclusion_trans_apply, tensorHsInclusion_refl_apply] using h

private theorem tensorHsInclusion_parameterDriftOperatorHsPi_normalized
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a : TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))
    (v : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) :
    (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))))
        (parameterDriftOperatorHsPi g a v) =
      normalizedDriftOperator g a
        ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := 0) (s := 0)
            (by norm_num : ((0 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 1))) v) := by
  apply PiLp.ext
  intro i
  apply tensorHsInclusion_injective (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
  have h := congrArg (fun w => w i)
    (tensorHsInclusion_parameterDriftOperatorHsPi g a v)
  simpa only [normalizedDriftOperator, scalarH0ToNatZeroPi,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.piLpMap_apply,
    ← tensorHsInclusion_trans_apply, tensorHsInclusion_refl_apply] using h

private theorem parameterPrincipalOperatorH0Pi_eq_continuous_mul
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (w : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2)))
    (a₁ : TensorHs g 0 0 ((1 : ℕ) : ℝ)) (i : ι) :
    let Z₀ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
    let B₂ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) + 2)
    let C := (scalarH1ToContinuous g).comp (tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let Q := Z₀.comp ((parameterSecondDerivativeHs g 0).comp (tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by norm_num : ((0 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ))))
    parameterPrincipalOperatorH0Pi g a₁ w i =
      scalarH0ContinuousMul g
        (C a₁ - ⟨laplacianPrincipalCoefficient g,
          (laplacianPrincipalCoefficient g).2.continuous⟩) (Q (B₂ (w i))) := by
  intro Z₀ B₂ C Q
  have hq : C (ccTensorToHs g 0 ((1 : ℕ) : ℝ)
      (scalarCc g (laplacianPrincipalCoefficient g))) =
      ⟨laplacianPrincipalCoefficient g,
        (laplacianPrincipalCoefficient g).2.continuous⟩ := by
    ext x
    simp only [C, ContinuousLinearMap.comp_apply, tensorHsInclusion_ccTensorToHs,
      scalarH1ToContinuous_apply_ccTensorToHs,
      DifferentialGeometry.Analysis.Sobolev.scalar0_scalarCc]
    rfl
  change scalarH0ContinuousMul g
    (C (a₁ - ccTensorToHs g 0 ((1 : ℕ) : ℝ)
      (scalarCc g (laplacianPrincipalCoefficient g))))
        (Z₀ (parameterSecondDerivativeHs g 0 (w i))) = _
  rw [C.map_sub, hq]
  simp only [Q, B₂, ContinuousLinearMap.comp_apply,
    ← tensorHsInclusion_trans_apply, tensorHsInclusion_refl_apply]

private theorem parameterDriftOperatorH0Pi_smul_eq_continuous_mul
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (c : ℝ)
    (w : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2)))
    (a₂ : TensorHs g 0 0 ((2 : ℕ) : ℝ)) (i : ι) :
    let N := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((2 : ℕ) : ℝ))
    let K₁ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) + 1 ≤ ((0 : ℕ) : ℝ) + 2)
    let Zr := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
    let B₂ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) + 2)
    let C := (scalarH1ToContinuous g).comp (tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let D := (parameterDerivativeHs g 1).comp N
    parameterDriftOperatorH0Pi g (c • N a₂)
      ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => K₁)) w) i =
        scalarH0ContinuousMul g
          (c • C (D a₂) - ⟨laplacianDriftCoefficient g,
            (laplacianDriftCoefficient g).2.continuous⟩) (Zr (D (B₂ (w i)))) := by
  intro N K₁ Zr B₂ C D
  let K₂ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((0 : ℕ) : ℝ) + 1 ≤ ((2 : ℕ) : ℝ))
  have hKw : (ContinuousLinearMap.piLpMap 2 (fun _ : ι => K₂))
      ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => B₂)) w) =
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι => K₁)) w := by
    apply PiLp.ext
    intro j
    simp only [K₂, K₁, B₂, ContinuousLinearMap.piLpMap_apply,
      ← tensorHsInclusion_trans_apply]
  have hh := congrArg (fun z => z i) (parameterDriftOperatorH0Pi_smul_apply g
    c a₂ ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => B₂)) w))
  change parameterDriftOperatorH0Pi g (c • N a₂)
    ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => K₂))
      ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => B₂)) w)) i = _ at hh
  rw [hKw] at hh
  simpa only [N, B₂, C, D, Zr, ContinuousLinearMap.piLpMap_apply,
    ContinuousLinearMap.comp_apply] using hh

private theorem exists_normalized_parameterDerivative_forcing_lift
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (c : ℝ)
    {T : ℝ} (hT : 0 < T)
    (a₂ : ℝ → TensorHs g 0 0 ((2 : ℕ) : ℝ))
    (ham : MemLp a₂ 2 (timeMeasure T)) (C2h C2l : ℝ≥0)
    (G : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((0 : ℕ) : ℝ))) T)
    (R : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))
    let N := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((2 : ℕ) : ℝ))
    let K₁ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) + 1 ≤ ((0 : ℕ) : ℝ) + 2)
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))
    let J₀ := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)
    (∀ᵐ t ∂timeMeasure T, ‖parameterPrincipalOperatorHsPi (ι := ι) g (J (a₂ t))‖ ≤ C2h) →
    (∀ᵐ t ∂timeMeasure T, ‖parameterPrincipalOperatorH0Pi (ι := ι) g (J (a₂ t))‖ ≤ C2l) →
    (C2h : ℝ) < 1 → (C2l : ℝ) < 1 →
    (∀ᵐ t ∂timeMeasure T,
      G t = normalizedPrincipalOperator g (J (a₂ t)) (heatDuhamelVectorField hT 0 G t) +
        normalizedDriftOperator g (c • N (a₂ t))
          ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => K₁))
            (heatDuhamelVectorField hT 0 G t)) + J₀.compLpL 2 (timeMeasure T) R t) →
    ∃ FH : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T,
      G = J₀.compLpL 2 (timeMeasure T) FH := by
  intro J N K₁ Z J₀ hC2h hC2l hC2hlt hC2llt hfLeq
  let R₀ := J₀.compLpL 2 (timeMeasure T) R
  let A2h : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((((1 : ℕ) : ℝ) + 2))) →L[ℝ]
      PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)) :=
    fun t => parameterPrincipalOperatorHsPi (ι := ι) g (J (a₂ t))
  let A2l : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((((0 : ℕ) : ℝ) + 2))) →L[ℝ]
      PiLp 2 (fun _ : ι => TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
    fun t => normalizedPrincipalOperator (ι := ι) g (J (a₂ t))
  let A1h : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((((1 : ℕ) : ℝ) + 1))) →L[ℝ]
      PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)) :=
    fun t => parameterDriftOperatorHsPi (ι := ι) g (c • N (a₂ t))
  let A1l : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((((0 : ℕ) : ℝ) + 1))) →L[ℝ]
      PiLp 2 (fun _ : ι => TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
    fun t => normalizedDriftOperator (ι := ι) g (c • N (a₂ t))
  have hA2h : AEStronglyMeasurable A2h (timeMeasure T) :=
    (memLp_parameterPrincipalOperatorHsPi g (ham.continuousLinearMap_comp J)).aestronglyMeasurable
  have hA2l : AEStronglyMeasurable A2l (timeMeasure T) :=
    (memLp_normalizedPrincipalOperator g (ham.continuousLinearMap_comp J)).aestronglyMeasurable
  have hA1h : MemLp A1h 2 (timeMeasure T) :=
    memLp_parameterDriftOperatorHsPi g ((ham.continuousLinearMap_comp N).const_smul c)
  have hA1l : MemLp A1l 2 (timeMeasure T) :=
    memLp_normalizedDriftOperator g ((ham.continuousLinearMap_comp N).const_smul c)
  have hC2l' : ∀ᵐ t ∂timeMeasure T, ‖A2l t‖ ≤ C2l := by
    filter_upwards [hC2l] with t ht
    exact (norm_normalizedPrincipalOperator_le g (J (a₂ t))).trans ht
  have hc := tensorResolventL2_isCompactOperator
    (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) g 0 0
  refine exists_heat_vector_forcing_lift_of_l2_coefficients
    (ι := ι) (E := ℝ) (H := ℝ) (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ))
    (g := g) (r := 0) (s := 0) (a := ((0 : ℕ) : ℝ)) (b := ((1 : ℕ) : ℝ))
    (by norm_num) hT hc 0 G A2h hA2h C2h hC2h A1h hA1h R
    A2l hA2l C2l hC2l' A1l hA1l R₀ ?_ ?_ rfl hfLeq hC2hlt hC2llt 0 ?_
  · exact Eventually.of_forall fun t x =>
      tensorHsInclusion_parameterPrincipalOperatorHsPi_normalized g (J (a₂ t)) x
  · exact Eventually.of_forall fun t x =>
      tensorHsInclusion_parameterDriftOperatorHsPi_normalized g (c • N (a₂ t)) x
  · exact (map_zero _).symm

private theorem exists_iteratedParameterDerivative_source_forcing_equation
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 2 : ℕ) : ℝ))) T)
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2)))
    (W : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)))
    (hW : ContinuousOn W (Icc 0 T))
    (a : timeL2 (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) T)
    (bHigh : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))) T)
    (b : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 2 : ℕ) : ℝ)))
    :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show k + 2 ≤ k + 3 by omega) :
        ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 ≤ k + 3 by omega) : ((1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let P := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith :
        ((k + 2 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 2)
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))
    let U := maximalRegularityDuhamelVectorField hT 0 F
    (∀ᵐ t ∂timeMeasure T, ∀ i, J (bHigh t i) = b t i) →
    (∀ᵐ t ∂timeMeasure T, ∀ i, W t i = K (U t i)) →
    (∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((k + 2 : ℕ) : ℝ) (U t i) +
        F t i = scalarHsMul g (k + 2) (by simp) (J (a t))
          (parameterSecondDerivativeHs g (k + 2) (P (f₀ i) + U t i)) + b t i) →
    let N := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; have := Nat.cast_nonneg (α := ℝ) k; linarith :
        ((1 : ℕ) : ℝ) + 1 ≤ ((k + 3 : ℕ) : ℝ))
    let K₁ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) + 1 ≤ ((0 : ℕ) : ℝ) + 2)
    let B := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let Qlow := (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((1 + k : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ))).comp
        ((parameterSecondDerivativeHs g (k + 1)).comp
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ))))
    let G := iteratedParameterDerivativeDuhamelForcing g 0 (k + 2) hT F
    ∃ R : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T,
      (∀ᵐ t ∂timeMeasure T, ∀ i,
        R t i = iteratedParameterDerivativeSourceHs g k (f₀ i) (a t) (bHigh t i)
          (Qlow (B (f₀ i) + W t i))) ∧
      ∀ᵐ t ∂timeMeasure T,
        G t = normalizedPrincipalOperator g (A (a t))
            (heatDuhamelVectorField hT 0 G t) +
          normalizedDriftOperator g (((k + 2 : ℕ) : ℝ) • N (a t))
            ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => K₁))
              (heatDuhamelVectorField hT 0 G t)) +
          (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)).compLpL 2 (timeMeasure T) R t := by
  intro J A P K Z U hb hWU heq Nout Kout Bout Qout Gout
  let H₂ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by exact_mod_cast (show 2 ≤ k + 3 by omega) :
      ((2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
  let a₂ : ℝ → TensorHs g 0 0 ((2 : ℕ) : ℝ) := fun t => H₂ (a t)
  let J₂ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))
  let N₂ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((2 : ℕ) : ℝ))
  let N := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by push_cast; have := Nat.cast_nonneg (α := ℝ) k; linarith :
      ((1 : ℕ) : ℝ) + 1 ≤ ((k + 3 : ℕ) : ℝ))
  let A₁ := (iteratedParameterDerivativeHs g 1 1).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 + 1 ≤ k + 3 by omega) :
        ((1 + 1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)))
  let K₁ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((0 : ℕ) : ℝ) + 1 ≤ ((0 : ℕ) : ℝ) + 2)
  let E₀ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
  let B₀ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((0 : ℕ) : ℝ) ≤ (0 : ℝ))
  let B₂ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((2 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) + 2)
  let E₂ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((0 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ))
  let Zr := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
  let C := (scalarH1ToContinuous g).comp (tensorHsInclusion
    (g := g) (r := 0) (s := 0) (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
  let Q := E₀.comp ((parameterSecondDerivativeHs g 0).comp E₂)
  let D := (parameterDerivativeHs g 1).comp N₂
  let D₀ := E₀.comp ((parameterDerivativeHs g 0).comp (K₁.comp E₂))
  have hEB (x : TensorHs g 0 0 (0 : ℝ)) : E₀ (B₀ x) = x := by
    simp only [E₀, B₀, ← tensorHsInclusion_trans_apply, tensorHsInclusion_refl_apply]
  have hEZ (x : TensorHs g 0 0 ((1 : ℕ) : ℝ)) : E₀ (Z x) = Zr x := by
    simp only [E₀, Z, Zr, ← tensorHsInclusion_trans_apply]
  have hJA (t : ℝ) : J₂ (a₂ t) = A (a t) := by
    simp only [J₂, a₂, H₂, A, ← tensorHsInclusion_trans_apply]
  have hNA (t : ℝ) : N₂ (a₂ t) = N (a t) := by
    simp only [N₂, a₂, H₂, N, ← tensorHsInclusion_trans_apply]
  have hfirst (x : TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) :
      A₁ x = parameterDerivativeHs g 1 (N x) := by
    simp only [A₁, N, iteratedParameterDerivativeHs, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ← tensorHsInclusion_trans_apply]
  have hDA (t : ℝ) : D (a₂ t) = A₁ (a t) := by
    simp only [D, ContinuousLinearMap.comp_apply, hNA, hfirst]
  have hD₀ (w : TensorHs g 0 0 ((2 : ℕ) : ℝ)) : D₀ w = Zr (D w) := by
    have hh := congrArg E₀
      (parameterDerivativeHs_tensorHsInclusion g (by omega : 0 ≤ 1) (N₂ w))
    simpa only [D₀, D, E₀, E₂, K₁, N₂, Zr, ContinuousLinearMap.comp_apply,
      ← tensorHsInclusion_trans_apply] using hh
  obtain ⟨R, hres⟩ := exists_timeL2_tensorHsInclusion_eq_iteratedParameterDerivativeSource
    g k f₀ a bHigh b W hW U hb hWU
  let J₀ := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)
  let R₀ := J₀.compLpL 2 (timeMeasure T) R
  let G := iteratedParameterDerivativeDuhamelForcing g 0 (k + 2) hT F
  let V := maximalRegularityDuhamelVectorField hT 0 G
  let A2l : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
    fun t => normalizedPrincipalOperator g (J₂ (a₂ t))
  let A1l : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((0 : ℕ) : ℝ) + 1)) →L[ℝ]
      PiLp 2 (fun _ : ι => TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
    fun t => normalizedDriftOperator g (((k + 2 : ℕ) : ℝ) • N₂ (a₂ t))
  have hc := tensorResolventL2_isCompactOperator
    (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) g 0 0
  have hlow := iteratedParameterDerivativeDuhamelForcing_ae_eq
    g k hT F ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => P)) f₀) a b heq
  have hheat : heatDuhamelVectorField hT 0 G = V := by
    simpa only [map_zero] using heatDuhamelVectorField_inclusion hT hc 0 G
  have hprincipal (w : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2)))
      (a₁ : TensorHs g 0 0 ((1 : ℕ) : ℝ)) (i : ι) :
      parameterPrincipalOperatorH0Pi g a₁ w i =
        scalarH0ContinuousMul g
          (C a₁ - ⟨laplacianPrincipalCoefficient g,
            (laplacianPrincipalCoefficient g).2.continuous⟩) (Q (B₂ (w i))) :=
    parameterPrincipalOperatorH0Pi_eq_continuous_mul g w a₁ i
  have hdrift (w : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2)))
      (t : ℝ) (i : ι) :
      parameterDriftOperatorH0Pi g (((k + 2 : ℕ) : ℝ) • N₂ (a₂ t))
        ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => K₁)) w) i =
          scalarH0ContinuousMul g
            (((k + 2 : ℕ) : ℝ) • C (D (a₂ t)) - ⟨laplacianDriftCoefficient g,
              (laplacianDriftCoefficient g).2.continuous⟩) (Zr (D (B₂ (w i)))) :=
    parameterDriftOperatorH0Pi_smul_eq_continuous_mul g ((k + 2 : ℕ) : ℝ) w (a₂ t) i
  have hfLeq : ∀ᵐ t ∂timeMeasure T,
      G t = A2l t (heatDuhamelVectorField hT 0 G t) +
        A1l t ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => K₁))
          (heatDuhamelVectorField hT 0 G t)) + R₀ t := by
    filter_upwards [hlow, hres, J₀.coeFn_compLpL R] with t hlt hrt hRt
    rw [hheat, hRt]
    apply PiLp.ext
    intro i
    apply tensorHsInclusion_injective (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
    change E₀ (G t i) = E₀ (B₀ (parameterPrincipalOperatorH0Pi g (J₂ (a₂ t)) (V t) i) +
      B₀ (parameterDriftOperatorH0Pi g (((k + 2 : ℕ) : ℝ) • N₂ (a₂ t))
        ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => K₁)) (V t)) i) + Z (R t i))
    rw [map_add, map_add, hEB, hEB, hEZ, hprincipal, hdrift, hJA, hDA, hrt i, ← hD₀]
    exact hlt i
  refine ⟨R, ?_, ?_⟩
  · exact iteratedParameterDerivativeSourceHs_ae_eq_of_projection
      g k f₀ a bHigh b W U R hb hWU hres
  · simpa only [A2l, A1l, hJA, hNA] using hfLeq

theorem exists_iteratedParameterDerivative_forcing_lift_of_principal_norm_lt_one
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 2 : ℕ) : ℝ))) T)
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2)))
    (W : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)))
    (hW : ContinuousOn W (Icc 0 T))
    (a : timeL2 (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) T)
    (bHigh : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))) T)
    (b : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 2 : ℕ) : ℝ)))
    (C2h C2l : ℝ≥0) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show k + 2 ≤ k + 3 by omega) :
        ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 ≤ k + 3 by omega) : ((1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let P := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith :
        ((k + 2 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 2)
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))
    let U := maximalRegularityDuhamelVectorField hT 0 F
    (∀ᵐ t ∂timeMeasure T, ∀ i, J (bHigh t i) = b t i) →
    (∀ᵐ t ∂timeMeasure T, ∀ i, W t i = K (U t i)) →
    (∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((k + 2 : ℕ) : ℝ) (U t i) +
        F t i = scalarHsMul g (k + 2) (by simp) (J (a t))
          (parameterSecondDerivativeHs g (k + 2) (P (f₀ i) + U t i)) + b t i) →
    (∀ᵐ t ∂timeMeasure T, ‖parameterPrincipalOperatorHsPi (ι := ι) g (A (a t))‖ ≤ C2h) →
    (∀ᵐ t ∂timeMeasure T, ‖parameterPrincipalOperatorH0Pi (ι := ι) g (A (a t))‖ ≤ C2l) →
    (C2h : ℝ) < 1 → (C2l : ℝ) < 1 →
    ∃ FH : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T,
      iteratedParameterDerivativeDuhamelForcing g 0 (k + 2) hT F =
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)).compLpL 2 (timeMeasure T) FH := by
  intro J A P K Z U hb hWU heq hC2h hC2l hC2hlt hC2llt
  obtain ⟨R, _, hfLeq⟩ := exists_iteratedParameterDerivative_source_forcing_equation
    g k hT F f₀ W hW a bHigh b hb hWU heq
  let H₂ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by exact_mod_cast (show 2 ≤ k + 3 by omega) :
      ((2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
  let a₂ : ℝ → TensorHs g 0 0 ((2 : ℕ) : ℝ) := fun t => H₂ (a t)
  let J₂ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))
  let N₂ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((2 : ℕ) : ℝ))
  let N := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by push_cast; have := Nat.cast_nonneg (α := ℝ) k; linarith :
      ((1 : ℕ) : ℝ) + 1 ≤ ((k + 3 : ℕ) : ℝ))
  have hJA (t : ℝ) : J₂ (a₂ t) = A (a t) := by
    simp only [J₂, a₂, H₂, A, ← tensorHsInclusion_trans_apply]
  have hNA (t : ℝ) : N₂ (a₂ t) = N (a t) := by
    simp only [N₂, a₂, H₂, N, ← tensorHsInclusion_trans_apply]
  have ham : MemLp a₂ 2 (timeMeasure T) := (Lp.memLp a).continuousLinearMap_comp H₂
  apply exists_normalized_parameterDerivative_forcing_lift g ((k + 2 : ℕ) : ℝ) hT
    a₂ ham C2h C2l (iteratedParameterDerivativeDuhamelForcing g 0 (k + 2) hT F) R
  · change ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorHsPi (ι := ι) g (J₂ (a₂ t))‖ ≤ C2h
    simpa only [hJA] using hC2h
  · change ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorH0Pi (ι := ι) g (J₂ (a₂ t))‖ ≤ C2l
    simpa only [hJA] using hC2l
  · exact hC2hlt
  · exact hC2llt
  · simpa only [a₂, H₂, ← tensorHsInclusion_trans_apply] using hfLeq

theorem exists_parameterSecondDerivative_forcing_lift_of_principal_norm_lt_one
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((2 : ℕ) : ℝ))) T)
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((3 : ℕ) : ℝ) + 2)))
    (W : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    (hW : ContinuousOn W (Icc 0 T))
    (aHigh : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) T)
    (bHigh : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) T)
    (a : ℝ → TensorHs g 0 0 ((2 : ℕ) : ℝ))
    (b : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((2 : ℕ) : ℝ)))
    (C2h C2l : ℝ≥0) :
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)
    let P := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) + 2 ≤ ((3 : ℕ) : ℝ) + 2)
    let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))
    let U := maximalRegularityDuhamelVectorField hT 0 F
    (fun t => A (aHigh t)) =ᵐ[timeMeasure T] a →
    (∀ᵐ t ∂timeMeasure T, ∀ i, A (bHigh t i) = b t i) →
    (∀ᵐ t ∂timeMeasure T, ∀ i, W t i = K (U t i)) →
    (∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((2 : ℕ) : ℝ) (U t i) + F t i =
        scalarHsMul g 2 (by norm_num) (a t)
          (parameterSecondDerivativeHs g 2 (P (f₀ i) + U t i)) + b t i) →
    (∀ᵐ t ∂timeMeasure T, ‖parameterPrincipalOperatorHsPi (ι := ι) g (J (a t))‖ ≤ C2h) →
    (∀ᵐ t ∂timeMeasure T, ‖parameterPrincipalOperatorH0Pi (ι := ι) g (J (a t))‖ ≤ C2l) →
    (C2h : ℝ) < 1 → (C2l : ℝ) < 1 →
    ∃ FH : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T,
      parameterSecondDerivativeDuhamelForcing g 0 hT F =
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)).compLpL 2 (timeMeasure T) FH := by
  intro A P K J Z U ha hb hWU heq hC2h hC2l hC2hlt hC2llt
  let B := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((3 : ℕ) : ℝ) + 2)
  let N := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((2 : ℕ) : ℝ))
  let K₁ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((0 : ℕ) : ℝ) + 1 ≤ ((0 : ℕ) : ℝ) + 2)
  let Z₀ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
  let E₀ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((0 : ℕ) : ℝ) ≤ (0 : ℝ))
  let Zr := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : (0 : ℝ) ≤ ((1 : ℕ) : ℝ))
  let B₂ := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((2 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) + 2)
  have hZE (x : TensorHs g 0 0 (0 : ℝ)) : Z₀ (E₀ x) = x := by
    simp only [Z₀, E₀, ← tensorHsInclusion_trans_apply, tensorHsInclusion_refl_apply]
  let C := (scalarH1ToContinuous g).comp (tensorHsInclusion
    (g := g) (r := 0) (s := 0) (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
  let Q := Z₀.comp ((parameterSecondDerivativeHs g 0).comp (tensorHsInclusion
    (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ))))
  let D := (parameterDerivativeHs g 1).comp N
  let v := fun t => (parameterSecondDerivativeHsPi (ι := ι) g 1)
    ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => B)) f₀ + W t)
  have hv : ContinuousOn v (Icc 0 T) :=
    (parameterSecondDerivativeHsPi (ι := ι) g 1).continuous.comp_continuousOn
      (continuousOn_const.add hW)
  let R := parameterSecondDerivativeSourceTimeL2 g f₀ aHigh bHigh hv
  let J₀ := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)
  let R₀ := J₀.compLpL 2 (timeMeasure T) R
  let G := parameterSecondDerivativeDuhamelForcing g 0 hT F
  let V := maximalRegularityDuhamelVectorField hT 0 G
  let A2l : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((((0 : ℕ) : ℝ) + 2))) →L[ℝ]
      PiLp 2 (fun _ : ι => TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
    fun t => normalizedPrincipalOperator (ι := ι) g (J (a t))
  let A1l : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((((0 : ℕ) : ℝ) + 1))) →L[ℝ]
      PiLp 2 (fun _ : ι => TensorHs g 0 0 ((0 : ℕ) : ℝ)) :=
    fun t => normalizedDriftOperator (ι := ι) g ((2 : ℝ) • N (a t))
  have ham : MemLp a 2 (timeMeasure T) :=
    ((Lp.memLp aHigh).continuousLinearMap_comp A).ae_eq ha
  have hc := tensorResolventL2_isCompactOperator
    (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) g 0 0
  have hres := tensorHsInclusion_parameterSecondDerivativeSourceTimeL2_ae_eq
    g f₀ aHigh bHigh hv a b W U ha hb hWU
      (Eventually.of_forall (fun _ _ => rfl))
  have hlow := parameterSecondDerivativeDuhamelForcing_ae_eq
    g hT F ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => P)) f₀) a b heq
  have hheat : heatDuhamelVectorField hT 0 G = V := by
    simpa only [map_zero] using heatDuhamelVectorField_inclusion hT hc 0 G
  have hprincipal (w : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2)))
      (a₁ : TensorHs g 0 0 ((1 : ℕ) : ℝ)) (i : ι) :
      parameterPrincipalOperatorH0Pi g a₁ w i =
        scalarH0ContinuousMul g
          (C a₁ - ⟨laplacianPrincipalCoefficient g,
            (laplacianPrincipalCoefficient g).2.continuous⟩) (Q (B₂ (w i))) :=
    parameterPrincipalOperatorH0Pi_eq_continuous_mul g w a₁ i
  have hdrift (w : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2)))
      (t : ℝ) (i : ι) :
      parameterDriftOperatorH0Pi g ((2 : ℝ) • N (a t))
        ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => K₁)) w) i =
          scalarH0ContinuousMul g
            ((2 : ℝ) • C (D (a t)) - ⟨laplacianDriftCoefficient g,
              (laplacianDriftCoefficient g).2.continuous⟩) (Zr (D (B₂ (w i)))) :=
    parameterDriftOperatorH0Pi_smul_eq_continuous_mul g (2 : ℝ) w (a t) i
  have hfLeq : ∀ᵐ t ∂timeMeasure T,
      G t = A2l t (heatDuhamelVectorField hT 0 G t) +
        A1l t ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => K₁))
          (heatDuhamelVectorField hT 0 G t)) + R₀ t := by
    filter_upwards [hlow, hres, J₀.coeFn_compLpL R] with t hlt hrt hRt
    rw [hheat, hRt]
    apply PiLp.ext
    intro i
    apply tensorHsInclusion_injective (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
    change Z₀ (G t i) = Z₀ (E₀ (parameterPrincipalOperatorH0Pi g (J (a t)) (V t) i) +
      E₀ (parameterDriftOperatorH0Pi g ((2 : ℝ) • N (a t))
        ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => K₁)) (V t)) i) + Z (R t i))
    rw [map_add, map_add, hZE, hZE, hprincipal, hdrift]
    have hZR : Z₀ (Z (R t i)) = Zr (R t i) := by
      simp only [Z₀, Z, Zr, ← tensorHsInclusion_trans_apply]
    rw [hZR, hrt i]
    exact hlt i
  exact exists_normalized_parameterDerivative_forcing_lift g (2 : ℝ) hT a ham C2h C2l G R
    hC2h hC2l hC2hlt hC2llt hfLeq


section ResidualSource

attribute [local instance] vectorTensorHsNormedSpace

private abbrev circleResidualCore
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (q : ℝ) {T : ℝ} :=
  @heatVectorForcingResidualL ι (by infer_instance)
      ℝ Real.normedAddCommGroup (@InnerProductSpace.toNormedSpace ℝ ℝ Real.instRCLike
        (@NonUnitalSeminormedRing.toSeminormedAddCommGroup ℝ
          (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing ℝ
            (@SeminormedCommRing.toNonUnitalSeminormedCommRing ℝ
              (@NormedCommRing.toSeminormedCommRing ℝ Real.normedCommRing))))
        (@RCLike.toInnerProductSpaceReal ℝ Real.instRCLike))
      (@FiniteDimensional.rclike_to_real ℝ Real.instRCLike) (by infer_instance)
      ℝ (@UniformSpace.toTopologicalSpace ℝ
        (@PseudoMetricSpace.toUniformSpace ℝ Real.pseudoMetricSpace))
      (𝓘(ℝ, ℝ)) (AddCircle (1 : ℝ))
      (@QuotientAddGroup.instTopologicalSpace ℝ
        (@UniformSpace.toTopologicalSpace ℝ
          (@PseudoMetricSpace.toUniformSpace ℝ Real.pseudoMetricSpace))
        Real.instAddGroup
        (@AddSubgroup.zmultiples ℝ
          Real.instAddGroup (1 : ℝ)))
      (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
      (by infer_instance) (by infer_instance) g 0 0 q T


private abbrev circleResidualInclusionCore
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ} (hT : 0 < T) :=
  @heatVectorForcingResidualL_eq_iff_tensorHsInclusion ι (by infer_instance)
      ℝ Real.normedAddCommGroup (@InnerProductSpace.toNormedSpace ℝ ℝ Real.instRCLike
        (@NonUnitalSeminormedRing.toSeminormedAddCommGroup ℝ
          (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing ℝ
            (@SeminormedCommRing.toNonUnitalSeminormedCommRing ℝ
              (@NormedCommRing.toSeminormedCommRing ℝ Real.normedCommRing))))
        (@RCLike.toInnerProductSpaceReal ℝ Real.instRCLike))
      (@FiniteDimensional.rclike_to_real ℝ Real.instRCLike) (by infer_instance)
      ℝ (@UniformSpace.toTopologicalSpace ℝ
        (@PseudoMetricSpace.toUniformSpace ℝ Real.pseudoMetricSpace))
      (𝓘(ℝ, ℝ)) (AddCircle (1 : ℝ))
      (@QuotientAddGroup.instTopologicalSpace ℝ
        (@UniformSpace.toTopologicalSpace ℝ
          (@PseudoMetricSpace.toUniformSpace ℝ Real.pseudoMetricSpace))
        Real.instAddGroup
        (@AddSubgroup.zmultiples ℝ
          Real.instAddGroup (1 : ℝ)))
      (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
      (by infer_instance) (by infer_instance) g 0 0 ((0 : ℕ) : ℝ) T ((1 : ℕ) : ℝ)
      (by norm_num) hT
      (tensorResolventL2_isCompactOperator (I := 𝓘(ℝ, ℝ))
        (M := AddCircle (1 : ℝ)) g 0 0)


section ResidualInclusion

variable {ι : Type*} [Fintype ι]
variable (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
variable {T : ℝ} (hT : 0 < T)
variable (a : ℝ → TensorHs g 0 0 ((1 : ℕ) : ℝ))
variable (b : ℝ → TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))
variable (ha : MemLp a 2 (timeMeasure T)) (hb : MemLp b 2 (timeMeasure T))
variable (Ch Cl : ℝ≥0)
variable (hCh : ∀ᵐ t ∂timeMeasure T,
  ‖AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (a t)‖ ≤ Ch)
variable (hCl : ∀ᵐ t ∂timeMeasure T,
  ‖AddCircle.parameterPrincipalOperatorH0Pi (ι := ι) g (a t)‖ ≤ Cl)

include hCl in
private theorem normalized_principal_bound :
    ∀ᵐ t ∂timeMeasure T, ‖normalizedPrincipalOperator (ι := ι) g (a t)‖ ≤ Cl := by
  filter_upwards [hCl] with t ht
  exact (norm_normalizedPrincipalOperator_le (ι := ι) g (a t)).trans ht

private abbrev circleResidualHigh :=
  circleResidualCore (ι := ι) g ((1 : ℕ) : ℝ) hT
    (fun t => AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (a t))
    (AddCircle.memLp_parameterPrincipalOperatorHsPi (ι := ι) g ha).aestronglyMeasurable
    Ch hCh (fun t => AddCircle.parameterDriftOperatorHsPi (ι := ι) g (b t))
    (AddCircle.memLp_parameterDriftOperatorHsPi (ι := ι) g hb)

private abbrev circleResidualLow :=
  circleResidualCore (ι := ι) g ((0 : ℕ) : ℝ) hT
    (fun t => normalizedPrincipalOperator (ι := ι) g (a t))
    (memLp_normalizedPrincipalOperator (ι := ι) g ha).aestronglyMeasurable
    Cl (normalized_principal_bound g a Cl hCl)
    (fun t => normalizedDriftOperator (ι := ι) g (b t))
    (memLp_normalizedDriftOperator (ι := ι) g hb)

private abbrev circleResidualInclusionHigh :=
  circleResidualInclusionCore (ι := ι) g hT
    (fun t => AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (a t))
    (AddCircle.memLp_parameterPrincipalOperatorHsPi (ι := ι) g ha).aestronglyMeasurable
    Ch hCh (fun t => AddCircle.parameterDriftOperatorHsPi (ι := ι) g (b t))
    (AddCircle.memLp_parameterDriftOperatorHsPi (ι := ι) g hb)

private abbrev circleResidualInclusionLow :=
  circleResidualInclusionHigh g hT a b ha hb Ch hCh
    (fun t => normalizedPrincipalOperator (ι := ι) g (a t))
    (memLp_normalizedPrincipalOperator (ι := ι) g ha).aestronglyMeasurable
    Cl (normalized_principal_bound g a Cl hCl)
    (fun t => normalizedDriftOperator (ι := ι) g (b t))
    (memLp_normalizedDriftOperator (ι := ι) g hb)

private abbrev circleResidualInclusionCompatibility :=
  circleResidualInclusionLow g hT a b ha hb Ch Cl hCh hCl
    (Eventually.of_forall fun t v =>
      tensorHsInclusion_parameterPrincipalOperatorHsPi_normalized g (a t) v)
    (Eventually.of_forall fun t v =>
      tensorHsInclusion_parameterDriftOperatorHsPi_normalized g (b t) v)

variable (FH R : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)

private abbrev circleResidualInclusionAt :=
  circleResidualInclusionCompatibility g hT a b ha hb Ch Cl hCh hCl FH R

private theorem parameterDerivative_forcing_residual_eq_iff_inclusion :
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))
    let J := (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)).compLpL 2 (timeMeasure T)
    circleResidualHigh g hT a b ha hb Ch hCh FH = R ↔
      circleResidualLow g hT a b ha hb Cl hCl (J FH) = J R := by
  with_reducible exact circleResidualInclusionAt g hT a b ha hb Ch Cl hCh hCl FH R

end ResidualInclusion

private abbrev circleResidualHeatCore
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ} (hT : 0 < T) :=
  @heatVectorForcingResidualL_eq_iff_heat ι (by infer_instance)
      ℝ Real.normedAddCommGroup (@InnerProductSpace.toNormedSpace ℝ ℝ Real.instRCLike
        (@NormedAddCommGroup.toSeminormedAddCommGroup ℝ Real.normedAddCommGroup)
        (@RCLike.toInnerProductSpaceReal ℝ Real.instRCLike))
      (@FiniteDimensional.rclike_to_real ℝ Real.instRCLike) (by infer_instance)
      ℝ (@UniformSpace.toTopologicalSpace ℝ
        (@PseudoMetricSpace.toUniformSpace ℝ Real.pseudoMetricSpace))
      (𝓘(ℝ, ℝ)) (AddCircle (1 : ℝ))
      (@QuotientAddGroup.instTopologicalSpace ℝ
        (@UniformSpace.toTopologicalSpace ℝ
          (@PseudoMetricSpace.toUniformSpace ℝ (@SeminormedAddCommGroup.toPseudoMetricSpace ℝ
          (@NormedAddCommGroup.toSeminormedAddCommGroup ℝ Real.normedAddCommGroup))))
        (@AddCommGroup.toAddGroup ℝ Real.instAddCommGroup)
        (@AddSubgroup.zmultiples ℝ
          (@AddCommGroup.toAddGroup ℝ Real.instAddCommGroup) (1 : ℝ)))
      (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
      (by infer_instance) (by infer_instance) g 0 0 ((0 : ℕ) : ℝ) T hT
      (tensorResolventL2_isCompactOperator (I := 𝓘(ℝ, ℝ))
        (M := AddCircle (1 : ℝ)) g 0 0)


section ResidualHeat

variable {ι : Type*} [Fintype ι]
variable (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
variable {T : ℝ} (hT : 0 < T)
variable (a : ℝ → TensorHs g 0 0 ((1 : ℕ) : ℝ))
variable (b : ℝ → TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))
variable (ha : MemLp a 2 (timeMeasure T)) (hb : MemLp b 2 (timeMeasure T))
variable (Cl : ℝ≥0)
variable (hCl : ∀ᵐ t ∂timeMeasure T,
  ‖AddCircle.parameterPrincipalOperatorH0Pi (ι := ι) g (a t)‖ ≤ Cl)

private abbrev normalizedPrincipalResidualHeatIff :=
  circleResidualHeatCore (ι := ι) g hT
    (fun t => normalizedPrincipalOperator (ι := ι) g (a t))
    (memLp_normalizedPrincipalOperator (ι := ι) g ha).aestronglyMeasurable
    Cl (normalized_principal_bound g a Cl hCl)

private abbrev normalizedResidualHeatIff :=
  normalizedPrincipalResidualHeatIff g hT a ha Cl hCl
    (fun t => normalizedDriftOperator (ι := ι) g (b t))
    (memLp_normalizedDriftOperator (ι := ι) g hb)

variable (G R : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((0 : ℕ) : ℝ))) T)

private abbrev normalizedResidualHeatAt :=
  normalizedResidualHeatIff g hT a b ha hb Cl hCl G R

private abbrev normalizedResidualHeatBackward :=
  (normalizedResidualHeatAt g hT a b ha hb Cl hCl G R).mpr

variable (heq : ∀ᵐ t ∂timeMeasure T,
      G t = normalizedPrincipalOperator g (a t) (heatDuhamelVectorField hT 0 G t) +
        normalizedDriftOperator g (b t)
          ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
            (g := g) (r := 0) (s := 0)
            (by norm_num : ((0 : ℕ) : ℝ) + 1 ≤ ((0 : ℕ) : ℝ) + 2)))
            (heatDuhamelVectorField hT 0 G t)) + R t)

private abbrev normalizedResidualHeatValue :=
  normalizedResidualHeatBackward g hT a b ha hb Cl hCl G R (by
    filter_upwards [heq] with t ht
    with_reducible exact ht)

include heq in
private theorem normalized_residual_eq_of_heat :
    circleResidualLow g hT a b ha hb Cl hCl G = R := by
  with_reducible exact normalizedResidualHeatValue g hT a b ha hb Cl hCl G R heq

end ResidualHeat

private theorem parameterDerivative_forcing_residual_eq_of_inclusion
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T)
    (a : ℝ → TensorHs g 0 0 ((1 : ℕ) : ℝ))
    (b : ℝ → TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))
    (ha : MemLp a 2 (timeMeasure T)) (hb : MemLp b 2 (timeMeasure T))
    (C2h C2l : ℝ≥0)
    (G : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((0 : ℕ) : ℝ))) T)
    (FH R : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T) :
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))
    let J₀ := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)
    let K₁ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) + 1 ≤ ((0 : ℕ) : ℝ) + 2)
    ∀ (hC2h : ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorHsPi (ι := ι) g (a t)‖ ≤ C2h), (∀ᵐ t ∂timeMeasure T,
        ‖parameterPrincipalOperatorH0Pi (ι := ι) g (a t)‖ ≤ C2l) →
    G = J₀.compLpL 2 (timeMeasure T) FH →
    (∀ᵐ t ∂timeMeasure T,
      G t = normalizedPrincipalOperator g (a t) (heatDuhamelVectorField hT 0 G t) +
        normalizedDriftOperator g (b t)
          ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => K₁))
            (heatDuhamelVectorField hT 0 G t)) + J₀.compLpL 2 (timeMeasure T) R t) →
    circleResidualHigh g hT a b ha hb C2h hC2h FH = R := by
  intro Z J₀ K₁ hC2h hC2l hlift hRlow
  have hlow := normalized_residual_eq_of_heat g hT a b ha hb C2l hC2l
    G (J₀.compLpL 2 (timeMeasure T) R) hRlow
  apply (parameterDerivative_forcing_residual_eq_iff_inclusion
    g hT a b ha hb C2h C2l hC2h hC2l FH R).mpr
  change circleResidualLow g hT a b ha hb C2l hC2l
    (J₀.compLpL 2 (timeMeasure T) FH) = J₀.compLpL 2 (timeMeasure T) R
  rw [← hlift]
  exact hlow

section

variable {ι : Type*} [Fintype ι]
variable (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
variable {T : ℝ} (hT : 0 < T)
variable (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 2 : ℕ) : ℝ))) T)
variable (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2)))
variable (W : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)))
variable (hW : ContinuousOn W (Icc 0 T))
variable (a : timeL2 (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) T)
variable (bHigh : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))) T)
variable (b : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 2 : ℕ) : ℝ)))
variable (FH : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
variable (C2h C2l : ℝ≥0)

include hW

theorem heatVectorForcingResidualL_iteratedParameterDerivative_lift_ae_eq :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show k + 2 ≤ k + 3 by omega) :
        ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 ≤ k + 3 by omega) : ((1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let P := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith :
        ((k + 2 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 2)
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))
    let U := maximalRegularityDuhamelVectorField hT 0 F
    (∀ᵐ t ∂timeMeasure T, ∀ i, J (bHigh t i) = b t i) →
    (∀ᵐ t ∂timeMeasure T, ∀ i, W t i = K (U t i)) →
    (∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((k + 2 : ℕ) : ℝ) (U t i) +
        F t i = scalarHsMul g (k + 2) (by simp) (J (a t))
          (parameterSecondDerivativeHs g (k + 2) (P (f₀ i) + U t i)) + b t i) →
    ∀ (hC2h : ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorHsPi (ι := ι) g (A (a t))‖ ≤ C2h), (∀ᵐ t ∂timeMeasure T,
        ‖parameterPrincipalOperatorH0Pi (ι := ι) g (A (a t))‖ ≤ C2l) →
    iteratedParameterDerivativeDuhamelForcing g 0 (k + 2) hT F =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)).compLpL 2 (timeMeasure T) FH →
    let N := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; have := Nat.cast_nonneg (α := ℝ) k; linarith :
        ((1 : ℕ) : ℝ) + 1 ≤ ((k + 3 : ℕ) : ℝ))
    let aH := fun t => A (a t)
    let bH := fun t => ((k + 2 : ℕ) : ℝ) • N (a t)
    let haH := (Lp.memLp a).continuousLinearMap_comp A
    let hbH := ((Lp.memLp a).continuousLinearMap_comp N).const_smul ((k + 2 : ℕ) : ℝ)
    let R := circleResidualHigh g hT aH bH haH hbH C2h hC2h FH
    let B := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let Qlow := (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((1 + k : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ))).comp
        ((parameterSecondDerivativeHs g (k + 1)).comp
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ))))
    ∀ᵐ t ∂timeMeasure T, ∀ i,
      R t i = iteratedParameterDerivativeSourceHs g k (f₀ i) (a t) (bHigh t i)
        (Qlow (B (f₀ i) + W t i)) := by
  intro J A P K Z U hb hWU heq hC2h hC2l hlift N aH bH haH hbH Rtarget B Qlow
  obtain ⟨R, hRsource, hRlow⟩ := exists_iteratedParameterDerivative_source_forcing_equation
    g k hT F f₀ W hW a bHigh b hb hWU heq
  have hhigh := parameterDerivative_forcing_residual_eq_of_inclusion g hT
    aH bH haH hbH C2h C2l
    (iteratedParameterDerivativeDuhamelForcing g 0 (k + 2) hT F) FH R
    hC2h hC2l hlift hRlow
  change ∀ᵐ t ∂timeMeasure T, ∀ i,
    (circleResidualHigh g hT aH bH haH hbH C2h hC2h FH) t i = _
  rw [hhigh]
  exact hRsource

end

end ResidualSource

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open TensorHeatEquation TensorSpectral TimeSobolev MaximalRegularity
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open AddCircle
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
attribute [local instance] vectorTensorHsNormedSpace

private abbrev referenceForcingStabilityCore
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ} (hT : 0 < T) :=
  @tendsto_heat_vector_forcing_of_tendsto_residual ι (by infer_instance)
      ℝ Real.normedAddCommGroup (@InnerProductSpace.toNormedSpace ℝ ℝ Real.instRCLike
        (@NonUnitalSeminormedRing.toSeminormedAddCommGroup ℝ
          (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing ℝ
            (@SeminormedCommRing.toNonUnitalSeminormedCommRing ℝ
              (@NormedCommRing.toSeminormedCommRing ℝ Real.normedCommRing))))
        (@RCLike.toInnerProductSpaceReal ℝ Real.instRCLike))
      (@FiniteDimensional.rclike_to_real ℝ Real.instRCLike) (by infer_instance)
      ℝ (@UniformSpace.toTopologicalSpace ℝ
        (@PseudoMetricSpace.toUniformSpace ℝ Real.pseudoMetricSpace))
      (𝓘(ℝ, ℝ)) (AddCircle (1 : ℝ))
      (@QuotientAddGroup.instTopologicalSpace ℝ
        (@UniformSpace.toTopologicalSpace ℝ
          (@PseudoMetricSpace.toUniformSpace ℝ Real.pseudoMetricSpace))
        Real.instAddGroup
        (@AddSubgroup.zmultiples ℝ
          Real.instAddGroup (1 : ℝ)))
      (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
      (by infer_instance) (by infer_instance) g 0 0 ((0 : ℕ) : ℝ) T ((1 : ℕ) : ℝ) X l
      (by norm_num) hT
      (tensorResolventL2_isCompactOperator (I := 𝓘(ℝ, ℝ))
        (M := AddCircle (1 : ℝ)) g 0 0)


section

variable
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T) (x₀ : X)
    (a : X → ℝ → TensorHs g 0 0 ((1 : ℕ) : ℝ))
    (b : X → ℝ → TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))
    (ha : ∀ x, MemLp (a x) 2 (timeMeasure T))
    (hb : ∀ x, MemLp (b x) 2 (timeMeasure T))
    (Ch Cl : X → ℝ≥0)
    (hCh : ∀ x, ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorHsPi (ι := ι) g (a x t)‖ ≤ Ch x)
    (hCl : ∀ x, ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorH0Pi (ι := ι) g (a x t)‖ ≤ Cl x)
    (hChlt : (Ch x₀ : ℝ) < 1) (hCllt : (Cl x₀ : ℝ) < 1)
    (FH : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)

private abbrev referenceStabilityHigh :=
  referenceForcingStabilityCore (l := l) (ι := ι) g hT
    (fun t => parameterPrincipalOperatorHsPi g (a x₀ t))
    (memLp_parameterPrincipalOperatorHsPi g (ha x₀)).aestronglyMeasurable
    (Ch x₀) (hCh x₀)
    (fun t => parameterDriftOperatorHsPi g (b x₀ t))
    (memLp_parameterDriftOperatorHsPi g (hb x₀))

private abbrev referenceStabilityLow :=
  referenceStabilityHigh (l := l) g hT x₀ a b ha hb Ch hCh
    (fun t => normalizedPrincipalOperator g (a x₀ t))
    (memLp_normalizedPrincipalOperator g (ha x₀)).aestronglyMeasurable
    (Cl x₀) (normalized_principal_bound g (a x₀) (Cl x₀) (hCl x₀))
    (fun t => normalizedDriftOperator g (b x₀ t))
    (memLp_normalizedDriftOperator g (hb x₀))

private abbrev referenceStabilityCompatibility :=
  referenceStabilityLow (l := l) g hT x₀ a b ha hb Ch Cl hCh hCl
    (Eventually.of_forall fun t v =>
      tensorHsInclusion_parameterPrincipalOperatorHsPi_normalized g (a x₀ t) v)
    (Eventually.of_forall fun t v =>
      tensorHsInclusion_parameterDriftOperatorHsPi_normalized g (b x₀ t) v)
    hChlt hCllt

private abbrev referenceStabilityFamily :=
  referenceStabilityCompatibility (l := l) g hT x₀ a b ha hb Ch Cl hCh hCl hChlt hCllt
    (fun x t => parameterPrincipalOperatorHsPi g (a x t))
    (fun x => (memLp_parameterPrincipalOperatorHsPi g (ha x)).aestronglyMeasurable)
    Ch hCh (fun x t => parameterDriftOperatorHsPi g (b x t))
    (fun x => memLp_parameterDriftOperatorHsPi g (hb x))
    (FH x₀) FH

include hCl hChlt hCllt in
private theorem reference_forcing_tendsto_of_residual :
    let J₀ := ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let Q := fun x => circleResidualHigh (ι := ι) g hT (a x) (b x) (ha x) (hb x) (Ch x) (hCh x)
    Tendsto Q l (𝓝 (Q x₀)) →
    Tendsto (fun x => J₀.compLpL 2 (timeMeasure T) (FH x)) l
      (𝓝 (J₀.compLpL 2 (timeMeasure T) (FH x₀))) →
    Tendsto (fun x => Q x (FH x)) l (𝓝 (Q x₀ (FH x₀))) →
    Tendsto FH l (𝓝 (FH x₀)) := by
  intro J₀ Q hQ hF hR
  exact referenceStabilityFamily (l := l) g hT x₀ a b ha hb Ch Cl hCh hCl hChlt hCllt FH hQ hF hR

end

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end

noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open TensorHeatEquation TimeSobolev
open DifferentialGeometry.Analysis.Spectral
open AddCircle
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
attribute [local instance] vectorTensorHsNormedSpace

private abbrev referenceResidualCongrCore
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ} (hT : 0 < T) :=
  @heatVectorForcingResidualL_congr_ae ι (by infer_instance)
      ℝ Real.normedAddCommGroup (@InnerProductSpace.toNormedSpace ℝ ℝ Real.instRCLike
        (@NonUnitalSeminormedRing.toSeminormedAddCommGroup ℝ
          (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing ℝ
            (@SeminormedCommRing.toNonUnitalSeminormedCommRing ℝ
              (@NormedCommRing.toSeminormedCommRing ℝ Real.normedCommRing))))
        (@RCLike.toInnerProductSpaceReal ℝ Real.instRCLike))
      (@FiniteDimensional.rclike_to_real ℝ Real.instRCLike) (by infer_instance)
      ℝ (@UniformSpace.toTopologicalSpace ℝ
        (@PseudoMetricSpace.toUniformSpace ℝ Real.pseudoMetricSpace))
      (𝓘(ℝ, ℝ)) (AddCircle (1 : ℝ))
      (@QuotientAddGroup.instTopologicalSpace ℝ
        (@UniformSpace.toTopologicalSpace ℝ
          (@PseudoMetricSpace.toUniformSpace ℝ Real.pseudoMetricSpace))
        Real.instAddGroup
        (@AddSubgroup.zmultiples ℝ
          Real.instAddGroup (1 : ℝ)))
      (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
      (by infer_instance) (by infer_instance) g 0 0 ((1 : ℕ) : ℝ) T hT


section ResidualCongruence

variable {ι : Type*} [Fintype ι]
variable (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
variable {T : ℝ} (hT : 0 < T)
variable (a₁ a₂ : ℝ → TensorHs g 0 0 ((1 : ℕ) : ℝ))
variable (b₁ b₂ : ℝ → TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))
variable (ha₁ : MemLp a₁ 2 (timeMeasure T)) (ha₂ : MemLp a₂ 2 (timeMeasure T))
variable (hb₁ : MemLp b₁ 2 (timeMeasure T)) (hb₂ : MemLp b₂ 2 (timeMeasure T))
variable (C₁ C₂ : ℝ≥0)
variable (hC₁ : ∀ᵐ t ∂timeMeasure T,
  ‖parameterPrincipalOperatorHsPi (ι := ι) g (a₁ t)‖ ≤ C₁)
variable (hC₂ : ∀ᵐ t ∂timeMeasure T,
  ‖parameterPrincipalOperatorHsPi (ι := ι) g (a₂ t)‖ ≤ C₂)
variable (hae : a₁ =ᵐ[timeMeasure T] a₂) (hbe : b₁ =ᵐ[timeMeasure T] b₂)

private abbrev referenceResidualCongrPrincipal :=
  referenceResidualCongrCore (ι := ι) g hT
    (fun t => parameterPrincipalOperatorHsPi (ι := ι) g (a₁ t))
    (fun t => parameterPrincipalOperatorHsPi (ι := ι) g (a₂ t))
    (memLp_parameterPrincipalOperatorHsPi (ι := ι) g ha₁).aestronglyMeasurable
    (memLp_parameterPrincipalOperatorHsPi (ι := ι) g ha₂).aestronglyMeasurable
    C₁ C₂ hC₁ hC₂

private abbrev referenceResidualCongrDrift :=
  referenceResidualCongrPrincipal g hT a₁ a₂ ha₁ ha₂ C₁ C₂ hC₁ hC₂
    (fun t => parameterDriftOperatorHsPi (ι := ι) g (b₁ t))
    (fun t => parameterDriftOperatorHsPi (ι := ι) g (b₂ t))
    (memLp_parameterDriftOperatorHsPi (ι := ι) g hb₁)
    (memLp_parameterDriftOperatorHsPi (ι := ι) g hb₂)

private abbrev referenceResidualCongrValue :=
  referenceResidualCongrDrift g hT a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ C₁ C₂ hC₁ hC₂
    (hae.fun_comp (parameterPrincipalOperatorHsPi (ι := ι) g))
    (hbe.fun_comp (parameterDriftOperatorHsPi (ι := ι) g))

include hae hbe in
private theorem reference_residual_congr_ae :
    circleResidualHigh (ι := ι) g hT a₁ b₁ ha₁ hb₁ C₁ hC₁ =
      circleResidualHigh (ι := ι) g hT a₂ b₂ ha₂ hb₂ C₂ hC₂ := by
  exact referenceResidualCongrValue g hT a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ C₁ C₂ hC₁ hC₂ hae hbe

end ResidualCongruence


private theorem reference_residual_tendsto_of_coefficient_representatives
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T) (x₀ : X)
    (a : X → ℝ → TensorHs g 0 0 ((1 : ℕ) : ℝ))
    (b : X → ℝ → TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))
    (ha : ∀ x, MemLp (a x) 2 (timeMeasure T))
    (hb : ∀ x, MemLp (b x) 2 (timeMeasure T))
    (Ch : X → ℝ≥0)
    (hCh : ∀ x, ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorHsPi (ι := ι) g (a x t)‖ ≤ Ch x)
    (aTop : X → Lp (TensorHs g 0 0 ((1 : ℕ) : ℝ)) ∞ (timeMeasure T))
    (bLp : X → timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (haTop : ∀ x, aTop x =ᵐ[timeMeasure T] a x)
    (hbLp : ∀ x, bLp x =ᵐ[timeMeasure T] b x)
    (halim : Tendsto aTop l (𝓝 (aTop x₀)))
    (hblim : Tendsto bLp l (𝓝 (bLp x₀))) :
    Tendsto (fun x => circleResidualHigh (ι := ι) g hT
      (a x) (b x) (ha x) (hb x) (Ch x) (hCh x)) l
      (𝓝 (circleResidualHigh (ι := ι) g hT
        (a x₀) (b x₀) (ha x₀) (hb x₀) (Ch x₀) (hCh x₀))) := by
  have hbound (x : X) : ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorHsPi (ι := ι) g (aTop x t)‖ ≤ Ch x := by
    filter_upwards [haTop x, hCh x] with t ht hbound
    rw [ht]
    exact hbound
  have htend := tendsto_heatVectorForcingResidualL_parameterOperators
    (ι := ι) g hT aTop (aTop x₀) bLp (bLp x₀) halim hblim Ch (Ch x₀)
      hbound (hbound x₀)
  have haTop₂ (x : X) : MemLp (fun t => aTop x t) 2 (timeMeasure T) :=
    (Lp.memLp (aTop x)).mono_exponent (by simp)
  have heq (x : X) :
      circleResidualHigh (ι := ι) g hT (fun t => aTop x t) (fun t => bLp x t)
        (haTop₂ x) (Lp.memLp (bLp x)) (Ch x) (hbound x) =
      circleResidualHigh (ι := ι) g hT (a x) (b x) (ha x) (hb x) (Ch x) (hCh x) := by
    exact reference_residual_congr_ae g hT (fun t => aTop x t) (a x)
      (fun t => bLp x t) (b x) (haTop₂ x) (ha x) (Lp.memLp (bLp x)) (hb x)
      (Ch x) (Ch x) (hbound x) (hCh x) (haTop x) (hbLp x)
  change Tendsto (fun x => circleResidualHigh (ι := ι) g hT
    (fun t => aTop x t) (fun t => bLp x t) (haTop₂ x) (Lp.memLp (bLp x)) (Ch x) (hbound x)) l
    (𝓝 (circleResidualHigh (ι := ι) g hT (fun t => aTop x₀ t) (fun t => bLp x₀ t)
      (haTop₂ x₀) (Lp.memLp (bLp x₀)) (Ch x₀) (hbound x₀))) at htend
  simp only [heq] at htend
  exact htend

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end

noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open TensorHeatEquation TensorSpectral TimeSobolev MaximalRegularity
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open AddCircle
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
attribute [local instance] vectorTensorHsNormedSpace

section

variable {X ι : Type*} [Fintype ι] {l : Filter X}
variable (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
variable {T : ℝ} (hT : 0 < T) (x₀ : X)
variable (F : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 2 : ℕ) : ℝ))) T)
variable (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2)))
variable (W : X → ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)))
variable (hW : ∀ x, ContinuousOn (W x) (Icc 0 T))
variable (a : X → timeL2 (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) T)
variable (b : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))) T)
variable (FH : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
variable (aTop : X → Lp (TensorHs g 0 0 ((1 : ℕ) : ℝ)) ∞ (timeMeasure T))
variable (Ch Cl : X → ℝ≥0)

include hW

theorem tendsto_iteratedParameterDerivative_forcing_lift
    (hf : Tendsto f l (𝓝 (f x₀)))
    (ha : Tendsto a l (𝓝 (a x₀))) (hb : Tendsto b l (𝓝 (b x₀)))
    (hWlim : TendstoUniformlyOn W (W x₀) l (Icc 0 T))
    (haToplim : Tendsto aTop l (𝓝 (aTop x₀))) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show k + 2 ≤ k + 3 by omega) :
        ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 ≤ k + 3 by omega) : ((1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let P := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith :
        ((k + 2 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 2)
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))
    let U := fun x => maximalRegularityDuhamelVectorField hT 0 (F x)
    let G := fun x => iteratedParameterDerivativeDuhamelForcing g 0 (k + 2) hT (F x)
    (∀ x, ∀ᵐ t ∂timeMeasure T, ∀ i, W x t i = K (U x t i)) →
    (∀ x, ∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((k + 2 : ℕ) : ℝ) (U x t i) +
        F x t i = scalarHsMul g (k + 2) (by simp) (J (a x t))
          (parameterSecondDerivativeHs g (k + 2) (P (f x i) + U x t i)) + J (b x t i)) →
    (∀ x, aTop x =ᵐ[timeMeasure T] (fun t => A (a x t))) →
    ∀ (hCh : ∀ x, ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorHsPi (ι := ι) g (A (a x t))‖ ≤ Ch x),
    (∀ x, ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorH0Pi (ι := ι) g (A (a x t))‖ ≤ Cl x) →
    (Ch x₀ : ℝ) < 1 → (Cl x₀ : ℝ) < 1 →
    (∀ x, G x = (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)).compLpL
      2 (timeMeasure T) (FH x)) →
    Tendsto G l (𝓝 (G x₀)) →
    Tendsto FH l (𝓝 (FH x₀)) := by
  intro J A P K Z U G hWU hPDE haTop hCh hCl hChlt hCllt hLift hG
  let N := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by push_cast; have := Nat.cast_nonneg (α := ℝ) k; linarith :
      ((1 : ℕ) : ℝ) + 1 ≤ ((k + 3 : ℕ) : ℝ))
  let aH := fun x t => A (a x t)
  let bH := fun x t => ((k + 2 : ℕ) : ℝ) • N (a x t)
  let haH := fun x => (Lp.memLp (a x)).continuousLinearMap_comp A
  let hbH := fun x => ((Lp.memLp (a x)).continuousLinearMap_comp N).const_smul ((k + 2 : ℕ) : ℝ)
  let Q := fun x => circleResidualHigh (ι := ι) g hT (aH x) (bH x)
    (haH x) (hbH x) (Ch x) (hCh x)
  let R := fun x => Q x (FH x)
  have hRsource (x : X) :=
    heatVectorForcingResidualL_iteratedParameterDerivative_lift_ae_eq
      g k hT (F x) (f x) (W x) (hW x) (a x) (b x)
      (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : ι => J) (b x t))
      (FH x) (Ch x) (Cl x) (Eventually.of_forall fun _ _ => rfl)
      (hWU x) (hPDE x) (hCh x) (hCl x) (hLift x)
  have hR : Tendsto R l (𝓝 (R x₀)) := by
    apply tendsto_timeL2_iteratedParameterDerivativeSourceHs_of_tendstoUniformlyOn
      g k T f (f x₀) a (a x₀) b (b x₀) W (W x₀) R (R x₀)
      hf ha hb hW (hW x₀) hWlim
    · exact hRsource
    · exact hRsource x₀
  let NL := (((k + 2 : ℕ) : ℝ) • N).compLpL 2 (timeMeasure T)
  let bLp := fun x => NL (a x)
  have hbLp (x : X) : bLp x =ᵐ[timeMeasure T] bH x := by
    exact (((k + 2 : ℕ) : ℝ) • N).coeFn_compLpL (a x)
  have hblim : Tendsto bLp l (𝓝 (bLp x₀)) :=
    (NL.continuous.tendsto (a x₀)).comp ha
  have hQ : Tendsto Q l (𝓝 (Q x₀)) :=
    reference_residual_tendsto_of_coefficient_representatives g hT x₀ aH bH
      haH hbH Ch hCh aTop bLp haTop hbLp haToplim hblim
  apply reference_forcing_tendsto_of_residual g hT x₀ aH bH haH hbH
    Ch Cl hCh hCl hChlt hCllt FH hQ
  · change Tendsto (fun x => (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)).compLpL
      2 (timeMeasure T) (FH x)) l
      (𝓝 ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)).compLpL
        2 (timeMeasure T) (FH x₀)))
    simpa only [← hLift] using hG
  · exact hR

end

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end

noncomputable section

open Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

open private parameterDerivativeDuhamelForcing_affineHeatEquation affineHeatEquation timeH1ToH0 from
  Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.AddCircleLinearizedLift

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Spectral
open TensorHeatEquation TensorSpectral TimeSobolev MaximalRegularity

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
attribute [local instance] vectorTensorHsNormedSpace

theorem heatVectorForcingResidualL_parameterDerivative_lift_eq
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2)))
    (a₂ : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (b₂ : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) T)
    (FH : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (C2h C2l : ℝ≥0) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let P := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))
    let J₀ := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)
    let U := maximalRegularityDuhamelVectorField hT 0 F
    let aH := fun t => J (a₂ t)
    let haH := (Lp.memLp a₂).continuousLinearMap_comp J
    ∀ (hC2h : ∀ᵐ t ∂timeMeasure T,
      ‖AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (aH t)‖ ≤ C2h),
    (∀ᵐ t ∂timeMeasure T,
      ‖AddCircle.parameterPrincipalOperatorH0Pi (ι := ι) g (aH t)‖ ≤ C2l) →
    parameterDerivativeDuhamelForcing g 0 hT F = J₀.compLpL 2 (timeMeasure T) FH →
    (∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((1 : ℕ) : ℝ) (U t i) + F t i =
        scalarHsMul g 1 (by norm_num) (aH t)
          (AddCircle.parameterSecondDerivativeHs g 1 (P (f₀ i) + U t i)) + J (b₂ t i)) →
    circleResidualHigh g hT aH (fun t => a₂ t) haH (Lp.memLp a₂) C2h hC2h FH =
      AddCircle.parameterDerivativeBaselineForcingLp g f₀ a₂ b₂ := by
  intro J P Z J₀ U aH haH hC2h hC2l hlift heq
  have hlow := parameterDerivativeDuhamelForcing_affineHeatEquation g hT F f₀ a₂ b₂ heq
  apply parameterDerivative_forcing_residual_eq_of_inclusion
    g hT aH (fun t => a₂ t) haH (Lp.memLp a₂) C2h C2l
    (parameterDerivativeDuhamelForcing g 0 hT F) FH
    (AddCircle.parameterDerivativeBaselineForcingLp g f₀ a₂ b₂) hC2h hC2l hlift
  unfold affineHeatEquation at hlow
  filter_upwards [hlow] with t ht
  unfold normalizedPrincipalOperator normalizedDriftOperator scalarH0ToNatZeroPi
  unfold timeH1ToH0 at ht
  with_reducible_and_instances exact ht

private theorem tendsto_parameterDerivativeDuhamelForcing
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    {T : ℝ} (hT : 0 < T)
    (F : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n + 1 : ℕ) : ℝ))) T)
    (F₀ : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n + 1 : ℕ) : ℝ))) T)
    (hF : Tendsto F l (𝓝 F₀)) :
    Tendsto (fun x => parameterDerivativeDuhamelForcing g n hT (F x)) l
      (𝓝 (parameterDerivativeDuhamelForcing g n hT F₀)) := by
  let S := maximalRegularityVectorFieldL (ι := ι) (g := g) (r := 0) (s := 0)
    ((n + 1 : ℕ) : ℝ) hT.le
  have hS : Tendsto (fun x => S (F x)) l (𝓝 (S F₀)) :=
    (S.continuous.tendsto F₀).comp hF
  have heq (f : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n + 1 : ℕ) : ℝ))) T) :
      S f = maximalRegularityDuhamelVectorField hT 0 f :=
    maximalRegularityVectorFieldL_eq_duhamel hT f
  have hU : Tendsto (fun x => maximalRegularityDuhamelVectorField hT 0 (F x)) l
      (𝓝 (maximalRegularityDuhamelVectorField hT 0 F₀)) := by
    simpa only [heq] using hS
  unfold parameterDerivativeDuhamelForcing
  dsimp only
  apply Filter.Tendsto.add
  · exact ((ContinuousLinearMap.continuous _).tendsto _).comp hF
  · exact ((ContinuousLinearMap.continuous _).tendsto _).comp hU

theorem tendsto_parameterDerivative_forcing_lift
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T) (x₀ : X)
    (F : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2)))
    (a : X → timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (b : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) T)
    (FH : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (aTop : X → Lp (TensorHs g 0 0 ((1 : ℕ) : ℝ)) ∞ (timeMeasure T))
    (Ch Cl : X → ℝ≥0)
    (hF : Tendsto F l (𝓝 (F x₀)))
    (hf : Tendsto f l (𝓝 (f x₀)))
    (ha : Tendsto a l (𝓝 (a x₀)))
    (hb : Tendsto b l (𝓝 (b x₀)))
    (haToplim : Tendsto aTop l (𝓝 (aTop x₀))) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let P := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))
    let U := fun x => maximalRegularityDuhamelVectorField hT 0 (F x)
    let G := fun x => parameterDerivativeDuhamelForcing g 0 hT (F x)
    (∀ x, ∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((1 : ℕ) : ℝ) (U x t i) + F x t i =
        scalarHsMul g 1 (by norm_num) (J (a x t))
          (AddCircle.parameterSecondDerivativeHs g 1 (P (f x i) + U x t i)) + J (b x t i)) →
    (∀ x, aTop x =ᵐ[timeMeasure T] (fun t => J (a x t))) →
    ∀ (hCh : ∀ x, ∀ᵐ t ∂timeMeasure T,
      ‖AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (J (a x t))‖ ≤ Ch x),
    (∀ x, ∀ᵐ t ∂timeMeasure T,
      ‖AddCircle.parameterPrincipalOperatorH0Pi (ι := ι) g (J (a x t))‖ ≤ Cl x) →
    (Ch x₀ : ℝ) < 1 → (Cl x₀ : ℝ) < 1 →
    (∀ x, G x = (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)).compLpL
      2 (timeMeasure T) (FH x)) →
    Tendsto FH l (𝓝 (FH x₀)) := by
  intro J P Z U G hPDE haTop hCh hCl hChlt hCllt hLift
  let aH := fun x t => J (a x t)
  let bH := fun x t => a x t
  let haH := fun x => (Lp.memLp (a x)).continuousLinearMap_comp J
  let hbH := fun x => Lp.memLp (a x)
  let Q := fun x => circleResidualHigh (ι := ι) g hT (aH x) (bH x)
    (haH x) (hbH x) (Ch x) (hCh x)
  have hsource (x : X) : Q x (FH x) =
      AddCircle.parameterDerivativeBaselineForcingLp g (f x) (a x) (b x) := by
    exact heatVectorForcingResidualL_parameterDerivative_lift_eq
      g hT (F x) (f x) (a x) (b x) (FH x) (Ch x) (Cl x)
      (hCh x) (hCl x) (hLift x) (hPDE x)
  have hR : Tendsto (fun x => Q x (FH x)) l (𝓝 (Q x₀ (FH x₀))) := by
    simpa only [hsource] using
      AddCircle.tendsto_parameterDerivativeBaselineForcingLp g f (f x₀)
        a (a x₀) b (b x₀) hf ha hb
  have hQ : Tendsto Q l (𝓝 (Q x₀)) :=
    reference_residual_tendsto_of_coefficient_representatives g hT x₀ aH bH
      haH hbH Ch hCh aTop a haTop (fun _ => Filter.EventuallyEq.rfl) haToplim ha
  have hG : Tendsto G l (𝓝 (G x₀)) :=
    tendsto_parameterDerivativeDuhamelForcing g 0 hT F (F x₀) hF
  apply reference_forcing_tendsto_of_residual g hT x₀ aH bH haH hbH
    Ch Cl hCh hCl hChlt hCllt FH hQ
  · change Tendsto (fun x => (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)).compLpL
      2 (timeMeasure T) (FH x)) l
      (𝓝 ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)).compLpL
        2 (timeMeasure T) (FH x₀)))
    simpa only [← hLift] using hG
  · exact hR

theorem exists_parameterDerivative_forcing_lift_of_principal_norm_lt_one
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((2 : ℕ) : ℝ) + 2)))
    (a₂ : timeL2 (TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) T)
    (b₂ : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1))) T)
    (C2h C2l : ℝ≥0) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
    let P := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((1 : ℕ) : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) + 2)
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))
    let J₀ := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)
    let U := maximalRegularityDuhamelVectorField hT 0 F
    (∀ᵐ t ∂timeMeasure T,
      ‖AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (J (a₂ t))‖ ≤ C2h) →
    (∀ᵐ t ∂timeMeasure T,
      ‖AddCircle.parameterPrincipalOperatorH0Pi (ι := ι) g (J (a₂ t))‖ ≤ C2l) →
    (C2h : ℝ) < 1 → (C2l : ℝ) < 1 →
    (∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((1 : ℕ) : ℝ) (U t i) + F t i =
        scalarHsMul g 1 (by norm_num) (J (a₂ t))
          (AddCircle.parameterSecondDerivativeHs g 1 (P (f₀ i) + U t i)) + J (b₂ t i)) →
    ∃ FH : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T,
      parameterDerivativeDuhamelForcing g 0 hT F = J₀.compLpL 2 (timeMeasure T) FH := by
  intro J P Z J₀ U hCh hCl hChlt hCllt hPDE
  have hlow := parameterDerivativeDuhamelForcing_affineHeatEquation g hT F f₀ a₂ b₂ hPDE
  let N := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((2 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)
  let J' := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ))
  let N' := tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ ((2 : ℕ) : ℝ))
  have hJN (v : TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) : J' (N v) = J v := by
    apply TensorHs.ext
    rfl
  have hNN (v : TensorHs g 0 0 (((1 : ℕ) : ℝ) + 1)) : N' (N v) = v := by
    apply TensorHs.ext
    rfl
  refine exists_normalized_parameterDerivative_forcing_lift g 1 hT
    (fun t => N (a₂ t)) ((Lp.memLp a₂).continuousLinearMap_comp N) C2h C2l
    (parameterDerivativeDuhamelForcing g 0 hT F)
    (AddCircle.parameterDerivativeBaselineForcingLp g f₀ a₂ b₂) ?_ ?_ hChlt hCllt ?_
  · change ∀ᵐ t ∂timeMeasure T,
      ‖AddCircle.parameterPrincipalOperatorHsPi (ι := ι) g (J' (N (a₂ t)))‖ ≤ C2h
    simpa only [hJN] using hCh
  · change ∀ᵐ t ∂timeMeasure T,
      ‖AddCircle.parameterPrincipalOperatorH0Pi (ι := ι) g (J' (N (a₂ t)))‖ ≤ C2l
    simpa only [hJN] using hCl
  · unfold affineHeatEquation at hlow
    filter_upwards [hlow] with t ht
    change _ = normalizedPrincipalOperator g (J' (N (a₂ t))) _ +
      normalizedDriftOperator g (1 • N' (N (a₂ t))) _ + _
    rw [hJN, hNN, one_smul]
    unfold normalizedPrincipalOperator normalizedDriftOperator scalarH0ToNatZeroPi
    unfold timeH1ToH0 at ht
    with_reducible_and_instances exact ht

section

open private tendsto_iteratedParameterDerivativeDuhamelForcing from
Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.AddCircleIteratedDifferentiation

open AddCircle (parameterSecondDerivativeHs parameterPrincipalOperatorHsPi
  parameterPrincipalOperatorH0Pi)

private theorem exists_tendsto_iteratedParameterDerivative_forcing_lift
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    {T : ℝ} (hT : 0 < T) (x₀ : X)
    (F : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 2 : ℕ) : ℝ))) T)
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2)))
    (W : X → ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)))
    (hW : ∀ x, ContinuousOn (W x) (Icc 0 T))
    (a : X → timeL2 (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) T)
    (b : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))) T)
    (aTop : X → Lp (TensorHs g 0 0 ((1 : ℕ) : ℝ)) ∞ (timeMeasure T))
    (Ch Cl : X → ℝ≥0)
    (hF : Tendsto F l (𝓝 (F x₀))) (hf : Tendsto f l (𝓝 (f x₀)))
    (ha : Tendsto a l (𝓝 (a x₀))) (hb : Tendsto b l (𝓝 (b x₀)))
    (hWlim : TendstoUniformlyOn W (W x₀) l (Icc 0 T))
    (haToplim : Tendsto aTop l (𝓝 (aTop x₀))) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show k + 2 ≤ k + 3 by omega) :
        ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 ≤ k + 3 by omega) : ((1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let P := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith :
        ((k + 2 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 2)
    let Z := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))
    let U := fun x => maximalRegularityDuhamelVectorField hT 0 (F x)
    (∀ x, ∀ᵐ t ∂timeMeasure T, ∀ i, W x t i = K (U x t i)) →
    (∀ x, ∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((k + 2 : ℕ) : ℝ) (U x t i) +
        F x t i = scalarHsMul g (k + 2) (by simp) (J (a x t))
          (parameterSecondDerivativeHs g (k + 2) (P (f x i) + U x t i)) + J (b x t i)) →
    (∀ x, aTop x =ᵐ[timeMeasure T] (fun t => A (a x t))) →
    (∀ x, ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorHsPi (ι := ι) g (A (a x t))‖ ≤ Ch x) →
    (∀ x, ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorH0Pi (ι := ι) g (A (a x t))‖ ≤ Cl x) →
    (∀ x, (Ch x : ℝ) < 1) → (∀ x, (Cl x : ℝ) < 1) →
    ∃ FH : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T,
      (∀ x, iteratedParameterDerivativeDuhamelForcing g 0 (k + 2) hT (F x) =
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Z)).compLpL
          2 (timeMeasure T) (FH x)) ∧
      Tendsto FH l (𝓝 (FH x₀)) := by
  intro J A P K Z U hWU hPDE haTop hCh hCl hChlt hCllt
  classical
  have hex (x : X) := exists_iteratedParameterDerivative_forcing_lift_of_principal_norm_lt_one
    g k hT (F x) (f x) (W x) (hW x) (a x) (b x)
    (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : ι => J) (b x t))
    (Ch x) (Cl x) (Eventually.of_forall fun _ _ => rfl)
    (hWU x) (hPDE x) (hCh x) (hCl x) (hChlt x) (hCllt x)
  choose FH hFH using hex
  refine ⟨FH, hFH, ?_⟩
  apply tendsto_iteratedParameterDerivative_forcing_lift
    g k hT x₀ F f W hW a b FH aTop Ch Cl hf ha hb hWlim haToplim
    hWU hPDE haTop hCh hCl (hChlt x₀) (hCllt x₀) hFH
  exact tendsto_iteratedParameterDerivativeDuhamelForcing g 0 (k + 2) hT (F x₀) F hF

end

section

open private exists_tendsto_normalized_duhamel_successor_states from
  Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.AddCircleIteratedDerivativeContinuity

open private exists_tendsto_forcing_with_representative from
  Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.AddCircleForcingContinuity

open _root_.AddCircle (parameterSecondDerivativeHs parameterPrincipalOperatorHsPi
  parameterPrincipalOperatorH0Pi)

private theorem exists_tendsto_duhamel_states_of_principal_norm_lt_one
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    {T : ℝ} (hT : 0 < T) (x₀ : X)
    (F : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 2 : ℕ) : ℝ))) T)
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2)))
    (W : X → ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)))
    (hW : ∀ x, ContinuousOn (W x) (Icc 0 T))
    (a : X → timeL2 (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) T)
    (b : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))) T)
    (aTop : X → Lp (TensorHs g 0 0 ((1 : ℕ) : ℝ)) ∞ (timeMeasure T))
    (Ch Cl : X → ℝ≥0)
    (hF : Tendsto F l (𝓝 (F x₀))) (hf : Tendsto f l (𝓝 (f x₀)))
    (ha : Tendsto a l (𝓝 (a x₀))) (hb : Tendsto b l (𝓝 (b x₀)))
    (hWlim : TendstoUniformlyOn W (W x₀) l (Icc 0 T))
    (haToplim : Tendsto aTop l (𝓝 (aTop x₀))) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show k + 2 ≤ k + 3 by omega) :
        ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast (show 1 ≤ k + 3 by omega) : ((1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let P := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith :
        ((k + 2 : ℕ) : ℝ) + 2 ≤ ((k + 3 : ℕ) : ℝ) + 2)
    let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : ((k + 3 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 2)
    let U := fun x => maximalRegularityDuhamelVectorField hT 0 (F x)
    (∀ x, ∀ᵐ t ∂timeMeasure T, ∀ i, W x t i = K (U x t i)) →
    (∀ x, ∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((k + 2 : ℕ) : ℝ) (U x t i) +
        F x t i = scalarHsMul g (k + 2) (by simp) (J (a x t))
          (parameterSecondDerivativeHs g (k + 2) (P (f x i) + U x t i)) + J (b x t i)) →
    (∀ x, aTop x =ᵐ[timeMeasure T] (fun t => A (a x t))) →
    (∀ x, ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorHsPi (ι := ι) g (A (a x t))‖ ≤ Ch x) →
    (∀ x, ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorH0Pi (ι := ι) g (A (a x t))‖ ≤ Cl x) →
    (∀ x, (Ch x : ℝ) < 1) → (∀ x, (Cl x : ℝ) < 1) →
    ∃ (Vnext : X → timeL2
        (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2))) T)
      (Wnext : X → ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 2))),
      (∀ x, (ContinuousLinearMap.piLpMap (𝕜 := ℝ)
        (E := fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2))
        (F := fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 2)) 2 (fun _ : ι => P)).compLpL
        2 (timeMeasure T) (Vnext x) = U x) ∧
      (∀ x, ContinuousOn (Wnext x) (Icc 0 T)) ∧
      (∀ x t, t ∈ Icc 0 T →
        ContinuousLinearMap.piLpMap (𝕜 := ℝ)
        (E := fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 2))
        (F := fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) 2 (fun _ : ι => K) (Wnext x t) = W x t) ∧
      (∀ x, Wnext x =ᵐ[timeMeasure T]
        fun t => ContinuousLinearMap.piLpMap (𝕜 := ℝ)
        (E := fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2))
        (F := fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 2)) 2 (fun _ : ι => P) (Vnext x t)) ∧
      Tendsto Vnext l (𝓝 (Vnext x₀)) ∧
      TendstoUniformlyOn Wnext (Wnext x₀) l (Icc 0 T) := by
  intro J A P K U hWU hPDE haTop hCh hCl hChlt hCllt
  obtain ⟨FH, hFH, hFHlim⟩ := exists_tendsto_iteratedParameterDerivative_forcing_lift
    g k hT x₀ F f W hW a b aTop Ch Cl hF hf ha hb hWlim haToplim
    hWU hPDE haTop hCh hCl hChlt hCllt
  exact exists_tendsto_normalized_duhamel_successor_states
    g k hT x₀ F FH W hW hF hFHlim hFH hWU

private def scalarSobolevPiInclusion
    {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {a b : ℝ} (hab : a ≤ b) :
    PiLp 2 (fun _ : ι => TensorHs g 0 0 b) →L[ℝ]
      PiLp 2 (fun _ : ι => TensorHs g 0 0 a) :=
  ContinuousLinearMap.piLpMap (𝕜 := ℝ)
    (E := fun _ : ι => TensorHs g 0 0 b)
    (F := fun _ : ι => TensorHs g 0 0 a)
    2 (fun _ : ι => tensorHsInclusion (g := g) (r := 0) (s := 0) hab)

variable
    {X ι : Type*} [Fintype ι] {l : Filter X}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    {T : ℝ} (hT : 0 < T) (x₀ : X)
    (F : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 2 : ℕ) : ℝ))) T)
    (f : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2)))
    (W : X → ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)))
    (hW : ∀ x, ContinuousOn (W x) (Icc 0 T))
    (a : X → timeL2 (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) T)
    (b : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))) T)
    (aTop : X → Lp (TensorHs g 0 0 ((1 : ℕ) : ℝ)) ∞ (timeMeasure T))
    (Ch Cl : X → ℝ≥0)
    (hF : Tendsto F l (𝓝 (F x₀))) (hf : Tendsto f l (𝓝 (f x₀)))
    (ha : Tendsto a l (𝓝 (a x₀))) (hb : Tendsto b l (𝓝 (b x₀)))
    (hWlim : TendstoUniformlyOn W (W x₀) l (Icc 0 T))
    (haToplim : Tendsto aTop l (𝓝 (aTop x₀)))

variable (hcoeffLift :
    ∀ Wnext : X → ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 2)),
      (∀ x, ContinuousOn (Wnext x) (Icc 0 T)) →
      (∀ x t, t ∈ Icc 0 T →
        scalarSobolevPiInclusion (ι := ι) g
          (by simpa only [Nat.cast_add, Nat.cast_ofNat] using
            (Nat.cast_le.mpr (by omega : k + 3 ≤ (k + 2) + 2) :
              ((k + 3 : ℕ) : ℝ) ≤ (((k + 2) + 2 : ℕ) : ℝ))) (Wnext x t) = W x t) →
      TendstoUniformlyOn Wnext (Wnext x₀) l (Icc 0 T) →
      ∃ aTop : X → Lp (TensorHs g 0 0 ((k + 3 : ℕ) : ℝ)) ∞ (timeMeasure T),
        (∀ x, aTop x =ᵐ[timeMeasure T] a x) ∧ Tendsto aTop l (𝓝 (aTop x₀)))

include hW hF hf ha hb hWlim haToplim hcoeffLift in
private theorem exists_tendsto_forcing_successor_of_coefficient_lift :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (Nat.cast_le.mpr (Nat.add_le_add_left (by decide : 2 ≤ 3) k) :
        ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let A := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (Nat.cast_le.mpr (by omega : 1 ≤ k + 3) : ((1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))
    let P := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (add_le_add_left (Nat.cast_le.mpr
        (Nat.add_le_add_left (by decide : 2 ≤ 3) k) :
          ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)) 2)
    let K := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by simpa only [Nat.cast_add, Nat.cast_ofNat] using
        (Nat.cast_le.mpr (by omega : k + 3 ≤ (k + 2) + 2) :
          ((k + 3 : ℕ) : ℝ) ≤ (((k + 2) + 2 : ℕ) : ℝ)))
    let U := fun x => maximalRegularityDuhamelVectorField hT 0 (F x)
    (∀ x, ∀ᵐ t ∂timeMeasure T, ∀ i, W x t i = K (U x t i)) →
    (∀ x, ∀ᵐ t ∂timeMeasure T, ∀ i,
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((k + 2 : ℕ) : ℝ) (U x t i) +
        F x t i = scalarHsMul g (k + 2) (by simp) (J (a x t))
          (parameterSecondDerivativeHs g (k + 2) (P (f x i) + U x t i)) + J (b x t i)) →
    (∀ x, aTop x =ᵐ[timeMeasure T] (fun t => A (a x t))) →
    (∀ x, ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorHsPi (ι := ι) g (A (a x t))‖ ≤ Ch x) →
    (∀ x, ∀ᵐ t ∂timeMeasure T,
      ‖parameterPrincipalOperatorH0Pi (ι := ι) g (A (a x t))‖ ≤ Cl x) →
    (∀ x, (Ch x : ℝ) < 1) → (∀ x, (Cl x : ℝ) < 1) →
    ∃ (forceNext : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k + 3 : ℕ) : ℝ))) T)
      (Vnext : X → timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 3 : ℕ) : ℝ) + 2))) T)
      (Wnext : X → ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((k + 2 : ℕ) : ℝ) + 2))),
      (∀ x, (scalarSobolevPiInclusion (ι := ι) g
        (Nat.cast_le.mpr (Nat.add_le_add_left (by decide : 2 ≤ 3) k) :
          ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ))).compLpL
        2 (timeMeasure T) (forceNext x) = F x) ∧
      (∀ x, Vnext x = maximalRegularityDuhamelVectorField hT 0 (forceNext x)) ∧
      (∀ x, ContinuousOn (Wnext x) (Icc 0 T)) ∧
      (∀ x t, t ∈ Icc 0 T →
        scalarSobolevPiInclusion (ι := ι) g
          (by simpa only [Nat.cast_add, Nat.cast_ofNat] using
            (Nat.cast_le.mpr (by omega : k + 3 ≤ (k + 2) + 2) :
              ((k + 3 : ℕ) : ℝ) ≤ (((k + 2) + 2 : ℕ) : ℝ))) (Wnext x t) = W x t) ∧
      (∀ x, Wnext x =ᵐ[timeMeasure T]
        fun t => scalarSobolevPiInclusion (ι := ι) g
          (add_le_add_left (Nat.cast_le.mpr
            (Nat.add_le_add_left (by decide : 2 ≤ 3) k) :
              ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ)) 2) (Vnext x t)) ∧
      (∀ x, ∀ᵐ t ∂timeMeasure T, ∀ i,
        tensorScaleLaplacian (g := g) (r := 0) (s := 0) ((k + 3 : ℕ) : ℝ) (Vnext x t i) +
          forceNext x t i = scalarHsMul g (k + 3) (by simp) (a x t)
            (parameterSecondDerivativeHs g (k + 3) (f x i + Vnext x t i)) + b x t i) ∧
      Tendsto forceNext l (𝓝 (forceNext x₀)) ∧
      Tendsto Vnext l (𝓝 (Vnext x₀)) ∧
      TendstoUniformlyOn Wnext (Wnext x₀) l (Icc 0 T) := by
  intro J A P K U hWU hPDE haTop hCh hCl hChlt hCllt
  obtain ⟨Vnext, Wnext, hs⟩ :=
    exists_tendsto_duhamel_states_of_principal_norm_lt_one
      (X := X) (ι := ι) (l := l) (T := T) g k hT x₀ F f W hW a b aTop Ch Cl hF hf ha hb hWlim haToplim
      hWU hPDE haTop hCh hCl hChlt hCllt
  obtain ⟨aHighTop, haHighTop, haHighToplim⟩ := hcoeffLift Wnext (hs.2.1) (hs.2.2.1) (hs.2.2.2.2.2)
  have hout := exists_tendsto_forcing_with_representative
    (X := X) (ι := ι) (l := l) (T := T) g k hT x₀ f Vnext F a aHighTop b W Wnext
    hs.2.1 hs.2.2.2.2.2 hf hs.2.2.2.2.1 haHighToplim hb haHighTop
    hs.1 hPDE hs.2.2.1 hs.2.2.2.1
  exact hout

end

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Existence/AddCircleDerivativeForcingLift.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/ChartTensor/Inner/OpenSubtype.lean ======
section


noncomputable section
open scoped Manifold
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]

theorem chartGramBilin_opens_model
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (α b : U) (u w : E) :
    DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := 𝓘(ℝ, E)) g α b u w = g.inner b u w := by
  rw [DifferentialGeometry.Tensor.Coordinates.chartGramBilin_eq_innerJinv]
  simp only [TensorMetric.modelInnerAt_apply]
  unfold Tensor.Tensor0SRiemannian.chartTrivializationLinearMapSymm
  rw [symmL_opens_model]
  rfl

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/ChartTensor/Inner/OpenSubtype.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Solution/PointwiseEquation.lean ======
section


noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open TensorHeatEquation TensorSpectral TimeSobolev
open DifferentialGeometry.Analysis.Spectral

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

variable {ι : Type*} [Fintype ι]

private theorem ae_spatial_time_derivative
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (u : timeH1 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (v : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (hlink : ∀ᵐ t ∂timeMeasure T,
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)) (v t) = f₀ + u.toFun t) :
    let C := ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let f := fun t (x : ℝ) => scalarH1PiToContinuous g (C (f₀ + u.toFun t))
      (x : AddCircle (1 : ℝ))
    ∀ᵐ t ∂timeMeasure T, ContDiff ℝ 2 (f t) ∧ ∀ x : ℝ,
      HasDerivAt (fun s => f s x)
        (scalarH1PiToContinuous g (C (u.deriv t)) (x : AddCircle (1 : ℝ))) t ∧
      deriv (deriv (f t)) x = scalarH1PiToContinuous g
        (C (AddCircle.parameterSecondDerivativeHsPi g 1 (v t)))
        (x : AddCircle (1 : ℝ)) := by
  intro C f
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0 : ℝ) T := by
    unfold timeMeasure
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hlink, u.ae_hasDerivWithinAt_toFun, hmem] with t ht hdt hmem
  have hlo : ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)) (v t) = C (f₀ + u.toFun t) := by
    rw [← ht]
    apply PiLp.ext
    intro i
    exact tensorHsInclusion_trans_apply (by norm_num) (by norm_num) (v t i)
  let V := ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
    (g := g) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)) (v t)
  have hV : ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) + 1)) V = C (f₀ + u.toFun t) := by
    rw [← hlo]
    apply PiLp.ext
    intro i
    exact (tensorHsInclusion_trans_apply (by norm_num) (by norm_num) (v t i)).symm
  constructor
  · have h := AddCircle.contDiff_two_scalarH1PiToContinuous g V
    rw [hV] at h
    exact h
  · intro x
    constructor
    · let L := (ContinuousMap.evalCLM ℝ (x : AddCircle (1 : ℝ))).comp
        ((scalarH1PiToContinuous (ι := ι) g).comp C)
      exact L.hasFDerivAt.comp_hasDerivAt t
        ((hdt.hasDerivAt (Icc_mem_nhds hmem.1 hmem.2)).const_add f₀)
    · have h := AddCircle.deriv_deriv_scalarH1PiToContinuous g (v t) x
      rw [hlo] at h
      exact h

theorem ae_hasDerivAt_of_circle_sobolev_equation
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (u : timeH1 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (v : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (a : ℝ → TensorHs g 0 0 ((1 : ℕ) : ℝ))
    (b : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (hlink : ∀ᵐ t ∂timeMeasure T,
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)) (v t) = f₀ + u.toFun t)
    (hpde : ∀ᵐ t ∂timeMeasure T, u.deriv t =
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => scalarHsMul g 1 (by norm_num) (a t))
        (AddCircle.parameterSecondDerivativeHsPi g 1 (v t)) + b t) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ))
    let C := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    let f := fun t (x : ℝ) => scalarH1PiToContinuous g (C (f₀ + u.toFun t))
      (x : AddCircle (1 : ℝ))
    ∀ᵐ t ∂timeMeasure T, ContDiff ℝ 2 (f t) ∧ ∀ x : ℝ,
      HasDerivAt (fun s => f s x)
        (scalarH1ToContinuous g (J (a t)) (x : AddCircle (1 : ℝ)) •
          deriv (deriv (f t)) x + scalarH1PiToContinuous g (C (b t))
            (x : AddCircle (1 : ℝ))) t := by
  intro J C f
  have hrep := ae_spatial_time_derivative g u v f₀ hlink
  filter_upwards [hrep, hpde] with t ht hpde
  refine ⟨ht.1, fun x => ?_⟩
  have hder := (ht.2 x).1
  have hsecond := (ht.2 x).2
  have heq : scalarH1PiToContinuous g (C (u.deriv t)) (x : AddCircle (1 : ℝ)) =
      scalarH1ToContinuous g (J (a t)) (x : AddCircle (1 : ℝ)) •
        deriv (deriv (f t)) x + scalarH1PiToContinuous g (C (b t))
          (x : AddCircle (1 : ℝ)) := by
    rw [hpde, hsecond]
    ext i
    change scalarH1ToContinuous g (J (_ + b t i)) _ = _
    rw [map_add, map_add]
    change scalarH1ToContinuous g (J (scalarHsMul g 1 (by norm_num) (a t)
      (AddCircle.parameterSecondDerivativeHsPi g 1 (v t) i))) _ +
        scalarH1ToContinuous g (J (b t i)) _ = _
    rw [scalarH1ToContinuous_scalarHsMul]
    rfl
  rw [heq] at hder
  exact hder

theorem ae_hasDerivAt_of_circle_sobolev_evolution
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (u : timeH1 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (field : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) T)
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    (force : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (L : PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (a : ℝ → TensorHs g 0 0 ((1 : ℕ) : ℝ))
    (b : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (hlink : u.toFunL2 =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2))).compLpL
            2 (timeMeasure T) field)
    (hderiv : u.deriv = L.compLpL 2 (timeMeasure T) field + force)
    (hpde : ∀ᵐ t ∂timeMeasure T, L (field t) + force t =
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => scalarHsMul g 1 (by norm_num) (a t))
        (AddCircle.parameterSecondDerivativeHsPi g 1 (f₀ + field t)) + b t) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ))
    let C := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    let K := ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2))
    let f := fun t (x : ℝ) => scalarH1PiToContinuous g (C (K f₀ + u.toFun t))
      (x : AddCircle (1 : ℝ))
    ∀ᵐ t ∂timeMeasure T, ContDiff ℝ 2 (f t) ∧ ∀ x : ℝ,
      HasDerivAt (fun s => f s x)
        (scalarH1ToContinuous g (J (a t)) (x : AddCircle (1 : ℝ)) •
          deriv (deriv (f t)) x + scalarH1PiToContinuous g (C (b t))
            (x : AddCircle (1 : ℝ))) t := by
  intro J C K f
  apply ae_hasDerivAt_of_circle_sobolev_equation g u
    (fun t => f₀ + field t) (K f₀) a b
  · have hcoe := K.coeFn_compLpL (p := 2) (μ := timeMeasure T) field
    have hu := coeFn_ofContinuousOn u.continuousOn_toFun
    filter_upwards [hcoe, hu] with t ht hut
    change u.toFunL2 t = u.toFun t at hut
    rw [hlink] at hut
    change K (f₀ + field t) = K f₀ + u.toFun t
    rw [map_add, ← ht, hut]
  · have hcoe := L.coeFn_compLpL (p := 2) (μ := timeMeasure T) field
    have hadd := Lp.coeFn_add (L.compLpL 2 (timeMeasure T) field) force
    filter_upwards [hcoe, hadd, hpde] with t ht hsum hpdet
    rw [hderiv, hsum, Pi.add_apply, ht]
    exact hpdet

theorem hasDerivWithinAt_of_circle_sobolev_equation
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {s : Set ℝ}
    (u : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (v : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (a : ℝ → TensorHs g 0 0 ((1 : ℕ) : ℝ))
    (b : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (hlink : ∀ t ∈ s,
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)) (v t) = f₀ + u t)
    (hpde : ∀ t ∈ s, HasDerivWithinAt u
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => scalarHsMul g 1 (by norm_num) (a t))
        (AddCircle.parameterSecondDerivativeHsPi g 1 (v t)) + b t) s t) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ))
    let C := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    let f := fun t (x : ℝ) => scalarH1PiToContinuous g (C (f₀ + u t))
      (x : AddCircle (1 : ℝ))
    ∀ t ∈ s, ContDiff ℝ 2 (f t) ∧ ∀ x : ℝ,
      HasDerivWithinAt (fun τ => f τ x)
        (scalarH1ToContinuous g (J (a t)) (x : AddCircle (1 : ℝ)) •
          deriv (deriv (f t)) x + scalarH1PiToContinuous g (C (b t))
            (x : AddCircle (1 : ℝ))) s t := by
  intro J C f t ht
  have hlo : ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)) (v t) = C (f₀ + u t) := by
    rw [← hlink t ht]
    apply PiLp.ext
    intro i
    exact tensorHsInclusion_trans_apply (by norm_num) (by norm_num) (v t i)
  let V := ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
    (g := g) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)) (v t)
  have hV : ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) + 1)) V = C (f₀ + u t) := by
    rw [← hlo]
    apply PiLp.ext
    intro i
    exact (tensorHsInclusion_trans_apply (by norm_num) (by norm_num) (v t i)).symm
  refine ⟨?_, fun x => ?_⟩
  · have h := AddCircle.contDiff_two_scalarH1PiToContinuous g V
    rw [hV] at h
    exact h
  · let L := (ContinuousMap.evalCLM ℝ (x : AddCircle (1 : ℝ))).comp
      ((scalarH1PiToContinuous (ι := ι) g).comp C)
    have hder := L.hasFDerivAt.comp_hasDerivWithinAt t ((hpde t ht).const_add f₀)
    have hsecond := AddCircle.deriv_deriv_scalarH1PiToContinuous g (v t) x
    rw [hlo] at hsecond
    have heq : L
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι => scalarHsMul g 1 (by norm_num) (a t))
          (AddCircle.parameterSecondDerivativeHsPi g 1 (v t)) + b t) =
        scalarH1ToContinuous g (J (a t)) (x : AddCircle (1 : ℝ)) •
          deriv (deriv (f t)) x + scalarH1PiToContinuous g (C (b t))
            (x : AddCircle (1 : ℝ)) := by
      rw [hsecond]
      ext i
      change scalarH1ToContinuous g (J (_ + b t i)) _ = _
      rw [map_add, map_add]
      change scalarH1ToContinuous g (J (scalarHsMul g 1 (by norm_num) (a t)
        (AddCircle.parameterSecondDerivativeHsPi g 1 (v t) i))) _ +
          scalarH1ToContinuous g (J (b t i)) _ = _
      rw [scalarH1ToContinuous_scalarHsMul]
      rfl
    rw [heq] at hder
    exact hder

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Solution/PointwiseEquation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Solution/AddCircleDerivativeContinuity.lean ======
section


noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open TensorHeatEquation TensorSpectral TimeSobolev
open DifferentialGeometry.Analysis.Spectral
variable {ι : Type*} [Fintype ι]
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

theorem exists_continuousOn_representative_of_parameterDerivative_forcing_lift
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    {T : ℝ} (hT : 0 < T)
    (F FH : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n + 1 : ℕ) : ℝ))) T)
    (hlift : parameterDerivativeDuhamelForcing g n hT F =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)))).compLpL
            2 (timeMeasure T) FH) :
    ∃ w : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2)),
      ContinuousOn w (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by linarith : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 2)) (w t) =
        (maximalRegularityDuhamelVectorMap hT 0 F).toFun t) ∧
      w =ᵐ[timeMeasure T] maximalRegularityDuhamelVectorField hT 0 F := by
  have hc := tensorResolventL2_isCompactOperator
    (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) g 0 0
  obtain ⟨u, hu, hulo, hufield⟩ :=
    maximalRegularityDuhamelVectorMap_exists_continuousOn_representative hT hc 0 F
  obtain ⟨v, hv, hvlo, _⟩ :=
    maximalRegularityDuhamelVectorMap_exists_continuousOn_representative hT hc 0 FH
  let K := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : (n : ℝ) + 2 ≤ ((n + 1 : ℕ) : ℝ) + 1))
  have hcompat (t : ℝ) (ht : t ∈ Icc 0 T) (i : ι) :
      tensorHsInclusion (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
        (AddCircle.parameterDerivativeHs g (n + 1)
          (tensorHsInclusion (by push_cast; linarith :
            ((n + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 2) (K (u t) i))) =
      tensorHsInclusion (by linarith : (n : ℝ) ≤ (n : ℝ) + 2) (K (v t) i) := by
    have hd := (parameterDerivative_duhamel_vector_eq g n hT F).2.2 t ht
    rw [hlift] at hd
    have hvmap := maximalRegularityDuhamelVectorMap_toFun_tensorHsInclusion
      (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) hT hc 0 FH ht
    rw [map_zero] at hvmap
    rw [← hvmap, ← hulo t ht, ← hvlo t ht] at hd
    have hdi := congrArg (fun z => z i) hd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.piLpMap_apply,
      AddCircle.parameterDerivativeHsPi_apply, ← tensorHsInclusion_trans_apply] at hdi
    simp only [K, ContinuousLinearMap.piLpMap_apply, ← tensorHsInclusion_trans_apply]
    have hcomm := AddCircle.parameterDerivativeHs_tensorHsInclusion g (Nat.le_succ n) (u t i)
    rw [← hdi] at hcomm
    exact hcomm.symm
  obtain ⟨w, hw, hwlo⟩ := AddCircle.exists_continuousOn_tensorHsInclusion_eq_of_parameterDerivative_lift
    g n (σ := n) (by exact_mod_cast Nat.le_succ n) (fun t => K (u t)) (fun t => K (v t))
      (K.continuous.comp_continuousOn hu) (K.continuous.comp_continuousOn hv) hcompat
  refine ⟨w, hw, ?_, ?_⟩
  · intro t ht
    have h := hwlo t ht
    apply PiLp.ext
    intro i
    have hi := congrArg (fun z => z i) h
    have hu := congrArg (fun z => z i) (hulo t ht)
    simp only [K, ContinuousLinearMap.piLpMap_apply] at hi hu ⊢
    rw [← hu]
    apply tensorHsInclusion_injective
      (by push_cast; linarith : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
    simp only [← tensorHsInclusion_trans_apply]
    have hi' := congrArg (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : (n : ℝ) ≤ (n : ℝ) + 2)) hi
    simpa only [← tensorHsInclusion_trans_apply] using hi'
  · filter_upwards [hufield, ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht hmem
    have h := hwlo t hmem
    rw [ht] at h
    apply PiLp.ext
    intro i
    apply tensorHsInclusion_injective (g := g) (r := 0) (s := 0)
      (by push_cast; linarith : (n : ℝ) + 2 ≤ ((n + 1 : ℕ) : ℝ) + 2)
    have hi := congrArg (fun z => z i) h
    simpa only [K, ContinuousLinearMap.piLpMap_apply,
      ← tensorHsInclusion_trans_apply] using hi


theorem exists_timeL2_tensorHsInclusion_eq_of_parameterSecondDerivative_forcing_lift
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (2 : ℝ))) T)
    (FH : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (hlift : parameterSecondDerivativeDuhamelForcing g 0 hT F =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ)))).compLpL 2 (timeMeasure T) FH) :
    ∃ w : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((3 : ℝ) + 2))) T,
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (2 : ℝ) + 2 ≤ (3 : ℝ) + 2))).compLpL
            2 (timeMeasure T) w = maximalRegularityDuhamelVectorField hT 0 F := by
  let U := maximalRegularityDuhamelVectorField hT 0 F
  let V := maximalRegularityDuhamelVectorField hT 0 FH
  let Dh := (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
    (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) + 2 ≤ ((0 + 2 : ℕ) : ℝ)))).comp
        (AddCircle.parameterSecondDerivativeHsPi (ι := ι) g (0 + 2))
  let J := ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
    (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) + 2 ≤ ((1 : ℕ) : ℝ) + 2))
  have hderiv := (parameterSecondDerivative_duhamel_vector_eq g 0 hT F).1
  change Dh.compLpL 2 (timeMeasure T) U =
    maximalRegularityDuhamelVectorField hT 0
      (parameterSecondDerivativeDuhamelForcing g 0 hT F) at hderiv
  have hnat : J.compLpL 2 (timeMeasure T) V =
      maximalRegularityDuhamelVectorField hT 0
        (parameterSecondDerivativeDuhamelForcing g 0 hT F) := by
    rw [hlift]
    simpa only [map_zero] using
      maximalRegularityDuhamelVectorField_compLpL_tensorHsInclusion
        (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ)) hT
        (tensorResolventL2_isCompactOperator g 0 0) 0 FH
  have hfield := hderiv.trans hnat.symm
  apply AddCircle.exists_timeL2_tensorHsInclusion_eq_of_parameterSecondDerivative_lift
    g 1 (σ := ((0 : ℕ) : ℝ) + 2) (by norm_num) U V
  filter_upwards [Dh.coeFn_compLpL U, J.coeFn_compLpL V] with t hDh hJ
  have ht : Dh (U t) = J (V t) := by
    rw [← hDh, ← hJ]
    exact congrArg (fun z : timeL2
      (PiLp 2 (fun _ : ι => TensorHs g 0 0 (((0 : ℕ) : ℝ) + 2))) T => z t) hfield
  intro i
  have hi := congrArg (fun z => z i) ht
  simpa only [Dh, J, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.piLpMap_apply, AddCircle.parameterSecondDerivativeHsPi_apply] using hi

theorem exists_continuousOn_representative_of_parameterSecondDerivative_forcing_lift
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T)
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (2 : ℝ))) T)
    (FH : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (hlift : parameterSecondDerivativeDuhamelForcing g 0 hT F =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ)))).compLpL 2 (timeMeasure T) FH) :
    ∃ w : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((2 : ℝ) + 2)),
      ContinuousOn w (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (2 : ℝ) ≤ (2 : ℝ) + 2)) (w t) =
        (maximalRegularityDuhamelVectorMap hT 0 F).toFun t) ∧
      w =ᵐ[timeMeasure T] maximalRegularityDuhamelVectorField hT 0 F := by
  have hc := tensorResolventL2_isCompactOperator
    (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) g 0 0
  obtain ⟨u, hu, hulo, hufield⟩ :=
    maximalRegularityDuhamelVectorMap_exists_continuousOn_representative hT hc 0 F
  obtain ⟨v, hv, hvlo, _⟩ :=
    maximalRegularityDuhamelVectorMap_exists_continuousOn_representative hT hc 0 FH
  let K₃ := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 + 1 : ℕ) : ℝ) + 2 ≤ (2 : ℝ) + 1))
  let K₂ := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) + 2 ≤ ((1 : ℕ) : ℝ) + 1))
  have hulo' (t : ℝ) (ht : t ∈ Icc 0 T) :
      ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (2 : ℝ) ≤ ((0 + 1 : ℕ) : ℝ) + 2)) (K₃ (u t)) =
        (maximalRegularityDuhamelVectorMap hT 0 F).toFun t := by
    apply PiLp.ext
    intro i
    have hi := congrArg (fun z => z i) (hulo t ht)
    simpa only [K₃, ContinuousLinearMap.piLpMap_apply,
      ← tensorHsInclusion_trans_apply] using hi
  have hvlo' (t : ℝ) (ht : t ∈ Icc 0 T) :
      ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : ((1 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) + 2)) (K₂ (v t)) =
        (maximalRegularityDuhamelVectorMap hT 0 FH).toFun t := by
    apply PiLp.ext
    intro i
    have hi := congrArg (fun z => z i) (hvlo t ht)
    simpa only [K₂, ContinuousLinearMap.piLpMap_apply,
      ← tensorHsInclusion_trans_apply] using hi
  have hcompat (t : ℝ) (ht : t ∈ Icc 0 T) (i : ι) :
      tensorHsInclusion (by norm_num : ((0 : ℕ) : ℝ) ≤ ((0 + 1 : ℕ) : ℝ))
        (AddCircle.parameterSecondDerivativeHs g (0 + 1) (K₃ (u t) i)) =
      tensorHsInclusion (by norm_num : ((0 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) + 2) (K₂ (v t) i) := by
    have hd := (parameterSecondDerivative_duhamel_vector_eq g 0 hT F).2.2 t ht
    rw [hlift] at hd
    have hvmap := maximalRegularityDuhamelVectorMap_toFun_tensorHsInclusion
      (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ)) hT hc 0 FH ht
    rw [map_zero] at hvmap
    rw [← hvmap, ← hulo' t ht, ← hvlo' t ht] at hd
    have hdi := congrArg (fun z => z i) hd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.piLpMap_apply,
      AddCircle.parameterSecondDerivativeHsPi_apply,
      ← tensorHsInclusion_trans_apply] at hdi
    have hcomm := AddCircle.parameterSecondDerivativeHs_tensorHsInclusion g
      (by decide : 0 ≤ 1) (K₃ (u t) i)
    exact hcomm.symm.trans hdi.symm
  obtain ⟨w, hw, hwlo⟩ :=
    AddCircle.exists_continuousOn_tensorHsInclusion_eq_of_parameterSecondDerivative_lift
      g 0 (σ := ((0 : ℕ) : ℝ)) (by norm_num) (fun t => K₃ (u t)) (fun t => K₂ (v t))
        (K₃.continuous.comp_continuousOn hu) (K₂.continuous.comp_continuousOn hv) hcompat
  refine ⟨w, hw, ?_, ?_⟩
  · intro t ht
    apply PiLp.ext
    intro i
    have hi := congrArg (fun z => z i) (hwlo t ht)
    have hp := congrArg (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (2 : ℝ) ≤ ((0 + 1 : ℕ) : ℝ) + 2)) hi
    have hu' := congrArg (fun z => z i) (hulo' t ht)
    simp only [ContinuousLinearMap.piLpMap_apply,
      ← tensorHsInclusion_trans_apply] at hp hu' ⊢
    exact hp.trans hu'
  · filter_upwards [hufield, ae_restrict_mem (μ := volume) measurableSet_Icc]
      with t ht hmem
    apply PiLp.ext
    intro i
    apply tensorHsInclusion_injective (g := g) (r := 0) (s := 0)
      (by norm_num : ((0 + 1 : ℕ) : ℝ) + 2 ≤ (2 : ℝ) + 2)
    have hi := congrArg (fun z => z i) (hwlo t hmem)
    rw [ht] at hi
    simpa only [K₃, ContinuousLinearMap.piLpMap_apply,
      ← tensorHsInclusion_trans_apply] using hi

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Solution/AddCircleDerivativeContinuity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleParameterNorm.lean ======
section


noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem exists_norm_ccTensorToHs_add_two_le_parameter_derivatives
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ 2, ‖ccTensorToHs g 0 (n : ℝ)
        ((parameterDerivativeCcTensor g)^[j] S)‖ ≤ B) →
      ‖ccTensorToHs g 0 ((n : ℝ) + 2) S‖ ≤ C * B := by
  let A := appHs g 0 0 n (scalarCc g (laplacianPrincipalCoefficient g))
  let D := appHs g 0 0 n (scalarCc g (laplacianDriftCoefficient g))
  refine ⟨1 + ‖A‖ + ‖D‖, by positivity, ?_⟩
  intro S B hB hbound
  have hmul (a : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯)
      (W : SmoothCcTensor g 0 0) :
      ‖ccTensorToHs g 0 (n : ℝ) (scalarSmul g 0 0 a W)‖ ≤
        ‖appHs g 0 0 n (scalarCc g a)‖ * ‖ccTensorToHs g 0 (n : ℝ) W‖ := by
    have hh := (appHs g 0 0 n (scalarCc g a)).le_opNorm
      (ccTensorToHs g 0 (n : ℝ) W)
    rw [appHs_apply_ccTensorToHs, app_scalarCc] at hh
    exact hh
  have hsub (U V : SmoothCcTensor g 0 0) :
      ccTensorToHs g 0 (n : ℝ) (U - V) =
        ccTensorToHs g 0 (n : ℝ) U - ccTensorToHs g 0 (n : ℝ) V :=
    (ccToHsLin g 0 (n : ℝ)).map_sub U V
  have h0 := hbound 0 (by omega)
  have h1 := hbound 1 (by omega)
  have h2 := hbound 2 (by omega)
  simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply] at h0 h1 h2
  calc
    ‖ccTensorToHs g 0 ((n : ℝ) + 2) S‖ =
        ‖ccTensorToHs g 0 (n : ℝ) (oneMinusConnLapSmooth g 0 0 S)‖ :=
      ccTensorToHs_add_two_norm_eq_oneMinusConnLap g 0 (n : ℝ) S
    _ ≤ ‖ccTensorToHs g 0 (n : ℝ) S‖ +
        ‖ccTensorToHs g 0 (n : ℝ) (rawTensorConnLapSmooth g 0 0 S)‖ := by
      rw [oneMinusConnLapSmooth, hsub]
      exact norm_sub_le _ _
    _ ≤ B + (‖A‖ * B + ‖D‖ * B) := by
      apply add_le_add h0
      rw [rawTensorConnLapSmooth_eq_principal_add_drift, ccTensorToHs_add]
      exact (norm_add_le _ _).trans (add_le_add
        ((hmul _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg A)))
        ((hmul _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg D))))
    _ = _ := by ring

private theorem exists_norm_ccTensorToHs_even_le_parameter_derivatives
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ 2 * n, ‖(parameterDerivativeCcTensor g)^[j] S‖ ≤ B) →
      ‖ccTensorToHs g 0 ((2 * n : ℕ) : ℝ) S‖ ≤ C * B := by
  induction n with
  | zero =>
      obtain ⟨C, hC, hzero⟩ := hs_le_jet g 0 0
      refine ⟨C, hC, ?_⟩
      intro S B hB hbound
      have hS : ‖S‖ ≤ B := by simpa using hbound 0 (by omega)
      have hz : ‖ccTensorToHs g 0 ((0 : ℕ) : ℝ) S‖ ≤ C * ‖S‖ := by
        simpa only [zero_add, Finset.sum_range_one,
          iteratedCovGrad_zero] using hzero S
      exact hz.trans (mul_le_mul_of_nonneg_left hS hC)
  | succ n ih =>
      obtain ⟨C, hC, hnorm⟩ := ih
      obtain ⟨A, hA, hstep⟩ :=
        exists_norm_ccTensorToHs_add_two_le_parameter_derivatives g (2 * n)
      refine ⟨A * C, mul_nonneg hA hC, ?_⟩
      intro S B hB hbound
      have hhigh : ‖ccTensorToHs g 0 (((2 * n : ℕ) : ℝ) + 2) S‖ ≤
          A * (C * B) := by
        apply hstep S (C * B) (mul_nonneg hC hB)
        intro j hj
        apply hnorm _ B hB
        intro k hk
        rw [← Function.iterate_add_apply]
        exact hbound (k + j) (by omega)
      have hexp : ((2 * (n + 1) : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) + 2 := by
        push_cast
        ring
      calc
        ‖ccTensorToHs g 0 ((2 * (n + 1) : ℕ) : ℝ) S‖ =
            ‖ccTensorToHs g 0 (((2 * n : ℕ) : ℝ) + 2) S‖ :=
          congrArg (fun t : ℝ => ‖ccTensorToHs g 0 t S‖) hexp
        _ ≤ A * (C * B) := hhigh
        _ = (A * C) * B := by ring

private theorem scalar0_iterate_parameterDerivativeCcTensor_coe
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (S : SmoothCcTensor g 0 0) (j : ℕ) (x : ℝ) :
    TensorRSField.scalar0 ((parameterDerivativeCcTensor g)^[j] S).toSection
        (x : AddCircle (1 : ℝ)) =
      iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 S.toSection
        (y : AddCircle (1 : ℝ))) x := by
  induction j generalizing x with
  | zero => simp only [Function.iterate_zero, id_eq, iteratedDeriv_zero]
  | succ j ih =>
      rw [Function.iterate_succ_apply', scalar0_parameterDerivativeCcTensor_coe,
        iteratedDeriv_succ]
      simp_rw [ih]

private theorem exists_norm_ccTensorToHs_le_iteratedDeriv_of_le_even
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {σ : ℝ} (n : ℕ) (hσ : σ ≤ ((2 * n : ℕ) : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ 2 * n, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 S.toSection
          (y : AddCircle (1 : ℝ))) x| ≤ B) →
      ‖ccTensorToHs g 0 σ S‖ ≤ C * B := by
  obtain ⟨C₁, hC₁, hspec⟩ := exists_norm_ccTensorToHs_even_le_parameter_derivatives g n
  obtain ⟨C₂, hC₂, hL2⟩ := SmoothCcTensor.exists_norm_le_mul_of_scalar0_bound g
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, ?_⟩
  intro S B hB hbound
  have hnorm (j : ℕ) (hj : j ≤ 2 * n) :
      ‖(parameterDerivativeCcTensor g)^[j] S‖ ≤ C₂ * B := by
    apply hL2 _ _ hB
    intro z
    have hz : z ∈ (fun x : ℝ => (x : AddCircle (1 : ℝ))) '' Set.Ioc (0 : ℝ) 1 := by
      rw [show (fun x : ℝ => (x : AddCircle (1 : ℝ))) '' Set.Ioc 0 1 = Set.univ by
        simpa only [zero_add] using coe_image_Ioc_eq (1 : ℝ) (0 : ℝ)]
      exact Set.mem_univ z
    obtain ⟨x, hx, rfl⟩ := hz
    rw [scalar0_iterate_parameterDerivativeCcTensor_coe]
    exact hbound j hj x ⟨hx.1.le, hx.2⟩
  calc
    ‖ccTensorToHs g 0 σ S‖ ≤ ‖ccTensorToHs g 0 ((2 * n : ℕ) : ℝ) S‖ :=
      ccToHs_norm_mono g 0 hσ S
    _ ≤ C₁ * (C₂ * B) := hspec S (C₂ * B) (mul_nonneg hC₂ hB) hnorm
    _ = _ := by ring

private theorem exists_norm_sub_ccTensorToHs_le_iteratedDeriv_of_le_even
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {σ : ℝ} (n : ℕ) (hσ : σ ≤ ((2 * n : ℕ) : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S T : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ 2 * n, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 S.toSection
          (y : AddCircle (1 : ℝ))) x -
          iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 T.toSection
            (y : AddCircle (1 : ℝ))) x| ≤ B) →
      ‖ccTensorToHs g 0 σ S - ccTensorToHs g 0 σ T‖ ≤ C * B := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_ccTensorToHs_le_iteratedDeriv_of_le_even g n hσ
  refine ⟨C, hC, ?_⟩
  intro S T B hB hST
  have hsub : ccTensorToHs g 0 σ (S - T) =
      ccTensorToHs g 0 σ S - ccTensorToHs g 0 σ T :=
    (ccToHsLin g 0 σ).map_sub S T
  rw [← hsub]
  apply hbound _ _ hB
  intro j hj x hx
  have hS : ContDiff ℝ ∞ (fun y : ℝ => TensorRSField.scalar0 S.toSection
      (y : AddCircle (1 : ℝ))) :=
    contMDiff_iff_contDiff.mp ((TensorRSField.scalar0_smooth S.toSection).comp contMDiff_coe)
  have hT : ContDiff ℝ ∞ (fun y : ℝ => TensorRSField.scalar0 T.toSection
      (y : AddCircle (1 : ℝ))) :=
    contMDiff_iff_contDiff.mp ((TensorRSField.scalar0_smooth T.toSection).comp contMDiff_coe)
  simp only [SmoothCcTensor.toSection_sub, TensorRSField.scalar0_sub, Pi.sub_apply]
  rw [iteratedDeriv_fun_sub (hS.of_le (by exact_mod_cast le_top)).contDiffAt
    (hT.of_le (by exact_mod_cast le_top)).contDiffAt]
  exact hST j hj x hx

theorem exists_norm_ccTensorToHs_le_iteratedDeriv
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (σ : ℝ) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ m, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 S.toSection
          (y : AddCircle (1 : ℝ))) x| ≤ B) →
      ‖ccTensorToHs g 0 σ S‖ ≤ C * B := by
  obtain ⟨n, hn⟩ := exists_nat_ge (σ / 2)
  have hσ : σ ≤ ((2 * n : ℕ) : ℝ) := by
    push_cast
    linarith
  exact ⟨2 * n, exists_norm_ccTensorToHs_le_iteratedDeriv_of_le_even g n hσ⟩

theorem exists_norm_sub_ccTensorToHs_le_iteratedDeriv
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (σ : ℝ) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (S T : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ m, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 S.toSection
          (y : AddCircle (1 : ℝ))) x -
          iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 T.toSection
            (y : AddCircle (1 : ℝ))) x| ≤ B) →
      ‖ccTensorToHs g 0 σ S - ccTensorToHs g 0 σ T‖ ≤ C * B := by
  obtain ⟨n, hn⟩ := exists_nat_ge (σ / 2)
  have hσ : σ ≤ ((2 * n : ℕ) : ℝ) := by
    push_cast
    linarith
  exact ⟨2 * n, exists_norm_sub_ccTensorToHs_le_iteratedDeriv_of_le_even g n hσ⟩

theorem exists_norm_ccTensorToHs_three_le_iteratedDeriv
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ 4, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 S.toSection
          (y : AddCircle (1 : ℝ))) x| ≤ B) →
      ‖ccTensorToHs g 0 3 S‖ ≤ C * B := by
  simpa only [show 2 * (2 : ℕ) = 4 by norm_num] using
    exists_norm_ccTensorToHs_le_iteratedDeriv_of_le_even g 2 (by norm_num : (3 : ℝ) ≤ 4)

theorem exists_norm_sub_ccTensorToHs_three_le_iteratedDeriv
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S T : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ 4, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 S.toSection
          (y : AddCircle (1 : ℝ))) x -
          iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 T.toSection
            (y : AddCircle (1 : ℝ))) x| ≤ B) →
      ‖ccTensorToHs g 0 3 S - ccTensorToHs g 0 3 T‖ ≤ C * B := by
  simpa only [show 2 * (2 : ℕ) = 4 by norm_num] using
    exists_norm_sub_ccTensorToHs_le_iteratedDeriv_of_le_even g 2
      (by norm_num : (3 : ℝ) ≤ 4)

end AddCircle

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleParameterNorm.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Embedding/LpInclusion.lean ======
section


noncomputable section
open MeasureTheory Filter
open scoped Manifold ENNReal ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem tensorHsPi_ae_eq_of_inclusion
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hdb : d ≤ b)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure Ω}
    (Z : Lp (PiLp 2 (fun _ : ι => TensorHs g r s b)) p μ)
    (W : Ω → PiLp 2 (fun _ : ι => TensorHs g r s a)) :
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := r) (s := s) hab)
    let Q := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := r) (s := s) hcd)
    let L := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := r) (s := s) hca)
    let U := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := r) (s := s) hdb)
    (fun t => P (Z t)) =ᵐ[μ] W →
    (fun t => Q ((U.compLpL p μ Z) t)) =ᵐ[μ] (fun t => L (W t)) := by
  intro P Q L U hZW
  filter_upwards [U.coeFn_compLpL Z, hZW] with t ht hpt
  rw [ht, ← hpt]
  apply PiLp.ext
  intro i
  apply TensorHs.ext
  rfl

end DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Embedding/LpInclusion.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Bochner/PairedSmallness.lean ======
section


open scoped NNReal

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem exists_pos_l2_slice_norm_lt {X : Type*} [NormedAddCommGroup X]
    {T : ℝ} (hT : 0 < T) (f : timeL2 X T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ T ∧ ∀ a b : ℝ, ∀ ha : 0 ≤ a, ∀ hbT : b ≤ T,
      0 ≤ b - a → b - a ≤ δ → ‖timeL2.slice f a b ha hbT‖ < ε := by
  let ε₀ : ℝ := min ε (1 / 2)
  have hε₀ : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀le : ε₀ ≤ 1 / 2 := min_le_right _ _
  let C : ℝ≥0 := ⟨1 - ε₀, by linarith⟩
  have hC : (C : ℝ) < 1 := by
    change 1 - ε₀ < 1
    linarith
  obtain ⟨δ, hδ, hδT, hs⟩ := exists_pos_l2_slice_contraction_lt hT f C hC
  refine ⟨δ, hδ, hδT, ?_⟩
  intro a b ha hbT hd hdδ
  have hsmall := hs a b ha hbT hd hdδ
  have hsqrt : 1 ≤ Real.sqrt (1 + (b - a)) :=
    Real.one_le_sqrt.mpr (by linarith)
  have hbase : (C : ℝ) ≤ (C : ℝ) * (1 + (b - a)) := by
    nlinarith [C.coe_nonneg]
  have hn := norm_nonneg (timeL2.slice f a b ha hbT)
  have hnorm : ‖timeL2.slice f a b ha hbT‖ ≤
      Real.sqrt (1 + (b - a)) * ‖timeL2.slice f a b ha hbT‖ := by
    nlinarith
  have htarget : ‖timeL2.slice f a b ha hbT‖ < ε₀ := by
    change 1 - ε₀ ≤ _ at hbase
    nlinarith
  exact htarget.trans_le (min_le_left _ _)

theorem exists_pos_l2_slice_pair_contraction_lt
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {T : ℝ} (hT : 0 < T) (f : timeL2 X T) (g : timeL2 Y T)
    {q B C : ℝ} (hq : q < 1) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ δ > 0, δ ≤ T ∧ ∀ a b : ℝ, ∀ ha : 0 ≤ a, ∀ hbT : b ≤ T,
      0 ≤ b - a → b - a ≤ δ →
        q + B * Real.sqrt (b - a) +
          C * (‖timeL2.slice f a b ha hbT‖ + ‖timeL2.slice g a b ha hbT‖) < 1 := by
  let gap : ℝ := 1 - q
  let ε : ℝ := gap / (8 * (C + 1))
  let η : ℝ := gap / (4 * (B + 1))
  have hgap : 0 < gap := sub_pos.mpr hq
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hη : 0 < η := by dsimp only [η]; positivity
  have hεeq : ε * (8 * (C + 1)) = gap :=
    div_mul_cancel₀ gap (by positivity)
  have hηeq : η * (4 * (B + 1)) = gap :=
    div_mul_cancel₀ gap (by positivity)
  obtain ⟨δ₁, hδ₁, hδ₁T, hs₁⟩ := exists_pos_l2_slice_norm_lt hT f hε
  obtain ⟨δ₂, hδ₂, _, hs₂⟩ := exists_pos_l2_slice_norm_lt hT g hε
  let δ : ℝ := min δ₁ (min δ₂ (η ^ 2))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ, (min_le_left _ _).trans hδ₁T, ?_⟩
  intro a b ha hbT hd hdδ
  have hd₁ : b - a ≤ δ₁ := hdδ.trans (min_le_left _ _)
  have hd₂ : b - a ≤ δ₂ :=
    hdδ.trans ((min_le_right δ₁ _).trans (min_le_left _ _))
  have hdη : b - a ≤ η ^ 2 :=
    hdδ.trans ((min_le_right δ₁ _).trans (min_le_right _ _))
  have hsqrt : Real.sqrt (b - a) ≤ η := Real.sqrt_le_iff.mpr ⟨hη.le, hdη⟩
  have hn₁ := hs₁ a b ha hbT hd hd₁
  have hn₂ := hs₂ a b ha hbT hd hd₂
  have hsum : ‖timeL2.slice f a b ha hbT‖ + ‖timeL2.slice g a b ha hbT‖ ≤ 2 * ε := by
    linarith
  have hBt := mul_le_mul_of_nonneg_left hsqrt hB
  have hCt := mul_le_mul_of_nonneg_left hsum hC
  dsimp only [gap] at hεeq hηeq hgap
  nlinarith

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Bochner/PairedSmallness.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/H1/Classical.lean ======
section


open MeasureTheory Set Filter

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem exists_timeH1_of_hasDerivWithinAt_separating
    {ι : Type*} (J : ι → X →L[ℝ] Y)
    (hJ : Function.Injective (fun x : X => fun i => J i x))
    {T : ℝ} (hT : 0 < T) (w v : ℝ → X)
    (hv : ContinuousOn v (Icc 0 T))
    (hw : ∀ i t, t ∈ Icc 0 T →
      HasDerivWithinAt (fun s => J i (w s)) (J i (v t)) (Icc 0 T) t) :
    ∃ u : timeH1 X T,
      timeH1.trace0 X T u = w 0 ∧ EqOn u.toFun w (Icc 0 T) ∧
        u.deriv =ᵐ[timeMeasure T] v := by
  let hvmem := memLp_of_continuousOn hv
  let u : timeH1 X T := timeH1.mk (w 0) (hvmem.toLp v)
  have hud : u.deriv =ᵐ[timeMeasure T] v := hvmem.coeFn_toLp
  refine ⟨u, rfl, ?_, hud⟩
  have hu (i : ι) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => J i (u.toFun s)) (J i (v t)) (Icc 0 T) t :=
    (J i).hasFDerivAt.comp_hasDerivWithinAt t
      (u.hasDerivWithinAt_toFun_of_continuousOn hv hud ht)
  intro t ht
  apply hJ
  funext i
  apply eq_of_derivWithin_eq
    (fun s hs => (hu i s hs).differentiableWithinAt)
    (fun s hs => (hw i s hs).differentiableWithinAt) ?_ ?_ t ht
  · intro s hs
    have hscc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
    rw [(hu i s hscc).derivWithin ((uniqueDiffOn_Icc hT) s hscc),
      (hw i s hscc).derivWithin ((uniqueDiffOn_Icc hT) s hscc)]
  · rw [timeH1.toFun_zero]
    rfl

theorem exists_timeH1_lift_of_hasDerivWithinAt_separating
    {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P L : Z →L[ℝ] X) (J : ι → X →L[ℝ] Y)
    (hJ : Function.Injective (fun x : X => fun i => J i x))
    {T : ℝ} (hT : 0 < T) (W : ℝ → Z) (V : ℝ → X)
    (hW : ContinuousOn W (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T))
    (heq : ∀ i t, t ∈ Icc 0 T →
      HasDerivWithinAt (fun s => J i (P (W s))) (J i (V t)) (Icc 0 T) t) :
    ∃ (u : timeH1 X T) (field : timeL2 Z T) (force : timeL2 X T),
      timeH1.trace0 X T u = P (W 0) ∧
        EqOn u.toFun (fun t => P (W t)) (Icc 0 T) ∧
        field =ᵐ[timeMeasure T] W ∧
        force =ᵐ[timeMeasure T] (fun t => V t - L (W t)) ∧
        P.compLpL 2 (timeMeasure T) field = u.toFunL2 ∧
        timeH1.timeDeriv X T u = L.compLpL 2 (timeMeasure T) field + force := by
  obtain ⟨u, htrace, hrep, hud⟩ := exists_timeH1_of_hasDerivWithinAt_separating
    J hJ hT (fun t => P (W t)) V hV heq
  let hWmem := memLp_of_continuousOn hW
  let field : timeL2 Z T := hWmem.toLp W
  let hFmem := memLp_of_continuousOn (hV.sub (L.continuous.comp_continuousOn hW))
  let force : timeL2 X T := hFmem.toLp (fun t => V t - L (W t))
  have hf : field =ᵐ[timeMeasure T] W := hWmem.coeFn_toLp
  have hforce : force =ᵐ[timeMeasure T] (fun t => V t - L (W t)) := hFmem.coeFn_toLp
  have hucoe : ⇑u.toFunL2 =ᵐ[timeMeasure T] u.toFun :=
    coeFn_ofContinuousOn u.continuousOn_toFun
  refine ⟨u, field, force, htrace, hrep, hf, hforce, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [P.coeFn_compLpL field, hf, hucoe,
      ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht hft hut htt
    rw [ht, hft, hut, hrep htt]
  · apply Lp.ext
    filter_upwards [hud, L.coeFn_compLpL field, hf, hforce,
      Lp.coeFn_add (L.compLpL 2 (timeMeasure T) field) force]
      with t hut ht hft hforcet hadd
    change u.deriv t = _
    rw [hut, hadd, Pi.add_apply, ht, hft, hforcet]
    abel

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/H1/Classical.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Solution/ClassicalEquation.lean ======
section


open MeasureTheory Filter Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

theorem exists_strongPair_of_classical_scalar_equation
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ M]
    [IsManifold 𝓘(ℝ, ℝ) ∞ M] [CompactSpace M] [T2Space M]
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) M)
    {T : ℝ} (hT : 0 < T)
    (W : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℝ) + 2)))
    (V : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 (1 : ℝ)))
    (hW : ContinuousOn W (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T))
    (heq : ∀ z : M, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt
        (fun s => scalarH1PiToContinuous g
          (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
            (g := g) (r := 0) (s := 0) (by norm_num : (1 : ℝ) ≤ 1 + 2)) (W s)) z)
        (scalarH1PiToContinuous g (V t) z) (Icc 0 T) t) :
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by norm_num : (1 : ℝ) ≤ 1 + 2))
    let L := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) (1 : ℝ))
    ∃ (u : timeH1 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (1 : ℝ))) T)
      (field : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((1 : ℝ) + 2))) T)
      (force : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (1 : ℝ))) T),
      timeH1.trace0 _ T u = P (W 0) ∧
        EqOn u.toFun (fun t => P (W t)) (Icc 0 T) ∧
        field =ᵐ[timeMeasure T] W ∧
        force =ᵐ[timeMeasure T] (fun t => V t - L (W t)) ∧
        P.compLpL 2 (timeMeasure T) field = u.toFunL2 ∧
        timeH1.timeDeriv _ T u = L.compLpL 2 (timeMeasure T) field + force := by
  intro P L
  let J (z : M) := (ContinuousMap.evalCLM ℝ z).comp
    (scalarH1PiToContinuous (ι := ι) g)
  have hJ : Function.Injective
      (fun x : PiLp 2 (fun _ : ι => TensorHs g 0 0 (1 : ℝ)) => fun z => J z x) := by
    intro x y hxy
    apply scalarH1PiToContinuous_injective g
    apply ContinuousMap.ext
    exact fun z => congrFun hxy z
  exact exists_timeH1_lift_of_hasDerivWithinAt_separating
    P L J hJ hT W V hW hV heq

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Solution/ClassicalEquation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Existence/AddCircleShiftedCoefficients.lean ======
section




section
noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private def coordinateMultiplication
    {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : X →L[ℝ] X →L[ℝ] X) :
    X →L[ℝ] PiLp 2 (fun _ : ι => X) →L[ℝ] PiLp 2 (fun _ : ι => X) :=
  LinearMap.mkContinuous
    { toFun := fun x => ContinuousLinearMap.piLpMap 2 (fun _ : ι => m x)
      map_add' := by
        intro x y
        ext v i
        simp only [ContinuousLinearMap.piLpMap_apply, map_add,
          add_apply, PiLp.add_apply]
      map_smul' := by
        intro c x
        ext v i
        simp only [ContinuousLinearMap.piLpMap_apply, map_smul,
          smul_apply, PiLp.smul_apply, RingHom.id_apply] }
    ‖m‖ (fun x => (ContinuousLinearMap.norm_piLpMap_le
      (fun _ : ι => m x) (norm_nonneg (m x)) (fun _ => le_refl _)).trans (m.le_opNorm x))

private theorem shifted_circle_operator_identity
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (hn : Module.finrank ℝ ℝ / 2 + 1 ≤ n)
    (f₀ v : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 2)))
    (a : TensorHs g 0 0 (n : ℝ))
    (b : PiLp 2 (fun _ : ι => TensorHs g 0 0 (n : ℝ))) :
    let m := coordinateMultiplication (ι := ι) (scalarHsMul g n hn)
    let q := ccTensorToHs g 0 (n : ℝ) (scalarCc g (AddCircle.laplacianPrincipalCoefficient g))
    let d := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      appHs g 0 0 n (scalarCc g (AddCircle.laplacianDriftCoefficient g)))
    let Q := AddCircle.parameterSecondDerivativeHsPi (ι := ι) g n
    let D := AddCircle.parameterDerivativeHsPi (ι := ι) g n
    let J := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith))
    ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ)) v +
      (m (a - q) (Q v) + m a (Q f₀) + b - d (D (J v))) =
      m a (Q (f₀ + v)) + b := by
  intro m q d Q D J
  have hbase :
      ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ)) v =
        m q (Q v) + d (D (J v)) := by
    dsimp only [m, q, d, Q, D, J]
    rw [AddCircle.piLpMap_tensorScaleLaplacian_eq_principal_add_drift]
    simp only [add_apply, ContinuousLinearMap.comp_apply]
    have hq : coordinateMultiplication (ι := ι) (scalarHsMul g n hn)
        (ccTensorToHs g 0 (n : ℝ) (scalarCc g (AddCircle.laplacianPrincipalCoefficient g))) =
        ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          appHs g 0 0 n (scalarCc g (AddCircle.laplacianPrincipalCoefficient g))) := by
      change ContinuousLinearMap.piLpMap 2 (fun _ : ι => _) = _
      rw [scalarHsMul_apply_ccTensorToHs_left]
    rw [hq]
  rw [hbase]
  exact shifted_remainder_operator_identity m Q J D d q
    (fun (_ : Unit) _ => a) (fun (_ : Unit) _ => b) f₀ () v

end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic

private theorem shifted_time_nemy_meas
    {A X Y Z : Type*}
    [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (m : A →L[ℝ] Y →L[ℝ] Y)
    (Q : X →L[ℝ] Y) (J : X →L[ℝ] Z) (D : Z →L[ℝ] Y)
    (c : Y) (d : Y →L[ℝ] Y) (q : A)
    (a : ℝ → Z → A) (B : ℝ → Z → Y)
    {R τ : ℝ} {S : Set X} (hzero : (0 : X) ∈ S)
    (hS : ∀ u : S, ‖J (u : X)‖ ≤ R)
    (ha : Continuous (fun p : Set.Icc (0 : ℝ) τ × Metric.closedBall (0 : Z) R =>
      a p.1 p.2))
    (hB : Continuous (fun p : Set.Icc (0 : ℝ) τ × Metric.closedBall (0 : Z) R =>
      B p.1 p.2)) :
    let N := fun t (u : S) =>
      m (a t (J (u : X)) - q) (Q (u : X)) + m (a t (J (u : X))) c +
        B t (J (u : X)) - d (D (J (u : X)))
    Continuous (fun p : Set.Icc (0 : ℝ) τ × S => N p.1 p.2) ∧
      QuasiLinear.TimeNemyMeas hzero N τ := by
  let j : S → Metric.closedBall (0 : Z) R :=
    fun u => ⟨J (u : X), by simpa only [Metric.mem_closedBall, dist_zero_right] using hS u⟩
  have hj : Continuous j :=
    (J.continuous.comp continuous_subtype_val).subtype_mk _
  have hJ : Continuous (fun p : Set.Icc (0 : ℝ) τ × S => J (p.2 : X)) :=
    J.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hQ : Continuous (fun p : Set.Icc (0 : ℝ) τ × S => Q (p.2 : X)) :=
    Q.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have ha' : Continuous (fun p : Set.Icc (0 : ℝ) τ × S => a p.1 (J (p.2 : X))) :=
    ha.comp (continuous_fst.prodMk (hj.comp continuous_snd))
  have hB' : Continuous (fun p : Set.Icc (0 : ℝ) τ × S => B p.1 (J (p.2 : X))) :=
    hB.comp (continuous_fst.prodMk (hj.comp continuous_snd))
  have hN : Continuous (fun p : Set.Icc (0 : ℝ) τ × S =>
      m (a p.1 (J (p.2 : X)) - q) (Q (p.2 : X)) +
        m (a p.1 (J (p.2 : X))) c + B p.1 (J (p.2 : X)) -
        d (D (J (p.2 : X)))) :=
    ((((m.continuous.comp (ha'.sub continuous_const)).clm_apply hQ).add
      ((m.continuous.comp ha').clm_apply continuous_const)).add hB').sub
        (d.continuous.comp (D.continuous.comp hJ))
  dsimp only
  refine ⟨hN, ?_⟩
  apply QuasiLinear.timeNemy_of_contOn_Icc hzero
  exact hN

end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic

private theorem shifted_tame_estimate
    {T A X Y Z : Type*}
    [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (m : A →L[ℝ] Y →L[ℝ] Y)
    (Q : X →L[ℝ] Y) (J : X →L[ℝ] Z) (D : Z →L[ℝ] Y)
    (c : Y) (d : Y →L[ℝ] Y) (q : A)
    (a : T → Z → A) (B : T → Z → Y)
    {R K L M : ℝ}
    (t : T)
    (ha_lip : ∀ z, ‖z‖ ≤ R → ∀ w, ‖w‖ ≤ R →
      ‖a t z - a t w‖ ≤ L * ‖z - w‖)
    (ha_close : ∀ z, ‖z‖ ≤ R → ‖a t z - q‖ ≤ K * R)
    (hB_lip : ∀ z, ‖z‖ ≤ R → ∀ w, ‖w‖ ≤ R →
      ‖B t z - B t w‖ ≤ M * ‖z - w‖)
    {u v : X} (hu : ‖J u‖ ≤ R) (hv : ‖J v‖ ≤ R) :
    let N := fun w : X =>
      m (a t (J w) - q) (Q w) + m (a t (J w)) c + B t (J w) - d (D (J w))
    (‖N u - N v‖ ≤
      (‖m‖ * K * ‖Q‖) * R * ‖u - v‖ +
      (‖m‖ * L * ‖c‖ + M + ‖d‖ * ‖D‖) * ‖J (u - v)‖ +
      (‖m‖ * L * ‖Q‖) * (‖u‖ + ‖v‖) * ‖J (u - v)‖) ∧
    ‖N 0‖ ≤ ‖m‖ * ‖a t 0‖ * ‖c‖ + ‖B t 0‖ := by
  dsimp only
  have hcoef_u := ha_close (J u) hu
  have hcoef_lip : ‖a t (J u) - a t (J v)‖ ≤ L * ‖J (u - v)‖ := by
    simpa only [map_sub] using ha_lip (J u) hu (J v) hv
  have hB : ‖B t (J u) - B t (J v)‖ ≤ M * ‖J (u - v)‖ := by
    simpa only [map_sub] using hB_lip (J u) hu (J v) hv
  have hprincipal :
      ‖m (a t (J u) - q) (Q u) - m (a t (J v) - q) (Q v)‖ ≤
        (‖m‖ * K * ‖Q‖) * R * ‖u - v‖ +
        (‖m‖ * L * ‖Q‖) * (‖u‖ + ‖v‖) * ‖J (u - v)‖ := by
    have heq : m (a t (J u) - q) (Q u) - m (a t (J v) - q) (Q v) =
        m (a t (J u) - q) (Q (u - v)) +
          m (a t (J u) - a t (J v)) (Q v) := by
      simp only [map_sub, sub_apply]
      module
    rw [heq]
    calc
      ‖m (a t (J u) - q) (Q (u - v)) +
          m (a t (J u) - a t (J v)) (Q v)‖ ≤
          ‖m (a t (J u) - q) (Q (u - v))‖ +
            ‖m (a t (J u) - a t (J v)) (Q v)‖ := norm_add_le _ _
      _ ≤ ‖m‖ * (K * R) * (‖Q‖ * ‖u - v‖) +
            ‖m‖ * (L * ‖J (u - v)‖) * (‖Q‖ * (‖u‖ + ‖v‖)) := by
        apply add_le_add
        · exact m.le_of_opNorm₂_le_of_le le_rfl hcoef_u (Q.le_opNorm _)
        · exact m.le_of_opNorm₂_le_of_le le_rfl hcoef_lip
            ((Q.le_opNorm v).trans
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg u)) (norm_nonneg Q)))
      _ = _ := by ring
  have hshift :
      ‖m (a t (J u)) c - m (a t (J v)) c‖ ≤
        (‖m‖ * L * ‖c‖) * ‖J (u - v)‖ := by
    have heq : m (a t (J u)) c - m (a t (J v)) c =
        m (a t (J u) - a t (J v)) c := by
      simp only [map_sub, sub_apply]
    rw [heq]
    calc
      ‖m (a t (J u) - a t (J v)) c‖ ≤
          ‖m‖ * ‖a t (J u) - a t (J v)‖ * ‖c‖ := m.le_opNorm₂ _ _
      _ ≤ ‖m‖ * (L * ‖J (u - v)‖) * ‖c‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoef_lip (norm_nonneg m)) (norm_nonneg c)
      _ = _ := by ring
  have hcorrection :
      ‖d (D (J u)) - d (D (J v))‖ ≤
        (‖d‖ * ‖D‖) * ‖J (u - v)‖ := by
    rw [← d.map_sub, ← D.map_sub, ← J.map_sub]
    calc
      ‖d (D (J (u - v)))‖ ≤ ‖d‖ * ‖D (J (u - v))‖ := d.le_opNorm _
      _ ≤ ‖d‖ * (‖D‖ * ‖J (u - v)‖) :=
        mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg d)
      _ = _ := by ring
  constructor
  · calc
      ‖(m (a t (J u) - q) (Q u) + m (a t (J u)) c + B t (J u) - d (D (J u))) -
          (m (a t (J v) - q) (Q v) + m (a t (J v)) c + B t (J v) - d (D (J v)))‖ =
        ‖(m (a t (J u) - q) (Q u) - m (a t (J v) - q) (Q v)) +
          (m (a t (J u)) c - m (a t (J v)) c) +
          (B t (J u) - B t (J v)) +
          -(d (D (J u)) - d (D (J v)))‖ := by congr 1; module
      _ ≤ ‖m (a t (J u) - q) (Q u) - m (a t (J v) - q) (Q v)‖ +
          ‖m (a t (J u)) c - m (a t (J v)) c‖ +
          ‖B t (J u) - B t (J v)‖ +
          ‖d (D (J u)) - d (D (J v))‖ := by
        simpa only [norm_neg] using (norm_add₄_le :
          ‖(m (a t (J u) - q) (Q u) - m (a t (J v) - q) (Q v)) +
              (m (a t (J u)) c - m (a t (J v)) c) +
              (B t (J u) - B t (J v)) +
              (-(d (D (J u)) - d (D (J v))))‖ ≤ _)
      _ ≤ _ := by linarith only [hprincipal, hshift, hB, hcorrection]
  · simp only [map_zero, zero_add, sub_zero]
    exact (norm_add_le _ _).trans (add_le_add (m.le_opNorm₂ _ _) le_rfl)

end DifferentialGeometry.Analysis.Parabolic


noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private abbrev CircleHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (a : ℝ) :=
  TensorHs g 0 0 a

private abbrev CircleHsPi
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (ι : Type*) (a : ℝ) :=
  PiLp 2 (fun _ : ι => CircleHs g a)

private def circleHsPiInclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (ι : Type*) [hι : Fintype ι] {a b : ℝ} (hab : a ≤ b) :
    CircleHsPi g ι b →L[ℝ] CircleHsPi g ι a :=
  let _ := hι
  ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion (g := g)
    (r := 0) (s := 0) hab)

private def shiftedRemainder
    {A X Y Z : Type*}
    [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (m : A →L[ℝ] Y →L[ℝ] Y)
    (Q : X →L[ℝ] Y) (J : X →L[ℝ] Z) (D : Z →L[ℝ] Y)
    (c : Y) (d : Y →L[ℝ] Y) (q : A)
    (alpha : ℝ → Z → A) (reaction : ℝ → Z → Y) (R : ℝ)
    (t : ℝ) (v : {u : X | ‖J u‖ ≤ R}) : Y :=
  m (alpha t (J v.val) - q) (Q v.val) + m (alpha t (J v.val)) c +
    reaction t (J v.val) - d (D (J v.val))

variable {ι : Type*} [Fintype ι]

private theorem circle_shifted_time_partial_tame
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (m : CircleHs g (n : ℝ) →L[ℝ] CircleHsPi g ι (n : ℝ) →L[ℝ] CircleHsPi g ι (n : ℝ))
    (Q : CircleHsPi g ι ((n : ℝ) + 2) →L[ℝ] CircleHsPi g ι (n : ℝ))
    (D : CircleHsPi g ι ((n : ℝ) + 1) →L[ℝ] CircleHsPi g ι (n : ℝ))
    (c : CircleHsPi g ι (n : ℝ)) (d : CircleHsPi g ι (n : ℝ) →L[ℝ] CircleHsPi g ι (n : ℝ))
    (q : CircleHs g (n : ℝ))
    (alpha : ℝ → CircleHsPi g ι ((n : ℝ) + 1) → CircleHs g (n : ℝ))
    (reaction : ℝ → CircleHsPi g ι ((n : ℝ) + 1) → CircleHsPi g ι (n : ℝ))
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) (K L M A₀ B₀ : ℝ≥0)
    (halip : ∀ t ∈ Icc (0 : ℝ) τ, ∀ z, ‖z‖ ≤ R → ∀ w, ‖w‖ ≤ R →
      ‖alpha t z - alpha t w‖ ≤ (L : ℝ) * ‖z - w‖)
    (haclose : ∀ t ∈ Icc (0 : ℝ) τ, ∀ z, ‖z‖ ≤ R →
      ‖alpha t z - q‖ ≤ (K : ℝ) * R)
    (hreaction : ∀ t ∈ Icc (0 : ℝ) τ, ∀ z, ‖z‖ ≤ R → ∀ w, ‖w‖ ≤ R →
      ‖reaction t z - reaction t w‖ ≤ (M : ℝ) * ‖z - w‖)
    (halpha_zero : ∀ t ∈ Icc (0 : ℝ) τ, ‖alpha t 0‖ ≤ A₀)
    (hreaction_zero : ∀ t ∈ Icc (0 : ℝ) τ, ‖reaction t 0‖ ≤ B₀)
    (hmeas : TimeNemyMeas
      (show (0 : CircleHsPi g ι ((n : ℝ) + 2)) ∈
          {u | ‖circleHsPiInclusion g ι (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith) u‖ ≤ R} by
        simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR.le)
      (shiftedRemainder m Q (circleHsPiInclusion g ι (by linarith)) D c d q alpha reaction R) τ)
    (hsmallA : (‖m‖ * K * ‖Q‖) * R ≤ 1 / 16)
    (hsmallC : (‖m‖ * L * ‖Q‖) * R ≤ 1 / 16) :
    let J := circleHsPiInclusion g ι (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith)
    let N := shiftedRemainder m Q J D c d q alpha reaction R
    let B : ℝ := ‖m‖ * (L : ℝ) * ‖c‖ + (M : ℝ) + ‖d‖ * ‖D‖
    let D₀ : ℝ := ‖m‖ * (A₀ : ℝ) * ‖c‖ + (B₀ : ℝ)
    ∃ T₀ : ℝ,
      T₀ = min τ (min 1 (min (1 / (64 * (B + 1) ^ 2))
        (((R / 4) / (2 * (D₀ + 1))) ^ 2))) ∧
      0 < T₀ ∧ ∀ {T : ℝ} (hT : 0 < T), T ≤ T₀ →
      ∃ (u : timeH1 (CircleHsPi g ι (n : ℝ)) T) (gforce : timeL2 (CircleHsPi g ι (n : ℝ)) T),
        let field := maximalRegularityDuhamelVectorField (I := 𝓘(ℝ, ℝ))
          (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (a := (n : ℝ)) hT 0 gforce
        u = maximalRegularityDuhamelVectorMap (I := 𝓘(ℝ, ℝ))
            (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (a := (n : ℝ)) hT 0 gforce ∧
          (∀ᵐ t ∂(timeMeasure T), field t ∈ {v | ‖J v‖ ≤ R}) ∧
          gforce =ᵐ[timeMeasure T] (fun t => N t (aeSetLift
            (show (0 : CircleHsPi g ι ((n : ℝ) + 2)) ∈ {v | ‖J v‖ ≤ R} by
              simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR.le) field t)) ∧
          u.toFunL2 = (circleHsPiInclusion g ι (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith)).compLpL
            2 (timeMeasure T) field ∧
          timeH1.trace0 _ T u = 0 ∧
          timeH1.timeDeriv _ T u =
            (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
              tensorScaleLaplacian (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ))
                (g := g) (r := 0) (s := 0) (n : ℝ))).compLpL 2 (timeMeasure T) field + gforce ∧
          ‖gforce‖ ≤ R / 4 := by
  let J := circleHsPiInclusion g ι (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith)
  let N := shiftedRemainder m Q J D c d q alpha reaction R
  let Aconst : ℝ≥0 := ‖m‖₊ * K * ‖Q‖₊
  let Bconst : ℝ≥0 := ‖m‖₊ * L * ‖c‖₊ + M + ‖d‖₊ * ‖D‖₊
  let Cconst : ℝ≥0 := ‖m‖₊ * L * ‖Q‖₊
  let Dconst : ℝ := ‖m‖ * A₀ * ‖c‖ + B₀
  have hD : 0 ≤ Dconst := by dsimp only [Dconst]; positivity
  have hzero : ∀ t ∈ Icc (0 : ℝ) τ,
      ‖N t ⟨0, by simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR.le⟩‖ ≤ Dconst := by
    intro t ht
    have hz : ‖J (0 : CircleHsPi g ι ((n : ℝ) + 2))‖ ≤ R := by
      simpa only [map_zero, norm_zero] using hR.le
    have hb := (shifted_tame_estimate m Q J D c d q alpha reaction t
      (halip t ht) (haclose t ht) (hreaction t ht) hz hz).2
    exact hb.trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (halpha_zero t ht) (norm_nonneg m)) (norm_nonneg c)) (hreaction_zero t ht))
  have htame : ∀ t ∈ Icc (0 : ℝ) τ, ∀ u v,
      ‖N t u - N t v‖ ≤ (Aconst : ℝ) * R * ‖u.val - v.val‖ +
        (Bconst : ℝ) * ‖J (u.val - v.val)‖ +
        (Cconst : ℝ) * (‖u.val‖ + ‖v.val‖) * ‖J (u.val - v.val)‖ := by
    intro t ht u v
    exact (shifted_tame_estimate m Q J D c d q alpha reaction t
      (halip t ht) (haclose t ht) (hreaction t ht) u.property v.property).1
  exact time_partial_tame_vector (ι := ι) g 0 0 (n : ℝ) hR hτ N hmeas
    Aconst Bconst Cconst Dconst hD hzero hsmallA hsmallC htame

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {ι : Type*} [Fintype ι]

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem circle_shifted_solution_of_continuous_coefficients
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (m : CircleHs g (n : ℝ) →L[ℝ] CircleHsPi g ι (n : ℝ) →L[ℝ] CircleHsPi g ι (n : ℝ))
    (Q : CircleHsPi g ι ((n : ℝ) + 2) →L[ℝ] CircleHsPi g ι (n : ℝ))
    (D : CircleHsPi g ι ((n : ℝ) + 1) →L[ℝ] CircleHsPi g ι (n : ℝ))
    (c : CircleHsPi g ι (n : ℝ)) (d : CircleHsPi g ι (n : ℝ) →L[ℝ] CircleHsPi g ι (n : ℝ))
    (q : CircleHs g (n : ℝ))
    (alpha : ℝ → CircleHsPi g ι ((n : ℝ) + 1) → CircleHs g (n : ℝ))
    (reaction : ℝ → CircleHsPi g ι ((n : ℝ) + 1) → CircleHsPi g ι (n : ℝ))
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) (K L M A₀ B₀ : ℝ≥0)
    (halip : ∀ t ∈ Icc (0 : ℝ) τ, ∀ z, ‖z‖ ≤ R → ∀ w, ‖w‖ ≤ R →
      ‖alpha t z - alpha t w‖ ≤ (L : ℝ) * ‖z - w‖)
    (haclose : ∀ t ∈ Icc (0 : ℝ) τ, ∀ z, ‖z‖ ≤ R →
      ‖alpha t z - q‖ ≤ (K : ℝ) * R)
    (hreaction : ∀ t ∈ Icc (0 : ℝ) τ, ∀ z, ‖z‖ ≤ R → ∀ w, ‖w‖ ≤ R →
      ‖reaction t z - reaction t w‖ ≤ (M : ℝ) * ‖z - w‖)
    (halpha_zero : ∀ t ∈ Icc (0 : ℝ) τ, ‖alpha t 0‖ ≤ A₀)
    (hreaction_zero : ∀ t ∈ Icc (0 : ℝ) τ, ‖reaction t 0‖ ≤ B₀)
    (halpha_cont : Continuous (fun p : Icc (0 : ℝ) τ ×
      Metric.closedBall (0 : CircleHsPi g ι ((n : ℝ) + 1)) R => alpha p.1 p.2))
    (hreaction_cont : Continuous (fun p : Icc (0 : ℝ) τ ×
      Metric.closedBall (0 : CircleHsPi g ι ((n : ℝ) + 1)) R => reaction p.1 p.2))
    (hsmallA : (‖m‖ * K * ‖Q‖) * R ≤ 1 / 16)
    (hsmallC : (‖m‖ * L * ‖Q‖) * R ≤ 1 / 16) :
    let J := circleHsPiInclusion g ι (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith)
    let N := shiftedRemainder m Q J D c d q alpha reaction R
    ∃ (T : ℝ) (hT : 0 < T), T ≤ τ ∧
      ∃ (u : timeH1 (CircleHsPi g ι (n : ℝ)) T) (gforce : timeL2 (CircleHsPi g ι (n : ℝ)) T),
        let field := maximalRegularityDuhamelVectorField (I := 𝓘(ℝ, ℝ))
          (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (a := (n : ℝ)) hT 0 gforce
        u = maximalRegularityDuhamelVectorMap (I := 𝓘(ℝ, ℝ))
            (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (a := (n : ℝ)) hT 0 gforce ∧
          (∀ᵐ t ∂(timeMeasure T), field t ∈ {v | ‖J v‖ ≤ R}) ∧
          gforce =ᵐ[timeMeasure T] (fun t => N t (aeSetLift
            (show (0 : CircleHsPi g ι ((n : ℝ) + 2)) ∈ {v | ‖J v‖ ≤ R} by
              simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR.le) field t)) ∧
          u.toFunL2 = (circleHsPiInclusion g ι (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith)).compLpL
            2 (timeMeasure T) field ∧
          timeH1.trace0 _ T u = 0 ∧
          timeH1.timeDeriv _ T u =
            (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
              tensorScaleLaplacian (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ))
                (g := g) (r := 0) (s := 0) (n : ℝ))).compLpL 2 (timeMeasure T) field + gforce ∧
          ‖gforce‖ ≤ R / 4 := by
  intro J N
  have hz : (0 : CircleHsPi g ι ((n : ℝ) + 2)) ∈ {v | ‖J v‖ ≤ R} := by
    simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR.le
  have hmeas : TimeNemyMeas hz N τ :=
    (shifted_time_nemy_meas m Q J D c d q alpha reaction hz
      (fun u => u.property) halpha_cont hreaction_cont).2
  obtain ⟨T₀, hT₀eq, hT₀pos, hex⟩ := circle_shifted_time_partial_tame g n m Q D
    c d q alpha reaction hR hτ K L M A₀ B₀ halip haclose hreaction
    halpha_zero hreaction_zero hmeas hsmallA hsmallC
  have hTτ : T₀ ≤ τ := hT₀eq ▸ min_le_left _ _
  exact ⟨T₀, hT₀pos, hTτ, hex hT₀pos le_rfl⟩


private theorem circle_shifted_solution_of_coefficient_bounds
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (hn : Module.finrank ℝ ℝ / 2 + 1 ≤ n)
    (f₀ : CircleHsPi g ι ((n : ℝ) + 2))
    (alpha : ℝ → CircleHsPi g ι ((n : ℝ) + 1) → CircleHs g (n : ℝ))
    (reaction : ℝ → CircleHsPi g ι ((n : ℝ) + 1) → CircleHsPi g ι (n : ℝ))
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) (K L M A₀ B₀ : ℝ≥0)
    (halip : ∀ t ∈ Icc (0 : ℝ) τ, ∀ z, ‖z‖ ≤ R → ∀ w, ‖w‖ ≤ R →
      ‖alpha t z - alpha t w‖ ≤ (L : ℝ) * ‖z - w‖)
    (haclose : ∀ t ∈ Icc (0 : ℝ) τ, ∀ z, ‖z‖ ≤ R →
      ‖alpha t z - ccTensorToHs g 0 (n : ℝ)
        (scalarCc g (AddCircle.laplacianPrincipalCoefficient g))‖ ≤ (K : ℝ) * R)
    (hreaction : ∀ t ∈ Icc (0 : ℝ) τ, ∀ z, ‖z‖ ≤ R → ∀ w, ‖w‖ ≤ R →
      ‖reaction t z - reaction t w‖ ≤ (M : ℝ) * ‖z - w‖)
    (halpha_zero : ∀ t ∈ Icc (0 : ℝ) τ, ‖alpha t 0‖ ≤ A₀)
    (hreaction_zero : ∀ t ∈ Icc (0 : ℝ) τ, ‖reaction t 0‖ ≤ B₀)
    (halpha_cont : Continuous (fun p : Icc (0 : ℝ) τ ×
      Metric.closedBall (0 : CircleHsPi g ι ((n : ℝ) + 1)) R => alpha p.1 p.2))
    (hreaction_cont : Continuous (fun p : Icc (0 : ℝ) τ ×
      Metric.closedBall (0 : CircleHsPi g ι ((n : ℝ) + 1)) R => reaction p.1 p.2)) :
    let m := coordinateMultiplication (ι := ι) (scalarHsMul g n hn)
    let q := ccTensorToHs g 0 (n : ℝ) (scalarCc g (AddCircle.laplacianPrincipalCoefficient g))
    let d := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      appHs g 0 0 n (scalarCc g (AddCircle.laplacianDriftCoefficient g)))
    let Q := AddCircle.parameterSecondDerivativeHsPi (ι := ι) g n
    let D := AddCircle.parameterDerivativeHsPi (ι := ι) g n
    let J := circleHsPiInclusion g ι (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith)
    let N := shiftedRemainder m Q J D (Q f₀) d q alpha reaction R
    (‖m‖ * K * ‖Q‖) * R ≤ 1 / 16 →
    (‖m‖ * L * ‖Q‖) * R ≤ 1 / 16 →
    ∃ (T : ℝ) (hT : 0 < T), T ≤ τ ∧
      ∃ (u : timeH1 (CircleHsPi g ι (n : ℝ)) T) (gforce : timeL2 (CircleHsPi g ι (n : ℝ)) T),
        let field := maximalRegularityDuhamelVectorField (I := 𝓘(ℝ, ℝ))
          (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (a := (n : ℝ)) hT 0 gforce
        u = maximalRegularityDuhamelVectorMap (I := 𝓘(ℝ, ℝ))
            (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (a := (n : ℝ)) hT 0 gforce ∧
          (∀ᵐ t ∂(timeMeasure T), field t ∈ {v | ‖J v‖ ≤ R}) ∧
          gforce =ᵐ[timeMeasure T] (fun t => N t (aeSetLift
            (show (0 : CircleHsPi g ι ((n : ℝ) + 2)) ∈ {v | ‖J v‖ ≤ R} by
              simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR.le) field t)) ∧
          u.toFunL2 = (circleHsPiInclusion g ι (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith)).compLpL
            2 (timeMeasure T) field ∧
          timeH1.trace0 _ T u = 0 ∧
          timeH1.timeDeriv _ T u =
            (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
              tensorScaleLaplacian (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ))
                (g := g) (r := 0) (s := 0) (n : ℝ))).compLpL 2 (timeMeasure T) field + gforce ∧
          ‖gforce‖ ≤ R / 4 ∧
          (∀ᵐ t ∂(timeMeasure T),
            ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorScaleLaplacian
              (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (n : ℝ))
                (field t) + gforce t =
              m (alpha t (J (field t))) (Q (f₀ + field t)) + reaction t (J (field t))) := by
  intro m q d Q D J N hsmallA hsmallC
  have hsel := circle_shifted_solution_of_continuous_coefficients
    g n m Q D (Q f₀) d q alpha reaction hR hτ K L M A₀ B₀
    halip haclose hreaction halpha_zero hreaction_zero halpha_cont hreaction_cont
    hsmallA hsmallC
  obtain ⟨T₀, hT₀pos, hTτ, u, F, hu, hstate, hforce, hcons, htrace, hpde, hnorm⟩ := hsel
  refine ⟨T₀, hT₀pos, hTτ, u, F, hu, hstate, hforce, hcons, htrace, hpde, hnorm, ?_⟩
  have hz : (0 : CircleHsPi g ι ((n : ℝ) + 2)) ∈ {v | ‖J v‖ ≤ R} := by
    simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR.le
  let field := maximalRegularityDuhamelVectorField (I := 𝓘(ℝ, ℝ))
    (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (a := (n : ℝ)) hT₀pos 0 F
  have hlift := aeSetLift_coe_ae hz field hstate
  filter_upwards [hforce, hlift] with t ht htval
  change F t = N t (aeSetLift hz field t) at ht
  change (aeSetLift hz field t).val = field t at htval
  dsimp only [N, shiftedRemainder] at ht
  rw [htval] at ht
  rw [ht]
  exact shifted_circle_operator_identity g n hn f₀ (field t)
    (alpha t (J (field t))) (reaction t (J (field t)))

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end
end
end


section
noncomputable section
open scoped NNReal

namespace DifferentialGeometry.Analysis.Parabolic

private def extendClosedBall
    {X Y : Type*} [SeminormedAddCommGroup X] {R : ℝ} (hR : 0 ≤ R)
    (N : ℝ → Metric.closedBall (0 : X) R → Y) (t : ℝ) (x : X) : Y := by
  classical
  exact if hx : x ∈ Metric.closedBall (0 : X) R then N t ⟨x, hx⟩
    else N t ⟨0, Metric.mem_closedBall_self hR⟩

private theorem extendClosedBall_apply
    {X Y : Type*} [SeminormedAddCommGroup X] {R : ℝ} (hR : 0 ≤ R)
    (N : ℝ → Metric.closedBall (0 : X) R → Y) (t : ℝ) (x : X)
    (hx : x ∈ Metric.closedBall (0 : X) R) :
    extendClosedBall hR N t x = N t ⟨x, hx⟩ := by
  simp only [extendClosedBall, dite_eq_left hx]

private theorem extendClosedBall_bounds
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) (hrR : r ≤ R)
    (N : ℝ → Metric.closedBall (0 : X) R → Y) (C : ℝ≥0)
    (hN : LipschitzWith C (fun p : ℝ × Metric.closedBall (0 : X) R => N p.1 p.2)) :
    (∀ t ∈ Set.Icc (0 : ℝ) r, ∀ z, ‖z‖ ≤ r → ∀ w, ‖w‖ ≤ r →
      ‖extendClosedBall hR N t z - extendClosedBall hR N t w‖ ≤ (C : ℝ) * ‖z - w‖) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) r, ∀ z, ‖z‖ ≤ r →
      ‖extendClosedBall hR N t z - N 0 ⟨0, Metric.mem_closedBall_self hR⟩‖ ≤ (C : ℝ) * r) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) r,
      ‖extendClosedBall hR N t 0‖ ≤ ‖N 0 ⟨0, Metric.mem_closedBall_self hR⟩‖ + (C : ℝ) * R) ∧
    Continuous (fun p : Set.Icc (0 : ℝ) r × Metric.closedBall (0 : X) r =>
      extendClosedBall hR N p.1 p.2) := by
  have hin (z : X) (hz : ‖z‖ ≤ r) : z ∈ Metric.closedBall (0 : X) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz.trans hrR
  have hdiff (t : ℝ) (z w : X) (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
      ‖extendClosedBall hR N t z - extendClosedBall hR N t w‖ ≤ (C : ℝ) * ‖z - w‖ := by
    rw [extendClosedBall_apply hR N t z (hin z hz), extendClosedBall_apply hR N t w (hin w hw)]
    simpa only [Prod.dist_eq, dist_self, Subtype.dist_eq, max_eq_right dist_nonneg, dist_eq_norm, max_eq_right (norm_nonneg (z-w))] using
      hN.dist_le_mul (t, ⟨z, hin z hz⟩) (t, ⟨w, hin w hw⟩)
  have hbase (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) r) (z : X) (hz : ‖z‖ ≤ r) :
      ‖extendClosedBall hR N t z - N 0 ⟨0, Metric.mem_closedBall_self hR⟩‖ ≤ (C : ℝ) * r := by
    rw [extendClosedBall_apply hR N t z (hin z hz)]
    have h := hN.dist_le_mul (t, ⟨z, hin z hz⟩) (0, ⟨0, Metric.mem_closedBall_self hR⟩)
    change dist (N t ⟨z, hin z hz⟩) (N 0 ⟨0, Metric.mem_closedBall_self hR⟩) ≤ (C : ℝ) * max (dist t 0) (dist z 0) at h
    rw [dist_eq_norm, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1, dist_zero_right] at h
    exact (show ‖N t ⟨z, hin z hz⟩ - N 0 ⟨0, Metric.mem_closedBall_self hR⟩‖ ≤ _ from h).trans
      (mul_le_mul_of_nonneg_left (max_le ht.2 hz) C.coe_nonneg)
  refine ⟨fun t _ z hz w hw => hdiff t z w hz hw, hbase, ?_, ?_⟩
  · intro t ht
    have hz := hbase t ht 0 (by simpa using hr)
    exact (norm_le_norm_sub_add _ _).trans
      (by linarith only [hz, mul_le_mul_of_nonneg_left hrR C.coe_nonneg])
  · let f : Set.Icc (0 : ℝ) r × Metric.closedBall (0 : X) r →
        ℝ × Metric.closedBall (0 : X) R := fun p =>
      (p.1, ⟨p.2, Metric.closedBall_subset_closedBall hrR p.2.2⟩)
    have hf : Continuous f := continuous_subtype_val.fst'.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    apply (hN.continuous.comp hf).congr
    intro p
    exact (extendClosedBall_apply hR N p.1 p.2 _).symm

end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic

private theorem exists_small_coefficient_radius
    {R : ℝ} (hR : 0 < R) (A C : ℝ≥0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ r ≤ 1 ∧ (A : ℝ) * r ≤ 1 / 16 ∧ (C : ℝ) * r ≤ 1 / 16 := by
  let r := min R (min 1 (1 / (16 * ((A : ℝ) + (C : ℝ) + 1))))
  have hden : 0 < 16 * ((A : ℝ) + (C : ℝ) + 1) := by positivity
  have hr : 0 < r := lt_min hR (lt_min zero_lt_one (one_div_pos.mpr hden))
  have hrR : r ≤ R := min_le_left _ _
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrd : r ≤ 1 / (16 * ((A : ℝ) + (C : ℝ) + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hAr : (A : ℝ) * r ≤ 1 / 16 := by
    have h := (le_div_iff₀ hden).mp hrd
    nlinarith [mul_nonneg C.coe_nonneg hr.le]
  have hCr : (C : ℝ) * r ≤ 1 / 16 := by
    have h := (le_div_iff₀ hden).mp hrd
    nlinarith [mul_nonneg A.coe_nonneg hr.le]
  exact ⟨r, hr, hrR, hr1, hAr, hCr⟩

end DifferentialGeometry.Analysis.Parabolic

end
end

noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
variable {ι : Type*} [Fintype ι]

private theorem circle_shifted_solution_with_radius_le_of_lipschitz_coefficients
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (hn : Module.finrank ℝ ℝ / 2 + 1 ≤ n)
    (f₀ : CircleHsPi g ι ((n : ℝ) + 2))
    {R : ℝ} (hR : 0 < R) {ρ : ℝ} (hρ : 0 < ρ)
    (alpha₀ : ℝ → Metric.closedBall (0 : CircleHsPi g ι ((n : ℝ) + 1)) R → CircleHs g (n : ℝ))
    (reaction₀ : ℝ → Metric.closedBall (0 : CircleHsPi g ι ((n : ℝ) + 1)) R → CircleHsPi g ι (n : ℝ))
    (Cα CB : ℝ≥0)
    (hα : LipschitzWith Cα (fun p : ℝ × Metric.closedBall
      (0 : CircleHsPi g ι ((n : ℝ) + 1)) R => alpha₀ p.1 p.2))
    (hB : LipschitzWith CB (fun p : ℝ × Metric.closedBall
      (0 : CircleHsPi g ι ((n : ℝ) + 1)) R => reaction₀ p.1 p.2))
    (hzero : alpha₀ 0 ⟨0, Metric.mem_closedBall_self hR.le⟩ =
      ccTensorToHs g 0 (n : ℝ) (scalarCc g (AddCircle.laplacianPrincipalCoefficient g))) :
    let alpha := extendClosedBall hR.le alpha₀
    let reaction := extendClosedBall hR.le reaction₀
    let m := coordinateMultiplication (ι := ι) (scalarHsMul g n hn)
    let q := ccTensorToHs g 0 (n : ℝ) (scalarCc g (AddCircle.laplacianPrincipalCoefficient g))
    let d := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      appHs g 0 0 n (scalarCc g (AddCircle.laplacianDriftCoefficient g)))
    let Q := AddCircle.parameterSecondDerivativeHsPi (ι := ι) g n
    let D := AddCircle.parameterDerivativeHsPi (ι := ι) g n
    let J := circleHsPiInclusion g ι (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith)
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ R ∧ r ≤ 1 ∧ r ≤ ρ ∧
    ∃ (T : ℝ) (hT : 0 < T), T ≤ r ∧
      let N := shiftedRemainder m Q J D (Q f₀) d q alpha reaction r
      ∃ (u : timeH1 (CircleHsPi g ι (n : ℝ)) T) (gforce : timeL2 (CircleHsPi g ι (n : ℝ)) T),
        let field := maximalRegularityDuhamelVectorField (I := 𝓘(ℝ, ℝ))
          (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (a := (n : ℝ)) hT 0 gforce
        u = maximalRegularityDuhamelVectorMap (I := 𝓘(ℝ, ℝ))
            (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (a := (n : ℝ)) hT 0 gforce ∧
          (∀ᵐ t ∂(timeMeasure T), field t ∈ {v | ‖J v‖ ≤ r}) ∧
          gforce =ᵐ[timeMeasure T] (fun t => N t (aeSetLift
            (show (0 : CircleHsPi g ι ((n : ℝ) + 2)) ∈ {v | ‖J v‖ ≤ r} by
              simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hr.le) field t)) ∧
          u.toFunL2 = (circleHsPiInclusion g ι (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith)).compLpL
            2 (timeMeasure T) field ∧
          timeH1.trace0 _ T u = 0 ∧
          timeH1.timeDeriv _ T u =
            (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
              tensorScaleLaplacian (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ))
                (g := g) (r := 0) (s := 0) (n : ℝ))).compLpL 2 (timeMeasure T) field + gforce ∧
          ‖gforce‖ ≤ r / 4 ∧
          (∀ᵐ t ∂(timeMeasure T),
            ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorScaleLaplacian
              (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (n : ℝ))
                (field t) + gforce t =
              m (alpha t (J (field t))) (Q (f₀ + field t)) + reaction t (J (field t))) := by
  intro alpha reaction m q d Q D J
  let A : ℝ≥0 := ‖m‖₊ * Cα * ‖Q‖₊
  obtain ⟨r, hr, hrmin, hr1, hsmall, _⟩ :=
    exists_small_coefficient_radius (lt_min hR hρ) A A
  have hrR : r ≤ R := hrmin.trans (min_le_left _ _)
  have hrρ : r ≤ ρ := hrmin.trans (min_le_right _ _)
  obtain ⟨halip, haclose, hazero, hacont⟩ :=
    extendClosedBall_bounds hR.le hr.le hrR alpha₀ Cα hα
  obtain ⟨hblip, _, hbzero, hbcont⟩ :=
    extendClosedBall_bounds hR.le hr.le hrR reaction₀ CB hB
  let A₀ : ℝ≥0 := ‖alpha₀ 0 ⟨0, Metric.mem_closedBall_self hR.le⟩‖₊ + Cα * ⟨R, hR.le⟩
  let B₀ : ℝ≥0 := ‖reaction₀ 0 ⟨0, Metric.mem_closedBall_self hR.le⟩‖₊ + CB * ⟨R, hR.le⟩
  have haclose' : ∀ t ∈ Icc (0 : ℝ) r, ∀ z, ‖z‖ ≤ r →
      ‖alpha t z - q‖ ≤ (Cα : ℝ) * r := by
    simpa only [hzero] using haclose
  have hs : (‖m‖ * Cα * ‖Q‖) * r ≤ 1 / 16 := hsmall
  refine ⟨r, hr, hrR, hr1, hrρ, ?_⟩
  exact circle_shifted_solution_of_coefficient_bounds g n hn f₀ alpha reaction hr hr
    Cα Cα CB A₀ B₀ halip haclose' hblip hazero hbzero hacont hbcont hs hs

private theorem circle_shifted_solution_of_lipschitz_coefficients
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (hn : Module.finrank ℝ ℝ / 2 + 1 ≤ n)
    (f₀ : CircleHsPi g ι ((n : ℝ) + 2))
    {R : ℝ} (hR : 0 < R)
    (alpha₀ : ℝ → Metric.closedBall (0 : CircleHsPi g ι ((n : ℝ) + 1)) R → CircleHs g (n : ℝ))
    (reaction₀ : ℝ → Metric.closedBall (0 : CircleHsPi g ι ((n : ℝ) + 1)) R → CircleHsPi g ι (n : ℝ))
    (Cα CB : ℝ≥0)
    (hα : LipschitzWith Cα (fun p : ℝ × Metric.closedBall
      (0 : CircleHsPi g ι ((n : ℝ) + 1)) R => alpha₀ p.1 p.2))
    (hB : LipschitzWith CB (fun p : ℝ × Metric.closedBall
      (0 : CircleHsPi g ι ((n : ℝ) + 1)) R => reaction₀ p.1 p.2))
    (hzero : alpha₀ 0 ⟨0, Metric.mem_closedBall_self hR.le⟩ =
      ccTensorToHs g 0 (n : ℝ) (scalarCc g (AddCircle.laplacianPrincipalCoefficient g))) :
    let alpha := extendClosedBall hR.le alpha₀
    let reaction := extendClosedBall hR.le reaction₀
    let m := coordinateMultiplication (ι := ι) (scalarHsMul g n hn)
    let q := ccTensorToHs g 0 (n : ℝ) (scalarCc g (AddCircle.laplacianPrincipalCoefficient g))
    let d := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      appHs g 0 0 n (scalarCc g (AddCircle.laplacianDriftCoefficient g)))
    let Q := AddCircle.parameterSecondDerivativeHsPi (ι := ι) g n
    let D := AddCircle.parameterDerivativeHsPi (ι := ι) g n
    let J := circleHsPiInclusion g ι (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith)
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ R ∧ r ≤ 1 ∧
    ∃ (T : ℝ) (hT : 0 < T), T ≤ r ∧
      let N := shiftedRemainder m Q J D (Q f₀) d q alpha reaction r
      ∃ (u : timeH1 (CircleHsPi g ι (n : ℝ)) T) (gforce : timeL2 (CircleHsPi g ι (n : ℝ)) T),
        let field := maximalRegularityDuhamelVectorField (I := 𝓘(ℝ, ℝ))
          (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (a := (n : ℝ)) hT 0 gforce
        u = maximalRegularityDuhamelVectorMap (I := 𝓘(ℝ, ℝ))
            (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (a := (n : ℝ)) hT 0 gforce ∧
          (∀ᵐ t ∂(timeMeasure T), field t ∈ {v | ‖J v‖ ≤ r}) ∧
          gforce =ᵐ[timeMeasure T] (fun t => N t (aeSetLift
            (show (0 : CircleHsPi g ι ((n : ℝ) + 2)) ∈ {v | ‖J v‖ ≤ r} by
              simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hr.le) field t)) ∧
          u.toFunL2 = (circleHsPiInclusion g ι (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith)).compLpL
            2 (timeMeasure T) field ∧
          timeH1.trace0 _ T u = 0 ∧
          timeH1.timeDeriv _ T u =
            (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
              tensorScaleLaplacian (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ))
                (g := g) (r := 0) (s := 0) (n : ℝ))).compLpL 2 (timeMeasure T) field + gforce ∧
          ‖gforce‖ ≤ r / 4 ∧
          (∀ᵐ t ∂(timeMeasure T),
            ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorScaleLaplacian
              (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (n : ℝ))
                (field t) + gforce t =
              m (alpha t (J (field t))) (Q (f₀ + field t)) + reaction t (J (field t))) := by
  intro alpha reaction m q d Q D J
  obtain ⟨r, hr, hrR, hr1, _, hsol⟩ :=
    circle_shifted_solution_with_radius_le_of_lipschitz_coefficients
      g n hn f₀ hR hR alpha₀ reaction₀ Cα CB hα hB hzero
  exact ⟨r, hr, hrR, hr1, hsol⟩

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end

section
noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private def circleHsPiCongr
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (ι : Type*) [Fintype ι] {a b : ℝ} (h : a = b) :
    PiLp 2 (fun _ : ι => TensorHs g 0 0 a) ≃ₗᵢ[ℝ]
      PiLp 2 (fun _ : ι => TensorHs g 0 0 b) :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : ι => tensorHsCongr g 0 0 h)

private theorem circleHsPiCongr_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (ι : Type*) [Fintype ι] {a b : ℝ} (h : a = b)
    (u : PiLp 2 (fun _ : ι => TensorHs g 0 0 a)) (i : ι) :
    circleHsPiCongr g ι h u i = tensorHsCongrL g 0 0 h (u i) := rfl

private theorem circleHsPiCongr_toContinuousLinearMap
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (ι : Type*) [Fintype ι] {a b : ℝ} (h : a = b) :
    (circleHsPiCongr g ι h).toLinearIsometry.toContinuousLinearMap =
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsCongrL g 0 0 h) := by
  ext u i
  rfl

private theorem circleHsPiCongr_norm
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (ι : Type*) [Fintype ι] {a b : ℝ} (h : a = b)
    (u : PiLp 2 (fun _ : ι => TensorHs g 0 0 a)) :
    ‖circleHsPiCongr g ι h u‖ = ‖u‖ :=
  (circleHsPiCongr g ι h).norm_map u

private theorem circleHsPiCongr_inclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (ι : Type*) [Fintype ι] {a b c d : ℝ}
    (hac : a = c) (hbd : b = d) (hab : a ≤ b) (hcd : c ≤ d)
    (u : PiLp 2 (fun _ : ι => TensorHs g 0 0 b)) :
    circleHsPiCongr g ι hac
        ((ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0) hab)) u) =
      ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0) hcd)
          (circleHsPiCongr g ι hbd u) := by
  apply PiLp.ext
  intro i
  exact tensorHsCongr_incl hac hbd hab hcd (u i)


end DifferentialGeometry.Analysis.Parabolic
end
end


noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open TensorHeatEquation TensorSpectral TimeSobolev

private theorem norm_le_on_Icc_of_ae_le
    {X : Type*} [SeminormedAddCommGroup X] {w : ℝ → X} {a b C : ℝ}
    (hab : a ≠ b) (hw : ContinuousOn w (Icc a b))
    (hbound : ∀ᵐ t ∂volume.restrict (Icc a b), ‖w t‖ ≤ C) :
    ∀ t ∈ Icc a b, ‖w t‖ ≤ C := by
  have heq : (fun t => max ‖w t‖ C) =ᵐ[volume.restrict (Icc a b)] fun _ => C := by
    filter_upwards [hbound] with t ht
    exact max_eq_right ht
  have h := Measure.eqOn_Icc_of_ae_eq volume hab heq
    (fun t ht => (hw t ht).norm.max continuousWithinAt_const) continuousOn_const
  intro t ht
  exact (le_max_left ‖w t‖ C).trans_eq (h ht)

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T R : ℝ}

private theorem exists_continuousOn_bounded_intermediate_representative
    (hT : 0 < T)
    (u : timeH1 (PiLp 2 (fun _ : ι => TensorHs (I := I) (M := M) g r s a)) T)
    (v : timeL2 (PiLp 2 (fun _ : ι => TensorHs (I := I) (M := M) g r s (a + 2))) T)
    (hreal : u.toFunL2 = (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith))).compLpL 2 (timeMeasure T) v)
    (hbound : ∀ᵐ t ∂timeMeasure T,
      ‖ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a + 1 ≤ a + 2 by linarith)) (v t)‖ ≤ R)
    (htrace : timeH1.trace0 _ T u = 0) :
    ∃ w : ℝ → PiLp 2 (fun _ : ι => TensorHs (I := I) (M := M) g r s (a + 1)),
      ContinuousOn w (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a ≤ a + 1 by linarith)) (w t) = u.toFun t) ∧
      w =ᵐ[timeMeasure T] (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a + 1 ≤ a + 2 by linarith)) (v t)) ∧
      (∀ t ∈ Icc 0 T, ‖w t‖ ≤ R) ∧ w 0 = 0 := by
  let L := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith))
  have hlink : ∀ᵐ t ∂timeMeasure T, L (v t) = u.toFun t := by
    have ha := L.coeFn_compLpL (p := 2) (μ := timeMeasure T) v
    have hb := coeFn_ofContinuousOn u.continuousOn_toFun
    filter_upwards [ha, hb] with t hta htb
    change (L.compLpL 2 (timeMeasure T) v) t = L (v t) at hta
    change u.toFunL2 t = u.toFun t at htb
    rw [← hreal] at hta
    exact hta.symm.trans htb
  obtain ⟨w, hw, hlo, hhi⟩ := exists_continuousOn_intermediate_representative hT u v hlink
  refine ⟨w, hw, hlo, hhi, ?_, ?_⟩
  · apply norm_le_on_Icc_of_ae_le (ne_of_lt hT) hw
    filter_upwards [hbound, hhi] with t ht heq
    rwa [heq]
  · apply PiLp.ext
    intro i
    apply tensorHsInclusion_injective (show a ≤ a + 1 by linarith)
    have hu0 : u.toFun 0 = 0 := by
      simpa only [timeH1.toFun_zero, timeH1.trace0_apply] using htrace
    have h := congrArg (fun z => z i) (hlo 0 ⟨le_rfl, hT.le⟩)
    simpa only [hu0, ContinuousLinearMap.piLpMap_apply, PiLp.zero_apply, map_zero] using h

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end


noncomputable section
open MeasureTheory Set Filter
open scoped Manifold NNReal
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩
private local instance scalarTensorHsNormedSpace
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (a : ℝ) :
    NormedSpace ℝ (TensorHs g 0 0 a) := inferInstance
variable {ι : Type*} [Fintype ι]
private local instance vectorTensorHsNormedSpace
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (a : ℝ) :
    NormedSpace ℝ (PiLp 2 (fun _ : ι => TensorHs g 0 0 a)) := inferInstance

theorem exists_shifted_circle_solution_of_coefficient_bounds
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (hn : 1 ≤ n)
    (f₀ : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 2)))
    (alpha : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1)) →
      TensorHs g 0 0 (n : ℝ))
    (reaction : ℝ → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1)) →
      PiLp 2 (fun _ : ι => TensorHs g 0 0 (n : ℝ)))
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) (K L M A₀ B₀ : ℝ≥0)
    (halip : ∀ t ∈ Icc (0 : ℝ) τ, ∀ z, ‖z‖ ≤ R → ∀ w, ‖w‖ ≤ R →
      ‖alpha t z - alpha t w‖ ≤ (L : ℝ) * ‖z - w‖)
    (haclose : ∀ t ∈ Icc (0 : ℝ) τ, ∀ z, ‖z‖ ≤ R →
      ‖alpha t z - ccTensorToHs g 0 (n : ℝ)
        (scalarCc g (AddCircle.laplacianPrincipalCoefficient g))‖ ≤ (K : ℝ) * R)
    (hreaction : ∀ t ∈ Icc (0 : ℝ) τ, ∀ z, ‖z‖ ≤ R → ∀ w, ‖w‖ ≤ R →
      ‖reaction t z - reaction t w‖ ≤ (M : ℝ) * ‖z - w‖)
    (halpha_zero : ∀ t ∈ Icc (0 : ℝ) τ, ‖alpha t 0‖ ≤ A₀)
    (hreaction_zero : ∀ t ∈ Icc (0 : ℝ) τ, ‖reaction t 0‖ ≤ B₀)
    (halpha_cont : Continuous (fun p : Icc (0 : ℝ) τ ×
      Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1))) R => alpha p.1 p.2))
    (hreaction_cont : Continuous (fun p : Icc (0 : ℝ) τ ×
      Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1))) R => reaction p.1 p.2)) :
    let m₀ : TensorHs g 0 0 (n : ℝ) →L[ℝ] TensorHs g 0 0 (n : ℝ) →L[ℝ]
        TensorHs g 0 0 (n : ℝ) := scalarHsMul g n (by simpa using hn)
    let m : TensorHs g 0 0 (n : ℝ) →L[ℝ]
        PiLp 2 (fun _ : ι => TensorHs g 0 0 (n : ℝ)) →L[ℝ]
          PiLp 2 (fun _ : ι => TensorHs g 0 0 (n : ℝ)) :=
      (ContinuousLinearMap.piLpMapL (ι := ι) 2).comp
        (ContinuousLinearMap.pi (fun _ : ι => m₀))
    let q := ccTensorToHs g 0 (n : ℝ) (scalarCc g (AddCircle.laplacianPrincipalCoefficient g))
    let d := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      appHs g 0 0 n (scalarCc g (AddCircle.laplacianDriftCoefficient g)))
    let D := AddCircle.parameterDerivativeHsPi (ι := ι) g n
    let Q := AddCircle.parameterSecondDerivativeHsPi (ι := ι) g n
    let J : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 2)) →L[ℝ]
        PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1)) :=
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := 0) (s := 0) (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith))
    (‖m‖ * K * ‖Q‖) * R ≤ 1 / 16 →
    (‖m‖ * L * ‖Q‖) * R ≤ 1 / 16 →
    ∃ (T : ℝ) (hT : 0 < T), T ≤ τ ∧
      ∃ (u : timeH1 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (n : ℝ))) T)
        (gforce : timeL2 (PiLp 2 (fun _ : ι => TensorHs g 0 0 (n : ℝ))) T),
        let field := maximalRegularityDuhamelVectorField (I := 𝓘(ℝ, ℝ))
          (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (a := (n : ℝ)) hT 0 gforce
        u = maximalRegularityDuhamelVectorMap (I := 𝓘(ℝ, ℝ))
            (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (a := (n : ℝ)) hT 0 gforce ∧
          (∀ᵐ t ∂(timeMeasure T), field t ∈ {v | ‖J v‖ ≤ R}) ∧
          u.toFunL2 = (ContinuousLinearMap.piLpMap
            (E := fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 2))
            (F := fun _ : ι => TensorHs g 0 0 (n : ℝ)) 2 (fun _ : ι => tensorHsInclusion
            (g := g) (r := 0) (s := 0) (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith))).compLpL
            2 (timeMeasure T) field ∧
          timeH1.trace0 _ T u = 0 ∧
          timeH1.timeDeriv _ T u =
            (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
              tensorScaleLaplacian (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ))
                (g := g) (r := 0) (s := 0) (n : ℝ))).compLpL 2 (timeMeasure T) field + gforce ∧
          ‖gforce‖ ≤ R / 4 ∧
          (∀ᵐ t ∂(timeMeasure T), gforce t =
            m (alpha t (J (field t)) - q) (Q (field t)) +
              m (alpha t (J (field t))) (Q f₀) + reaction t (J (field t)) -
              d (D (J (field t)))) ∧
          (∀ᵐ t ∂(timeMeasure T),
            ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorScaleLaplacian
              (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (n : ℝ))
                (field t) + gforce t =
              ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
                m₀ (alpha t (J (field t)))) (Q (f₀ + field t)) +
                  reaction t (J (field t))) := by
  intro m₀ m q d D Q J hsmallA hsmallC
  have hAlg : Module.finrank ℝ ℝ / 2 + 1 ≤ n := by simpa using hn
  have hsol :=
    circle_shifted_solution_of_coefficient_bounds (ι := ι) g n hAlg f₀ alpha reaction
      hR hτ K L M A₀ B₀ halip haclose hreaction halpha_zero hreaction_zero
      halpha_cont hreaction_cont hsmallA hsmallC
  obtain ⟨T, hT, hTτ, u, F, hu, hstate, hforce, hcons, htrace, hpde, hnorm, hpoint⟩ := hsol
  refine ⟨T, hT, hTτ, u, F, hu, hstate, hcons, htrace, hpde, hnorm, ?_, hpoint⟩
  let field := maximalRegularityDuhamelVectorField (I := 𝓘(ℝ, ℝ))
    (M := AddCircle (1 : ℝ)) (g := g) (r := 0) (s := 0) (a := (n : ℝ)) hT 0 F
  have hz : (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 2))) ∈
      {v | ‖J v‖ ≤ R} := by
    simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR.le
  have hlift := aeSetLift_coe_ae hz field hstate
  filter_upwards [hforce, hlift] with t ht hval
  change (aeSetLift hz field t).val = field t at hval
  change F t = m (alpha t (J (aeSetLift hz field t).val) - q)
      (Q (aeSetLift hz field t).val) + m (alpha t (J (aeSetLift hz field t).val)) (Q f₀) +
      reaction t (J (aeSetLift hz field t).val) - d (D (J (aeSetLift hz field t).val)) at ht
  rw [hval] at ht
  exact ht

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Existence/AddCircleShiftedCoefficients.lean ======
