-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/HamiltonGramReaction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/CurvatureBlock.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/TriangularJets.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/FullyPulledDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/HeatCommutator.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/PEvolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/MEvolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/BlockEvolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/BlockReaction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/PreSquareEvolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/ExactBlockEvolution.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.HamiltonHarnack.BlockAlgebra
import Submission.DG.Geometry.Curvature.Algebraic.Tensor
import Submission.DG.Geometry.Curvature.Algebraic.TensorMetric
import Submission.DG.Geometry.Curvature.Bounds.RicciOperatorNorm
import Submission.DG.Geometry.Metric.TensorInner.Fiber.MetricData
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
import Submission.DG.Tensor.RSTensor.Algebra.Product
import Submission.DG.Tensor.Multilinear.Bundle.Basis
import Submission.DG.Geometry.Flow.RicciFlow.HamiltonHarnack.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Submission.DG.Geometry.Curvature.Metric.Defs
import Submission.DG.Geometry.Operator.Laplacian.Rough
import Submission.DG.Geometry.Metric.TensorInner.Cotangent.InverseMetric
import Submission.DG.Geometry.Curvature.Bochner.Tensor.Norm.Product
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricDeriv
import Submission.DG.Geometry.Connection.MetricCompatibility.Tensor.Metric
import Submission.DG.Geometry.Connection.TensorNabla.Naturality.SlotPermutation
import Submission.DG.Geometry.Connection.TensorNabla.Connection.OneJet
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization
import Submission.DG.Geometry.Connection.TensorNabla.Iterated.Linearity
import Submission.DG.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ProductLeibniz
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.Isometry
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.UhlenbeckReduction
import Submission.DG.Geometry.Operator.Laplacian.TensorInner

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/HamiltonGramReaction.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Spectral

open scoped BigOperators

private theorem swap_sum {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (f : α → β → R) : (∑ a, ∑ b, f a b) = ∑ b, ∑ a, f a b := by
  exact @Finset.sum_comm β R α _ Finset.univ Finset.univ f

private theorem swap_first3 {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    (f : ι → ι → ι → R) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ a, ∑ b, ∑ c, f b a c := by
  calc
    _ = ∑ b, ∑ a, ∑ c, f a b c := swap_sum (fun a b => ∑ c, f a b c)
    _ = ∑ a, ∑ b, ∑ c, f b a c := by
      rfl

private theorem sum_congr3 {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    {f g : ι → ι → ι → R} (h : ∀ a b c, f a b c = g a b c) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ a, ∑ b, ∑ c, g a b c := by
  refine Finset.sum_congr rfl (fun a _ => ?_)
  refine Finset.sum_congr rfl (fun b _ => ?_)
  refine Finset.sum_congr rfl (fun c _ => h a b c)

private theorem const_mul_sum2 {ι R : Type*} [Fintype ι] [Ring R]
    (k : R) (f : ι → ι → R) :
    (∑ a, ∑ b, k * f a b) = k * (∑ a, ∑ b, f a b) := by
  calc
    _ = ∑ a, k * (∑ b, f a b) := by
      refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum (Finset.univ) _ _).symm
    _ = k * (∑ a, ∑ b, f a b) := by rw [Finset.mul_sum]

private theorem neg_sum3 {ι R : Type*} [Fintype ι] [Ring R]
    (f : ι → ι → ι → R) :
    (∑ a, ∑ b, ∑ c, -f a b c) = -(∑ a, ∑ b, ∑ c, f a b c) := by
  simp only [Finset.sum_neg_distrib]

private theorem sum_congr5 {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    {f g : ι → ι → ι → ι → ι → R}
    (h : ∀ a b c d e, f a b c d e = g a b c d e) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, g a b c d e := by
  refine Finset.sum_congr rfl (fun a _ => ?_)
  refine Finset.sum_congr rfl (fun b _ => ?_)
  refine Finset.sum_congr rfl (fun c _ => ?_)
  refine Finset.sum_congr rfl (fun d _ => ?_)
  refine Finset.sum_congr rfl (fun e _ => h a b c d e)

private theorem neg_sum1 {ι R : Type*} [Fintype ι] [Ring R]
    (f : ι → R) : (∑ a, -f a) = -(∑ a, f a) := by
  simp only [Finset.sum_neg_distrib]

private theorem neg_sum5 {ι R : Type*} [Fintype ι] [Ring R]
    (f : ι → ι → ι → ι → ι → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, -f a b c d e) =
      -(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) := by
  simp only [Finset.sum_neg_distrib]

private theorem reaction_reduce {κ : Type*} [Fintype κ]
    (A C : κ → κ → Real) (hC : ∀ r s, C s r = -C r s) :
    (∑ r, ∑ s, (A r s - A s r - 2 * C r s) ^ 2) =
      2 * (∑ r, ∑ s, A r s ^ 2) -
        2 * (∑ r, ∑ s, A r s * A s r) +
        4 * (∑ r, ∑ s, C r s ^ 2) -
        8 * (∑ r, ∑ s, A r s * C r s) := by
  have hAsq : (∑ r, ∑ s, (A s r) ^ 2) = ∑ r, ∑ s, (A r s) ^ 2 := by
    simpa using (swap_sum (fun r s => (A s r) ^ 2))
  have hACswap : (∑ r, ∑ s, A s r * C r s) =
      -(∑ r, ∑ s, A r s * C r s) := by
    calc
      _ = ∑ s, ∑ r, A r s * C s r := by
        rfl
      _ = ∑ s, ∑ r, -(A r s * C r s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hC r s]
        ring
      _ = -(∑ r, ∑ s, A r s * C r s) := by
        simp only [Finset.sum_neg_distrib]
        congr 1
        simpa using (swap_sum (fun r s => A r s * C r s)).symm
  have h4c : (∑ r, ∑ s, 4 * C r s ^ 2) =
      4 * (∑ r, ∑ s, C r s ^ 2) := const_mul_sum2 4 _
  have h2aa : (∑ r, ∑ s, 2 * (A r s * A s r)) =
      2 * (∑ r, ∑ s, A r s * A s r) := const_mul_sum2 2 _
  have h4ac : (∑ r, ∑ s, 4 * (A r s * C r s)) =
      4 * (∑ r, ∑ s, A r s * C r s) := const_mul_sum2 4 _
  have h4swap : (∑ r, ∑ s, 4 * (A s r * C r s)) =
      4 * (∑ r, ∑ s, A s r * C r s) := const_mul_sum2 4 _
  have hsq (r s : κ) :
      (A r s - A s r - 2 * C r s) ^ 2 =
        A r s ^ 2 + A s r ^ 2 + 4 * C r s ^ 2 -
          2 * (A r s * A s r) - 4 * (A r s * C r s) +
          4 * (A s r * C r s) := by ring
  calc
    _ = (∑ r, ∑ s, A r s ^ 2) + (∑ r, ∑ s, A s r ^ 2) +
          (∑ r, ∑ s, 4 * C r s ^ 2) -
          (∑ r, ∑ s, 2 * (A r s * A s r)) -
          (∑ r, ∑ s, 4 * (A r s * C r s)) +
          (∑ r, ∑ s, 4 * (A s r * C r s)) := by
      simp_rw [hsq]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = 2 * (∑ r, ∑ s, A r s ^ 2) -
          2 * (∑ r, ∑ s, A r s * A s r) +
          4 * (∑ r, ∑ s, C r s ^ 2) -
          8 * (∑ r, ∑ s, A r s * C r s) := by
      rw [h4c, h2aa, h4ac, h4swap, hAsq, hACswap]
      ring

private theorem move3 {α β γ R : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid R]
    (f : α → β → γ → R) : (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  calc
    _ = ∑ b, ∑ a, ∑ c, f a b c := swap_sum (fun a b => ∑ c, f a b c)
    _ = ∑ b, ∑ c, ∑ a, f a b c := by
      refine Finset.sum_congr rfl fun b _ => swap_sum _

private theorem move4 {α β γ δ R : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid R] (f : α → β → γ → δ → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  calc
    _ = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := swap_sum (fun a b => ∑ c, ∑ d, f a b c d)
    _ = ∑ b, ∑ c, ∑ a, ∑ d, f a b c d := by
      refine Finset.sum_congr rfl fun b _ => swap_sum (fun a c => ∑ d, f a b c d)
    _ = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => swap_sum _

private theorem move5 {α β γ δ ε R : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] [AddCommMonoid R] (f : α → β → γ → δ → ε → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, f a b c d e := by
  calc
    _ = ∑ b, ∑ a, ∑ c, ∑ d, ∑ e, f a b c d e := swap_sum (fun a b => ∑ c, ∑ d, ∑ e, f a b c d e)
    _ = ∑ b, ∑ c, ∑ a, ∑ d, ∑ e, f a b c d e := by
      refine Finset.sum_congr rfl fun b _ => swap_sum (fun a c => ∑ d, ∑ e, f a b c d e)
    _ = ∑ b, ∑ c, ∑ d, ∑ a, ∑ e, f a b c d e := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => swap_sum _
    _ = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, f a b c d e := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun d _ => swap_sum _

private theorem move6 {α β γ δ ε ζ R : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] [Fintype ζ] [AddCommMonoid R] (f : α → β → γ → δ → ε → ζ → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ z, f a b c d e z) =
      ∑ b, ∑ c, ∑ d, ∑ e, ∑ z, ∑ a, f a b c d e z := by
  calc
    _ = ∑ b, ∑ a, ∑ c, ∑ d, ∑ e, ∑ z, f a b c d e z := swap_sum (fun a b => ∑ c, ∑ d, ∑ e, ∑ z, f a b c d e z)
    _ = ∑ b, ∑ c, ∑ a, ∑ d, ∑ e, ∑ z, f a b c d e z := by
      refine Finset.sum_congr rfl fun b _ => swap_sum (fun a c => ∑ d, ∑ e, ∑ z, f a b c d e z)
    _ = ∑ b, ∑ c, ∑ d, ∑ a, ∑ e, ∑ z, f a b c d e z := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => swap_sum _
    _ = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, ∑ z, f a b c d e z := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun d _ => swap_sum _
    _ = ∑ b, ∑ c, ∑ d, ∑ e, ∑ z, ∑ a, f a b c d e z := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun e _ => swap_sum _

private theorem move7 {α β γ δ ε ζ η R : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] [Fintype ζ] [Fintype η] [AddCommMonoid R]
    (f : α → β → γ → δ → ε → ζ → η → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ z, ∑ q, f a b c d e z q) =
      ∑ b, ∑ c, ∑ d, ∑ e, ∑ z, ∑ q, ∑ a, f a b c d e z q := by
  calc
    _ = ∑ b, ∑ a, ∑ c, ∑ d, ∑ e, ∑ z, ∑ q, f a b c d e z q := swap_sum (fun a b => ∑ c, ∑ d, ∑ e, ∑ z, ∑ q, f a b c d e z q)
    _ = ∑ b, ∑ c, ∑ a, ∑ d, ∑ e, ∑ z, ∑ q, f a b c d e z q := by
      refine Finset.sum_congr rfl fun b _ => swap_sum (fun a c => ∑ d, ∑ e, ∑ z, ∑ q, f a b c d e z q)
    _ = ∑ b, ∑ c, ∑ d, ∑ a, ∑ e, ∑ z, ∑ q, f a b c d e z q := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => swap_sum _
    _ = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, ∑ z, ∑ q, f a b c d e z q := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun d _ => swap_sum _
    _ = ∑ b, ∑ c, ∑ d, ∑ e, ∑ z, ∑ a, ∑ q, f a b c d e z q := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun e _ => swap_sum _
    _ = ∑ b, ∑ c, ∑ d, ∑ e, ∑ z, ∑ q, ∑ a, f a b c d e z q := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun e _ => ?_
      refine Finset.sum_congr rfl fun z _ => swap_sum _

private theorem move8 {α β γ δ ε ζ η θ R : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] [Fintype ζ] [Fintype η] [Fintype θ] [AddCommMonoid R]
    (f : α → β → γ → δ → ε → ζ → η → θ → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ z, ∑ q, ∑ p, f a b c d e z q p) =
      ∑ b, ∑ c, ∑ d, ∑ e, ∑ z, ∑ q, ∑ p, ∑ a, f a b c d e z q p := by
  calc
    _ = ∑ b, ∑ a, ∑ c, ∑ d, ∑ e, ∑ z, ∑ q, ∑ p, f a b c d e z q p := swap_sum (fun a b => ∑ c, ∑ d, ∑ e, ∑ z, ∑ q, ∑ p, f a b c d e z q p)
    _ = ∑ b, ∑ c, ∑ a, ∑ d, ∑ e, ∑ z, ∑ q, ∑ p, f a b c d e z q p := by
      refine Finset.sum_congr rfl fun b _ => swap_sum (fun a c => ∑ d, ∑ e, ∑ z, ∑ q, ∑ p, f a b c d e z q p)
    _ = ∑ b, ∑ c, ∑ d, ∑ a, ∑ e, ∑ z, ∑ q, ∑ p, f a b c d e z q p := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => swap_sum _
    _ = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, ∑ z, ∑ q, ∑ p, f a b c d e z q p := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun d _ => swap_sum _
    _ = ∑ b, ∑ c, ∑ d, ∑ e, ∑ z, ∑ a, ∑ q, ∑ p, f a b c d e z q p := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun e _ => swap_sum _
    _ = ∑ b, ∑ c, ∑ d, ∑ e, ∑ z, ∑ q, ∑ a, ∑ p, f a b c d e z q p := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun e _ => ?_
      refine Finset.sum_congr rfl fun z _ => swap_sum _
    _ = ∑ b, ∑ c, ∑ d, ∑ e, ∑ z, ∑ q, ∑ p, ∑ a, f a b c d e z q p := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun e _ => ?_
      refine Finset.sum_congr rfl fun z _ => ?_
      refine Finset.sum_congr rfl fun q _ => swap_sum _

private theorem reorder6_rs {ι κ R : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid R]
    (f : κ → κ → ι → ι → ι → ι → R) :
    (∑ r, ∑ s, ∑ a, ∑ b, ∑ c, ∑ d, f r s a b c d) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ r, ∑ s, f r s a b c d := by
  calc
    _ = ∑ s, ∑ a, ∑ b, ∑ c, ∑ d, ∑ r, f r s a b c d := move6 _
    _ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ r, ∑ s, f r s a b c d :=
      move6 (fun s a b c d r => f r s a b c d)

private theorem reorder7_rs {ι κ R : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid R]
    (f : κ → κ → ι → ι → ι → ι → ι → R) :
    (∑ r, ∑ s, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f r s a b c d e) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, f r s a b c d e := by
  calc
    _ = ∑ s, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, f r s a b c d e := move7 _
    _ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s, f r s a b c d e :=
      move7 (fun s a b c d e r => f r s a b c d e)

private theorem reorder8_rs {ι κ R : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid R]
    (f : κ → κ → ι → ι → ι → ι → ι → ι → R) :
    (∑ r, ∑ s, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ p, f r s a b c d e p) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ p, ∑ r, ∑ s, f r s a b c d e p := by
  calc
    _ = ∑ s, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ p, ∑ r, f r s a b c d e p := move8 _
    _ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ p, ∑ r, ∑ s, f r s a b c d e p :=
      move8 (fun s a b c d e p r => f r s a b c d e p)

private theorem reorder5_perm {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    (f : ι → ι → ι → ι → ι → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f c a e b d := by
  calc
    _ = ∑ b, ∑ a, ∑ c, ∑ d, ∑ e, f a b c d e :=
      swap_sum (fun a b => ∑ c, ∑ d, ∑ e, f a b c d e)
    _ = ∑ b, ∑ c, ∑ a, ∑ d, ∑ e, f a b c d e := by
      refine Finset.sum_congr rfl fun b _ => swap_sum (fun a c => ∑ d, ∑ e, f a b c d e)
    _ = ∑ b, ∑ c, ∑ d, ∑ a, ∑ e, f a b c d e := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => swap_sum _
    _ = ∑ b, ∑ d, ∑ c, ∑ a, ∑ e, f a b c d e := by
      refine Finset.sum_congr rfl fun b _ => swap_sum (fun c d => ∑ a, ∑ e, f a b c d e)
    _ = ∑ b, ∑ d, ∑ a, ∑ c, ∑ e, f a b c d e := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun d _ => swap_sum _
    _ = ∑ b, ∑ d, ∑ a, ∑ e, ∑ c, f a b c d e := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun a _ => swap_sum _
    _ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f c a e b d := by
      rfl

private theorem swap23_6 {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    (f : ι → ι → ι → ι → ι → ι → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ k, f a b c d e k) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ k, f a c b d e k := by
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ d, ∑ e, ∑ k, f a b c d e k := by
      refine Finset.sum_congr rfl fun a _ => swap_sum (fun b c => ∑ d, ∑ e, ∑ k, f a b c d e k)
    _ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ k, f a c b d e k := by
      rfl

theorem hamiltonGram_reaction_eq_hamiltonReactionPolynomial
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real)
    (hY : ∀ r a b, Y r a b = -Y r b a)
    (hU : ∀ a b, U a b = -U b a) :
    hamiltonGramReaction Y X U W =
      hamiltonReactionPolynomial (hamiltonGramK Y) (hamiltonGramP Y X)
        (hamiltonGramM X) U W := by
  classical
  let A : κ → κ → Real := fun r s => ∑ a, ∑ c, Y r a c * X s c * W a
  let C : κ → κ → Real := fun r s => ∑ a, ∑ b, ∑ c,
    Y r a c * Y s b c * U a b
  have hCswap (r s : κ) : C s r = -C r s := by
    unfold C
    calc
      (∑ a, ∑ b, ∑ c, Y s a c * Y r b c * U a b) =
          ∑ a, ∑ b, ∑ c, Y s b c * Y r a c * U b a := by
        exact swap_first3 (fun a b c => Y s a c * Y r b c * U a b)
      _ = -(∑ a, ∑ b, ∑ c, Y r a c * Y s b c * U a b) := by
        calc
          _ = ∑ a, ∑ b, ∑ c,
              -(Y r a c * Y s b c * U a b) := by
            apply sum_congr3
            intro a b c
            rw [hU b a]
            ring
          _ = _ := neg_sum3 _
  have hrewrite : hamiltonGramReaction Y X U W =
      ∑ r, ∑ s, (A r s - A s r - 2 * C r s) ^ 2 := by
    rfl
  rw [hrewrite]
  rw [reaction_reduce A C hCswap]
  have hA2 :
      (∑ r, ∑ s, A r s ^ 2) =
        ∑ a, ∑ b, ∑ c, ∑ d,
          (∑ r, Y r a c * Y r b d) *
            (∑ s, X s c * X s d) * W a * W b := by
    have hp (r s : κ) : A r s ^ 2 =
        ∑ a, ∑ b, ∑ c, ∑ d,
          Y r a c * X s c * W a *
            (Y r b d * X s d * W b) := by
      unfold A
      rw [pow_two, Fintype.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fintype.sum_mul_sum]
    simp_rw [hp]
    rw [reorder6_rs]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    calc
      _ = ∑ r, ∑ s,
          (Y r a c * Y r b d) * (X s c * X s d) * W a * W b := by
        refine Finset.sum_congr rfl fun r _ => ?_
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
      _ = ((∑ r, Y r a c * Y r b d) * ∑ s, X s c * X s d) * W a * W b := by
        calc
          _ = (∑ r, ∑ s,
              (W a * W b) * ((Y r a c * Y r b d) * (X s c * X s d))) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            refine Finset.sum_congr rfl fun s _ => ?_
            ring
          _ = (W a * W b) *
              (∑ r, ∑ s, (Y r a c * Y r b d) * (X s c * X s d)) :=
            const_mul_sum2 (W a * W b) _
          _ = ((∑ r, Y r a c * Y r b d) * ∑ s, X s c * X s d) * W a * W b := by
            rw [← Fintype.sum_mul_sum]
            ring
  have hAA :
      (∑ r, ∑ s, A r s * A s r) =
        ∑ a, ∑ b, ∑ c, ∑ d,
          (∑ r, Y r a c * X r d) *
            (∑ s, Y s b d * X s c) * W a * W b := by
    have hp (r s : κ) : A r s * A s r =
        ∑ a, ∑ b, ∑ c, ∑ d,
          Y r a c * X s c * W a *
            (Y s b d * X r d * W b) := by
      unfold A
      rw [Fintype.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fintype.sum_mul_sum]
    simp_rw [hp]
    rw [reorder6_rs]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    calc
      _ = ∑ r, ∑ s,
          (W a * W b) * ((Y r a c * X r d) * (Y s b d * X s c)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
      _ = (W a * W b) *
          (∑ r, ∑ s, (Y r a c * X r d) * (Y s b d * X s c)) :=
        const_mul_sum2 (W a * W b) _
      _ = ((∑ r, Y r a c * X r d) * ∑ s, Y s b d * X s c) * W a * W b := by
        rw [← Fintype.sum_mul_sum]
        ring
  have hC2 :
      (∑ r, ∑ s, C r s ^ 2) =
        ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
          (∑ r, Y r a e * Y r b f) *
            (∑ s, Y s c e * Y s d f) * U a c * U b d := by
    have hp (r s : κ) : C r s ^ 2 =
        ∑ a, ∑ d, ∑ b, ∑ e, ∑ c, ∑ f,
          Y r a c * Y s b c * U a b *
            (Y r d f * Y s e f * U d e) := by
      unfold C
      rw [pow_two, Fintype.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fintype.sum_mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Fintype.sum_mul_sum]
    simp_rw [hp]
    rw [reorder8_rs]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun f _ => ?_
    calc
      _ = ∑ r, ∑ s,
          (U a c * U b d) * ((Y r a e * Y r b f) * (Y s c e * Y s d f)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
      _ = (U a c * U b d) *
          (∑ r, ∑ s, (Y r a e * Y r b f) * (Y s c e * Y s d f)) :=
        const_mul_sum2 (U a c * U b d) _
      _ = ((∑ r, Y r a e * Y r b f) * ∑ s, Y s c e * Y s d f) * U a c * U b d := by
        rw [← Fintype.sum_mul_sum]
        ring
  have hAC :
      (∑ r, ∑ s, A r s * C r s) =
        -(∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
          (∑ r, Y r a d * Y r c e) *
            (∑ s, Y s d b * X s e) * U a b * W c) := by
    have hp (r s : κ) : A r s * C r s =
        ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
          Y r a c * X s c * W a *
            (Y r b e * Y s d e * U b d) := by
      unfold A C
      rw [Fintype.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hp]
    rw [reorder7_rs]
    let Fsource : ι → ι → ι → ι → ι → Real := fun a b c d e =>
      (∑ r, Y r a c * Y r b e) * (∑ s, X s c * Y s d e) * U b d * W a
    have hfactor :
        (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ r, ∑ s,
          Y r a c * X s c * W a * (Y r b e * Y s d e * U b d)) =
          ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, Fsource a b c d e := by
      apply sum_congr5
      intro a b c d e
      calc
        _ = (W a * U b d) *
            (∑ r, ∑ s, (Y r a c * Y r b e) * (X s c * Y s d e)) := by
          calc
            _ = ∑ r, ∑ s,
                (W a * U b d) * ((Y r a c * Y r b e) * (X s c * Y s d e)) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              refine Finset.sum_congr rfl fun s _ => ?_
              ring
            _ = _ := const_mul_sum2 (W a * U b d) _
        _ = (W a * U b d) *
            ((∑ r, Y r a c * Y r b e) * (∑ s, X s c * Y s d e)) := by
          rw [← Fintype.sum_mul_sum]
        _ = Fsource a b c d e := by
          dsimp [Fsource]
          ring
    rw [hfactor, reorder5_perm]
    rw [← neg_sum5 (fun a b c d e =>
      ((∑ r, Y r a d * Y r c e) * (∑ s, Y s d b * X s e) * U a b * W c))]
    apply sum_congr5
    intro a b c d e
    have hr : (∑ r, Y r c e * Y r a d) =
        ∑ r, Y r a d * Y r c e := by
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    have hs : (∑ s, X s e * Y s b d) =
        -(∑ s, Y s d b * X s e) := by
      calc
        _ = ∑ s, -(Y s d b * X s e) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hY s b d]
          ring
        _ = _ := neg_sum1 _
    dsimp [Fsource]
    rw [hr, hs]
    ring
  have hC2' :
      (∑ r, ∑ s, C r s ^ 2) =
        ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
          (∑ r, Y r a e * Y r c f) *
            (∑ s, Y s b e * Y s d f) * U a b * U c d := by
    calc
      _ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
          (∑ r, Y r a e * Y r b f) *
            (∑ s, Y s c e * Y s d f) * U a c * U b d := hC2
      _ = _ := by
        symm
        exact swap23_6 (fun a b c d e f =>
          (∑ r, Y r a e * Y r c f) *
            (∑ s, Y s b e * Y s d f) * U a b * U c d)
  unfold hamiltonReactionPolynomial hamiltonGramK hamiltonGramP hamiltonGramM
  rw [hA2, hAA, hC2', hAC]
  ring

theorem hamiltonReactionPolynomial_nonneg_of_gram
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real)
    (hY : ∀ r a b, Y r a b = -Y r b a)
    (hU : ∀ a b, U a b = -U b a) :
    0 ≤ hamiltonReactionPolynomial (hamiltonGramK Y) (hamiltonGramP Y X)
      (hamiltonGramM X) U W := by
  rw [← hamiltonGram_reaction_eq_hamiltonReactionPolynomial Y X U W hY hU]
  exact hamiltonGram_reaction_nonneg Y X U W

theorem hamiltonQuadraticForm_add_hamiltonReactionPolynomial_nonneg_of_gram
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real)
    (hY : ∀ r a b, Y r a b = -Y r b a)
    (hU : ∀ a b, U a b = -U b a) :
    0 ≤ hamiltonQuadraticForm (hamiltonGramK Y) (hamiltonGramP Y X)
      (hamiltonGramM X) U W +
      hamiltonReactionPolynomial (hamiltonGramK Y) (hamiltonGramP Y X)
        (hamiltonGramM X) U W := by
  rw [← hamiltonGram_quadratic_eq_hamiltonQuadraticForm Y X U W,
    ← hamiltonGram_reaction_eq_hamiltonReactionPolynomial Y X U W hY hU]
  exact hamiltonGram_reaction_tangent_nonneg Y X U W

end DifferentialGeometry.Analysis.Spectral
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/HamiltonGramReaction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/CurvatureBlock.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

noncomputable local instance harnackTwoFormFiniteDimensional (x : M) :
    FiniteDimensional Real
      (HamiltonHarnackTwoForm (TangentSpace I x)) := by
  let _ : FiniteDimensional Real
      (ContinuousMultilinearMap Real
        (fun _ : Fin 2 ↦ TangentSpace I x) Real) :=
    DifferentialGeometry.Tensor.Multilinear.continuousMultilinearMap_finiteDimensional 2
  exact FiniteDimensional.of_injective
    ContinuousAlternatingMap.toContinuousMultilinearMapLinear
    ContinuousAlternatingMap.toContinuousMultilinearMap_injective

namespace HamiltonHarnackTwoForm

noncomputable def toTensor0S {x : M}
    (U : HamiltonHarnackTwoForm (TangentSpace I x)) :
    Tensor0SSpace 2 I x :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).symm
    U.toContinuousMultilinearMap

omit [FiniteDimensional Real E] in
@[simp]
theorem toTensor0S_apply {x : M}
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (v : Fin 2 → TangentSpace I x) :
    U.toTensor0S v = U v :=
  rfl

omit [FiniteDimensional Real E] in
@[simp]
theorem toTensor0S_add {x : M}
    (U V : HamiltonHarnackTwoForm (TangentSpace I x)) :
    (U + V).toTensor0S = U.toTensor0S + V.toTensor0S := by
  apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).injective
  ext v
  rfl

omit [FiniteDimensional Real E] in
@[simp]
theorem toTensor0S_smul {x : M} (c : Real)
    (U : HamiltonHarnackTwoForm (TangentSpace I x)) :
    (c • U).toTensor0S = c • U.toTensor0S := by
  apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).injective
  ext v
  rfl

omit [FiniteDimensional Real E] in
noncomputable def ofTensor0S {x : M}
    (U : Tensor0SSpace (I := I) 2 x)
    (hU : ∀ X Y : TangentSpace I x, U ![X, Y] = -U ![Y, X]) :
    HamiltonHarnackTwoForm (TangentSpace I x) := by
  refine ContinuousAlternatingMap.mk
    ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x) U) ?_
  intro v i j hv hij
  change U v = 0
  have hvslots : v = ![v 0, v 1] := by
    funext a
    fin_cases a <;> rfl
  rw [hvslots]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · have heq : v 0 = v 1 := hv
    rw [heq]
    have hskew := hU (v 1) (v 1)
    linarith
  · have heq : v 0 = v 1 := hv.symm
    rw [heq]
    have hskew := hU (v 1) (v 1)
    linarith
  · exact (hij rfl).elim

omit [FiniteDimensional Real E] in
@[simp] theorem toTensor0S_ofTensor0S {x : M}
    (U : Tensor0SSpace (I := I) 2 x)
    (hU : ∀ X Y : TangentSpace I x, U ![X, Y] = -U ![Y, X]) :
    (ofTensor0S (I := I) U hU).toTensor0S = U := by
  apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).injective
  rfl

omit [FiniteDimensional Real E] in
theorem toTensor0S_injective {x : M} :
    Function.Injective
      (toTensor0S (I := I) (M := M) (x := x)) := by
  intro U V h
  apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  exact (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).symm.injective h

def component {Idx : Type*} {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (a b : Idx) : Real :=
  component0S (I := I) basis U.toTensor0S ![a, b]

omit [FiniteDimensional Real E] in
theorem component_skew {Idx : Type*} {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (a b : Idx) :
    component (I := I) basis U a b = -component (I := I) basis U b a := by
  unfold component
  simp only [component0S_apply, toTensor0S_apply]
  have hswap := U.map_swap (v := ![basis b, basis a]) (i := (0 : Fin 2))
    (j := (1 : Fin 2)) (by decide)
  have hslots :
      ![basis b, basis a] ∘ (Equiv.swap (0 : Fin 2) 1) =
        ![basis a, basis b] := by
    funext i
    fin_cases i <;> rfl
  rw [hslots] at hswap
  have hab : (fun i => basis (![a, b] i)) = ![basis a, basis b] := by
    funext i
    fin_cases i <;> rfl
  have hba : (fun i => basis (![b, a] i)) = ![basis b, basis a] := by
    funext i
    fin_cases i <;> rfl
  rw [hab, hba]
  exact hswap

def rawInner (g : SmoothRiemannianMetric I M) {x : M}
    (U V : HamiltonHarnackTwoForm (TangentSpace I x)) : Real :=
  inner0S (I := I) g x 2 U.toTensor0S V.toTensor0S

def inner (g : SmoothRiemannianMetric I M) {x : M}
    (U V : HamiltonHarnackTwoForm (TangentSpace I x)) : Real :=
  (2 : Real)⁻¹ * rawInner g U V

def rawNormSq (g : SmoothRiemannianMetric I M) {x : M}
    (U : HamiltonHarnackTwoForm (TangentSpace I x)) : Real :=
  normSq0S (I := I) g x 2 U.toTensor0S

def normSq (g : SmoothRiemannianMetric I M) {x : M}
    (U : HamiltonHarnackTwoForm (TangentSpace I x)) : Real :=
  inner g U U

theorem rawInner_self (g : SmoothRiemannianMetric I M) {x : M}
    (U : HamiltonHarnackTwoForm (TangentSpace I x)) :
    rawInner g U U = rawNormSq g U :=
  rfl

theorem normSq_eq_half_rawNormSq (g : SmoothRiemannianMetric I M) {x : M}
    (U : HamiltonHarnackTwoForm (TangentSpace I x)) :
    normSq g U = (2 : Real)⁻¹ * rawNormSq g U :=
  rfl

theorem rawNormSq_eq_two_mul_normSq (g : SmoothRiemannianMetric I M) {x : M}
    (U : HamiltonHarnackTwoForm (TangentSpace I x)) :
    rawNormSq g U = 2 * normSq g U := by
  rw [normSq_eq_half_rawNormSq]
  ring

theorem inner_comm (g : SmoothRiemannianMetric I M) {x : M}
    (U V : HamiltonHarnackTwoForm (TangentSpace I x)) :
    inner g U V = inner g V U := by
  unfold inner rawInner
  rw [_root_.DifferentialGeometry.Tensor0SBundle.inner0S_comm]

noncomputable def metricData (g : SmoothRiemannianMetric I M) (x : M) :
    MetricFiberData (HamiltonHarnackTwoForm (TangentSpace I x)) := by
  let flat : HamiltonHarnackTwoForm (TangentSpace I x) →ₗ[Real]
      Module.Dual Real (HamiltonHarnackTwoForm (TangentSpace I x)) :=
    { toFun := fun U =>
        { toFun := fun V => inner g U V
          map_add' := by
            intro V W
            simp only [inner, rawInner, toTensor0S_add, inner0S_add_right]
            ring
          map_smul' := by
            intro c V
            change inner g U (c • V) = c • inner g U V
            simp only [inner, rawInner, toTensor0S_smul,
              _root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_right, smul_eq_mul]
            ring }
      map_add' := by
        intro U V
        ext W
        change inner g (U + V) W = inner g U W + inner g V W
        simp only [inner, rawInner, toTensor0S_add, inner0S_add_left]
        ring
      map_smul' := by
        intro c U
        ext V
        change inner g (c • U) V = c • inner g U V
        simp only [inner, rawInner, toTensor0S_smul,
          _root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_left, smul_eq_mul]
        ring }
  refine MetricFiberData.ofFlat flat ?_ ?_ ?_
  · intro U V hUV
    have hsub : flat (U - V) = 0 := by
      rw [map_sub, hUV, sub_self]
    have hzero : inner g (U - V) (U - V) = 0 := by
      change flat (U - V) (U - V) = 0
      rw [hsub]
      rfl
    have htensor : (U - V).toTensor0S = 0 := by
      apply ((tensor0SMetricData (I := I) g x 2).inner_self_eq_zero_iff _).mp
      change rawInner g (U - V) (U - V) = 0
      unfold inner at hzero
      linarith
    have huv : U - V = 0 := by
      apply toTensor0S_injective (I := I) (M := M)
      rw [htensor]
      rfl
    exact sub_eq_zero.mp huv
  · intro U V
    exact inner_comm g U V
  · intro U
    change 0 ≤ inner g U U
    unfold inner rawInner
    rw [show inner0S (I := I) g x 2 U.toTensor0S U.toTensor0S =
      normSq0S (I := I) g x 2 U.toTensor0S from rfl]
    exact mul_nonneg (by norm_num) (normSq0S_nonneg (I := I) g x 2 U.toTensor0S)

theorem metricData_inner (g : SmoothRiemannianMetric I M) (x : M)
    (U V : HamiltonHarnackTwoForm (TangentSpace I x)) :
    (metricData g x).inner U V = inner g U V :=
  rfl

end HamiltonHarnackTwoForm

def curvatureSlotSwap : Equiv.Perm (Fin 4) :=
  Equiv.swap 2 3

@[simp]
theorem curvatureSlotSwap_zero : curvatureSlotSwap 0 = 0 := by
  decide

@[simp]
theorem curvatureSlotSwap_one : curvatureSlotSwap 1 = 1 := by
  decide

@[simp]
theorem curvatureSlotSwap_two : curvatureSlotSwap 2 = 3 := by
  decide

@[simp]
theorem curvatureSlotSwap_three : curvatureSlotSwap 3 = 2 := by
  decide

def curvatureBlock {x : M}
    (g : SmoothRiemannianMetric I M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (U V : HamiltonHarnackTwoForm (TangentSpace I x)) : Real :=
  inner0S (I := I) g x 4
    ((A : Tensor0SSpace 4 I x).domDomCongr curvatureSlotSwap)
    (U.toTensor0S.product V.toTensor0S)

def hamiltonQuadraticAt {x : M}
    (g : SmoothRiemannianMetric I M)
    (R : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (P : Tensor0SSpace 3 I x) (Mbar : Tensor0SSpace 2 I x)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) : Real :=
  curvatureBlock g R U U +
    2 * inner0S (I := I) g x 3 P (U.toTensor0S.product W) +
    inner0S (I := I) g x 2 Mbar (W.product W)

theorem curvatureBlock_eq_sum {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (g : SmoothRiemannianMetric I M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (U V : HamiltonHarnackTwoForm (TangentSpace I x))
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Idx))) :
    curvatureBlock g A U V =
      ∑ slots : Fin 4 → Idx,
        tensor04StandardAt (I := I) (M := M)
            (A : Tensor04At (I := I) (M := M) x)
            (basis (slots 0)) (basis (slots 1))
            (basis (slots 3)) (basis (slots 2)) *
          (U (vec2 (I := I) (basis (slots 0)) (basis (slots 1))) *
            V (vec2 (I := I) (basis (slots 2)) (basis (slots 3)))) := by
  rw [curvatureBlock,
    DifferentialGeometry.Tensor0SBundle.inner0S_identity_eq_sum (I := I) g x 4 basis hinv]
  apply Finset.sum_congr rfl
  intro slots _
  rw [component0S_apply, component0S_apply,
    Tensor0SSpace.domDomCongr_apply, Tensor0SSpace.product_apply]
  congr 1
  · change (A : Tensor04At (I := I) (M := M) x)
      (fun i => basis (slots (curvatureSlotSwap i))) = _
    congr 1
    funext i
    fin_cases i <;> simp [vec4]
  · congr 1
    · rw [HamiltonHarnackTwoForm.toTensor0S_apply]
      congr 1
      funext i
      fin_cases i <;> simp [vec2]
    · rw [HamiltonHarnackTwoForm.toTensor0S_apply]
      congr 1
      funext i
      fin_cases i <;> simp [vec2]

omit [FiniteDimensional Real E] in
private theorem curvatureKernel_finAddFlip {x : M}
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    (((A : Tensor0SSpace 4 I x).domDomCongr curvatureSlotSwap).domDomCongr
        (finAddFlip (m := 2) (n := 2))) =
      (A : Tensor0SSpace 4 I x).domDomCongr curvatureSlotSwap := by
  ext v
  rw [Tensor0SSpace.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply]
  have hleft :
      (fun i => v ((finAddFlip (m := 2) (n := 2)) (curvatureSlotSwap i))) =
        vec4 (I := I) (v 2) (v 3) (v 1) (v 0) := by
    funext i
    fin_cases i <;> rfl
  have hright :
      (fun i => v (curvatureSlotSwap i)) =
        vec4 (I := I) (v 0) (v 1) (v 3) (v 2) := by
    funext i
    fin_cases i <;> rfl
  rw [hleft, hright]
  have hA := mem_algebraicCurvatureTensorSubmodule.mp A.2
  calc
    tensor04StandardAt (I := I) (M := M)
        (A : Tensor04At (I := I) (M := M) x)
        (v 2) (v 3) (v 1) (v 0) =
      -tensor04StandardAt (I := I) (M := M)
        (A : Tensor04At (I := I) (M := M) x)
        (v 3) (v 2) (v 1) (v 0) := hA.anti_first _ _ _ _
    _ = tensor04StandardAt (I := I) (M := M)
        (A : Tensor04At (I := I) (M := M) x)
        (v 3) (v 2) (v 0) (v 1) := (hA.anti_last _ _ _ _).symm
    _ = tensor04StandardAt (I := I) (M := M)
        (A : Tensor04At (I := I) (M := M) x)
        (v 0) (v 1) (v 3) (v 2) := (hA.pair_swap _ _ _ _).symm

omit [FiniteDimensional Real E] in
private theorem product_finAddFlip {x : M}
    (U V : HamiltonHarnackTwoForm (TangentSpace I x)) :
    (U.toTensor0S.product V.toTensor0S).domDomCongr
        (finAddFlip (m := 2) (n := 2)) =
      V.toTensor0S.product U.toTensor0S := by
  ext v
  rw [Tensor0SSpace.domDomCongr_apply,
    Tensor0SSpace.product_apply, Tensor0SSpace.product_apply]
  rw [HamiltonHarnackTwoForm.toTensor0S_apply,
    HamiltonHarnackTwoForm.toTensor0S_apply,
    HamiltonHarnackTwoForm.toTensor0S_apply,
    HamiltonHarnackTwoForm.toTensor0S_apply]
  have hleft0 :
      (fun i => v ((finAddFlip (m := 2) (n := 2)) i)) ∘ Fin.castAdd 2 =
        vec2 (I := I) (v 2) (v 3) := by
    funext i
    fin_cases i <;> rfl
  have hleft1 :
      (fun i => v ((finAddFlip (m := 2) (n := 2)) i)) ∘ Fin.natAdd 2 =
        vec2 (I := I) (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  have hright0 : v ∘ Fin.castAdd 2 = vec2 (I := I) (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  have hright1 : v ∘ Fin.natAdd 2 = vec2 (I := I) (v 2) (v 3) := by
    funext i
    fin_cases i <;> rfl
  rw [hleft0, hleft1, hright0, hright1, mul_comm]

theorem curvatureBlock_comm {x : M}
    (g : SmoothRiemannianMetric I M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (U V : HamiltonHarnackTwoForm (TangentSpace I x)) :
    curvatureBlock g A U V = curvatureBlock g A V U := by
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := I) g x
  have hinv := metricInverseInBasis_of_orthonormal (I := I) g basis hON
  have h := DifferentialGeometry.Tensor0SBundle.inner0S_domDomCongr (I := I) g x basis hinv
    (finAddFlip (m := 2) (n := 2))
    ((A : Tensor0SSpace 4 I x).domDomCongr curvatureSlotSwap)
    (U.toTensor0S.product V.toTensor0S)
  rw [curvatureKernel_finAddFlip, product_finAddFlip] at h
  exact h.symm

omit [FiniteDimensional Real E] in
private theorem product_add_right {x : M}
    (U V W : HamiltonHarnackTwoForm (TangentSpace I x)) :
    U.toTensor0S.product (V + W).toTensor0S =
      U.toTensor0S.product V.toTensor0S +
        U.toTensor0S.product W.toTensor0S := by
  ext v
  simp only [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.product_apply,
    HamiltonHarnackTwoForm.toTensor0S_add, Tensor0SSpace.add_apply]
  ring

omit [FiniteDimensional Real E] in
private theorem product_add_left {x : M}
    (U V W : HamiltonHarnackTwoForm (TangentSpace I x)) :
    (U + V).toTensor0S.product W.toTensor0S =
      U.toTensor0S.product W.toTensor0S +
        V.toTensor0S.product W.toTensor0S := by
  ext v
  simp only [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.product_apply,
    HamiltonHarnackTwoForm.toTensor0S_add, Tensor0SSpace.add_apply]
  ring

omit [FiniteDimensional Real E] in
private theorem product_smul_right {x : M} (c : Real)
    (U V : HamiltonHarnackTwoForm (TangentSpace I x)) :
    U.toTensor0S.product (c • V).toTensor0S =
      c • (U.toTensor0S.product V.toTensor0S) := by
  ext v
  simp only [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.product_apply,
    HamiltonHarnackTwoForm.toTensor0S_smul, Tensor0SSpace.smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional Real E] in
private theorem product_smul_left {x : M} (c : Real)
    (U V : HamiltonHarnackTwoForm (TangentSpace I x)) :
    (c • U).toTensor0S.product V.toTensor0S =
      c • (U.toTensor0S.product V.toTensor0S) := by
  ext v
  simp only [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.product_apply,
    HamiltonHarnackTwoForm.toTensor0S_smul, Tensor0SSpace.smul_apply, smul_eq_mul]
  ring

private theorem curvatureBlock_add_right {x : M}
    (g : SmoothRiemannianMetric I M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (U V W : HamiltonHarnackTwoForm (TangentSpace I x)) :
    curvatureBlock g A U (V + W) =
      curvatureBlock g A U V + curvatureBlock g A U W := by
  unfold curvatureBlock
  rw [product_add_right, inner0S_add_right]

private theorem curvatureBlock_add_left {x : M}
    (g : SmoothRiemannianMetric I M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (U V W : HamiltonHarnackTwoForm (TangentSpace I x)) :
    curvatureBlock g A (U + V) W =
      curvatureBlock g A U W + curvatureBlock g A V W := by
  unfold curvatureBlock
  rw [product_add_left, inner0S_add_right]

private theorem curvatureBlock_smul_right {x : M}
    (g : SmoothRiemannianMetric I M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (c : Real) (U V : HamiltonHarnackTwoForm (TangentSpace I x)) :
    curvatureBlock g A U (c • V) = c * curvatureBlock g A U V := by
  unfold curvatureBlock
  rw [product_smul_right, _root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_right]

private theorem curvatureBlock_smul_left {x : M}
    (g : SmoothRiemannianMetric I M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (c : Real) (U V : HamiltonHarnackTwoForm (TangentSpace I x)) :
    curvatureBlock g A (c • U) V = c * curvatureBlock g A U V := by
  unfold curvatureBlock
  rw [product_smul_left, _root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_right]

noncomputable def curvatureBlockDual {x : M}
    (g : SmoothRiemannianMetric I M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (U : HamiltonHarnackTwoForm (TangentSpace I x)) :
    Module.Dual Real (HamiltonHarnackTwoForm (TangentSpace I x)) where
  toFun V := (2 : Real)⁻¹ * curvatureBlock g A U V
  map_add' V W := by
    rw [curvatureBlock_add_right]
    ring
  map_smul' c V := by
    rw [curvatureBlock_smul_right]
    simp only [RingHom.id_apply]
    ring

noncomputable def curvatureBlockDualLinear {x : M}
    (g : SmoothRiemannianMetric I M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    HamiltonHarnackTwoForm (TangentSpace I x) →ₗ[Real]
      Module.Dual Real (HamiltonHarnackTwoForm (TangentSpace I x)) where
  toFun U := curvatureBlockDual g A U
  map_add' U V := by
    ext W
    change (2 : Real)⁻¹ * curvatureBlock g A (U + V) W =
      (2 : Real)⁻¹ * curvatureBlock g A U W +
        (2 : Real)⁻¹ * curvatureBlock g A V W
    rw [curvatureBlock_add_left]
    ring
  map_smul' c U := by
    ext V
    change (2 : Real)⁻¹ * curvatureBlock g A (c • U) V =
      c • ((2 : Real)⁻¹ * curvatureBlock g A U V)
    rw [curvatureBlock_smul_left]
    simp only [smul_eq_mul]
    ring

noncomputable def curvatureOperator {x : M}
    (g : SmoothRiemannianMetric I M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    HamiltonHarnackTwoForm (TangentSpace I x) →ₗ[Real]
      HamiltonHarnackTwoForm (TangentSpace I x) :=
  (HamiltonHarnackTwoForm.metricData g x).sharp.toLinearMap.comp
    (curvatureBlockDualLinear g A)

theorem curvatureOperator_inner {x : M}
    (g : SmoothRiemannianMetric I M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (U V : HamiltonHarnackTwoForm (TangentSpace I x)) :
    HamiltonHarnackTwoForm.inner g (curvatureOperator g A U) V =
      (2 : Real)⁻¹ * curvatureBlock g A U V := by
  change (HamiltonHarnackTwoForm.metricData g x).flat
      ((HamiltonHarnackTwoForm.metricData g x).flat.symm
        (curvatureBlockDual g A U)) V = _
  rw [(HamiltonHarnackTwoForm.metricData g x).flat.apply_symm_apply]
  rfl

theorem curvatureOperator_inner_comm {x : M}
    (g : SmoothRiemannianMetric I M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (U V : HamiltonHarnackTwoForm (TangentSpace I x)) :
    HamiltonHarnackTwoForm.inner g (curvatureOperator g A U) V =
      HamiltonHarnackTwoForm.inner g U (curvatureOperator g A V) := by
  calc
    HamiltonHarnackTwoForm.inner g (curvatureOperator g A U) V =
        (2 : Real)⁻¹ * curvatureBlock g A U V :=
      curvatureOperator_inner g A U V
    _ = (2 : Real)⁻¹ * curvatureBlock g A V U := by
      rw [curvatureBlock_comm]
    _ = HamiltonHarnackTwoForm.inner g (curvatureOperator g A V) U :=
      (curvatureOperator_inner g A V U).symm
    _ = HamiltonHarnackTwoForm.inner g U (curvatureOperator g A V) :=
      HamiltonHarnackTwoForm.inner_comm g _ _

theorem curvatureBlock_eq_two_inner_curvatureOperator {x : M}
    (g : SmoothRiemannianMetric I M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (U : HamiltonHarnackTwoForm (TangentSpace I x)) :
    curvatureBlock g A U U =
      2 * HamiltonHarnackTwoForm.inner g (curvatureOperator g A U) U := by
  rw [curvatureOperator_inner]
  ring

noncomputable def metricCurvatureBlock [T2Space M]
    (g : SmoothRiemannianMetric I M) {x : M}
    (U V : HamiltonHarnackTwoForm (TangentSpace I x)) : Real :=
  curvatureBlock g
    (metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x) U V

noncomputable def metricCurvatureOperator [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M) :
    HamiltonHarnackTwoForm (TangentSpace I x) →ₗ[Real]
      HamiltonHarnackTwoForm (TangentSpace I x) :=
  curvatureOperator g
    (metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x)

theorem metricCurvatureBlock_eq_two_inner_metricCurvatureOperator [T2Space M]
    (g : SmoothRiemannianMetric I M) {x : M}
    (U : HamiltonHarnackTwoForm (TangentSpace I x)) :
    metricCurvatureBlock g U U =
      2 * HamiltonHarnackTwoForm.inner g
        (metricCurvatureOperator g x U) U := by
  exact curvatureBlock_eq_two_inner_curvatureOperator g
    (metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x) U

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/CurvatureBlock.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/TriangularJets.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Geometry Geometry.Connection Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorLieDeriv
open scoped Manifold ContDiff BigOperators

variable {Idx : Type*}

def hamiltonTriangularA
    (S : Idx -> Idx -> Real) (W : Idx -> Real)
    (a b c : Idx) : Real :=
  (1 / 2 : Real) * (S a b * W c - S a c * W b)

def hamiltonTestJetDU
    (clock : HarnackClock)
    (Ric h : Idx -> Idx -> Real) (W : Idx -> Real)
    (a b c : Idx) : Real :=
  (1 / 2 : Real) * (Ric a b * W c - Ric a c * W b) +
    (1 / (4 * clock.elapsed) : Real) * (h a b * W c - h a c * W b)

def hamiltonTriangularConnectionU
    (S : Idx -> Idx -> Real) (W : Idx -> Real)
    (DU : Idx -> Idx -> Idx -> Real) (a b c : Idx) : Real :=
  DU a b c - hamiltonTriangularA S W a b c

def hamiltonTriangularConnectionW
    (DW : Idx -> Idx -> Real) (a b : Idx) : Real :=
  DW a b

theorem hamiltonTriangularA_skew
    (S : Idx -> Idx -> Real) (W : Idx -> Real)
    (a b c : Idx) :
    hamiltonTriangularA S W a b c = -hamiltonTriangularA S W a c b := by
  unfold hamiltonTriangularA
  ring

theorem hamiltonTestJetDU_skew
    (clock : HarnackClock)
    (Ric h : Idx -> Idx -> Real) (W : Idx -> Real)
    (a b c : Idx) :
    hamiltonTestJetDU clock Ric h W a b c =
      -hamiltonTestJetDU clock Ric h W a c b := by
  unfold hamiltonTestJetDU
  ring

theorem hamiltonTestJetDU_eq_triangularA
    (clock : HarnackClock)
    (Ric h : Idx -> Idx -> Real) (W : Idx -> Real)
    (a b c : Idx) :
    hamiltonTestJetDU clock Ric h W a b c =
      hamiltonTriangularA
        (fun i j => Ric i j + (1 / (2 * clock.elapsed) : Real) * h i j)
        W a b c := by
  unfold hamiltonTestJetDU hamiltonTriangularA
  field_simp [HarnackClock.elapsed_ne_zero clock]
  ring

theorem hamiltonTriangularConnectionU_zero_of_testJet
    (clock : HarnackClock)
    (Ric h : Idx -> Idx -> Real) (W : Idx -> Real)
    (a b c : Idx) :
    hamiltonTriangularConnectionU
        (fun i j => Ric i j + (1 / (2 * clock.elapsed) : Real) * h i j)
        W (hamiltonTestJetDU clock Ric h W) a b c = 0 := by
  unfold hamiltonTriangularConnectionU
  rw [hamiltonTestJetDU_eq_triangularA]
  ring

theorem hamiltonTriangularConnectionW_zero_of_testJet
    (DW : Idx -> Idx -> Real) (a b : Idx)
    (hDW : DW a b = 0) :
    hamiltonTriangularConnectionW DW a b = 0 := by
  exact hDW

theorem hamiltonTestJetDU_clock_coefficient
    (clock : HarnackClock) :
    (1 / (4 * clock.elapsed) : Real) =
      (1 / 2 : Real) * (1 / (2 * clock.elapsed) : Real) := by
  field_simp [HarnackClock.elapsed_ne_zero clock]
  ring

theorem hamiltonTestJetDU_clock_coefficient_pos
    (clock : HarnackClock) :
    0 < (1 / (4 * clock.elapsed) : Real) := by
  exact one_div_pos.mpr (mul_pos (by norm_num) clock.elapsed_pos)

theorem hamiltonTestJetDU_zero_of_zero_W
    (clock : HarnackClock)
    (Ric h : Idx -> Idx -> Real) (a b c : Idx) :
    hamiltonTestJetDU clock Ric h (fun _ => 0) a b c = 0 := by
  unfold hamiltonTestJetDU
  simp

private theorem hamiltonTriangularA_sq_sum_le
    {Idx : Type*} [Fintype Idx]
    (S : Idx -> Idx -> Real) (W : Idx -> Real) (D : Real)
    (hD : 0 <= D) (hS : forall a b, |S a b| <= D) :
    (∑ e, ∑ a, ∑ b, (hamiltonTriangularA S W e a b) ^ 2) <=
      D ^ 2 * (Fintype.card Idx : Real) ^ 2 *
        (∑ a, (W a) ^ 2) := by
  classical
  have hterm : forall e a b,
      (hamiltonTriangularA S W e a b) ^ 2 <=
        (D ^ 2 / 2) * ((W a) ^ 2 + (W b) ^ 2) := by
    intro e a b
    have hea : (S e a) ^ 2 <= D ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg hD]
      exact hS e a
    have heb : (S e b) ^ 2 <= D ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg hD]
      exact hS e b
    have hwa : 0 <= (W a) ^ 2 := sq_nonneg _
    have hwb : 0 <= (W b) ^ 2 := sq_nonneg _
    have hmulA : (S e a) ^ 2 * (W b) ^ 2 <= D ^ 2 * (W b) ^ 2 :=
      mul_le_mul_of_nonneg_right hea hwb
    have hmulB : (S e b) ^ 2 * (W a) ^ 2 <= D ^ 2 * (W a) ^ 2 :=
      mul_le_mul_of_nonneg_right heb hwa
    unfold hamiltonTriangularA
    nlinarith [sq_nonneg (S e a * W b + S e b * W a)]
  calc
    (∑ e, ∑ a, ∑ b, (hamiltonTriangularA S W e a b) ^ 2) <=
        ∑ e, ∑ a, ∑ b,
          (D ^ 2 / 2) * ((W a) ^ 2 + (W b) ^ 2) := by
      exact Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun b _ => hterm e a b
    _ = D ^ 2 * (Fintype.card Idx : Real) ^ 2 *
        (∑ a, (W a) ^ 2) := by
      have hsum (q : Real) :
          (∑ x, q * (W x) ^ 2) = q * (∑ x, (W x) ^ 2) := by
        rw [Finset.mul_sum]
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have hfirst :
          (∑ x, (Fintype.card Idx : Real) *
              (D ^ 2 / 2 * (W x) ^ 2)) =
            ((Fintype.card Idx : Real) * D ^ 2 / 2) *
              (∑ x, (W x) ^ 2) := by
        calc
          (∑ x, (Fintype.card Idx : Real) *
              (D ^ 2 / 2 * (W x) ^ 2)) =
              ∑ x, ((Fintype.card Idx : Real) * D ^ 2 / 2) *
                (W x) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            ring
          _ = ((Fintype.card Idx : Real) * D ^ 2 / 2) *
              (∑ x, (W x) ^ 2) := hsum _
      have hsecond :
          (∑ x, D ^ 2 / 2 * (W x) ^ 2) =
            (D ^ 2 / 2) * (∑ x, (W x) ^ 2) := by
        exact hsum _
      rw [hfirst, hsecond]
      ring

theorem hamiltonTestJetDU_sq_sum_le
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (clock : HarnackClock) (Ric : Idx -> Idx -> Real)
    (W : Idx -> Real) (B : Real) (hB : 0 <= B)
    (hRic : forall a b, |Ric a b| <= B) :
    (∑ e, ∑ a, ∑ b,
        (hamiltonTestJetDU clock Ric
          (fun i j => if i = j then 1 else 0) W e a b) ^ 2) <=
      (2 * B ^ 2 + 1 / (2 * clock.elapsed ^ 2)) *
        (Fintype.card Idx : Real) ^ 2 *
        (∑ a, (W a) ^ 2) := by
  let S : Idx -> Idx -> Real := fun i j =>
    Ric i j + (1 / (2 * clock.elapsed)) * (if i = j then 1 else 0)
  let D := B + 1 / (2 * clock.elapsed)
  have hclock : 0 <= 1 / (2 * clock.elapsed) :=
    (one_div_pos.mpr (mul_pos (by norm_num) clock.elapsed_pos)).le
  have hD : 0 <= D := add_nonneg hB hclock
  have hS : forall i j, |S i j| <= D := by
    intro i j
    dsimp [S, D]
    calc
      |Ric i j + (1 / (2 * clock.elapsed)) * (if i = j then 1 else 0)| <=
          |Ric i j| + |(1 / (2 * clock.elapsed)) *
            (if i = j then 1 else 0)| := abs_add_le _ _
      _ <= B + 1 / (2 * clock.elapsed) := by
        exact add_le_add (hRic i j) (by
          by_cases hij : i = j
          · rw [ite_eq_left hij, mul_one, abs_of_nonneg hclock]
          · rw [ite_eq_right hij, mul_zero, abs_zero]
            exact hclock)
  have htri := hamiltonTriangularA_sq_sum_le S W D hD hS
  have hrewrite : forall e a b,
      hamiltonTestJetDU clock Ric
          (fun i j => if i = j then 1 else 0) W e a b =
        hamiltonTriangularA S W e a b := by
    intro e a b
    rw [hamiltonTestJetDU_eq_triangularA]
  simp_rw [hrewrite] at ⊢
  calc
    (∑ e, ∑ a, ∑ b, (hamiltonTriangularA S W e a b) ^ 2) <=
        D ^ 2 * (Fintype.card Idx : Real) ^ 2 *
          (∑ a, (W a) ^ 2) := htri
    _ <= (2 * B ^ 2 + 1 / (2 * clock.elapsed ^ 2)) *
        (Fintype.card Idx : Real) ^ 2 *
        (∑ a, (W a) ^ 2) := by
      have hsquares : 0 <= (Fintype.card Idx : Real) ^ 2 *
          (∑ a, (W a) ^ 2) :=
        mul_nonneg (sq_nonneg _)
          (Finset.sum_nonneg fun a _ => sq_nonneg _)
      have hDsq : D ^ 2 <= 2 * B ^ 2 + 1 / (2 * clock.elapsed ^ 2) := by
        have hx :
            2 * (1 / (2 * clock.elapsed)) ^ 2 =
              1 / (2 * clock.elapsed ^ 2) := by
          field_simp [HarnackClock.elapsed_ne_zero clock]
        dsimp [D]
        rw [← hx]
        nlinarith [sq_nonneg (B - 1 / (2 * clock.elapsed))]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hDsq hsquares

private def hamiltonTestUCoordinate
    [Fintype Idx]
    (clock : HarnackClock)
    (Ric h U : Idx -> Idx -> Real) (W : Idx -> Real)
    (D2U : Idx -> Idx -> Idx -> Real)
    (p : Real × (Idx -> Real)) (b c : Idx) : Real :=
  U b c +
    (∑ a : Idx, p.2 a * hamiltonTestJetDU clock Ric h W a b c) +
    (1 / 2 : Real) * (∑ a : Idx, (p.2 a) ^ 2 * D2U a b c) +
    (p.1 - clock.time) * ∑ a : Idx, D2U a b c

private def hamiltonTestWCoordinate
    [Fintype Idx]
    (clock : HarnackClock) (W : Idx -> Real)
    (D2W : Idx -> Idx -> Real)
    (p : Real × (Idx -> Real)) (b : Idx) : Real :=
  W b + (1 / 2 : Real) * (∑ a : Idx, (p.2 a) ^ 2 * D2W a b) +
    (p.1 - clock.time) *
      ((∑ a : Idx, D2W a b) + (1 / clock.elapsed) * W b)

private theorem hamiltonTestUCoordinate_base
    [Fintype Idx]
    (clock : HarnackClock)
    (Ric h U : Idx -> Idx -> Real) (W : Idx -> Real)
    (D2U : Idx -> Idx -> Idx -> Real) (b c : Idx) :
    hamiltonTestUCoordinate clock Ric h U W D2U
      (clock.time, 0) b c = U b c := by
  simp [hamiltonTestUCoordinate]

private theorem hamiltonTestWCoordinate_base
    [Fintype Idx]
    (clock : HarnackClock) (W : Idx -> Real)
    (D2W : Idx -> Idx -> Real) (b : Idx) :
    hamiltonTestWCoordinate clock W D2W (clock.time, 0) b = W b := by
  simp [hamiltonTestWCoordinate]

private theorem hamiltonTestUCoordinate_contDiff
    [Fintype Idx]
    (clock : HarnackClock)
    (Ric h U : Idx -> Idx -> Real) (W : Idx -> Real)
    (D2U : Idx -> Idx -> Idx -> Real) :
    ContDiff Real (∞ : WithTop ℕ∞)
      (fun p => fun b c => hamiltonTestUCoordinate clock Ric h U W D2U p b c) := by
  rw [contDiff_pi]
  intro b
  rw [contDiff_pi]
  intro c
  unfold hamiltonTestUCoordinate
  fun_prop

private theorem hamiltonTestWCoordinate_contDiff
    [Fintype Idx]
    (clock : HarnackClock) (W : Idx -> Real)
    (D2W : Idx -> Idx -> Real) :
    ContDiff Real (∞ : WithTop ℕ∞)
      (fun p => fun b => hamiltonTestWCoordinate clock W D2W p b) := by
  rw [contDiff_pi]
  intro b
  unfold hamiltonTestWCoordinate
  fun_prop

private theorem hamiltonTestUCoordinate_spatial_formula
    [Fintype Idx] [DecidableEq Idx]
    (clock : HarnackClock)
    (Ric h U : Idx -> Idx -> Real) (W : Idx -> Real)
    (D2U : Idx -> Idx -> Idx -> Real) (e b c : Idx) (r : Real) :
    hamiltonTestUCoordinate clock Ric h U W D2U
        (clock.time, fun a => if a = e then r else 0) b c =
      U b c + r * hamiltonTestJetDU clock Ric h W e b c +
        (1 / 2 : Real) * r ^ 2 * D2U e b c := by
  simp [hamiltonTestUCoordinate]
  ring

private theorem hamiltonTestWCoordinate_spatial_formula
    [Fintype Idx] [DecidableEq Idx]
    (clock : HarnackClock) (W : Idx -> Real)
    (D2W : Idx -> Idx -> Real) (e b : Idx) (r : Real) :
    hamiltonTestWCoordinate clock W D2W
        (clock.time, fun a => if a = e then r else 0) b =
      W b + (1 / 2 : Real) * r ^ 2 * D2W e b := by
  simp [hamiltonTestWCoordinate]
  ring

private theorem hamiltonTestUCoordinate_spatial_at
    [Fintype Idx] [DecidableEq Idx]
    (clock : HarnackClock)
    (Ric h U : Idx -> Idx -> Real) (W : Idx -> Real)
    (D2U : Idx -> Idx -> Idx -> Real) (e b c : Idx) (r : Real) :
    HasDerivAt
      (fun s : Real => hamiltonTestUCoordinate clock Ric h U W D2U
        (clock.time, fun a => if a = e then s else 0) b c)
      (hamiltonTestJetDU clock Ric h W e b c + r * D2U e b c) r := by
  have hfun :
      (fun s : Real => hamiltonTestUCoordinate clock Ric h U W D2U
        (clock.time, fun a => if a = e then s else 0) b c) =
      fun s : Real => U b c + s * hamiltonTestJetDU clock Ric h W e b c +
        (1 / 2 : Real) * s ^ 2 * D2U e b c := by
    funext s
    exact hamiltonTestUCoordinate_spatial_formula clock Ric h U W D2U e b c s
  rw [hfun]
  have hid : HasDerivAt (fun s : Real => s) 1 r := hasDerivAt_id r
  have hlin := hid.mul_const (hamiltonTestJetDU clock Ric h W e b c)
  have hquad : HasDerivAt
      (fun s : Real => (1 / 2 : Real) * s ^ 2 * D2U e b c)
      (r * D2U e b c) r := by
    have hraw := (hid.mul hid).const_mul (1 / 2 : Real) |>.mul_const (D2U e b c)
    have hraw' : HasDerivAt
        (fun s : Real => (1 / 2 : Real) * s ^ 2 * D2U e b c)
        ((1 / 2 : Real) * (1 * r + r * 1) * D2U e b c) r :=
      hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp [Pi.mul_apply, pow_two])
    convert hraw' using 1
    ring
  simpa [Pi.add_apply, add_assoc] using
    (hlin.add hquad).const_add (U b c)

private theorem hamiltonTestUCoordinate_spatial
    [Fintype Idx] [DecidableEq Idx]
    (clock : HarnackClock)
    (Ric h U : Idx -> Idx -> Real) (W : Idx -> Real)
    (D2U : Idx -> Idx -> Idx -> Real) (e b c : Idx) :
    HasDerivAt
      (fun r : Real => hamiltonTestUCoordinate clock Ric h U W D2U
        (clock.time, fun a => if a = e then r else 0) b c)
      (hamiltonTestJetDU clock Ric h W e b c) 0 := by
  simpa using hamiltonTestUCoordinate_spatial_at clock Ric h U W D2U e b c 0

private theorem hamiltonTestWCoordinate_spatial_at
    [Fintype Idx] [DecidableEq Idx]
    (clock : HarnackClock) (W : Idx -> Real)
    (D2W : Idx -> Idx -> Real) (e b : Idx) (r : Real) :
    HasDerivAt
      (fun s : Real => hamiltonTestWCoordinate clock W D2W
        (clock.time, fun a => if a = e then s else 0) b)
      (r * D2W e b) r := by
  have hfun :
      (fun s : Real => hamiltonTestWCoordinate clock W D2W
        (clock.time, fun a => if a = e then s else 0) b) =
      fun s : Real => W b + (1 / 2 : Real) * s ^ 2 * D2W e b := by
    funext s
    exact hamiltonTestWCoordinate_spatial_formula clock W D2W e b s
  rw [hfun]
  have hid : HasDerivAt (fun s : Real => s) 1 r := hasDerivAt_id r
  have hquad : HasDerivAt
      (fun s : Real => (1 / 2 : Real) * s ^ 2 * D2W e b)
      (r * D2W e b) r := by
    have hraw := (hid.mul hid).const_mul (1 / 2 : Real) |>.mul_const (D2W e b)
    have hraw' : HasDerivAt
        (fun s : Real => (1 / 2 : Real) * s ^ 2 * D2W e b)
        ((1 / 2 : Real) * (1 * r + r * 1) * D2W e b) r :=
      hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp [Pi.mul_apply, pow_two])
    convert hraw' using 1
    ring
  exact hquad.const_add (W b)

private theorem hamiltonTestWCoordinate_spatial
    [Fintype Idx] [DecidableEq Idx]
    (clock : HarnackClock) (W : Idx -> Real)
    (D2W : Idx -> Idx -> Real) (e b : Idx) :
    HasDerivAt
      (fun r : Real => hamiltonTestWCoordinate clock W D2W
        (clock.time, fun a => if a = e then r else 0) b) 0 0 := by
  simpa using hamiltonTestWCoordinate_spatial_at clock W D2W e b 0

private theorem hamiltonTestUCoordinate_spatialSecond
    (clock : HarnackClock)
    (Ric h : Idx -> Idx -> Real) (W : Idx -> Real)
    (D2U : Idx -> Idx -> Idx -> Real) (e b c : Idx) (r : Real) :
    HasDerivAt
      (fun s : Real => hamiltonTestJetDU clock Ric h W e b c + s * D2U e b c)
      (D2U e b c) r := by
  simpa using (hasDerivAt_id r).mul_const (D2U e b c) |>.const_add
    (hamiltonTestJetDU clock Ric h W e b c)

private theorem hamiltonTestWCoordinate_spatialSecond
    (D2W : Idx -> Idx -> Real) (e b : Idx) (r : Real) :
    HasDerivAt (fun s : Real => s * D2W e b) (D2W e b) r := by
  simpa using (hasDerivAt_id r).mul_const (D2W e b)

private theorem hamiltonTestUCoordinate_time
    [Fintype Idx]
    (clock : HarnackClock)
    (Ric h U : Idx -> Idx -> Real) (W : Idx -> Real)
    (D2U : Idx -> Idx -> Idx -> Real) (b c : Idx) :
    HasDerivAt
      (fun s : Real => hamiltonTestUCoordinate clock Ric h U W D2U (s, 0) b c)
      (∑ a : Idx, D2U a b c) clock.time := by
  have hid : HasDerivAt (fun s : Real => s) 1 clock.time :=
    hasDerivAt_id clock.time
  have hmul := (hid.sub_const clock.time).mul_const (∑ a : Idx, D2U a b c)
  have hderiv := hmul.const_add (U b c)
  simpa only [one_mul] using hderiv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [hamiltonTestUCoordinate])

private theorem hamiltonTestWCoordinate_time
    [Fintype Idx]
    (clock : HarnackClock) (W : Idx -> Real)
    (D2W : Idx -> Idx -> Real) (b : Idx) :
    HasDerivAt
      (fun s : Real => hamiltonTestWCoordinate clock W D2W (s, 0) b)
      ((∑ a : Idx, D2W a b) + (1 / clock.elapsed) * W b) clock.time := by
  have hid : HasDerivAt (fun s : Real => s) 1 clock.time :=
    hasDerivAt_id clock.time
  have hmul := (hid.sub_const clock.time).mul_const
    ((∑ a : Idx, D2W a b) + (1 / clock.elapsed) * W b)
  have hderiv := hmul.const_add (W b)
  simpa only [one_mul] using hderiv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [hamiltonTestWCoordinate])

private def hamiltonTestUCoordinateHeat
    [Fintype Idx]
    (dtU : Idx -> Idx -> Real) (D2U : Idx -> Idx -> Idx -> Real)
    (b c : Idx) : Real :=
  dtU b c - ∑ a : Idx, D2U a b c

private def hamiltonTestWCoordinateHeat
    [Fintype Idx]
    (dtW : Idx -> Real) (D2W : Idx -> Idx -> Real) (b : Idx) : Real :=
  dtW b - ∑ a : Idx, D2W a b

private theorem hamiltonTestUCoordinate_heat
    [Fintype Idx] (D2U : Idx -> Idx -> Idx -> Real) (b c : Idx) :
    hamiltonTestUCoordinateHeat (fun i j => ∑ a : Idx, D2U a i j) D2U b c = 0 := by
  simp [hamiltonTestUCoordinateHeat]

private theorem hamiltonTestWCoordinate_heat
    [Fintype Idx] (clock : HarnackClock) (W : Idx -> Real)
    (D2W : Idx -> Idx -> Real) (b : Idx) :
    hamiltonTestWCoordinateHeat
        (fun i => (∑ a : Idx, D2W a i) + (1 / clock.elapsed) * W i) D2W b =
      (1 / clock.elapsed) * W b := by
  simp [hamiltonTestWCoordinateHeat]

private theorem hamiltonTestUCoordinate_skew
    [Fintype Idx]
    (clock : HarnackClock)
    (Ric h U : Idx -> Idx -> Real) (W : Idx -> Real)
    (D2U : Idx -> Idx -> Idx -> Real)
    (hU : ∀ b c, U b c = -U c b)
    (hD2U : ∀ a b c, D2U a b c = -D2U a c b)
    (p : Real × (Idx -> Real)) (b c : Idx) :
    hamiltonTestUCoordinate clock Ric h U W D2U p b c =
      -hamiltonTestUCoordinate clock Ric h U W D2U p c b := by
  unfold hamiltonTestUCoordinate
  have hsum :
      (∑ a : Idx, p.2 a * hamiltonTestJetDU clock Ric h W a b c) =
        -∑ a : Idx, p.2 a * hamiltonTestJetDU clock Ric h W a c b := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hamiltonTestJetDU_skew clock Ric h W a b c]
    ring
  have hsum2 :
      (∑ a : Idx, (p.2 a) ^ 2 * D2U a b c) =
        -∑ a : Idx, (p.2 a) ^ 2 * D2U a c b := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hD2U]
    ring
  have htrace :
      (∑ a : Idx, D2U a b c) = -∑ a : Idx, D2U a c b := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => hD2U a b c
  rw [hU, hsum, hsum2, htrace]
  ring

private theorem hamilton_coordinate_test_jet_realization_with_spatial_second
    [Fintype Idx] [DecidableEq Idx]
    (clock : HarnackClock)
    (Ric h U : Idx -> Idx -> Real) (W : Idx -> Real)
    (D2U : Idx -> Idx -> Idx -> Real) (D2W : Idx -> Idx -> Real)
    (hU : ∀ b c, U b c = -U c b)
    (hD2U : ∀ a b c, D2U a b c = -D2U a c b) :
    ∃ (u : Real × (Idx -> Real) -> Idx -> Idx -> Real)
      (w : Real × (Idx -> Real) -> Idx -> Real),
      ContDiff Real (∞ : WithTop ℕ∞) (fun p => fun b c => u p b c) ∧
      ContDiff Real (∞ : WithTop ℕ∞) (fun p => fun b => w p b) ∧
      (∀ b c, u (clock.time, 0) b c = U b c) ∧
      (∀ b, w (clock.time, 0) b = W b) ∧
      (∀ e b c,
        HasDerivAt
          (fun r : Real => u (clock.time, fun a => if a = e then r else 0) b c)
          (hamiltonTestJetDU clock Ric h W e b c) 0) ∧
      (∀ e b,
        HasDerivAt
          (fun r : Real => w (clock.time, fun a => if a = e then r else 0) b) 0 0) ∧
      (∀ e b c r,
        HasDerivAt
          (fun s : Real => u (clock.time, fun a => if a = e then s else 0) b c)
          (hamiltonTestJetDU clock Ric h W e b c + r * D2U e b c) r) ∧
      (∀ e b r,
        HasDerivAt
          (fun s : Real => w (clock.time, fun a => if a = e then s else 0) b)
          (r * D2W e b) r) ∧
      (∀ e b c r,
        HasDerivAt
          (fun s : Real => hamiltonTestJetDU clock Ric h W e b c + s * D2U e b c)
          (D2U e b c) r) ∧
      (∀ e b r,
        HasDerivAt (fun s : Real => s * D2W e b) (D2W e b) r) ∧
      (∀ b c,
        HasDerivAt
          (fun s : Real => u (s, 0) b c) (∑ a : Idx, D2U a b c) clock.time) ∧
      (∀ b,
        HasDerivAt
          (fun s : Real => w (s, 0) b)
          ((∑ a : Idx, D2W a b) + (1 / clock.elapsed) * W b) clock.time) ∧
      (∀ b c,
        hamiltonTestUCoordinateHeat (fun i j => ∑ a : Idx, D2U a i j) D2U b c = 0) ∧
      (∀ b,
        hamiltonTestWCoordinateHeat
            (fun i => (∑ a : Idx, D2W a i) + (1 / clock.elapsed) * W i) D2W b =
          (1 / clock.elapsed) * W b) ∧
      (∀ p b c, u p b c = -u p c b) ∧
      (∀ a b c,
        hamiltonTriangularConnectionU
          (fun i j => Ric i j + (1 / (2 * clock.elapsed) : Real) * h i j)
          W (hamiltonTestJetDU clock Ric h W) a b c = 0) ∧
      (∀ a b, hamiltonTriangularConnectionW (Idx := Idx)
        (fun _ _ : Idx => (0 : Real)) a b = 0) := by
  refine ⟨hamiltonTestUCoordinate clock Ric h U W D2U,
    hamiltonTestWCoordinate clock W D2W, ?_⟩
  refine ⟨hamiltonTestUCoordinate_contDiff clock Ric h U W D2U,
    hamiltonTestWCoordinate_contDiff clock W D2W, ?_⟩
  refine ⟨fun b c => hamiltonTestUCoordinate_base clock Ric h U W D2U b c, ?_⟩
  refine ⟨fun b => hamiltonTestWCoordinate_base clock W D2W b, ?_⟩
  refine ⟨fun e b c => hamiltonTestUCoordinate_spatial clock Ric h U W D2U e b c, ?_⟩
  refine ⟨fun e b => hamiltonTestWCoordinate_spatial clock W D2W e b, ?_⟩
  refine ⟨fun e b c r => hamiltonTestUCoordinate_spatial_at
    clock Ric h U W D2U e b c r, ?_⟩
  refine ⟨fun e b r => hamiltonTestWCoordinate_spatial_at clock W D2W e b r, ?_⟩
  refine ⟨fun e b c r => hamiltonTestUCoordinate_spatialSecond
    clock Ric h W D2U e b c r, ?_⟩
  refine ⟨fun e b r => hamiltonTestWCoordinate_spatialSecond D2W e b r, ?_⟩
  refine ⟨fun b c => hamiltonTestUCoordinate_time clock Ric h U W D2U b c, ?_⟩
  refine ⟨fun b => hamiltonTestWCoordinate_time clock W D2W b, ?_⟩
  refine ⟨fun b c => hamiltonTestUCoordinate_heat D2U b c, ?_⟩
  refine ⟨fun b => hamiltonTestWCoordinate_heat clock W D2W b, ?_⟩
  refine ⟨fun p b c => hamiltonTestUCoordinate_skew
    clock Ric h U W D2U hU hD2U p b c, ?_⟩
  refine ⟨fun a b c => hamiltonTriangularConnectionU_zero_of_testJet
    clock Ric h W a b c, ?_⟩
  exact fun a b => hamiltonTriangularConnectionW_zero_of_testJet
    (Idx := Idx) (fun _ _ : Idx => (0 : Real)) a b rfl

private theorem hamilton_coordinate_test_jet_realization
    [Fintype Idx] [DecidableEq Idx]
    (clock : HarnackClock)
    (Ric h U : Idx -> Idx -> Real) (W : Idx -> Real)
    (hU : ∀ b c, U b c = -U c b) :
    ∃ (u : Real × (Idx -> Real) -> Idx -> Idx -> Real)
      (w : Real × (Idx -> Real) -> Idx -> Real),
      ContDiff Real (∞ : WithTop ℕ∞) (fun p => fun b c => u p b c) ∧
      ContDiff Real (∞ : WithTop ℕ∞) (fun p => fun b => w p b) ∧
      (∀ b c, u (clock.time, 0) b c = U b c) ∧
      (∀ b, w (clock.time, 0) b = W b) ∧
      (∀ e b c,
        HasDerivAt
          (fun r : Real => u (clock.time, fun a => if a = e then r else 0) b c)
          (hamiltonTestJetDU clock Ric h W e b c) 0) ∧
      (∀ e b,
        HasDerivAt
          (fun r : Real => w (clock.time, fun a => if a = e then r else 0) b) 0 0) ∧
      (∀ e b c r,
        HasDerivAt
          (fun s : Real => u (clock.time, fun a => if a = e then s else 0) b c)
          (hamiltonTestJetDU clock Ric h W e b c) r) ∧
      (∀ e b r,
        HasDerivAt
          (fun s : Real => w (clock.time, fun a => if a = e then s else 0) b) 0 r) ∧
      (∀ e b c r,
        HasDerivAt (fun _ : Real => hamiltonTestJetDU clock Ric h W e b c) 0 r) ∧
      (∀ (_ _ : Idx) (r : Real), HasDerivAt (fun _ : Real => (0 : Real)) 0 r) ∧
      (∀ b c, HasDerivAt (fun s : Real => u (s, 0) b c) 0 clock.time) ∧
      (∀ b,
        HasDerivAt
          (fun s : Real => w (s, 0) b)
          ((1 / clock.elapsed) * W b) clock.time) ∧
      (∀ b c,
        hamiltonTestUCoordinateHeat (fun _ _ : Idx => 0)
          (fun _ _ _ : Idx => 0) b c = 0) ∧
      (∀ b,
        hamiltonTestWCoordinateHeat (fun i => (1 / clock.elapsed) * W i)
            (fun _ _ : Idx => 0) b =
          (1 / clock.elapsed) * W b) ∧
      (∀ p b c, u p b c = -u p c b) ∧
      (∀ a b c,
        hamiltonTriangularConnectionU
          (fun i j => Ric i j + (1 / (2 * clock.elapsed) : Real) * h i j)
          W (hamiltonTestJetDU clock Ric h W) a b c = 0) ∧
      (∀ a b, hamiltonTriangularConnectionW (Idx := Idx)
        (fun _ _ : Idx => (0 : Real)) a b = 0) := by
  simpa using hamilton_coordinate_test_jet_realization_with_spatial_second
    clock Ric h U W (fun _ _ _ => 0) (fun _ _ => 0) hU
      (fun _ _ _ => by simp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

private theorem hamilton_carrier_coordinate_test_jet_realization
    [Fintype Idx] [DecidableEq Idx]
    {x : M}
    (clock : HarnackClock)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (Ric h : Tensor0SBundle.Tensor0SSpace 2 I x)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : StrongDual Real (TangentSpace I x)) :
    let RicCoord : Idx → Idx → Real := fun a b =>
      Tensor0SBundle.component0S (I := I) basis Ric ![a, b]
    let hCoord : Idx → Idx → Real := fun a b =>
      Tensor0SBundle.component0S (I := I) basis h ![a, b]
    let UCoord : Idx → Idx → Real := fun a b =>
      HamiltonHarnackTwoForm.component (I := I) basis U a b
    let WCoord : Idx → Real := fun a => W (basis a)
    ∃ (u : Real × (Idx → Real) → Idx → Idx → Real)
      (w : Real × (Idx → Real) → Idx → Real),
      ContDiff Real (∞ : WithTop ℕ∞) (fun p => fun b c => u p b c) ∧
      ContDiff Real (∞ : WithTop ℕ∞) (fun p => fun b => w p b) ∧
      (∀ b c, u (clock.time, 0) b c = UCoord b c) ∧
      (∀ b, w (clock.time, 0) b = WCoord b) ∧
      (∀ e b c,
        HasDerivAt
          (fun r : Real => u (clock.time, fun a => if a = e then r else 0) b c)
          (hamiltonTestJetDU clock RicCoord hCoord WCoord e b c) 0) ∧
      (∀ e b,
        HasDerivAt
          (fun r : Real => w (clock.time, fun a => if a = e then r else 0) b) 0 0) ∧
      (∀ e b c r,
        HasDerivAt
          (fun s : Real => u (clock.time, fun a => if a = e then s else 0) b c)
          (hamiltonTestJetDU clock RicCoord hCoord WCoord e b c) r) ∧
      (∀ e b r,
        HasDerivAt
          (fun s : Real => w (clock.time, fun a => if a = e then s else 0) b) 0 r) ∧
      (∀ e b c r,
        HasDerivAt
          (fun _ : Real => hamiltonTestJetDU clock RicCoord hCoord WCoord e b c) 0 r) ∧
      (∀ (_ _ : Idx) (r : Real), HasDerivAt (fun _ : Real => (0 : Real)) 0 r) ∧
      (∀ b c, HasDerivAt (fun s : Real => u (s, 0) b c) 0 clock.time) ∧
      (∀ b,
        HasDerivAt
          (fun s : Real => w (s, 0) b)
          ((1 / clock.elapsed) * WCoord b) clock.time) ∧
      (∀ b c,
        hamiltonTestUCoordinateHeat (fun _ _ : Idx => 0)
          (fun _ _ _ : Idx => 0) b c = 0) ∧
      (∀ b,
        hamiltonTestWCoordinateHeat (fun i => (1 / clock.elapsed) * WCoord i)
            (fun _ _ : Idx => 0) b =
          (1 / clock.elapsed) * WCoord b) ∧
      (∀ p b c, u p b c = -u p c b) ∧
      (∀ a b c,
        hamiltonTriangularConnectionU
          (fun i j => RicCoord i j + (1 / (2 * clock.elapsed) : Real) * hCoord i j)
          WCoord (hamiltonTestJetDU clock RicCoord hCoord WCoord) a b c = 0) ∧
      (∀ a b, hamiltonTriangularConnectionW (Idx := Idx)
        (fun _ _ : Idx => (0 : Real)) a b = 0) := by
  dsimp only
  exact hamilton_coordinate_test_jet_realization clock
    (fun a b => Tensor0SBundle.component0S (I := I) basis Ric ![a, b])
    (fun a b => Tensor0SBundle.component0S (I := I) basis h ![a, b])
    (fun a b => HamiltonHarnackTwoForm.component (I := I) basis U a b)
    (fun a => W (basis a))
    (HamiltonHarnackTwoForm.component_skew (I := I) basis U)

variable [FiniteDimensional Real E] [T2Space M]

private def metricDualField
    (g : SmoothRiemannianMetric I M)
    (Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1 :=
  partialEval0SField (I := I) (metricTensorField (I := I) g) Y

omit [T2Space M] in
private theorem metricDualField_apply
    (g : SmoothRiemannianMetric I M)
    (Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (y : M) (Z : TangentSpace I y) :
    metricDualField (I := I) g Y y (fun _ : Fin 1 => Z) =
      g.inner y (Y y) Z := by
  rw [metricDualField, partialEval0SField_apply, tensor0S_curry_apply_cons,
    metricTensorField_apply]
  simp only [Fin.cons_zero]
  rfl

private theorem metricDualField_totalNabla_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    (Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x : M) (X Z : TangentSpace I x) :
    totalNabla0SFun (I := I) (M := M) 1 cov
        (metricDualField (I := I) g Y) x ![X, Z] =
      g.inner x ((cov (fun y : M => Y y) x) X) Z := by
  let _ : CompleteSpace E := FiniteDimensional.complete Real E
  obtain ⟨Xsec, hXsec⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x X
  have htotal := totalNabla0SFun_apply_section (I := I) 1 cov Xsec
    (metricDualField (I := I) g Y) x (fun _ : Fin 1 => Z)
  have hnabla := nabla_partialEval0S (I := I) cov
    (metricTensorField (I := I) g)
    (0 : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 3)
    (zero_realizes_metric (I := I) cov g hmc) Xsec Y x
  rw [metricDualField] at htotal
  have hslots : ![X, Z] = Fin.cons (Xsec x) (fun _ : Fin 1 => Z) := by
    funext i
    fin_cases i <;> simp [hXsec]
  rw [metricDualField]
  rw [hslots, htotal, hnabla, hXsec]
  rw [Tensor0SSpace.add_apply, freezeFirstTwoArgs0S_apply]
  rw [tensor0S_curry_apply_cons, metricTensorField_apply]
  change (0 : Real) + g.inner x ((cov (fun y : M => Y y) x) X) Z = _
  exact zero_add _

private def raiseFirstTensorSlot
    (g : SmoothRiemannianMetric I M) {x : M}
    (S : Tensor0SSpace (I := I) 2 x) :
    TangentSpace I x →L[Real] TangentSpace I x :=
  LinearMap.toContinuousLinearMap
    ((cotangentSharpLinear (I := I) g x).comp
      ((tensor0SCurry (I := I) (M := M) 1 x) S).toLinearMap)

omit [T2Space M] in
private theorem raiseFirstTensorSlot_pairing
    (g : SmoothRiemannianMetric I M) {x : M}
    (S : Tensor0SSpace (I := I) 2 x)
    (X Z : TangentSpace I x) :
    g.inner x (raiseFirstTensorSlot (I := I) g S X) Z = S ![X, Z] := by
  rw [raiseFirstTensorSlot, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    cotangentSharpLinear_apply, cotangentSharp_inner_eval]
  have h := tensor0S_curry_apply_cons (I := I) 1 S X (fun _ : Fin 1 => Z)
  have hslots : Fin.cons X (fun _ : Fin 1 => Z) = ![X, Z] := by
    funext i
    fin_cases i <;> rfl
  rw [hslots] at h
  exact h

private theorem exists_one_form_tensor_first_covariant_derivative_eq
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    (x : M) (S : Tensor0SSpace (I := I) 2 x) :
    ∃ A : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1,
      A x = 0 ∧ totalNabla0SFun (I := I) (M := M) 1 cov A x = S := by
  let _ : CompleteSpace E := FiniteDimensional.complete Real E
  obtain ⟨Y, hY, hDY⟩ := exists_cov_eq_at (I := I) cov x 0
    (raiseFirstTensorSlot (I := I) g S)
  refine ⟨metricDualField (I := I) g Y, ?_, ?_⟩
  · apply tensor0SSpace_ext (I := I) 1 x
    intro v
    have hv : v = fun _ : Fin 1 => v 0 := by
      funext i
      fin_cases i
      rfl
    rw [hv, metricDualField_apply, hY, Tensor0SSpace.zero_apply]
    simp
  · apply tensor0SSpace_ext (I := I) 2 x
    intro v
    have hv : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hv, metricDualField_totalNabla_apply (I := I) cov g hmc Y x, hDY,
      raiseFirstTensorSlot_pairing (I := I)]

private theorem exists_parallel_one_form_tensor
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    (x : M) (alpha : StrongDual Real (TangentSpace I x)) :
    ∃ A : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1,
      (∀ Z : TangentSpace I x, A x (fun _ : Fin 1 => Z) = alpha Z) ∧
      totalNabla0SFun (I := I) (M := M) 1 cov A x = 0 := by
  let _ : CompleteSpace E := FiniteDimensional.complete Real E
  obtain ⟨Y, hY, hDY⟩ := exists_cov_zero_at (I := I) cov x
    (Geometry.Operator.metricSharp (I := I) g x alpha)
  refine ⟨metricDualField (I := I) g Y, ?_, ?_⟩
  · intro Z
    rw [metricDualField_apply, hY]
    exact Geometry.Operator.inner_metricSharp (I := I) g x alpha Z
  · apply tensor0SSpace_ext (I := I) 2 x
    intro v
    have hv : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hv, metricDualField_totalNabla_apply (I := I) cov g hmc Y x, hDY]
    change g.inner x 0 (v 1) = 0
    simp

private def normalizedWedgeTensorField
    (A B : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1) :
    Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2 :=
  (1 / 2 : Real) •
    (tensor0SFieldProduct ∞ A B -
      Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1)
        (tensor0SFieldProduct ∞ A B))

omit [T2Space M] in
private theorem normalizedWedgeTensorField_apply
    (A B : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (y : M) (X Y : TangentSpace I y) :
    normalizedWedgeTensorField (I := I) A B y ![X, Y] =
      (1 / 2 : Real) *
        (A y (fun _ : Fin 1 => X) * B y (fun _ : Fin 1 => Y) -
          A y (fun _ : Fin 1 => Y) * B y (fun _ : Fin 1 => X)) := by
  rw [normalizedWedgeTensorField]
  simp only [ContMDiffSection.coe_smul, Pi.smul_apply,
    ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.smul_apply,
    Tensor0SSpace.sub_apply, smul_eq_mul]
  rw [tensor0SField_product_apply, Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply, tensor0SField_product_apply]
  have hAX : ![X, Y] ∘ Fin.castAdd 1 = fun _ : Fin 1 => X := by
    funext i
    fin_cases i
    rfl
  have hBY : ![X, Y] ∘ Fin.natAdd 1 = fun _ : Fin 1 => Y := by
    funext i
    fin_cases i
    rfl
  have hAY : (fun i => ![X, Y] ((Equiv.swap 0 1) i)) ∘ Fin.castAdd 1 =
      fun _ : Fin 1 => Y := by
    funext i
    fin_cases i
    rfl
  have hBX : (fun i => ![X, Y] ((Equiv.swap 0 1) i)) ∘ Fin.natAdd 1 =
      fun _ : Fin 1 => X := by
    funext i
    fin_cases i
    rfl
  rw [hAX, hBY, hAY, hBX]

omit [T2Space M] in
private theorem normalizedWedgeTensorField_skew
    (A B : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (y : M) (X Y : TangentSpace I y) :
    normalizedWedgeTensorField (I := I) A B y ![X, Y] =
      -normalizedWedgeTensorField (I := I) A B y ![Y, X] := by
  rw [normalizedWedgeTensorField_apply, normalizedWedgeTensorField_apply]
  ring

private theorem totalNabla0SFun_product_one_one_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (A B : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (x : M) (X Y Z : TangentSpace I x) :
    totalNabla0SFun (I := I) (M := M) 2 cov
        (tensor0SFieldProduct ∞ A B) x ![X, Y, Z] =
      totalNabla0SFun (I := I) (M := M) 1 cov A x ![X, Y] *
          B x (fun _ : Fin 1 => Z) +
        A x (fun _ : Fin 1 => Y) *
          totalNabla0SFun (I := I) (M := M) 1 cov B x ![X, Z] := by
  let _ : CompleteSpace E := FiniteDimensional.complete Real E
  let hregA := totalNabla0S_regularity (I := I) 1 cov hcov A
  let hregB := totalNabla0S_regularity (I := I) 1 cov hcov B
  let nablaA := totalNabla0S (I := I) 1 cov A hregA
  let nablaB := totalNabla0S (I := I) 1 cov B hregB
  have hA := totalNabla0S_realizes (I := I) 1 cov A hregA
  have hB := totalNabla0S_realizes (I := I) 1 cov B hregB
  obtain ⟨Xsec, hXsec⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x X
  obtain ⟨Ysec, hYsec⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Y
  obtain ⟨Zsec, hZsec⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Z
  let Vsec : Fin 2 → ContMDiffSection I E ∞ (TangentSpace I) :=
    ![Ysec, Zsec]
  have hprod := nabla0SFun_product_eval (I := I) cov A B
    nablaA nablaB hA hB Xsec Vsec x
  rw [← totalNabla0SFun_apply_section (I := I) 2 cov Xsec
    (tensor0SFieldProduct ∞ A B) x] at hprod
  simp only [nablaA, nablaB, totalNabla0S_apply] at hprod
  have hleft :
      (fun a : Fin 1 => Vsec (Fin.castAdd 1 a) x) =
        fun _ : Fin 1 => Y := by
    funext i
    fin_cases i
    simp [Vsec, hYsec]
  have hright :
      (fun a : Fin 1 => Vsec (Fin.natAdd 1 a) x) =
        fun _ : Fin 1 => Z := by
    funext i
    fin_cases i
    simp [Vsec, hZsec]
  have hslots :
      Fin.cons (Xsec x) (fun i : Fin 2 => Vsec i x) =
        ![X, Y, Z] := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hXsec
    · fin_cases j
      · exact hYsec
      · exact hZsec
  rw [hslots, hleft, hright] at hprod
  have hAX : Fin.cons (Xsec x) (fun _ : Fin 1 => Y) = ![X, Y] := by
    funext i
    fin_cases i <;> simp [hXsec]
  have hAZ : Fin.cons (Xsec x) (fun _ : Fin 1 => Z) = ![X, Z] := by
    funext i
    fin_cases i <;> simp [hXsec]
  rw [hAX, hAZ] at hprod
  exact hprod

private theorem normalizedWedgeTensorField_totalNabla_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (A B : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (x : M)
    (hA : totalNabla0SFun (I := I) (M := M) 1 cov A x = 0)
    (hB : totalNabla0SFun (I := I) (M := M) 1 cov B x = 0) :
    totalNabla0SFun (I := I) (M := M) 2 cov
      (normalizedWedgeTensorField (I := I) A B) x = 0 := by
  apply tensor0SSpace_ext (I := I) 3 x
  intro v
  have hv : v = ![v 0, v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, normalizedWedgeTensorField]
  rw [totalNabla0SFun_smul, sub_eq_add_neg,
    show -Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1)
        (tensor0SFieldProduct ∞ A B) =
      (-1 : Real) • Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1)
        (tensor0SFieldProduct ∞ A B) by simp,
    totalNabla0SFun_add, totalNabla0SFun_smul]
  rw [Tensor0SSpace.smul_apply, Tensor0SSpace.add_apply,
    Tensor0SSpace.smul_apply]
  rw [totalNabla0SFun_product_one_one_apply (I := I) cov hcov A B]
  rw [totalNabla0SFun_domDomCongr, Tensor0SSpace.domDomCongr_apply]
  have hperm :
      (fun i => ![v 0, v 1, v 2]
        (frontExtendEquiv (Equiv.swap (0 : Fin 2) 1) i)) =
      ![v 0, v 2, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hperm]
  rw [totalNabla0SFun_product_one_one_apply (I := I) cov hcov A B]
  simp only [hA, hB, Tensor0SSpace.zero_apply, zero_mul, mul_zero, add_zero,
    smul_zero]

private theorem normalizedWedgeTensorField_totalNabla_of_first_eq
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (A B : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (x : M) (S : Tensor0SSpace (I := I) 2 x)
    (hA : A x = 0)
    (hDA : totalNabla0SFun (I := I) (M := M) 1 cov A x = S)
    (hDB : totalNabla0SFun (I := I) (M := M) 1 cov B x = 0)
    (X Y Z : TangentSpace I x) :
    totalNabla0SFun (I := I) (M := M) 2 cov
        (normalizedWedgeTensorField (I := I) A B) x ![X, Y, Z] =
      (1 / 2 : Real) *
        (S ![X, Y] * B x (fun _ : Fin 1 => Z) -
          S ![X, Z] * B x (fun _ : Fin 1 => Y)) := by
  rw [normalizedWedgeTensorField]
  rw [totalNabla0SFun_smul, sub_eq_add_neg,
    show -Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1)
        (tensor0SFieldProduct ∞ A B) =
      (-1 : Real) • Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1)
        (tensor0SFieldProduct ∞ A B) by simp,
    totalNabla0SFun_add, totalNabla0SFun_smul]
  rw [Tensor0SSpace.smul_apply, Tensor0SSpace.add_apply,
    Tensor0SSpace.smul_apply]
  rw [totalNabla0SFun_product_one_one_apply (I := I) cov hcov A B]
  rw [totalNabla0SFun_domDomCongr, Tensor0SSpace.domDomCongr_apply]
  have hperm :
      (fun i => ![X, Y, Z]
        (frontExtendEquiv (Equiv.swap (0 : Fin 2) 1) i)) =
      ![X, Z, Y] := by
    funext i
    fin_cases i <;> rfl
  rw [hperm]
  rw [totalNabla0SFun_product_one_one_apply (I := I) cov hcov A B]
  simp only [hA, hDA, hDB, Tensor0SSpace.zero_apply, zero_mul, add_zero,
    smul_eq_mul]
  ring

private theorem totalNabla0SFun_zero
    {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) :
    totalNabla0SFun (I := I) (M := M) s cov
      (0 : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ s) x = 0 := by
  let A : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ s := 0
  have h := totalNabla0SFun_smul (I := I) cov (0 : Real) A x
  simpa [A] using h

private theorem totalNabla0SFun_finset_sum
    {ι : Type*} {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (S : Finset ι)
    (A : ι → Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ s) :
    totalNabla0SFun (I := I) (M := M) s cov (∑ i ∈ S, A i) x =
      ∑ i ∈ S, totalNabla0SFun (I := I) (M := M) s cov (A i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [totalNabla0SFun_zero (I := I) cov x]
  | @insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        totalNabla0SFun_add, ih]

omit [T2Space M] in
private theorem tensor0SField_sum_apply
    {ι : Type*} [Fintype ι] {s : ℕ}
    (A : ι → Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ s)
    (x : M) (v : Fin s → TangentSpace I x) :
    (∑ i : ι, A i) x v = ∑ i : ι, A i x v := by
  classical
  rw [ContMDiffSection.finset_sum_apply]
  exact tensor0S_sum_apply (I := I) (fun i => A i x) v

omit [T2Space M] in
private theorem tensor0SField_smul_apply
    {s : ℕ} (c : Real)
    (A : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ s)
    (x : M) (v : Fin s → TangentSpace I x) :
    (c • A) x v = c * A x v := by
  rw [ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.smul_apply]
  rfl

private theorem exists_parallel_two_form_tensor
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    (x : M) (U₀ : HamiltonHarnackTwoForm (TangentSpace I x)) :
    ∃ U : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2,
      U x = U₀.toTensor0S ∧
      totalNabla0SFun (I := I) (M := M) 2 cov U x = 0 ∧
      ∀ y : M, ∀ X Y : TangentSpace I y,
        U y ![X, Y] = -U y ![Y, X] := by
  let _ : CompleteSpace E := FiniteDimensional.complete Real E
  let d := Module.finrank Real (TangentSpace I x)
  let basis : Module.Basis (Fin d) Real (TangentSpace I x) :=
    Module.finBasis Real (TangentSpace I x)
  let dual : Fin d → StrongDual Real (TangentSpace I x) :=
    fun i => (basis.coord i).toContinuousLinearMap
  choose A hAvalue hAnabla using fun i : Fin d =>
    exists_parallel_one_form_tensor (I := I) cov g hmc x (dual i)
  let U : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2 :=
    ∑ i : Fin d, ∑ j : Fin d,
      (U₀ ![basis i, basis j]) • normalizedWedgeTensorField (I := I) (A i) (A j)
  refine ⟨U, ?_, ?_, ?_⟩
  · apply ext0S_basis (I := I) basis
    intro slots
    simp only [U, component0S_apply,
      HamiltonHarnackTwoForm.toTensor0S_apply]
    have hslotvec : (fun a => basis (slots a)) =
        ![basis (slots 0), basis (slots 1)] := by
      funext a
      fin_cases a <;> rfl
    rw [hslotvec]
    rw [tensor0SField_sum_apply (I := I)]
    have hinner (i : Fin d) :
        ((∑ j : Fin d,
            (U₀ ![basis i, basis j]) •
              normalizedWedgeTensorField (I := I) (A i) (A j)) x)
            ![basis (slots 0), basis (slots 1)] =
          ∑ j : Fin d,
            ((U₀ ![basis i, basis j]) •
              normalizedWedgeTensorField (I := I) (A i) (A j)) x
                ![basis (slots 0), basis (slots 1)] :=
      tensor0SField_sum_apply (I := I) _ x _
    simp_rw [hinner, tensor0SField_smul_apply (I := I),
      normalizedWedgeTensorField_apply (I := I), hAvalue]
    simp only [dual, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    simp only [Module.Basis.repr_self_apply]
    classical
    ring_nf
    simp only [mul_boole, ite_mul, zero_mul, Finset.sum_add_distrib]
    simp only [Fintype.sum_ite_eq]
    have hskew := U₀.map_swap (v := ![basis (slots 0), basis (slots 1)])
      (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    have hslots :
        ![basis (slots 0), basis (slots 1)] ∘ (Equiv.swap (0 : Fin 2) 1) =
          ![basis (slots 1), basis (slots 0)] := by
      funext i
      fin_cases i <;> rfl
    rw [hslots] at hskew
    change
      U₀.toAlternatingMap ![basis (slots 0), basis (slots 1)] * (1 / 2) +
          U₀.toAlternatingMap ![basis (slots 1), basis (slots 0)] * (-1 / 2) =
        U₀.toAlternatingMap ![basis (slots 0), basis (slots 1)]
    rw [hskew]
    ring
  · simp only [U]
    rw [totalNabla0SFun_finset_sum (I := I)]
    apply Finset.sum_eq_zero
    intro i _
    rw [totalNabla0SFun_finset_sum (I := I)]
    apply Finset.sum_eq_zero
    intro j _
    rw [totalNabla0SFun_smul]
    rw [normalizedWedgeTensorField_totalNabla_zero
      (I := I) cov hcov (A i) (A j) x (hAnabla i) (hAnabla j)]
    simp
  · intro y X Y
    simp only [U]
    rw [tensor0SField_sum_apply (I := I)]
    rw [tensor0SField_sum_apply (I := I)]
    have hinner (Z T : TangentSpace I y) (i : Fin d) :
        ((∑ j : Fin d,
            (U₀ ![basis i, basis j]) •
              normalizedWedgeTensorField (I := I) (A i) (A j)) y) ![Z, T] =
          ∑ j : Fin d,
            ((U₀ ![basis i, basis j]) •
              normalizedWedgeTensorField (I := I) (A i) (A j)) y ![Z, T] :=
      tensor0SField_sum_apply (I := I) _ y _
    simp_rw [hinner, tensor0SField_smul_apply (I := I),
      normalizedWedgeTensorField_skew (I := I) (A := A _)
      (B := A _) y X Y]
    simp only [mul_neg, Finset.sum_neg_distrib]

private theorem exists_spatial_test_tensor_fields
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    (x : M) (U₀ : HamiltonHarnackTwoForm (TangentSpace I x))
    (W₀ : StrongDual Real (TangentSpace I x))
    (S : Tensor0SSpace (I := I) 2 x) :
    ∃ (U : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
      (W : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1),
      U x = U₀.toTensor0S ∧
      (∀ Z : TangentSpace I x, W x (fun _ : Fin 1 => Z) = W₀ Z) ∧
      totalNabla0SFun (I := I) (M := M) 1 cov W x = 0 ∧
      (∀ X Y Z : TangentSpace I x,
        totalNabla0SFun (I := I) (M := M) 2 cov U x ![X, Y, Z] =
          (1 / 2 : Real) * (S ![X, Y] * W₀ Z - S ![X, Z] * W₀ Y)) ∧
      ∀ y : M, ∀ X Y : TangentSpace I y,
        U y ![X, Y] = -U y ![Y, X] := by
  obtain ⟨Upar, hUparValue, hUparNabla, hUparSkew⟩ :=
    exists_parallel_two_form_tensor (I := I) cov hcov g hmc x U₀
  obtain ⟨Wpar, hWparValue, hWparNabla⟩ :=
    exists_parallel_one_form_tensor (I := I) cov g hmc x W₀
  obtain ⟨beta, hbetaValue, hbetaNabla⟩ :=
    exists_one_form_tensor_first_covariant_derivative_eq
      (I := I) cov g hmc x S
  let wedge := normalizedWedgeTensorField (I := I) beta Wpar
  let U := Upar + wedge
  have hwedgeValue : wedge x = 0 := by
    apply tensor0SSpace_ext (I := I) 2 x
    intro v
    have hv : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    change normalizedWedgeTensorField (I := I) beta Wpar x ![v 0, v 1] = 0
    simp only [normalizedWedgeTensorField_apply, hbetaValue,
      Tensor0SSpace.zero_apply, zero_mul, mul_zero, sub_self]
  refine ⟨U, Wpar, ?_, hWparValue, hWparNabla, ?_, ?_⟩
  · change Upar x + wedge x = U₀.toTensor0S
    rw [hUparValue, hwedgeValue, add_zero]
  · intro X Y Z
    change totalNabla0SFun (I := I) (M := M) 2 cov (Upar + wedge) x
        ![X, Y, Z] = _
    rw [totalNabla0SFun_add, Tensor0SSpace.add_apply, hUparNabla,
      Tensor0SSpace.zero_apply, zero_add]
    change totalNabla0SFun (I := I) (M := M) 2 cov
        (normalizedWedgeTensorField (I := I) beta Wpar) x ![X, Y, Z] = _
    rw [normalizedWedgeTensorField_totalNabla_of_first_eq
      (I := I) cov hcov beta Wpar x S hbetaValue hbetaNabla hWparNabla X Y Z]
    rw [hWparValue, hWparValue]
  · intro y X Y
    change (Upar y + wedge y) ![X, Y] = -(Upar y + wedge y) ![Y, X]
    rw [Tensor0SSpace.add_apply, Tensor0SSpace.add_apply, hUparSkew y X Y]
    change
      -Upar y ![Y, X] +
          normalizedWedgeTensorField (I := I) beta Wpar y ![X, Y] =
        -(Upar y ![Y, X] +
          normalizedWedgeTensorField (I := I) beta Wpar y ![Y, X])
    rw [normalizedWedgeTensorField_skew (I := I) beta Wpar y X Y]
    ring

omit [T2Space M] in
private theorem tensor0SField_eq_neg_swap
    (A : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (hA : ∀ y : M, ∀ X Y : TangentSpace I y,
      A y ![X, Y] = -A y ![Y, X]) :
    A = (-1 : Real) •
      Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1) A := by
  apply DFunLike.ext _ _
  intro y
  apply tensor0SSpace_ext (I := I) 2 y
  intro v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  rw [ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.smul_apply,
    Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply]
  have hslots :
      (fun i => ![v 0, v 1] ((Equiv.swap (0 : Fin 2) 1) i)) =
        ![v 1, v 0] := by
    funext i
    fin_cases i <;> rfl
  rw [hslots, hA y (v 0) (v 1)]
  ring

private theorem totalNabla0S_eq_neg_domDomCongr
    {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (e : Equiv.Perm (Fin s))
    (A : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ s)
    (hA : A = (-1 : Real) • Tensor0SField.domDomCongr ∞ e A) :
    let hreg := totalNabla0S_regularity (I := I) s cov hcov A
    let nablaA := totalNabla0S (I := I) s cov A hreg
    nablaA = (-1 : Real) •
      Tensor0SField.domDomCongr ∞ (frontExtendEquiv e) nablaA := by
  dsimp only
  apply DFunLike.ext _ _
  intro y
  rw [totalNabla0S_apply]
  conv_lhs => rw [hA]
  rw [totalNabla0SFun_smul, totalNabla0SFun_domDomCongr]
  rw [ContMDiffSection.coe_smul, Pi.smul_apply,
    Tensor0SField.domDomCongr_apply, totalNabla0S_apply]

private theorem canonicalSecondNabla0S_eq_neg_domDomCongr
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (A : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (hA : A = (-1 : Real) •
      Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1) A) :
    let derivs := CanonicalSpatialDerivs0S.ofSmoothConnection
      (I := I) cov hcov A
    derivs.nabla2A = (-1 : Real) •
      Tensor0SField.domDomCongr ∞
        (frontExtendEquiv (frontExtendEquiv (Equiv.swap (0 : Fin 2) 1)))
        derivs.nabla2A := by
  dsimp only
  let hreg1 := totalNabla0S_regularity (I := I) 2 cov hcov A
  let nablaA := totalNabla0S (I := I) 2 cov A hreg1
  have hnablaA : nablaA = (-1 : Real) •
      Tensor0SField.domDomCongr ∞
        (frontExtendEquiv (Equiv.swap (0 : Fin 2) 1)) nablaA :=
    totalNabla0S_eq_neg_domDomCongr (I := I) cov hcov
      (Equiv.swap (0 : Fin 2) 1) A hA
  let hreg2 := totalNabla0S_regularity (I := I) 3 cov hcov nablaA
  let nabla2A := totalNabla0S (I := I) 3 cov nablaA hreg2
  have hnabla2A : nabla2A = (-1 : Real) •
      Tensor0SField.domDomCongr ∞
        (frontExtendEquiv (frontExtendEquiv (Equiv.swap (0 : Fin 2) 1)))
        nabla2A :=
    totalNabla0S_eq_neg_domDomCongr (I := I) cov hcov
      (frontExtendEquiv (Equiv.swap (0 : Fin 2) 1)) nablaA hnablaA
  simpa only [CanonicalSpatialDerivs0S.ofSmoothConnection, hreg1, nablaA,
    hreg2, nabla2A] using hnabla2A

private def canonicalRoughLap0SField
    {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (A : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ s) :
    Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ s :=
  DifferentialGeometry.Tensor.RSTensor.metricTraceFirstTwoField
    (I := I) (M := M) g
    (CanonicalSpatialDerivs0S.ofSmoothConnection
      (I := I) cov hcov A).nabla2A

private theorem canonicalRoughLap0SField_eq_neg_swap
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (A : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (hA : A = (-1 : Real) •
      Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1) A) :
    canonicalRoughLap0SField (I := I) g cov hcov A =
      (-1 : Real) • Tensor0SField.domDomCongr ∞
        (Equiv.swap (0 : Fin 2) 1)
        (canonicalRoughLap0SField (I := I) g cov hcov A) := by
  have hsecond := canonicalSecondNabla0S_eq_neg_domDomCongr
    (I := I) cov hcov A hA
  dsimp only at hsecond
  have htrace :=
    Tensor.RSTensor.metricTraceFirstTwoField_domDomCongr_frontExtendEquiv
      (I := I) (M := M) g (Equiv.swap (0 : Fin 2) 1)
      (CanonicalSpatialDerivs0S.ofSmoothConnection (I := I) cov hcov A).nabla2A
  calc canonicalRoughLap0SField (I := I) g cov hcov A
      = Tensor.RSTensor.metricTraceFirstTwoField (I := I) (M := M) g
          (CanonicalSpatialDerivs0S.ofSmoothConnection (I := I) cov hcov A).nabla2A :=
        rfl
    _ = Tensor.RSTensor.metricTraceFirstTwoField (I := I) (M := M) g
          ((-1 : Real) • Tensor0SField.domDomCongr ∞
            (frontExtendEquiv (frontExtendEquiv (Equiv.swap (0 : Fin 2) 1)))
            (CanonicalSpatialDerivs0S.ofSmoothConnection (I := I) cov hcov A).nabla2A) := by
        exact congrArg
          (fun B => Tensor.RSTensor.metricTraceFirstTwoField (I := I) (M := M) g B)
          hsecond
    _ = (-1 : Real) • Tensor.RSTensor.metricTraceFirstTwoField (I := I) (M := M) g
          (Tensor0SField.domDomCongr ∞
            (frontExtendEquiv (frontExtendEquiv (Equiv.swap (0 : Fin 2) 1)))
            (CanonicalSpatialDerivs0S.ofSmoothConnection (I := I) cov hcov A).nabla2A) := by
        exact Tensor.RSTensor.metricTraceFirstTwoField_smul (I := I) (M := M) g
          (-1 : Real) _
    _ = (-1 : Real) • Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1)
          (Tensor.RSTensor.metricTraceFirstTwoField (I := I) (M := M) g
            (CanonicalSpatialDerivs0S.ofSmoothConnection (I := I) cov hcov A).nabla2A) := by
        exact congrArg
          (fun B => (-1 : Real) • B) htrace
    _ = (-1 : Real) • Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1)
          (canonicalRoughLap0SField (I := I) g cov hcov A) :=
        rfl

private theorem canonicalRoughLap0SField_skew
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (A : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (hA : ∀ y : M, ∀ X Y : TangentSpace I y,
      A y ![X, Y] = -A y ![Y, X])
    (y : M) (X Y : TangentSpace I y) :
    canonicalRoughLap0SField (I := I) g cov hcov A y ![X, Y] =
      -canonicalRoughLap0SField (I := I) g cov hcov A y ![Y, X] := by
  have hfield := canonicalRoughLap0SField_eq_neg_swap
    (I := I) g cov hcov A (tensor0SField_eq_neg_swap (I := I) A hA)
  conv_lhs => rw [hfield]
  rw [ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.smul_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  have hslots :
      (fun i => ![X, Y] ((Equiv.swap (0 : Fin 2) 1) i)) = ![Y, X] := by
    funext i
    fin_cases i <;> rfl
  rw [hslots]
  ring

private def skewProjection0SField
    (A : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2) :
    Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2 :=
  (1 / 2 : Real) •
    (A - Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1) A)

omit [T2Space M] in
private theorem skewProjection0SField_apply
    (A : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (y : M) (X Y : TangentSpace I y) :
    skewProjection0SField (I := I) A y ![X, Y] =
      (A y ![X, Y] - A y ![Y, X]) / 2 := by
  rw [skewProjection0SField]
  simp only [ContMDiffSection.coe_smul, Pi.smul_apply,
    ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.smul_apply,
    Tensor0SSpace.sub_apply, Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply, smul_eq_mul]
  have hslots : (fun i => ![X, Y] ((Equiv.swap 0 1) i)) = ![Y, X] := by
    funext i
    fin_cases i <;> rfl
  rw [hslots]
  ring

omit [T2Space M] in
private theorem skewProjection0SField_skew
    (A : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (y : M) (X Y : TangentSpace I y) :
    skewProjection0SField (I := I) A y ![X, Y] =
      -skewProjection0SField (I := I) A y ![Y, X] := by
  rw [skewProjection0SField_apply, skewProjection0SField_apply]
  ring

omit [T2Space M] in
private theorem affineTensor0SField_contMDiff
    {s : ℕ}
    (A B : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ s)
    (t₀ : Real) :
    ContMDiff (I.prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, Tensor0SModel s Real E)) ∞
      (fun p : M × Real =>
        (⟨p.1, A p.1 + (p.2 - t₀) • B p.1⟩ :
          TotalSpace (Tensor0SModel s Real E)
            (fun y : M => Tensor0SSpace s I y))) := by
  have hfst : ContMDiff (I.prod 𝓘(Real, Real)) I ∞
      (fun p : M × Real => p.1) := contMDiff_fst
  have hsnd : ContMDiff (I.prod 𝓘(Real, Real)) 𝓘(Real, Real) ∞
      (fun p : M × Real => p.2) := contMDiff_snd
  have hA : ContMDiff (I.prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, Tensor0SModel s Real E)) ∞
      (fun p : M × Real =>
        (⟨p.1, A p.1⟩ : TotalSpace (Tensor0SModel s Real E)
          (fun y : M => Tensor0SSpace s I y))) := A.contMDiff.comp hfst
  have hB : ContMDiff (I.prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, Tensor0SModel s Real E)) ∞
      (fun p : M × Real =>
        (⟨p.1, B p.1⟩ : TotalSpace (Tensor0SModel s Real E)
          (fun y : M => Tensor0SSpace s I y))) := B.contMDiff.comp hfst
  intro p₀
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  set e := trivializationAt (Tensor0SModel s Real E)
    (fun y : M => Tensor0SSpace s I y) x₀ with he
  have hA' := (Bundle.contMDiffAt_totalSpace
    (F := Tensor0SModel s Real E)
    (E := fun y : M => Tensor0SSpace s I y)).mp (hA p₀)
  have hB' := (Bundle.contMDiffAt_totalSpace
    (F := Tensor0SModel s Real E)
    (E := fun y : M => Tensor0SSpace s I y)).mp (hB p₀)
  have hscalar : ContMDiffAt (I.prod 𝓘(Real, Real)) 𝓘(Real, Real) ∞
      (fun p : M × Real => p.2 - t₀) p₀ :=
    (hsnd.sub contMDiff_const).contMDiffAt
  refine (hA'.2.add (hscalar.smul hB'.2)).congr_of_eventuallyEq ?_
  · have hbase : ∀ᶠ p : M × Real in nhds p₀, p.1 ∈ e.baseSet :=
      continuousAt_fst (e.open_baseSet.mem_nhds (by
        rw [he, ← hx₀]
        exact mem_baseSet_trivializationAt _ _ p₀.1))
    filter_upwards [hbase] with p hp
    rw [(e.linear Real hp).map_add, (e.linear Real hp).map_smul]
    simp only [Pi.add_apply, Pi.smul_apply']
    rw [he, hx₀]

omit [T2Space M] in
private theorem affineTensor0SField_hasDerivAt
    {s : ℕ}
    (A B : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ s)
    (x : M) (t₀ : Real) (v : Fin s → TangentSpace I x) :
    HasDerivAt (fun t : Real => (A x + (t - t₀) • B x) v) (B x v) t₀ := by
  change HasDerivAt (fun t : Real => A x v + (t - t₀) * B x v) (B x v) t₀
  have hlinear := ((hasDerivAt_id t₀).sub_const t₀).mul_const (B x v)
  simpa only [id_eq, one_mul] using hlinear.const_add (A x v)
private theorem hamilton_intrinsic_test_jet_realization
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    (x : M) (clock : HarnackClock)
    (Ric : Tensor0SSpace (I := I) 2 x)
    (U₀ : HamiltonHarnackTwoForm (TangentSpace I x))
    (W₀ : StrongDual Real (TangentSpace I x)) :
    ∃ (U : Real →
        Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
      (W : Real →
        Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1),
      ContMDiff (I.prod 𝓘(Real, Real))
        (I.prod 𝓘(Real, Tensor0SModel 2 Real E)) ∞
        (fun p : M × Real =>
          (⟨p.1, U p.2 p.1⟩ : TotalSpace (Tensor0SModel 2 Real E)
            (fun y : M => Tensor0SSpace 2 I y))) ∧
      ContMDiff (I.prod 𝓘(Real, Real))
        (I.prod 𝓘(Real, Tensor0SModel 1 Real E)) ∞
        (fun p : M × Real =>
          (⟨p.1, W p.2 p.1⟩ : TotalSpace (Tensor0SModel 1 Real E)
            (fun y : M => Tensor0SSpace 1 I y))) ∧
      U clock.time x = U₀.toTensor0S ∧
      (∀ Z : TangentSpace I x,
        W clock.time x (fun _ : Fin 1 => Z) = W₀ Z) ∧
      totalNabla0SFun (I := I) (M := M) 1 cov (W clock.time) x = 0 ∧
      (∀ X Y Z : TangentSpace I x,
        totalNabla0SFun (I := I) (M := M) 2 cov (U clock.time) x
            ![X, Y, Z] =
          (1 / 2 : Real) * (Ric ![X, Y] * W₀ Z - Ric ![X, Z] * W₀ Y) +
          (1 / (4 * clock.elapsed) : Real) *
            (g.inner x X Y * W₀ Z - g.inner x X Z * W₀ Y)) ∧
      (∀ r : Real, ∀ y : M, ∀ X Y : TangentSpace I y,
        U r y ![X, Y] = -U r y ![Y, X]) ∧
      (∀ v : Fin 2 → TangentSpace I x,
        HasDerivAt (fun r : Real => U r x v)
          ((Geometry.Operator.roughLap0STensor (I := I) g
              ((CanonicalSpatialDerivs0S.ofSmoothConnection
                (I := I) cov hcov (U clock.time)).nabla2A x) -
            covariantEndomorphismAction0S (I := I) (U clock.time x)
              (DifferentialGeometry.Geometry.Curvature.ricciEndAt
                (I := I) g Ric).toContinuousLinearMap) v)
          clock.time) ∧
      ∀ v : Fin 1 → TangentSpace I x,
        HasDerivAt (fun r : Real => W r x v)
          ((Geometry.Operator.roughLap0STensor (I := I) g
                ((CanonicalSpatialDerivs0S.ofSmoothConnection
                  (I := I) cov hcov (W clock.time)).nabla2A x) +
              (1 / clock.elapsed : Real) • W clock.time x -
            covariantEndomorphismAction0S (I := I) (W clock.time x)
              (DifferentialGeometry.Geometry.Curvature.ricciEndAt
                (I := I) g Ric).toContinuousLinearMap) v)
          clock.time := by
  let S : Tensor0SSpace (I := I) 2 x :=
    Ric + (1 / (2 * clock.elapsed) : Real) • metricTensorField (I := I) g x
  obtain ⟨Usp, Wsp, hUvalue, hWvalue, hDW, hDU, hUskew⟩ :=
    exists_spatial_test_tensor_fields (I := I) cov hcov g hmc x U₀ W₀ S
  let roughU := canonicalRoughLap0SField (I := I) g cov hcov Usp
  let roughW := canonicalRoughLap0SField (I := I) g cov hcov Wsp
  let RicEnd :=
    (DifferentialGeometry.Geometry.Curvature.ricciEndAt
      (I := I) g Ric).toContinuousLinearMap
  let UactionAt := covariantEndomorphismAction0S (I := I) (Usp x) RicEnd
  let WactionAt := covariantEndomorphismAction0S (I := I) (Wsp x) RicEnd
  let _ : CompleteSpace E := FiniteDimensional.complete Real E
  obtain ⟨UactionRaw, hUactionRaw⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := Tensor0SModel 2 Real E)
      (V := fun y : M => Tensor0SSpace 2 I y) (n := (⊤ : ℕ∞)) x UactionAt
  let Uaction := skewProjection0SField (I := I) UactionRaw
  obtain ⟨Waction, hWaction⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := Tensor0SModel 1 Real E)
      (V := fun y : M => Tensor0SSpace 1 I y) (n := (⊤ : ℕ∞)) x WactionAt
  have hUaction : Uaction x = UactionAt := by
    apply tensor0SSpace_ext (I := I) 2 x
    intro v
    have hv : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    simp only [Uaction]
    rw [skewProjection0SField_apply, hUactionRaw]
    have hskew := covariantEndomorphismAction0S_two_skew
      (I := I) (Usp x) RicEnd (hUskew x) (v 0) (v 1)
    simpa only [UactionAt] using
      (show
        (UactionAt ![v 0, v 1] - UactionAt ![v 1, v 0]) / 2 =
          UactionAt ![v 0, v 1] by rw [hskew]; ring)
  let Udot := roughU - Uaction
  let Wdot := roughW + (1 / clock.elapsed : Real) • Wsp - Waction
  let U : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2 :=
    fun r => Usp + (r - clock.time) • Udot
  let W : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1 :=
    fun r => Wsp + (r - clock.time) • Wdot
  have hUtime : U clock.time = Usp := by
    simp only [U, sub_self, zero_smul, add_zero]
  have hWtime : W clock.time = Wsp := by
    simp only [W, sub_self, zero_smul, add_zero]
  refine ⟨U, W, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [U, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffSection.coe_smul, Pi.smul_apply] using
      affineTensor0SField_contMDiff (I := I) Usp Udot clock.time
  · simpa only [W, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffSection.coe_smul, Pi.smul_apply] using
      affineTensor0SField_contMDiff (I := I) Wsp Wdot clock.time
  · rw [hUtime]
    exact hUvalue
  · rw [hWtime]
    exact hWvalue
  · rw [hWtime]
    exact hDW
  · intro X Y Z
    rw [hUtime, hDU]
    simp only [S, Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply,
      metricTensorField_apply, smul_eq_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [HarnackClock.elapsed_ne_zero clock]
    ring
  · intro r y X Y
    simp only [U, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.add_apply,
      Tensor0SSpace.smul_apply, Udot, ContMDiffSection.coe_sub, Pi.sub_apply,
      Tensor0SSpace.sub_apply, smul_eq_mul]
    rw [hUskew y X Y,
      canonicalRoughLap0SField_skew (I := I) g cov hcov Usp hUskew y X Y,
      skewProjection0SField_skew (I := I) UactionRaw y X Y]
    ring
  · intro v
    rw [hUtime]
    have htime := affineTensor0SField_hasDerivAt
      (I := I) Usp Udot x clock.time v
    have hUdotx : Udot x = roughU x - Uaction x := rfl
    have hUdotAt : Udot x = roughU x - UactionAt := by
      rw [hUdotx, hUaction]
    rw [hUdotAt] at htime
    simpa only [U, hUdotAt, roughU, canonicalRoughLap0SField,
      UactionAt, RicEnd,
      DifferentialGeometry.Tensor.RSTensor.metricTraceFirstTwoField_apply,
      Geometry.Operator.roughLap0STensor, ContMDiffSection.coe_add,
      ContMDiffSection.coe_sub,
      Pi.add_apply, ContMDiffSection.coe_smul, Pi.smul_apply,
      Pi.sub_apply, Tensor0SSpace.sub_apply] using htime
  · intro v
    rw [hWtime]
    have htime := affineTensor0SField_hasDerivAt
      (I := I) Wsp Wdot x clock.time v
    have hWdotx : Wdot x =
        roughW x + (1 / clock.elapsed : Real) • Wsp x - Waction x := rfl
    have hWdotAt : Wdot x =
        roughW x + (1 / clock.elapsed : Real) • Wsp x - WactionAt := by
      rw [hWdotx, hWaction]
    rw [hWdotAt] at htime
    simpa only [W, hWdotAt, roughW, canonicalRoughLap0SField,
      WactionAt, RicEnd,
      DifferentialGeometry.Tensor.RSTensor.metricTraceFirstTwoField_apply,
      Geometry.Operator.roughLap0STensor, ContMDiffSection.coe_add,
      ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply,
      ContMDiffSection.coe_smul, Pi.smul_apply,
      Tensor0SSpace.add_apply, Tensor0SSpace.sub_apply,
      Tensor0SSpace.smul_apply, smul_eq_mul] using htime

theorem hamilton_test_jet_realization
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    (x : M) (clock : HarnackClock)
    (Ric : Tensor0SSpace (I := I) 2 x)
    (U₀ : HamiltonHarnackTwoForm (TangentSpace I x))
    (W₀ : StrongDual Real (TangentSpace I x)) :
    ∃ (U : ∀ (_ : Real) (y : M),
        HamiltonHarnackTwoForm (TangentSpace I y))
      (U_tensor : Real →
        Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
      (W : Real →
        Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1),
      (∀ r : Real, ∀ y : M, (U r y).toTensor0S = U_tensor r y) ∧
      ContMDiff (I.prod 𝓘(Real, Real))
        (I.prod 𝓘(Real, Tensor0SModel 2 Real E)) ∞
        (fun p : M × Real =>
          (⟨p.1, U_tensor p.2 p.1⟩ : TotalSpace (Tensor0SModel 2 Real E)
            (fun y : M => Tensor0SSpace 2 I y))) ∧
      ContMDiff (I.prod 𝓘(Real, Real))
        (I.prod 𝓘(Real, Tensor0SModel 1 Real E)) ∞
        (fun p : M × Real =>
          (⟨p.1, W p.2 p.1⟩ : TotalSpace (Tensor0SModel 1 Real E)
            (fun y : M => Tensor0SSpace 1 I y))) ∧
      U clock.time x = U₀ ∧
      (∀ Z : TangentSpace I x,
        W clock.time x (fun _ : Fin 1 => Z) = W₀ Z) ∧
      totalNabla0SFun (I := I) (M := M) 1 cov (W clock.time) x = 0 ∧
      (∀ X Y Z : TangentSpace I x,
        totalNabla0SFun (I := I) (M := M) 2 cov (U_tensor clock.time) x
            ![X, Y, Z] =
          (1 / 2 : Real) * (Ric ![X, Y] * W₀ Z - Ric ![X, Z] * W₀ Y) +
          (1 / (4 * clock.elapsed) : Real) *
            (g.inner x X Y * W₀ Z - g.inner x X Z * W₀ Y)) ∧
      (∀ v : Fin 2 → TangentSpace I x,
        HasDerivAt (fun r : Real => U_tensor r x v)
          ((Geometry.Operator.roughLap0STensor (I := I) g
              ((CanonicalSpatialDerivs0S.ofSmoothConnection
                (I := I) cov hcov (U_tensor clock.time)).nabla2A x) -
            covariantEndomorphismAction0S (I := I) (U_tensor clock.time x)
              (DifferentialGeometry.Geometry.Curvature.ricciEndAt
                (I := I) g Ric).toContinuousLinearMap) v)
          clock.time) ∧
      ∀ v : Fin 1 → TangentSpace I x,
        HasDerivAt (fun r : Real => W r x v)
          ((Geometry.Operator.roughLap0STensor (I := I) g
                ((CanonicalSpatialDerivs0S.ofSmoothConnection
                  (I := I) cov hcov (W clock.time)).nabla2A x) +
              (1 / clock.elapsed : Real) • W clock.time x -
            covariantEndomorphismAction0S (I := I) (W clock.time x)
              (DifferentialGeometry.Geometry.Curvature.ricciEndAt
                (I := I) g Ric).toContinuousLinearMap) v)
          clock.time := by
  obtain ⟨U_tensor, W, hUjoint, hWjoint, hUvalue, hWvalue, hDW, hDU,
      hUskew, hUtime, hWtime⟩ :=
    hamilton_intrinsic_test_jet_realization
      (I := I) cov hcov g hmc x clock Ric U₀ W₀
  let U : ∀ (_ : Real) (y : M),
      HamiltonHarnackTwoForm (TangentSpace I y) :=
    fun r y => HamiltonHarnackTwoForm.ofTensor0S
      (I := I) (U_tensor r y) (hUskew r y)
  refine ⟨U, U_tensor, W, ?_, hUjoint, hWjoint, ?_, hWvalue,
    hDW, hDU, hUtime, hWtime⟩
  · intro r y
    exact HamiltonHarnackTwoForm.toTensor0S_ofTensor0S
      (I := I) (U_tensor r y) (hUskew r y)
  · apply HamiltonHarnackTwoForm.toTensor0S_injective (I := I)
    rw [show (U clock.time x).toTensor0S = U_tensor clock.time x by
      exact HamiltonHarnackTwoForm.toTensor0S_ofTensor0S
        (I := I) (U_tensor clock.time x) (hUskew clock.time x)]
    exact hUvalue

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/TriangularJets.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/FullyPulledDerivative.lean ======
section


open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [SigmaCompactSpace M] [T2Space M]

noncomputable def uhlenbeckPulledTensor0SAt
    {s : Nat} {x : M}
    (U : TangentSpace I x →L[Real] TangentSpace I x)
    (A : Tensor0SSpace s I x) : Tensor0SSpace s I x :=
  A.compContinuousLinearMap (fun _ : Fin s ↦ U)

omit [FiniteDimensional Real E] [CompleteSpace E]
    [IsManifold I ∞ M] [IsManifold I 2 M]
    [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem uhlenbeckPulledTensor0SAt_apply
    {s : Nat} {x : M}
    (U : TangentSpace I x →L[Real] TangentSpace I x)
    (A : Tensor0SSpace s I x) (slots : Fin s → TangentSpace I x) :
    uhlenbeckPulledTensor0SAt (I := I) U A slots = A (fun i ↦ U (slots i)) := by
  exact ContinuousMultilinearMap.compContinuousLinearMap_apply _ _ _

noncomputable def uhlenbeckPulledCovariantDerivativeAt
    {s : Nat}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x : M) (U : TangentSpace I x →L[Real] TangentSpace I x) :
    Tensor0SSpace (s + 1) I x :=
  uhlenbeckPulledTensor0SAt (I := I) U
    (totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov A x)

omit [CompleteSpace E] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem uhlenbeckPulledCovariantDerivativeAt_apply
    {s : Nat}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x : M) (U : TangentSpace I x →L[Real] TangentSpace I x)
    (slots : Fin (s + 1) → TangentSpace I x) :
    uhlenbeckPulledCovariantDerivativeAt (I := I) cov A x U slots =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov A x (fun i ↦ U (slots i)) := by
  exact uhlenbeckPulledTensor0SAt_apply (I := I) U _ slots

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem uhlenbeckPulledCovariantDerivativeAt_eq_realized
    {s : Nat}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (DA : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (hDA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) s cov A DA)
    (x : M) (U : TangentSpace I x →L[Real] TangentSpace I x)
    (slots : Fin (s + 1) → TangentSpace I x) :
    uhlenbeckPulledCovariantDerivativeAt (I := I) cov A x U slots =
      DA x (fun i => U (slots i)) := by
  classical
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    ⟨smoothExtensionTangent (I := I) x (U (slots 0)),
      smoothExtensionTangent_contMDiff (I := I) x (U (slots 0))⟩
  let rest : Fin s → TangentSpace I x :=
    fun i => U (slots i.succ)
  have hX : X x = U (slots 0) := by
    simp [X]
  have hcons :
      (Fin.cons (X x) rest : Fin (s + 1) → TangentSpace I x) =
        (fun i => U (slots i)) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [hX]
    | succ j => rfl
  have hreal := hDA X x rest
  have htotal := totalNabla0SFun_apply_section
    (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    s cov X A x rest
  rw [uhlenbeckPulledCovariantDerivativeAt_apply]
  calc
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov A x (fun i => U (slots i)) =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov A x (Fin.cons (X x) rest) := by rw [hcons]
    _ = nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov X A x rest := htotal
    _ = DA x (Fin.cons (X x) rest) := hreal.symm
    _ = DA x (fun i => U (slots i)) := by rw [hcons]

noncomputable def uhlenbeckPulledNablaKRm04At
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {Idx : Type*} [Fintype Idx]
    (basisAt : ∀ x : M, Module.Basis Idx Real (TangentSpace I x))
    (iota : MatrixComp M Idx) (t : Real) (x : M) (k : Nat) :
    Tensor0SSpace (4 + k) I x :=
  uhlenbeckPulledTensor0SAt (I := I)
    (uhlenbeckEndomorphismAt (basisAt x) iota t)
    (nablaKRm04Field (I := I) S t k x)

omit [SigmaCompactSpace M] in
@[simp] theorem uhlenbeckPulledNablaKRm04At_apply
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {Idx : Type*} [Fintype Idx]
    (basisAt : ∀ x : M, Module.Basis Idx Real (TangentSpace I x))
    (iota : MatrixComp M Idx) (t : Real) (x : M) (k : Nat)
    (slots : Fin (4 + k) → TangentSpace I x) :
    uhlenbeckPulledNablaKRm04At (I := I) S basisAt iota t x k slots =
      nablaKRm04Field (I := I) S t k x
        (fun a ↦ uhlenbeckEndomorphismAt (basisAt x) iota t (slots a)) := by
  exact uhlenbeckPulledTensor0SAt_apply (I := I) _ _ slots

omit [SigmaCompactSpace M] in
theorem uhlenbeckPulledNablaKRm04At_succ
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {Idx : Type*} [Fintype Idx]
    (basisAt : ∀ x : M, Module.Basis Idx Real (TangentSpace I x))
    (iota : MatrixComp M Idx) (t : Real) (x : M) (k : Nat) :
    uhlenbeckPulledNablaKRm04At (I := I) S basisAt iota t x (k + 1) =
      uhlenbeckPulledCovariantDerivativeAt (I := I)
        (S.family.connection t) (nablaKRm04Field (I := I) S t k) x
        (uhlenbeckEndomorphismAt (basisAt x) iota t) := by
  simp only [uhlenbeckPulledNablaKRm04At,
    uhlenbeckPulledCovariantDerivativeAt, nablaKRm04Field_succ]
  rfl

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/FullyPulledDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/HeatCommutator.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open scoped BigOperators

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

def covariantTensorSkewAction {q : Nat}
    (A : (Fin q -> Idx) -> Real) (c d : Idx) (b : Fin q -> Idx) : Real :=
  ∑ r : Fin q,
    ((if c = b r then A (Function.update b r d) else 0) -
      (if d = b r then A (Function.update b r c) else 0))

def curvatureSkewActionContraction {q : Nat}
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (DA : Idx -> (Fin q -> Idx) -> Real)
    (a : Idx) (b : Fin q -> Idx) : Real :=
  ∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
    R a e d c * covariantTensorSkewAction (DA e) c d b

def curvatureSlotActionContraction {q : Nat}
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (DA : Idx -> (Fin q -> Idx) -> Real)
    (a : Idx) (b : Fin q -> Idx) : Real :=
  2 * ∑ r : Fin q, ∑ e : Idx, ∑ d : Idx,
    R a e d (b r) * DA e (Function.update b r d)

theorem curvatureSkewActionContraction_eq_slots {q : Nat}
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (DA : Idx -> (Fin q -> Idx) -> Real)
    (hskew : ∀ a e c d, R a e c d = -R a e d c)
    (a : Idx) (b : Fin q -> Idx) :
    curvatureSkewActionContraction R DA a b =
      curvatureSlotActionContraction R DA a b := by
  classical
  have hslot (r : Fin q) (e : Idx) :
      (∑ c : Idx, ∑ d : Idx,
        R a e d c *
          ((if c = b r then DA e (Function.update b r d) else 0) -
            (if d = b r then DA e (Function.update b r c) else 0))) =
        2 * ∑ d : Idx,
          R a e d (b r) * DA e (Function.update b r d) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]
    have hfirst :
        (∑ c : Idx, ∑ d : Idx,
          if c = b r then R a e d c * DA e (Function.update b r d) else 0) =
          ∑ d : Idx, R a e d (b r) * DA e (Function.update b r d) := by
      rw [Finset.sum_eq_single (b r)]
      · simp
      · intro c _ hc
        simp [hc]
      · intro h
        exact False.elim (h (Finset.mem_univ (b r)))
    rw [hfirst]
    calc
      (∑ d : Idx, R a e d (b r) * DA e (Function.update b r d)) -
          ∑ c : Idx, R a e (b r) c * DA e (Function.update b r c) =
        (∑ d : Idx, R a e d (b r) * DA e (Function.update b r d)) -
          ∑ c : Idx, (-R a e c (b r)) * DA e (Function.update b r c) := by
            congr 1
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [hskew a e (b r) c]
      _ = 2 * ∑ d : Idx,
          R a e d (b r) * DA e (Function.update b r d) := by
            simp only [neg_mul, Finset.sum_neg_distrib]
            ring
  simp only [curvatureSkewActionContraction, curvatureSlotActionContraction,
    covariantTensorSkewAction, Finset.mul_sum]
  calc
    (∑ e : Idx, ∑ c : Idx, ∑ d : Idx, ∑ r : Fin q,
        R a e d c *
          ((if c = b r then DA e (Function.update b r d) else 0) -
            (if d = b r then DA e (Function.update b r c) else 0))) =
      ∑ r : Fin q, ∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
        R a e d c *
          ((if c = b r then DA e (Function.update b r d) else 0) -
            (if d = b r then DA e (Function.update b r c) else 0)) := by
          calc
            _ = ∑ e : Idx, ∑ c : Idx, ∑ r : Fin q, ∑ d : Idx,
                R a e d c *
                  ((if c = b r then DA e (Function.update b r d) else 0) -
                    (if d = b r then DA e (Function.update b r c) else 0)) := by
                  refine Finset.sum_congr rfl fun e _ ↦ ?_
                  refine Finset.sum_congr rfl fun c _ ↦ ?_
                  exact Finset.sum_comm
            _ = ∑ e : Idx, ∑ r : Fin q, ∑ c : Idx, ∑ d : Idx,
                R a e d c *
                  ((if c = b r then DA e (Function.update b r d) else 0) -
                    (if d = b r then DA e (Function.update b r c) else 0)) := by
                  refine Finset.sum_congr rfl fun e _ ↦ ?_
                  exact Finset.sum_comm
            _ = _ := Finset.sum_comm
    _ = ∑ r : Fin q, ∑ e : Idx,
        2 * ∑ d : Idx,
          R a e d (b r) * DA e (Function.update b r d) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          refine Finset.sum_congr rfl fun e _ ↦ hslot r e
    _ = ∑ r : Fin q, ∑ e : Idx, ∑ d : Idx,
        2 * (R a e d (b r) * DA e (Function.update b r d)) := by
          simp only [Finset.mul_sum]

omit [DecidableEq Idx] in
@[simp] theorem curvatureSlotActionContraction_zero
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (DA : Idx -> (Fin 0 -> Idx) -> Real)
    (a : Idx) (b : Fin 0 -> Idx) :
    curvatureSlotActionContraction R DA a b = 0 := by
  simp [curvatureSlotActionContraction]

omit [DecidableEq Idx] in
theorem curvatureSlotActionContraction_one
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (DA : Idx -> Idx -> Real) (a b : Idx) :
    curvatureSlotActionContraction R (fun e (slots : Fin 1 -> Idx) ↦ DA e (slots 0)) a
        (fun _ ↦ b) =
      2 * ∑ e : Idx, ∑ d : Idx, R a e d b * DA e d := by
  simp [curvatureSlotActionContraction]

def covariantTensorSecondDerivativeCommutatorComponents {q : Nat}
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (A : (Fin q -> Idx) -> Real)
    (D2A : Idx -> Idx -> (Fin q -> Idx) -> Real) : Prop :=
  forall a b slots,
    D2A a b slots - D2A b a slots =
      (1 / 2 : Real) * ∑ c : Idx, ∑ d : Idx,
        R a b d c * covariantTensorSkewAction A c d slots

theorem half_curvature_skew_action_eq_slots {q : Nat}
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (A : (Fin q -> Idx) -> Real)
    (hskewLast : forall a b c d, R a b c d = -R a b d c)
    (a b : Idx) (slots : Fin q -> Idx) :
    (1 / 2 : Real) * ∑ c : Idx, ∑ d : Idx,
        R a b d c * covariantTensorSkewAction A c d slots =
      ∑ r : Fin q, ∑ d : Idx,
        R a b d (slots r) * A (Function.update slots r d) := by
  classical
  have hslot (r : Fin q) :
      (∑ c : Idx, ∑ d : Idx,
          R a b d c *
            ((if c = slots r then A (Function.update slots r d) else 0) -
              (if d = slots r then A (Function.update slots r c) else 0))) =
        2 * ∑ d : Idx, R a b d (slots r) * A (Function.update slots r d) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
    have hfirst :
        (∑ c : Idx, ∑ d : Idx,
            if c = slots r then
              R a b d c * A (Function.update slots r d) else 0) =
          ∑ d : Idx,
            R a b d (slots r) * A (Function.update slots r d) := by
      rw [Finset.sum_eq_single (slots r)]
      · simp
      · intro c _ hc
        simp [hc]
      · intro h
        exact False.elim (h (Finset.mem_univ (slots r)))
    have hsecond :
        (∑ c : Idx, ∑ d : Idx,
            if d = slots r then
              R a b d c * A (Function.update slots r c) else 0) =
          ∑ c : Idx,
            R a b (slots r) c * A (Function.update slots r c) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single (slots r)]
      · simp
      · intro d _ hd
        simp [hd]
      · intro h
        exact False.elim (h (Finset.mem_univ (slots r)))
    rw [hfirst, hsecond]
    calc
      (∑ d : Idx, R a b d (slots r) * A (Function.update slots r d)) -
          ∑ c : Idx, R a b (slots r) c * A (Function.update slots r c) =
        (∑ d : Idx, R a b d (slots r) * A (Function.update slots r d)) -
          ∑ c : Idx, (-R a b c (slots r)) * A (Function.update slots r c) := by
            congr 1
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [hskewLast a b (slots r) c]
      _ = _ := by
        simp only [neg_mul, Finset.sum_neg_distrib]
        ring_nf
  simp only [covariantTensorSkewAction]
  calc
    (1 / 2 : Real) *
        (∑ c : Idx, ∑ d : Idx,
          R a b d c *
            ∑ r : Fin q,
              ((if c = slots r then A (Function.update slots r d) else 0) -
                (if d = slots r then A (Function.update slots r c) else 0))) =
      (1 / 2 : Real) *
        (∑ c : Idx, ∑ d : Idx, ∑ r : Fin q,
          R a b d c *
            ((if c = slots r then A (Function.update slots r d) else 0) -
              (if d = slots r then A (Function.update slots r c) else 0))) := by
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
    _ =
    (1 / 2 : Real) *
        ∑ r : Fin q, ∑ c : Idx, ∑ d : Idx,
          R a b d c *
            ((if c = slots r then A (Function.update slots r d) else 0) -
              (if d = slots r then A (Function.update slots r c) else 0)) := by
        congr 1
        calc
          (∑ c : Idx, ∑ d : Idx, ∑ r : Fin q,
              R a b d c *
                ((if c = slots r then A (Function.update slots r d) else 0) -
                  (if d = slots r then A (Function.update slots r c) else 0))) =
            ∑ c : Idx, ∑ r : Fin q, ∑ d : Idx,
              R a b d c *
                ((if c = slots r then A (Function.update slots r d) else 0) -
                  (if d = slots r then A (Function.update slots r c) else 0)) := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ = (1 / 2 : Real) *
        ∑ r : Fin q, 2 * ∑ d : Idx,
          R a b d (slots r) * A (Function.update slots r d) := by
      congr 1
      refine Finset.sum_congr rfl fun r _ => hslot r
    _ = _ := by
      simp only [Finset.mul_sum]
      ring_nf

theorem covariantTensorSecondDerivativeCommutatorComponents_eq_slots {q : Nat}
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (A : (Fin q -> Idx) -> Real)
    (D2A : Idx -> Idx -> (Fin q -> Idx) -> Real)
    (hcomm : covariantTensorSecondDerivativeCommutatorComponents R A D2A)
    (hskewLast : forall a b c d, R a b c d = -R a b d c)
    (a b : Idx) (slots : Fin q -> Idx) :
    D2A a b slots - D2A b a slots =
      ∑ r : Fin q, ∑ d : Idx,
        R a b d (slots r) * A (Function.update slots r d) := by
  rw [hcomm a b slots]
  exact half_curvature_skew_action_eq_slots R A hskewLast a b slots

def covariantTensorRicciSlotAction {q : Nat}
    (Ric : Idx -> Idx -> Real) (A : (Fin q -> Idx) -> Real)
    (b : Fin q -> Idx) : Real :=
  ∑ r : Fin q, ∑ c : Idx,
    Ric (b r) c * A (Function.update b r c)

def covariantTensorNablaRicciSlotAction {q : Nat}
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (A : (Fin q -> Idx) -> Real) (a : Idx) (b : Fin q -> Idx) : Real :=
  ∑ r : Fin q, ∑ c : Idx,
    nablaRic a (b r) c * A (Function.update b r c)

def ricciFlowConnectionVariationOrthonormal
    (nablaRic : Idx -> Idx -> Idx -> Real) (a b c : Idx) : Real :=
  -nablaRic a b c - nablaRic b a c + nablaRic c a b

def uhlenbeckTimeDerivativeOfCovariantDerivative {q : Nat}
    (Ric : Idx -> Idx -> Real) (nablaRic : Idx -> Idx -> Idx -> Real)
    (A : (Fin q -> Idx) -> Real) (DA : Idx -> (Fin q -> Idx) -> Real)
    (nablaDtA : Idx -> (Fin q -> Idx) -> Real)
    (a : Idx) (b : Fin q -> Idx) : Real :=
  nablaDtA a b -
      ∑ r : Fin q, ∑ c : Idx,
        ricciFlowConnectionVariationOrthonormal nablaRic a (b r) c *
          A (Function.update b r c) +
    (∑ c : Idx, Ric a c * DA c b) +
    covariantTensorRicciSlotAction Ric (DA a) b

def uhlenbeckCovariantDerivativeOfTimeDerivative {q : Nat}
    (Ric : Idx -> Idx -> Real) (nablaRic : Idx -> Idx -> Idx -> Real)
    (A : (Fin q -> Idx) -> Real) (DA : Idx -> (Fin q -> Idx) -> Real)
    (nablaDtA : Idx -> (Fin q -> Idx) -> Real)
    (a : Idx) (b : Fin q -> Idx) : Real :=
  nablaDtA a b + covariantTensorNablaRicciSlotAction nablaRic A a b +
    covariantTensorRicciSlotAction Ric (DA a) b

private theorem nablaRicciSkewAction_eq_slots {q : Nat}
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (A : (Fin q -> Idx) -> Real) (a : Idx) (b : Fin q -> Idx) :
    (∑ c : Idx, ∑ d : Idx,
        nablaRic c a d * covariantTensorSkewAction A c d b) =
      ∑ r : Fin q, ∑ c : Idx,
        (nablaRic (b r) a c - nablaRic c a (b r)) *
          A (Function.update b r c) := by
  classical
  simp only [covariantTensorSkewAction, Finset.mul_sum, mul_sub,
    mul_ite, mul_zero]
  calc
    (∑ c : Idx, ∑ d : Idx, ∑ r : Fin q,
        ((if c = b r then nablaRic c a d * A (Function.update b r d) else 0) -
          (if d = b r then nablaRic c a d * A (Function.update b r c) else 0))) =
      ∑ r : Fin q, ∑ c : Idx, ∑ d : Idx,
        ((if c = b r then nablaRic c a d * A (Function.update b r d) else 0) -
          (if d = b r then nablaRic c a d * A (Function.update b r c) else 0)) := by
            calc
              _ = ∑ c : Idx, ∑ r : Fin q, ∑ d : Idx,
                  ((if c = b r then nablaRic c a d * A (Function.update b r d) else 0) -
                    (if d = b r then nablaRic c a d * A (Function.update b r c) else 0)) := by
                      refine Finset.sum_congr rfl fun c _ ↦ ?_
                      exact Finset.sum_comm
              _ = _ := Finset.sum_comm
    _ = ∑ r : Fin q,
        ((∑ d : Idx, nablaRic (b r) a d * A (Function.update b r d)) -
          ∑ c : Idx, nablaRic c a (b r) * A (Function.update b r c)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [Finset.sum_sub_distrib]
            congr 1
            · rw [Finset.sum_eq_single (b r)]
              · simp
              · intro c _ hc
                simp [hc]
              · intro h
                exact False.elim (h (Finset.mem_univ (b r)))
            · refine Finset.sum_congr rfl fun c _ ↦ ?_
              simp
    _ = ∑ r : Fin q, ∑ c : Idx,
        (nablaRic (b r) a c - nablaRic c a (b r)) *
          A (Function.update b r c) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            calc
              (∑ d : Idx, nablaRic (b r) a d * A (Function.update b r d)) -
                  ∑ c : Idx, nablaRic c a (b r) * A (Function.update b r c) =
                ∑ c : Idx,
                  (nablaRic (b r) a c * A (Function.update b r c) -
                    nablaRic c a (b r) * A (Function.update b r c)) := by
                      rw [Finset.sum_sub_distrib]
              _ = _ := by
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                ring

theorem uhlenbeck_time_covariantDerivative_commutator {q : Nat}
    (Ric : Idx -> Idx -> Real) (nablaRic : Idx -> Idx -> Idx -> Real)
    (A : (Fin q -> Idx) -> Real) (DA : Idx -> (Fin q -> Idx) -> Real)
    (nablaDtA : Idx -> (Fin q -> Idx) -> Real)
    (a : Idx) (b : Fin q -> Idx) :
    uhlenbeckTimeDerivativeOfCovariantDerivative Ric nablaRic A DA nablaDtA a b -
        uhlenbeckCovariantDerivativeOfTimeDerivative Ric nablaRic A DA nablaDtA a b =
      (∑ c : Idx, ∑ d : Idx,
        nablaRic c a d * covariantTensorSkewAction A c d b) +
      ∑ c : Idx, Ric a c * DA c b := by
  classical
  rw [nablaRicciSkewAction_eq_slots]
  have hconnection :
      -(∑ r : Fin q, ∑ c : Idx,
          ricciFlowConnectionVariationOrthonormal nablaRic a (b r) c *
            A (Function.update b r c)) -
          covariantTensorNablaRicciSlotAction nablaRic A a b =
        ∑ r : Fin q, ∑ c : Idx,
          (nablaRic (b r) a c - nablaRic c a (b r)) *
            A (Function.update b r c) := by
    rw [covariantTensorNablaRicciSlotAction]
    calc
      _ = ∑ r : Fin q, ∑ c : Idx,
          (-(ricciFlowConnectionVariationOrthonormal nablaRic a (b r) c *
              A (Function.update b r c)) -
            nablaRic a (b r) c * A (Function.update b r c)) := by
              simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      _ = _ := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [ricciFlowConnectionVariationOrthonormal]
        ring
  calc
    uhlenbeckTimeDerivativeOfCovariantDerivative Ric nablaRic A DA nablaDtA a b -
        uhlenbeckCovariantDerivativeOfTimeDerivative Ric nablaRic A DA nablaDtA a b =
      (-(∑ r : Fin q, ∑ c : Idx,
          ricciFlowConnectionVariationOrthonormal nablaRic a (b r) c *
            A (Function.update b r c)) -
        covariantTensorNablaRicciSlotAction nablaRic A a b) +
          ∑ c : Idx, Ric a c * DA c b := by
            simp only [uhlenbeckTimeDerivativeOfCovariantDerivative,
              uhlenbeckCovariantDerivativeOfTimeDerivative]
            ring
    _ = _ := by rw [hconnection]

omit [DecidableEq Idx] in
theorem uhlenbeck_time_covariantDerivative_commutator_zero
    (Ric : Idx -> Idx -> Real) (nablaRic : Idx -> Idx -> Idx -> Real)
    (A : (Fin 0 -> Idx) -> Real) (DA : Idx -> (Fin 0 -> Idx) -> Real)
    (nablaDtA : Idx -> (Fin 0 -> Idx) -> Real)
    (a : Idx) (b : Fin 0 -> Idx) :
    uhlenbeckTimeDerivativeOfCovariantDerivative Ric nablaRic A DA nablaDtA a b -
        uhlenbeckCovariantDerivativeOfTimeDerivative Ric nablaRic A DA nablaDtA a b =
      ∑ c : Idx, Ric a c * DA c b := by
  classical
  simpa [covariantTensorSkewAction] using
    uhlenbeck_time_covariantDerivative_commutator
      (Ric := Ric) (nablaRic := nablaRic) (A := A) (DA := DA)
      (nablaDtA := nablaDtA) a b

def prependCovariantDerivativeComponents {q : Nat}
    (DA : Idx -> (Fin q -> Idx) -> Real) (slots : Fin (q + 1) -> Idx) : Real :=
  DA (slots 0) (fun r ↦ slots r.succ)

omit [Fintype Idx] [DecidableEq Idx] in
private theorem prependCovariantDerivativeComponents_update_zero {q : Nat}
    (DA : Idx -> (Fin q -> Idx) -> Real) (e c : Idx) (b : Fin q -> Idx) :
    prependCovariantDerivativeComponents DA
        (Function.update (Fin.cons e b) 0 c) =
      DA c b := by
  classical
  simp [prependCovariantDerivativeComponents, Function.update]

omit [Fintype Idx] [DecidableEq Idx] in
private theorem prependCovariantDerivativeComponents_update_succ {q : Nat}
    (DA : Idx -> (Fin q -> Idx) -> Real) (e c : Idx) (b : Fin q -> Idx)
    (r : Fin q) :
    prependCovariantDerivativeComponents DA
        (Function.update (Fin.cons e b) r.succ c) =
      DA e (Function.update b r c) := by
  classical
  have hzero : ¬(0 : Fin (q + 1)) = r.succ := by
    exact (Fin.succ_ne_zero r) ∘ Eq.symm
  simp only [prependCovariantDerivativeComponents, Function.update_apply,
    hzero, ite_false, Fin.cons_zero, Fin.cons_succ, Fin.succ_inj]
  apply congrArg (DA e)
  funext r₁
  simp only [Function.update_apply]

omit [Fintype Idx] in
private theorem covariantTensorSkewAction_prepend {q : Nat}
    (DA : Idx -> (Fin q -> Idx) -> Real) (c d e : Idx)
    (b : Fin q -> Idx) :
    covariantTensorSkewAction (prependCovariantDerivativeComponents DA) c d
        (Fin.cons e b) =
      ((if c = e then DA d b else 0) - (if d = e then DA c b else 0)) +
        covariantTensorSkewAction (DA e) c d b := by
  classical
  rw [covariantTensorSkewAction, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ,
    prependCovariantDerivativeComponents_update_zero,
    prependCovariantDerivativeComponents_update_succ]
  rfl

omit [Fintype Idx] in
private theorem covariantTensorSkewAction_swap {q : Nat}
    (A : (Fin q -> Idx) -> Real) (c d : Idx) (b : Fin q -> Idx) :
    covariantTensorSkewAction A d c b =
      -covariantTensorSkewAction A c d b := by
  simp only [covariantTensorSkewAction]
  calc
    (∑ r, ((if d = b r then A (Function.update b r c) else 0) -
        (if c = b r then A (Function.update b r d) else 0))) =
      ∑ r, -((if c = b r then A (Function.update b r d) else 0) -
        (if d = b r then A (Function.update b r c) else 0)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
    _ = -(∑ r, ((if c = b r then A (Function.update b r d) else 0) -
        (if d = b r then A (Function.update b r c) else 0))) :=
      by simp only [Finset.sum_neg_distrib]

def nablaCurvatureSkewActionContraction {q : Nat}
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (A : (Fin q -> Idx) -> Real) (a : Idx) (b : Fin q -> Idx) : Real :=
  ∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
    nablaR e e a d c * covariantTensorSkewAction A c d b

def gradientCurvatureSkewActionContraction {q : Nat}
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (DA : Idx -> (Fin q -> Idx) -> Real)
    (a : Idx) (b : Fin q -> Idx) : Real :=
  ∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
    R e a d c *
      covariantTensorSkewAction (prependCovariantDerivativeComponents DA)
        c d (Fin.cons e b)

def roughLaplacianCovariantDerivativeComponents {q : Nat}
    (D3A : Idx -> Idx -> Idx -> (Fin q -> Idx) -> Real)
    (a : Idx) (b : Fin q -> Idx) : Real :=
  ∑ e : Idx, D3A e e a b

def covariantDerivativeRoughLaplacianComponents {q : Nat}
    (D3A : Idx -> Idx -> Idx -> (Fin q -> Idx) -> Real)
    (a : Idx) (b : Fin q -> Idx) : Real :=
  ∑ e : Idx, D3A a e e b

def differentiatedTensorRicciIdentityComponents {q : Nat}
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (A : (Fin q -> Idx) -> Real)
    (DA : Idx -> (Fin q -> Idx) -> Real)
    (D3A : Idx -> Idx -> Idx -> (Fin q -> Idx) -> Real) : Prop :=
  ∀ e a b,
    D3A e e a b - D3A e a e b =
      (1 / 2 : Real) *
        ((∑ c : Idx, ∑ d : Idx,
            nablaR e e a d c * covariantTensorSkewAction A c d b) +
          ∑ c : Idx, ∑ d : Idx,
            R e a d c * covariantTensorSkewAction (DA e) c d b)

def tensorGradientRicciIdentityComponents {q : Nat}
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (DA : Idx -> (Fin q -> Idx) -> Real)
    (D3A : Idx -> Idx -> Idx -> (Fin q -> Idx) -> Real) : Prop :=
  ∀ e a b,
    D3A e a e b - D3A a e e b =
      (1 / 2 : Real) *
        ∑ c : Idx, ∑ d : Idx,
          R e a d c *
            covariantTensorSkewAction (prependCovariantDerivativeComponents DA)
              c d (Fin.cons e b)

def contractedCurvatureDerivativeComponents
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real) : Prop :=
  ∀ a c d,
    (∑ e : Idx, nablaR e e a d c) =
      nablaRic c a d - nablaRic d a c

def curvatureRicciTraceComponents
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real) : Prop :=
  ∀ a d, (∑ e : Idx, R e a d e) = Ric a d

omit [DecidableEq Idx] in
private theorem half_skewDifference_contraction
    (F K : Idx -> Idx -> Real)
    (hK : ∀ c d, K d c = -K c d) :
    (1 / 2 : Real) * ∑ c : Idx, ∑ d : Idx,
        (F c d - F d c) * K c d =
      ∑ c : Idx, ∑ d : Idx, F c d * K c d := by
  classical
  have hswap :
      (∑ c : Idx, ∑ d : Idx, F d c * K c d) =
        -∑ c : Idx, ∑ d : Idx, F c d * K c d := by
    calc
      (∑ c : Idx, ∑ d : Idx, F d c * K c d) =
          ∑ d : Idx, ∑ c : Idx, F c d * K d c := by
            rw [Finset.sum_comm]
      _ = ∑ d : Idx, ∑ c : Idx, -(F c d * K c d) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hK c d]
        ring
      _ = -∑ d : Idx, ∑ c : Idx, F c d * K c d := by
        simp only [Finset.sum_neg_distrib]
      _ = -∑ c : Idx, ∑ d : Idx, F c d * K c d := by
        rw [Finset.sum_comm]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hswap]
  ring

private theorem nablaCurvatureSkewActionContraction_eq
    {q : Nat}
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (A : (Fin q -> Idx) -> Real)
    (hcontract : contractedCurvatureDerivativeComponents nablaR nablaRic)
    (a : Idx) (b : Fin q -> Idx) :
    (1 / 2 : Real) * nablaCurvatureSkewActionContraction nablaR A a b =
      ∑ c : Idx, ∑ d : Idx,
        nablaRic c a d * covariantTensorSkewAction A c d b := by
  classical
  rw [nablaCurvatureSkewActionContraction]
  calc
    (1 / 2 : Real) *
        (∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
          nablaR e e a d c * covariantTensorSkewAction A c d b) =
      (1 / 2 : Real) *
        ∑ c : Idx, ∑ d : Idx,
          (∑ e : Idx, nablaR e e a d c) *
            covariantTensorSkewAction A c d b := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Finset.sum_comm]
              simp only [Finset.sum_mul]
    _ = (1 / 2 : Real) *
        ∑ c : Idx, ∑ d : Idx,
          (nablaRic c a d - nablaRic d a c) *
            covariantTensorSkewAction A c d b := by
              congr 1
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              rw [hcontract a c d]
    _ = _ := half_skewDifference_contraction
      (fun c d ↦ nablaRic c a d)
      (fun c d ↦ covariantTensorSkewAction A c d b)
      (fun c d ↦ covariantTensorSkewAction_swap A c d b)

private theorem gradientCurvatureSkewActionContraction_eq
    {q : Nat}
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (DA : Idx -> (Fin q -> Idx) -> Real)
    (hskew : ∀ e a c d, R e a c d = -R e a d c)
    (htrace : curvatureRicciTraceComponents R Ric)
    (a : Idx) (b : Fin q -> Idx) :
    gradientCurvatureSkewActionContraction R DA a b =
      2 * (∑ d : Idx, Ric a d * DA d b) +
        (∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
          R e a d c * covariantTensorSkewAction (DA e) c d b) := by
  classical
  rw [gradientCurvatureSkewActionContraction]
  simp_rw [covariantTensorSkewAction_prepend]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  calc
    (∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
        R e a d c *
          ((if c = e then DA d b else 0) - (if d = e then DA c b else 0))) =
      ∑ e : Idx, 2 * ∑ d : Idx, R e a d e * DA d b := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
        have hfirst :
            (∑ c : Idx, ∑ d : Idx,
              if c = e then R e a d c * DA d b else 0) =
              ∑ d : Idx, R e a d e * DA d b := by
          rw [Finset.sum_eq_single e]
          · simp
          · intro c _ hc
            simp [hc]
          · intro h
            exact False.elim (h (Finset.mem_univ e))
        have hsecond :
            (∑ c : Idx, ∑ d : Idx,
              if d = e then R e a d c * DA c b else 0) =
              ∑ c : Idx, R e a e c * DA c b := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_eq_single e]
          · simp
          · intro d _ hd
            simp [hd]
          · intro h
            exact False.elim (h (Finset.mem_univ e))
        rw [hfirst, hsecond]
        calc
          (∑ d : Idx, R e a d e * DA d b) -
              ∑ c : Idx, R e a e c * DA c b =
            (∑ d : Idx, R e a d e * DA d b) -
              ∑ c : Idx, (-R e a c e) * DA c b := by
                congr 1
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                rw [hskew e a e c]
          _ = 2 * ∑ d : Idx, R e a d e * DA d b := by
                simp only [neg_mul, Finset.sum_neg_distrib]
                ring
    _ = 2 * ∑ d : Idx, Ric a d * DA d b := by
      simp only [Finset.mul_sum]
      calc
        (∑ e : Idx, ∑ d : Idx, 2 * (R e a d e * DA d b)) =
          ∑ d : Idx, 2 * ((∑ e : Idx, R e a d e) * DA d b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            calc
              (∑ e : Idx, 2 * (R e a d e * DA d b)) =
                  2 * ∑ e : Idx, R e a d e * DA d b := by
                    rw [Finset.mul_sum]
              _ = 2 * ((∑ e : Idx, R e a d e) * DA d b) := by
                    rw [Finset.sum_mul]
        _ = _ := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [htrace a d]

theorem uhlenbeck_roughLaplacian_covariantDerivative_commutator
    {q : Nat}
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (A : (Fin q -> Idx) -> Real)
    (DA : Idx -> (Fin q -> Idx) -> Real)
    (D3A : Idx -> Idx -> Idx -> (Fin q -> Idx) -> Real)
    (hdiff : differentiatedTensorRicciIdentityComponents R nablaR A DA D3A)
    (hgrad : tensorGradientRicciIdentityComponents R DA D3A)
    (hcontract : contractedCurvatureDerivativeComponents nablaR nablaRic)
    (hskew : ∀ e a c d, R e a c d = -R e a d c)
    (htrace : curvatureRicciTraceComponents R Ric)
    (a : Idx) (b : Fin q -> Idx) :
    roughLaplacianCovariantDerivativeComponents D3A a b -
        covariantDerivativeRoughLaplacianComponents D3A a b =
      (∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
        R e a d c * covariantTensorSkewAction (DA e) c d b) +
      (∑ d : Idx, Ric a d * DA d b) +
      ∑ c : Idx, ∑ d : Idx,
        nablaRic c a d * covariantTensorSkewAction A c d b := by
  classical
  have htraceDiff :
      roughLaplacianCovariantDerivativeComponents D3A a b -
          covariantDerivativeRoughLaplacianComponents D3A a b =
        (1 / 2 : Real) *
            (nablaCurvatureSkewActionContraction nablaR A a b +
              (∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
                R e a d c * covariantTensorSkewAction (DA e) c d b)) +
          (1 / 2 : Real) *
            gradientCurvatureSkewActionContraction R DA a b := by
    rw [roughLaplacianCovariantDerivativeComponents,
      covariantDerivativeRoughLaplacianComponents]
    calc
      (∑ e : Idx, D3A e e a b) - ∑ e : Idx, D3A a e e b =
        ∑ e : Idx,
          ((D3A e e a b - D3A e a e b) +
            (D3A e a e b - D3A a e e b)) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              ring
      _ = ∑ e : Idx,
          ((1 / 2 : Real) *
              ((∑ c : Idx, ∑ d : Idx,
                  nablaR e e a d c * covariantTensorSkewAction A c d b) +
                ∑ c : Idx, ∑ d : Idx,
                  R e a d c * covariantTensorSkewAction (DA e) c d b) +
            (1 / 2 : Real) *
              ∑ c : Idx, ∑ d : Idx,
                R e a d c *
                  covariantTensorSkewAction (prependCovariantDerivativeComponents DA)
                    c d (Fin.cons e b)) := by
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              rw [hdiff e a b, hgrad e a b]
      _ = _ := by
        simp only [mul_add, Finset.mul_sum,
          Finset.sum_add_distrib,
          nablaCurvatureSkewActionContraction,
          gradientCurvatureSkewActionContraction]
  rw [htraceDiff, mul_add,
    nablaCurvatureSkewActionContraction_eq nablaR nablaRic A hcontract a b,
    gradientCurvatureSkewActionContraction_eq R Ric DA hskew htrace a b]
  ring

theorem uhlenbeck_heat_covariantDerivative_commutator
    {q : Nat}
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (A : (Fin q -> Idx) -> Real)
    (DA : Idx -> (Fin q -> Idx) -> Real)
    (nablaDtA : Idx -> (Fin q -> Idx) -> Real)
    (D3A : Idx -> Idx -> Idx -> (Fin q -> Idx) -> Real)
    (hdiff : differentiatedTensorRicciIdentityComponents R nablaR A DA D3A)
    (hgrad : tensorGradientRicciIdentityComponents R DA D3A)
    (hcontract : contractedCurvatureDerivativeComponents nablaR nablaRic)
    (hskewFirst : ∀ a e c d, R a e c d = -R e a c d)
    (hskewLast : ∀ a e c d, R a e c d = -R a e d c)
    (htrace : curvatureRicciTraceComponents R Ric)
    (a : Idx) (b : Fin q -> Idx) :
    (uhlenbeckTimeDerivativeOfCovariantDerivative
          Ric nablaRic A DA nablaDtA a b -
        roughLaplacianCovariantDerivativeComponents D3A a b) -
      (uhlenbeckCovariantDerivativeOfTimeDerivative
          Ric nablaRic A DA nablaDtA a b -
        covariantDerivativeRoughLaplacianComponents D3A a b) =
      curvatureSlotActionContraction R DA a b := by
  classical
  have htime := uhlenbeck_time_covariantDerivative_commutator
    (Ric := Ric) (nablaRic := nablaRic) (A := A) (DA := DA)
    (nablaDtA := nablaDtA) a b
  have hspace := uhlenbeck_roughLaplacian_covariantDerivative_commutator
    (R := R) (nablaR := nablaR) (Ric := Ric) (nablaRic := nablaRic)
    (A := A) (DA := DA) (D3A := D3A) hdiff hgrad hcontract
    hskewLast htrace a b
  calc
    (uhlenbeckTimeDerivativeOfCovariantDerivative
          Ric nablaRic A DA nablaDtA a b -
        roughLaplacianCovariantDerivativeComponents D3A a b) -
      (uhlenbeckCovariantDerivativeOfTimeDerivative
          Ric nablaRic A DA nablaDtA a b -
        covariantDerivativeRoughLaplacianComponents D3A a b) =
        (uhlenbeckTimeDerivativeOfCovariantDerivative
            Ric nablaRic A DA nablaDtA a b -
          uhlenbeckCovariantDerivativeOfTimeDerivative
            Ric nablaRic A DA nablaDtA a b) -
        (roughLaplacianCovariantDerivativeComponents D3A a b -
          covariantDerivativeRoughLaplacianComponents D3A a b) := by
            ring
    _ =
        -(∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
          R e a d c * covariantTensorSkewAction (DA e) c d b) := by
            rw [htime, hspace]
            ring
    _ = curvatureSkewActionContraction R DA a b := by
      rw [curvatureSkewActionContraction]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [hskewFirst e a d c]
      ring
    _ = curvatureSlotActionContraction R DA a b :=
      curvatureSkewActionContraction_eq_slots R DA hskewLast a b

theorem uhlenbeck_heat_covariantDerivative_commutator_slots
    {q : Nat}
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (A : (Fin q -> Idx) -> Real)
    (DA : Idx -> (Fin q -> Idx) -> Real)
    (nablaDtA : Idx -> (Fin q -> Idx) -> Real)
    (D3A : Idx -> Idx -> Idx -> (Fin q -> Idx) -> Real)
    (hdiff : differentiatedTensorRicciIdentityComponents R nablaR A DA D3A)
    (hgrad : tensorGradientRicciIdentityComponents R DA D3A)
    (hcontract : contractedCurvatureDerivativeComponents nablaR nablaRic)
    (hskewFirst : ∀ a e c d, R a e c d = -R e a c d)
    (hskewLast : ∀ a e c d, R a e c d = -R a e d c)
    (htrace : curvatureRicciTraceComponents R Ric)
    (a : Idx) (b : Fin q -> Idx) :
    (uhlenbeckTimeDerivativeOfCovariantDerivative
          Ric nablaRic A DA nablaDtA a b -
        roughLaplacianCovariantDerivativeComponents D3A a b) -
      (uhlenbeckCovariantDerivativeOfTimeDerivative
          Ric nablaRic A DA nablaDtA a b -
        covariantDerivativeRoughLaplacianComponents D3A a b) =
      2 * ∑ r : Fin q, ∑ e : Idx, ∑ d : Idx,
        R a e d (b r) * DA e (Function.update b r d) := by
  rw [uhlenbeck_heat_covariantDerivative_commutator
    R nablaR Ric nablaRic A DA nablaDtA D3A hdiff hgrad hcontract
    hskewFirst hskewLast htrace a b]
  rfl

theorem uhlenbeck_heat_covariantDerivative_commutator_zero
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (A : (Fin 0 -> Idx) -> Real)
    (DA : Idx -> (Fin 0 -> Idx) -> Real)
    (nablaDtA : Idx -> (Fin 0 -> Idx) -> Real)
    (D3A : Idx -> Idx -> Idx -> (Fin 0 -> Idx) -> Real)
    (hdiff : differentiatedTensorRicciIdentityComponents R nablaR A DA D3A)
    (hgrad : tensorGradientRicciIdentityComponents R DA D3A)
    (hcontract : contractedCurvatureDerivativeComponents nablaR nablaRic)
    (hskewFirst : ∀ a e c d, R a e c d = -R e a c d)
    (hskewLast : ∀ a e c d, R a e c d = -R a e d c)
    (htrace : curvatureRicciTraceComponents R Ric)
    (a : Idx) (b : Fin 0 -> Idx) :
    (uhlenbeckTimeDerivativeOfCovariantDerivative
          Ric nablaRic A DA nablaDtA a b -
        roughLaplacianCovariantDerivativeComponents D3A a b) -
      (uhlenbeckCovariantDerivativeOfTimeDerivative
          Ric nablaRic A DA nablaDtA a b -
        covariantDerivativeRoughLaplacianComponents D3A a b) = 0 := by
  rw [uhlenbeck_heat_covariantDerivative_commutator
    R nablaR Ric nablaRic A DA nablaDtA D3A hdiff hgrad hcontract
    hskewFirst hskewLast htrace a b]
  exact curvatureSlotActionContraction_zero R DA a b

theorem uhlenbeck_heat_covariantDerivative_commutator_one
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (A : Idx -> Real)
    (DA : Idx -> Idx -> Real)
    (nablaDtA : Idx -> Idx -> Real)
    (D3A : Idx -> Idx -> Idx -> Idx -> Real)
    (hdiff : differentiatedTensorRicciIdentityComponents R nablaR
      (fun slots : Fin 1 -> Idx ↦ A (slots 0))
      (fun e (slots : Fin 1 -> Idx) ↦ DA e (slots 0))
      (fun e f a (slots : Fin 1 -> Idx) ↦ D3A e f a (slots 0)))
    (hgrad : tensorGradientRicciIdentityComponents R
      (fun e (slots : Fin 1 -> Idx) ↦ DA e (slots 0))
      (fun e f a (slots : Fin 1 -> Idx) ↦ D3A e f a (slots 0)))
    (hcontract : contractedCurvatureDerivativeComponents nablaR nablaRic)
    (hskewFirst : ∀ a e c d, R a e c d = -R e a c d)
    (hskewLast : ∀ a e c d, R a e c d = -R a e d c)
    (htrace : curvatureRicciTraceComponents R Ric)
    (a b : Idx) :
    (uhlenbeckTimeDerivativeOfCovariantDerivative Ric nablaRic
          (fun slots : Fin 1 -> Idx ↦ A (slots 0))
          (fun e (slots : Fin 1 -> Idx) ↦ DA e (slots 0))
          (fun e (slots : Fin 1 -> Idx) ↦ nablaDtA e (slots 0))
          a (fun _ : Fin 1 ↦ b) -
        roughLaplacianCovariantDerivativeComponents
          (fun e f a (slots : Fin 1 -> Idx) ↦ D3A e f a (slots 0))
          a (fun _ : Fin 1 ↦ b)) -
      (uhlenbeckCovariantDerivativeOfTimeDerivative Ric nablaRic
          (fun slots : Fin 1 -> Idx ↦ A (slots 0))
          (fun e (slots : Fin 1 -> Idx) ↦ DA e (slots 0))
          (fun e (slots : Fin 1 -> Idx) ↦ nablaDtA e (slots 0))
          a (fun _ : Fin 1 ↦ b) -
        covariantDerivativeRoughLaplacianComponents
          (fun e f a (slots : Fin 1 -> Idx) ↦ D3A e f a (slots 0))
          a (fun _ : Fin 1 ↦ b)) =
      2 * ∑ e : Idx, ∑ d : Idx, R a e d b * DA e d := by
  rw [uhlenbeck_heat_covariantDerivative_commutator
    R nablaR Ric nablaRic (fun slots : Fin 1 -> Idx ↦ A (slots 0))
    (fun e (slots : Fin 1 -> Idx) ↦ DA e (slots 0))
    (fun e (slots : Fin 1 -> Idx) ↦ nablaDtA e (slots 0))
    (fun e f a (slots : Fin 1 -> Idx) ↦ D3A e f a (slots 0))
    hdiff hgrad hcontract hskewFirst hskewLast htrace a
    (fun _ : Fin 1 ↦ b)]
  exact curvatureSlotActionContraction_one R DA a b

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/HeatCommutator.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/PEvolution.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open scoped BigOperators

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

def hamiltonPComponent
    (nablaRic : Idx -> Idx -> Idx -> Real) (a b c : Idx) : Real :=
  nablaRic a b c - nablaRic b a c

def hamiltonPTimeDerivativeComponent
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nablaDtRic : Idx -> Idx -> Idx -> Real)
    (a b c : Idx) : Real :=
  nablaDtRic a b c - nablaDtRic b a c -
    ∑ p : Idx,
      ricciFlowConnectionVariationOrthonormal nablaRic a c p * Ric p b +
    ∑ p : Idx,
      ricciFlowConnectionVariationOrthonormal nablaRic b c p * Ric p a

def hamiltonRawRicciReactionComponent
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real) (b c : Idx) : Real :=
  2 * ∑ d : Idx, ∑ e : Idx, R b d e c * Ric d e -
    2 * ∑ d : Idx, Ric b d * Ric d c

def hamiltonNablaRawRicciReactionComponent
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (a b c : Idx) : Real :=
  2 * ∑ d : Idx, ∑ e : Idx,
    (nablaR a b d e c * Ric d e + R b d e c * nablaRic a d e) -
  2 * ∑ d : Idx,
    (nablaRic a b d * Ric d c + Ric b d * nablaRic a d c)

def hamiltonNablaRicciReactionComponent
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (a b c : Idx) : Real :=
  2 * ∑ d : Idx, ∑ e : Idx,
    (nablaR a b d e c * Ric d e + R b d e c * nablaRic a d e)

omit [DecidableEq Idx] in
theorem hamilton_ricci_reaction_uhlenbeck_correction
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (hRic : forall a b, Ric a b = Ric b a)
    (hNablaRic : forall a b c, nablaRic a b c = nablaRic a c b)
    (a b c : Idx) :
    hamiltonNablaRawRicciReactionComponent R nablaR Ric nablaRic a b c +
        covariantTensorNablaRicciSlotAction nablaRic
          (fun slots : Fin 2 -> Idx => Ric (slots 0) (slots 1)) a
          (fun q : Fin 2 => if q = 0 then b else c) +
      covariantTensorRicciSlotAction Ric
          (fun slots : Fin 2 -> Idx => nablaRic a (slots 0) (slots 1))
          (fun q : Fin 2 => if q = 0 then b else c) =
      hamiltonNablaRicciReactionComponent R nablaR Ric nablaRic a b c := by
  classical
  simp only [hamiltonNablaRawRicciReactionComponent,
    hamiltonNablaRicciReactionComponent,
    covariantTensorNablaRicciSlotAction, covariantTensorRicciSlotAction,
    Fin.sum_univ_two, Function.update_apply]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one]
  have hOne :
      (∑ d : Idx, nablaRic a b d * Ric d c) =
        ∑ d : Idx, Ric c d * nablaRic a b d := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hRic d c]
    ring
  have hTwo :
      (∑ d : Idx, Ric b d * nablaRic a d c) =
        ∑ d : Idx, nablaRic a c d * Ric b d := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hNablaRic a d c]
    ring
  simp only [Finset.sum_add_distrib]
  rw [hOne, hTwo]
  ring

def hamiltonPEvolutionReactionComponent
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (a b c : Idx) : Real :=
  2 * ∑ d : Idx, ∑ e : Idx,
      R a d e b * hamiltonPComponent nablaRic d e c +
    2 * ∑ d : Idx, ∑ e : Idx,
      R a d e c * hamiltonPComponent nablaRic d b e +
    2 * ∑ d : Idx, ∑ e : Idx,
      R b d e c * hamiltonPComponent nablaRic a d e -
    2 * ∑ d : Idx, ∑ e : Idx, Ric d e * nablaR d a b e c

def uhlenbeckHeatNablaRicciComponent
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nablaDtRic : Idx -> Idx -> Idx -> Real)
    (nabla3Ric : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (a b c : Idx) : Real :=
  uhlenbeckTimeDerivativeOfCovariantDerivative Ric nablaRic
      (fun slots : Fin 2 -> Idx => Ric (slots 0) (slots 1))
      (fun e (slots : Fin 2 -> Idx) => nablaRic e (slots 0) (slots 1))
      (fun e (slots : Fin 2 -> Idx) => nablaDtRic e (slots 0) (slots 1))
      a (fun q : Fin 2 => if q = 0 then b else c) -
    roughLaplacianCovariantDerivativeComponents
      (fun e f d (slots : Fin 2 -> Idx) => nabla3Ric e f d (slots 0) (slots 1))
      a (fun q : Fin 2 => if q = 0 then b else c)

def uhlenbeckNablaHeatRicciComponent
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nablaDtRic : Idx -> Idx -> Idx -> Real)
    (nabla3Ric : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (a b c : Idx) : Real :=
  uhlenbeckCovariantDerivativeOfTimeDerivative Ric nablaRic
      (fun slots : Fin 2 -> Idx => Ric (slots 0) (slots 1))
      (fun e (slots : Fin 2 -> Idx) => nablaRic e (slots 0) (slots 1))
      (fun e (slots : Fin 2 -> Idx) => nablaDtRic e (slots 0) (slots 1))
      a (fun q : Fin 2 => if q = 0 then b else c) -
    covariantDerivativeRoughLaplacianComponents
      (fun e f d (slots : Fin 2 -> Idx) => nabla3Ric e f d (slots 0) (slots 1))
      a (fun q : Fin 2 => if q = 0 then b else c)

omit [DecidableEq Idx] in
theorem uhlenbeck_nabla_heat_ricci_eq_hamilton_reaction
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nablaDtRic : Idx -> Idx -> Idx -> Real)
    (nabla3Ric : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (hRic : forall a b, Ric a b = Ric b a)
    (hNablaRic : forall a b c, nablaRic a b c = nablaRic a c b)
    (hRaw : forall a b c,
      nablaDtRic a b c -
          covariantDerivativeRoughLaplacianComponents
            (fun e f d (slots : Fin 2 -> Idx) =>
              nabla3Ric e f d (slots 0) (slots 1)) a
            (fun q : Fin 2 => if q = 0 then b else c) =
        hamiltonNablaRawRicciReactionComponent
          R nablaR Ric nablaRic a b c)
    (a b c : Idx) :
    uhlenbeckNablaHeatRicciComponent
        Ric nablaRic nablaDtRic nabla3Ric a b c =
      hamiltonNablaRicciReactionComponent R nablaR Ric nablaRic a b c := by
  have hCorrection := hamilton_ricci_reaction_uhlenbeck_correction
    R nablaR Ric nablaRic hRic hNablaRic a b c
  rw [uhlenbeckNablaHeatRicciComponent,
    uhlenbeckCovariantDerivativeOfTimeDerivative]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  linear_combination hRaw a b c + hCorrection

def hamiltonPHeatComponent
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nablaDtRic : Idx -> Idx -> Idx -> Real)
    (nabla3Ric : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (a b c : Idx) : Real :=
  uhlenbeckHeatNablaRicciComponent Ric nablaRic nablaDtRic nabla3Ric a b c -
    uhlenbeckHeatNablaRicciComponent Ric nablaRic nablaDtRic nabla3Ric b a c

omit [DecidableEq Idx] in
private theorem sum_swap_two (F : Idx -> Idx -> Real) :
    (∑ a : Idx, ∑ b : Idx, F a b) = ∑ a : Idx, ∑ b : Idx, F b a := by
  exact Finset.sum_comm.trans (by rfl)

omit [DecidableEq Idx] in
private theorem hamiltonP_reaction_regroup
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (hPair : forall a b c d, R a b c d = R c d a b)
    (hSkewFirst : forall a b c d, R a b c d = -R b a c d)
    (hSkewLast : forall a b c d, R a b c d = -R a b d c)
    (hNablaSkewFirst : forall d a b c e,
      nablaR d a b c e = -nablaR d b a c e)
    (hSecond : forall a b d e c,
      nablaR a b d e c + nablaR b d a e c + nablaR d a b e c = 0)
    (a b c : Idx) :
    hamiltonNablaRicciReactionComponent R nablaR Ric nablaRic a b c -
        hamiltonNablaRicciReactionComponent R nablaR Ric nablaRic b a c +
        curvatureSlotActionContraction R
          (fun e (slots : Fin 2 -> Idx) => nablaRic e (slots 0) (slots 1)) a
          (fun q : Fin 2 => if q = 0 then b else c) -
      curvatureSlotActionContraction R
          (fun e (slots : Fin 2 -> Idx) => nablaRic e (slots 0) (slots 1)) b
          (fun q : Fin 2 => if q = 0 then a else c) =
      hamiltonPEvolutionReactionComponent R Ric nablaR nablaRic a b c := by
  classical
  have hBianchi (d e : Idx) :
      nablaR a b d e c - nablaR b a d e c = -nablaR d a b e c := by
    have h := hSecond a b d e c
    rw [hNablaSkewFirst b d a e c] at h
    linarith
  have hCurv (d e : Idx) : R b d e a = R a e d b := by
    calc
      R b d e a = R e a b d := hPair b d e a
      _ = -R a e b d := hSkewFirst e a b d
      _ = R a e d b := by rw [hSkewLast a e b d]; ring
  have hDerivative :
      (∑ d : Idx, ∑ e : Idx, nablaR a b d e c * Ric d e) -
          (∑ d : Idx, ∑ e : Idx, nablaR b a d e c * Ric d e) =
        -(∑ d : Idx, ∑ e : Idx, Ric d e * nablaR d a b e c) := by
    calc
      (∑ d : Idx, ∑ e : Idx, nablaR a b d e c * Ric d e) -
          (∑ d : Idx, ∑ e : Idx, nablaR b a d e c * Ric d e) =
        ∑ d : Idx, ∑ e : Idx,
          (nablaR a b d e c - nablaR b a d e c) * Ric d e := by
            simp only [sub_mul, Finset.sum_sub_distrib]
      _ = -(∑ d : Idx, ∑ e : Idx, Ric d e * nablaR d a b e c) := by
        simp_rw [hBianchi]
        simp only [neg_mul, Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
  have hReaction :
      hamiltonNablaRicciReactionComponent R nablaR Ric nablaRic a b c -
          hamiltonNablaRicciReactionComponent R nablaR Ric nablaRic b a c =
        -(2 * ∑ d : Idx, ∑ e : Idx, Ric d e * nablaR d a b e c) +
          2 * ∑ d : Idx, ∑ e : Idx, R b d e c * nablaRic a d e -
          2 * ∑ d : Idx, ∑ e : Idx, R a d e c * nablaRic b d e := by
    rw [hamiltonNablaRicciReactionComponent,
      hamiltonNablaRicciReactionComponent]
    simp only [Finset.sum_add_distrib, mul_add]
    linear_combination 2 * hDerivative
  have hswap :
      (∑ d : Idx, ∑ e : Idx, R b d e a * nablaRic d e c) =
        ∑ d : Idx, ∑ e : Idx, R a d e b * nablaRic e d c := by
    calc
      (∑ d : Idx, ∑ e : Idx, R b d e a * nablaRic d e c) =
          ∑ d : Idx, ∑ e : Idx, R a e d b * nablaRic d e c := by
            refine Finset.sum_congr rfl fun d _ => ?_
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [hCurv d e]
      _ = ∑ d : Idx, ∑ e : Idx, R a d e b * nablaRic e d c := by
            exact sum_swap_two
              (fun d e => R a e d b * nablaRic d e c)
  have hSlotA :
      curvatureSlotActionContraction R
          (fun e (slots : Fin 2 -> Idx) => nablaRic e (slots 0) (slots 1)) a
          (fun q : Fin 2 => if q = 0 then b else c) =
        2 * (∑ d : Idx, ∑ e : Idx, R a d e b * nablaRic d e c) +
          2 * (∑ d : Idx, ∑ e : Idx, R a d e c * nablaRic d b e) := by
    simp only [curvatureSlotActionContraction, Fin.sum_univ_two,
      Function.update_apply]
    simp
    ring
  have hSlotB :
      curvatureSlotActionContraction R
          (fun e (slots : Fin 2 -> Idx) => nablaRic e (slots 0) (slots 1)) b
          (fun q : Fin 2 => if q = 0 then a else c) =
        2 * (∑ d : Idx, ∑ e : Idx, R b d e a * nablaRic d e c) +
          2 * (∑ d : Idx, ∑ e : Idx, R b d e c * nablaRic d a e) := by
    simp only [curvatureSlotActionContraction, Fin.sum_univ_two,
      Function.update_apply]
    simp
    ring
  have hRHS :
      hamiltonPEvolutionReactionComponent R Ric nablaR nablaRic a b c =
        2 * (∑ d : Idx, ∑ e : Idx, R a d e b * nablaRic d e c) -
        2 * (∑ d : Idx, ∑ e : Idx, R a d e b * nablaRic e d c) +
        2 * (∑ d : Idx, ∑ e : Idx, R a d e c * nablaRic d b e) -
        2 * (∑ d : Idx, ∑ e : Idx, R a d e c * nablaRic b d e) +
        2 * (∑ d : Idx, ∑ e : Idx, R b d e c * nablaRic a d e) -
        2 * (∑ d : Idx, ∑ e : Idx, R b d e c * nablaRic d a e) -
        2 * (∑ d : Idx, ∑ e : Idx, Ric d e * nablaR d a b e c) := by
    simp only [hamiltonPEvolutionReactionComponent, hamiltonPComponent,
      mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hReaction, hSlotA, hSlotB, hRHS, hswap]
  ring

theorem hamiltonP_evolution
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nablaDtRic : Idx -> Idx -> Idx -> Real)
    (nabla3Ric : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (hdiff : differentiatedTensorRicciIdentityComponents R nablaR
      (fun slots : Fin 2 -> Idx => Ric (slots 0) (slots 1))
      (fun e (slots : Fin 2 -> Idx) => nablaRic e (slots 0) (slots 1))
      (fun e f d (slots : Fin 2 -> Idx) => nabla3Ric e f d (slots 0) (slots 1)))
    (hgrad : tensorGradientRicciIdentityComponents R
      (fun e (slots : Fin 2 -> Idx) => nablaRic e (slots 0) (slots 1))
      (fun e f d (slots : Fin 2 -> Idx) => nabla3Ric e f d (slots 0) (slots 1)))
    (hcontract : contractedCurvatureDerivativeComponents nablaR nablaRic)
    (hSkewFirst : forall a b c d, R a b c d = -R b a c d)
    (hSkewLast : forall a b c d, R a b c d = -R a b d c)
    (hPair : forall a b c d, R a b c d = R c d a b)
    (hTrace : curvatureRicciTraceComponents R Ric)
    (hNablaSkewFirst : forall d a b c e,
      nablaR d a b c e = -nablaR d b a c e)
    (hSecond : forall a b d e c,
      nablaR a b d e c + nablaR b d a e c + nablaR d a b e c = 0)
    (hRic : forall a b, Ric a b = Ric b a)
    (hNablaRic : forall a b c, nablaRic a b c = nablaRic a c b)
    (hRawRicciReactionDerivative : forall a b c,
      nablaDtRic a b c -
          covariantDerivativeRoughLaplacianComponents
            (fun e f d (slots : Fin 2 -> Idx) =>
              nabla3Ric e f d (slots 0) (slots 1)) a
            (fun q : Fin 2 => if q = 0 then b else c) =
        hamiltonNablaRawRicciReactionComponent
          R nablaR Ric nablaRic a b c)
    (a b c : Idx) :
    hamiltonPHeatComponent Ric nablaRic nablaDtRic nabla3Ric a b c =
      hamiltonPEvolutionReactionComponent R Ric nablaR nablaRic a b c := by
  have hRicciReactionDerivative :=
    uhlenbeck_nabla_heat_ricci_eq_hamilton_reaction
      R Ric nablaR nablaRic nablaDtRic nabla3Ric hRic hNablaRic
        hRawRicciReactionDerivative
  have hCommA := uhlenbeck_heat_covariantDerivative_commutator
    R nablaR Ric nablaRic
    (fun slots : Fin 2 -> Idx => Ric (slots 0) (slots 1))
    (fun e slots => nablaRic e (slots 0) (slots 1))
    (fun e slots => nablaDtRic e (slots 0) (slots 1))
    (fun e f d slots => nabla3Ric e f d (slots 0) (slots 1))
    hdiff hgrad hcontract hSkewFirst hSkewLast hTrace a
    (fun q => if q = 0 then b else c)
  have hCommB := uhlenbeck_heat_covariantDerivative_commutator
    R nablaR Ric nablaRic
    (fun slots : Fin 2 -> Idx => Ric (slots 0) (slots 1))
    (fun e slots => nablaRic e (slots 0) (slots 1))
    (fun e slots => nablaDtRic e (slots 0) (slots 1))
    (fun e f d slots => nabla3Ric e f d (slots 0) (slots 1))
    hdiff hgrad hcontract hSkewFirst hSkewLast hTrace b
    (fun q => if q = 0 then a else c)
  change
    uhlenbeckHeatNablaRicciComponent Ric nablaRic nablaDtRic nabla3Ric a b c -
        uhlenbeckNablaHeatRicciComponent Ric nablaRic nablaDtRic nabla3Ric a b c =
      curvatureSlotActionContraction R
        (fun e (slots : Fin 2 -> Idx) => nablaRic e (slots 0) (slots 1)) a
        (fun q : Fin 2 => if q = 0 then b else c) at hCommA
  change
    uhlenbeckHeatNablaRicciComponent Ric nablaRic nablaDtRic nabla3Ric b a c -
        uhlenbeckNablaHeatRicciComponent Ric nablaRic nablaDtRic nabla3Ric b a c =
      curvatureSlotActionContraction R
        (fun e (slots : Fin 2 -> Idx) => nablaRic e (slots 0) (slots 1)) b
        (fun q : Fin 2 => if q = 0 then a else c) at hCommB
  rw [hRicciReactionDerivative a b c] at hCommA
  rw [hRicciReactionDerivative b a c] at hCommB
  have hRegroup := hamiltonP_reaction_regroup R Ric nablaR nablaRic
    hPair hSkewFirst hSkewLast hNablaSkewFirst hSecond a b c
  rw [hamiltonPHeatComponent]
  linear_combination hRegroup + hCommA - hCommB

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/PEvolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/MEvolution.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open scoped BigOperators

variable {Idx : Type*} [Fintype Idx]

def hamiltonBComponent
    (R : Idx -> Idx -> Idx -> Idx -> Real) (a b c d : Idx) : Real :=
  -(∑ e : Idx, ∑ f : Idx, R a e b f * R c e d f)

def hamiltonCurvatureCommutatorComponent
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (c d i j k l : Idx) : Real :=
  ∑ p : Idx,
    (R c d p i * R p j k l + R c d p j * R i p k l +
      R c d p k * R i j p l + R c d p l * R i j k p)

private theorem sum_cycle_four
    (F : Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx, F a b c d) =
      ∑ b : Idx, ∑ c : Idx, ∑ d : Idx, ∑ a : Idx, F a b c d := by
  calc
    (∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx, F a b c d) =
        ∑ b : Idx, ∑ a : Idx, ∑ c : Idx, ∑ d : Idx, F a b c d :=
      Finset.sum_comm
    _ = ∑ b : Idx, ∑ c : Idx, ∑ a : Idx, ∑ d : Idx, F a b c d := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b : Idx, ∑ c : Idx, ∑ d : Idx, ∑ a : Idx, F a b c d := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem hamiltonCurvatureCommutator_contraction
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (hRm : Rm04Symm R)
    (hRic : forall a b, Ric a b = Ric b a)
    (hTrace : forall a d, (∑ e : Idx, R e a d e) = Ric a d)
    (a b : Idx) :
    -2 * ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
        Ric d e * hamiltonCurvatureCommutatorComponent R c d c a e b =
      2 * ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
        Ric c d * Ric c e * R a d e b +
      2 * ∑ c : Idx, ∑ d : Idx,
        Ric c d *
          (hamiltonBComponent R a b c d + hamiltonBComponent R a c b d -
            hamiltonBComponent R a c d b - hamiltonBComponent R a d c b) := by
  classical
  have hTraceTerm :
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx, ∑ p : Idx,
          Ric d e * (R c d p c * R p a e b)) =
        -(∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          Ric c d * Ric c e * R a d e b) := by
    calc
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx, ∑ p : Idx,
          Ric d e * (R c d p c * R p a e b)) =
          ∑ d : Idx, ∑ e : Idx, ∑ p : Idx, ∑ c : Idx,
            Ric d e * (R c d p c * R p a e b) :=
        sum_cycle_four (fun c d e p => Ric d e * (R c d p c * R p a e b))
      _ = ∑ d : Idx, ∑ e : Idx, ∑ p : Idx,
          Ric d e * Ric d p * R p a e b := by
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        refine Finset.sum_congr rfl fun p _ => ?_
        calc
          (∑ c : Idx, Ric d e * (R c d p c * R p a e b)) =
              ∑ c : Idx, (Ric d e * R c d p c) * R p a e b := by
            refine Finset.sum_congr rfl fun c _ => ?_
            ring_nf
          _ = (∑ c : Idx, Ric d e * R c d p c) * R p a e b := by
            rw [Finset.sum_mul]
          _ = (Ric d e * ∑ c : Idx, R c d p c) * R p a e b := by
            rw [Finset.mul_sum]
          _ = _ := by rw [hTrace d p]
      _ = ∑ d : Idx, ∑ e : Idx, ∑ p : Idx,
          -(Ric d e * Ric d p * R a p e b) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hRm.swap12 p a e b]
        ring_nf
      _ = -(∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          Ric c d * Ric c e * R a d e b) := by
        simp only [Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        ring_nf
  have hSecondTerm :
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx, ∑ p : Idx,
          Ric d e * (R c d p a * R c p e b)) =
        (∑ c : Idx, ∑ d : Idx,
            Ric c d * (-hamiltonBComponent R a c b d)) -
          ∑ c : Idx, ∑ d : Idx,
            Ric c d * (-hamiltonBComponent R a c d b) := by
    have hPoint (d e : Idx) :
        (∑ c : Idx, ∑ p : Idx, R c d p a * R c p e b) =
          (∑ u : Idx, ∑ v : Idx, R a u d v * R b u e v) -
            ∑ u : Idx, ∑ v : Idx, R a u d v * R e u b v := by
      have hBianchi (u v : Idx) :
          R b u e v - R e u b v = -R e b u v := by
        have h := hRm.bianchi b u e v
        rw [hRm.swap12 e u b v]
        linarith
      calc
        (∑ c : Idx, ∑ p : Idx, R c d p a * R c p e b) =
            ∑ c : Idx, ∑ p : Idx,
              -(R a p d c * R e b p c) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hRm.pair c d p a, hRm.swap12 p a c d,
            hRm.swap34 a p c d, hRm.pair c p e b,
            hRm.swap34 e b c p]
          ring_nf
        _ = -(∑ u : Idx, ∑ v : Idx,
            R a u d v * R e b u v) := by
          simp only [Finset.sum_neg_distrib]
          congr 1
          rw [Finset.sum_comm]
        _ = (∑ u : Idx, ∑ v : Idx, R a u d v * R b u e v) -
            ∑ u : Idx, ∑ v : Idx, R a u d v * R e u b v := by
          symm
          calc
            (∑ u : Idx, ∑ v : Idx, R a u d v * R b u e v) -
                ∑ u : Idx, ∑ v : Idx, R a u d v * R e u b v =
              ∑ u : Idx, ∑ v : Idx,
                (R a u d v * R b u e v - R a u d v * R e u b v) := by
              simp only [Finset.sum_sub_distrib]
            _ = ∑ u : Idx, ∑ v : Idx,
                -(R a u d v * R e b u v) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              refine Finset.sum_congr rfl fun v _ => ?_
              calc
                R a u d v * R b u e v - R a u d v * R e u b v =
                    R a u d v * (R b u e v - R e u b v) := by ring_nf
                _ = _ := by rw [hBianchi u v]; ring_nf
            _ = -(∑ u : Idx, ∑ v : Idx,
                R a u d v * R e b u v) := by
              simp only [Finset.sum_neg_distrib]
    calc
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx, ∑ p : Idx,
          Ric d e * (R c d p a * R c p e b)) =
          ∑ d : Idx, ∑ e : Idx, Ric d e *
            (∑ c : Idx, ∑ p : Idx, R c d p a * R c p e b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
      _ = ∑ d : Idx, ∑ e : Idx, Ric d e *
          ((∑ u : Idx, ∑ v : Idx, R a u d v * R b u e v) -
            ∑ u : Idx, ∑ v : Idx, R a u d v * R e u b v) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hPoint d e]
      _ = _ := by
        simp only [hamiltonBComponent, neg_neg, mul_sub,
          Finset.sum_sub_distrib]
  have hThirdTerm :
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx, ∑ p : Idx,
          Ric d e * (R c d p e * R c a p b)) =
        ∑ c : Idx, ∑ d : Idx,
          Ric c d * (-hamiltonBComponent R a b c d) := by
    have hPoint (d e : Idx) :
        (∑ c : Idx, ∑ p : Idx, R c d p e * R c a p b) =
          ∑ u : Idx, ∑ v : Idx, R a u b v * R d u e v := by
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hRm.swap12 c d p e, hRm.swap34 d c p e,
        hRm.swap12 c a p b, hRm.swap34 a c p b]
      ring_nf
    calc
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx, ∑ p : Idx,
          Ric d e * (R c d p e * R c a p b)) =
          ∑ d : Idx, ∑ e : Idx, Ric d e *
            (∑ c : Idx, ∑ p : Idx, R c d p e * R c a p b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
      _ = ∑ d : Idx, ∑ e : Idx, Ric d e *
          (∑ u : Idx, ∑ v : Idx, R a u b v * R d u e v) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hPoint d e]
      _ = _ := by simp only [hamiltonBComponent, neg_neg]
  have hBsym :
      (∑ c : Idx, ∑ d : Idx,
          Ric c d * hamiltonBComponent R a c d b) =
        ∑ c : Idx, ∑ d : Idx,
          Ric c d * hamiltonBComponent R a d c b := by
    calc
      (∑ c : Idx, ∑ d : Idx,
          Ric c d * hamiltonBComponent R a c d b) =
          ∑ d : Idx, ∑ c : Idx,
            Ric c d * hamiltonBComponent R a c d b := Finset.sum_comm
      _ = ∑ c : Idx, ∑ d : Idx,
          Ric c d * hamiltonBComponent R a d c b := by
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hRic d c]
  have hFourthTerm :
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx, ∑ p : Idx,
          Ric d e * (R c d p b * R c a e p)) =
        -(∑ c : Idx, ∑ d : Idx,
          Ric c d * (-hamiltonBComponent R a c d b)) := by
    have hPoint (d e : Idx) :
        (∑ c : Idx, ∑ p : Idx, R c d p b * R c a e p) =
          -(∑ u : Idx, ∑ v : Idx, R a u e v * R d u b v) := by
      calc
        (∑ c : Idx, ∑ p : Idx, R c d p b * R c a e p) =
            ∑ c : Idx, ∑ p : Idx,
              -(R a c e p * R d c b p) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hRm.swap12 c d p b, hRm.swap34 d c p b,
            hRm.swap12 c a e p]
          ring_nf
        _ = _ := by simp only [Finset.sum_neg_distrib]
    calc
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx, ∑ p : Idx,
          Ric d e * (R c d p b * R c a e p)) =
          ∑ d : Idx, ∑ e : Idx, Ric d e *
            (∑ c : Idx, ∑ p : Idx, R c d p b * R c a e p) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
      _ = ∑ d : Idx, ∑ e : Idx, Ric d e *
          (-(∑ u : Idx, ∑ v : Idx, R a u e v * R d u b v)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hPoint d e]
      _ = -(∑ c : Idx, ∑ d : Idx, Ric c d *
          (∑ u : Idx, ∑ v : Idx, R a u c v * R d u b v)) := by
        simp only [mul_neg, Finset.sum_neg_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hRic d c]
      _ = _ := by simp only [hamiltonBComponent, neg_neg]
  have hSplit :
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          Ric d e * hamiltonCurvatureCommutatorComponent R c d c a e b) =
        (∑ c : Idx, ∑ d : Idx, ∑ e : Idx, ∑ p : Idx,
          Ric d e * (R c d p c * R p a e b)) +
        (∑ c : Idx, ∑ d : Idx, ∑ e : Idx, ∑ p : Idx,
          Ric d e * (R c d p a * R c p e b)) +
        (∑ c : Idx, ∑ d : Idx, ∑ e : Idx, ∑ p : Idx,
          Ric d e * (R c d p e * R c a p b)) +
        (∑ c : Idx, ∑ d : Idx, ∑ e : Idx, ∑ p : Idx,
          Ric d e * (R c d p b * R c a e p)) := by
    simp only [hamiltonCurvatureCommutatorComponent, Finset.mul_sum,
      mul_add, Finset.sum_add_distrib]
  rw [hSplit, hTraceTerm, hSecondTerm, hThirdTerm, hFourthTerm]
  simp only [mul_add, mul_sub, neg_mul, mul_neg,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  linear_combination (norm := ring_nf) -2 * hBsym

def differentiatedCurvatureDivergenceComponents
    (nabla2R : Idx -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall d a e b,
    (∑ c : Idx, nabla2R d c c a e b) = nablaP d b e a

section

variable [DecidableEq Idx]

theorem hamilton_contracted_nabla2_curvature
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nabla2R : Idx -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (hRm : Rm04Symm R)
    (hRic : forall a b, Ric a b = Ric b a)
    (hTrace : forall a d, (∑ e : Idx, R e a d e) = Ric a d)
    (hComm : covariantTensorSecondDerivativeCommutatorComponents R
      (fun slots : Fin 4 -> Idx => R (slots 0) (slots 1) (slots 2) (slots 3))
      (fun c d (slots : Fin 4 -> Idx) =>
        nabla2R c d (slots 0) (slots 1) (slots 2) (slots 3)))
    (hDiv : differentiatedCurvatureDivergenceComponents nabla2R nablaP)
    (hNablaPSkew : forall d a b c, nablaP d a b c = -nablaP d b a c)
    (a b : Idx) :
    -2 * ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
        Ric d e * nabla2R c d c a e b =
      2 * ∑ c : Idx, ∑ d : Idx, Ric c d * nablaP c d b a +
      2 * ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
        Ric c d * Ric c e * R a d e b +
      2 * ∑ c : Idx, ∑ d : Idx,
        Ric c d *
          (hamiltonBComponent R a b c d + hamiltonBComponent R a c b d -
            hamiltonBComponent R a c d b - hamiltonBComponent R a d c b) := by
  classical
  have hCommSlots (c d i j k l : Idx) :
      nabla2R c d i j k l - nabla2R d c i j k l =
        hamiltonCurvatureCommutatorComponent R c d i j k l := by
    have h := covariantTensorSecondDerivativeCommutatorComponents_eq_slots
      R
      (fun slots : Fin 4 -> Idx => R (slots 0) (slots 1) (slots 2) (slots 3))
      (fun c d (slots : Fin 4 -> Idx) =>
        nabla2R c d (slots 0) (slots 1) (slots 2) (slots 3))
      hComm hRm.swap34 c d
      (fun q : Fin 4 =>
        if q = 0 then i else if q = 1 then j else if q = 2 then k else l)
    simpa [Fin.sum_univ_four, hamiltonCurvatureCommutatorComponent,
      Finset.sum_add_distrib] using h
  have hSplit :
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          Ric d e * nabla2R c d c a e b) =
        (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          Ric d e * nabla2R d c c a e b) +
        ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          Ric d e * hamiltonCurvatureCommutatorComponent R c d c a e b := by
    calc
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          Ric d e * nabla2R c d c a e b) =
          ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            Ric d e *
              (nabla2R d c c a e b +
                hamiltonCurvatureCommutatorComponent R c d c a e b) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← hCommSlots c d c a e b]
        ring_nf
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib]
  have hDivergence :
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          Ric d e * nabla2R d c c a e b) =
        -(∑ c : Idx, ∑ d : Idx, Ric c d * nablaP c d b a) := by
    calc
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          Ric d e * nabla2R d c c a e b) =
          ∑ d : Idx, ∑ e : Idx, Ric d e *
            (∑ c : Idx, nabla2R d c c a e b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
      _ = ∑ d : Idx, ∑ e : Idx,
          Ric d e * nablaP d b e a := by
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hDiv d a e b]
      _ = ∑ d : Idx, ∑ e : Idx,
          -(Ric d e * nablaP d e b a) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hNablaPSkew d b e a]
        ring_nf
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have hCurvature := hamiltonCurvatureCommutator_contraction
    R Ric hRm hRic hTrace a b
  rw [hSplit, hDivergence]
  linear_combination (norm := ring_nf) hCurvature

end

theorem hamilton_divP_gradient_reaction_regroup
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (hNablaRic : forall a b c, nablaRic a b c = nablaRic a c b)
    (hNablaRSkewFirst : forall d a b c e,
      nablaR d a b c e = -nablaR d b a c e)
    (hcontract : contractedCurvatureDerivativeComponents nablaR nablaRic)
    (a b : Idx) :
    2 * ((∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
        nablaR c c d e a * hamiltonPComponent nablaRic d e b) +
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
        nablaR c c d e b * hamiltonPComponent nablaRic d a e) +
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
        nablaR c a d e b * hamiltonPComponent nablaRic c d e) -
      ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
        nablaRic c d e * nablaR d c a e b) =
      (∑ c : Idx, ∑ d : Idx,
        hamiltonPComponent nablaRic c d a * hamiltonPComponent nablaRic c d b) -
      2 * ∑ c : Idx, ∑ d : Idx,
        hamiltonPComponent nablaRic a c d * hamiltonPComponent nablaRic b d c +
      2 * ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
        nablaR e a c d b * nablaRic e c d := by
  classical
  have sum_swap_two (F : Idx -> Idx -> Real) :
      (∑ c : Idx, ∑ d : Idx, F c d) =
        ∑ c : Idx, ∑ d : Idx, F d c := by
    exact Finset.sum_comm.trans (by rfl)
  have sum_cycle_three (F : Idx -> Idx -> Idx -> Real) :
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx, F c d e) =
        ∑ c : Idx, ∑ d : Idx, ∑ e : Idx, F e c d := by
    calc
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx, F c d e) =
          ∑ d : Idx, ∑ c : Idx, ∑ e : Idx, F c d e := Finset.sum_comm
      _ = ∑ d : Idx, ∑ e : Idx, ∑ c : Idx, F c d e := by
        refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = _ := by rfl
  let P := hamiltonPComponent nablaRic
  have hPSkew (i j k : Idx) : P i j k = -P j i k := by
    simp only [P, hamiltonPComponent]
    ring_nf
  have hPCyclic (i j k : Idx) : P i j k + P j k i + P k i j = 0 := by
    simp only [P, hamiltonPComponent]
    rw [hNablaRic i j k, hNablaRic j k i, hNablaRic k i j]
    ring_nf
  have hDivR (d e i : Idx) :
      (∑ c : Idx, nablaR c c d e i) = P i e d := by
    rw [hcontract d i e]
    simp only [P, hamiltonPComponent]
    rw [hNablaRic i d e, hNablaRic e d i]
  have hXswap :
      (∑ c : Idx, ∑ d : Idx, P a d c * P c d b) =
        -(∑ c : Idx, ∑ d : Idx, P a c d * P c d b) := by
    calc
      (∑ c : Idx, ∑ d : Idx, P a d c * P c d b) =
          ∑ c : Idx, ∑ d : Idx, P a c d * P d c b :=
        sum_swap_two (fun c d => P a d c * P c d b)
      _ = ∑ c : Idx, ∑ d : Idx, -(P a c d * P c d b) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hPSkew d c b]
        ring_nf
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have hXdiff :
      (∑ c : Idx, ∑ d : Idx, P a c d * P c d b) -
          (∑ c : Idx, ∑ d : Idx, P a d c * P c d b) =
        -(∑ c : Idx, ∑ d : Idx, P c d a * P c d b) := by
    calc
      (∑ c : Idx, ∑ d : Idx, P a c d * P c d b) -
          (∑ c : Idx, ∑ d : Idx, P a d c * P c d b) =
        ∑ c : Idx, ∑ d : Idx,
          (P a c d - P a d c) * P c d b := by
            simp only [sub_mul, Finset.sum_sub_distrib]
      _ = ∑ c : Idx, ∑ d : Idx,
          -(P c d a * P c d b) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        have h := hPCyclic a c d
        rw [hPSkew d a c] at h
        have : P a c d - P a d c = -P c d a := by linarith
        rw [this]
        ring_nf
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have hFirstP :
      2 * (∑ c : Idx, ∑ d : Idx, P a c d * P d c b) =
        ∑ c : Idx, ∑ d : Idx, P c d a * P c d b := by
    have hSkewSum :
        (∑ c : Idx, ∑ d : Idx, P a c d * P d c b) =
          -(∑ c : Idx, ∑ d : Idx, P a c d * P c d b) := by
      calc
        (∑ c : Idx, ∑ d : Idx, P a c d * P d c b) =
            ∑ c : Idx, ∑ d : Idx, -(P a c d * P c d b) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [hPSkew d c b]
          ring_nf
        _ = _ := by simp only [Finset.sum_neg_distrib]
    linear_combination (norm := ring_nf) -hXdiff - hXswap + 2 * hSkewSum
  have hFirst :
      2 * (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          nablaR c c d e a * P d e b) =
        ∑ c : Idx, ∑ d : Idx, P c d a * P c d b := by
    calc
      2 * (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          nablaR c c d e a * P d e b) =
        2 * ∑ d : Idx, ∑ e : Idx,
          (∑ c : Idx, nablaR c c d e a) * P d e b := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_mul]
      _ = 2 * ∑ d : Idx, ∑ e : Idx, P a e d * P d e b := by
        refine congrArg (2 * ·) ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hDivR d e a]
      _ = 2 * ∑ c : Idx, ∑ d : Idx, P a c d * P d c b := by
        congr 1
        exact sum_swap_two (fun d e => P a e d * P d e b)
      _ = _ := hFirstP
  have hSecond :
      2 * (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          nablaR c c d e b * P d a e) =
        -2 * ∑ c : Idx, ∑ d : Idx, P a c d * P b d c := by
    calc
      2 * (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          nablaR c c d e b * P d a e) =
        2 * ∑ d : Idx, ∑ e : Idx,
          (∑ c : Idx, nablaR c c d e b) * P d a e := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_mul]
      _ = 2 * ∑ d : Idx, ∑ e : Idx, P b e d * P d a e := by
        refine congrArg (2 * ·) ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hDivR d e b]
      _ = -2 * ∑ d : Idx, ∑ e : Idx, P b e d * P a d e := by
        have hSkewSum :
            (∑ d : Idx, ∑ e : Idx, P b e d * P d a e) =
              -(∑ d : Idx, ∑ e : Idx, P b e d * P a d e) := by
          calc
            (∑ d : Idx, ∑ e : Idx, P b e d * P d a e) =
                ∑ d : Idx, ∑ e : Idx, -(P b e d * P a d e) := by
              refine Finset.sum_congr rfl fun d _ => ?_
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [hPSkew d a e]
              ring_nf
            _ = _ := by simp only [Finset.sum_neg_distrib]
        rw [hSkewSum]
        ring_nf
      _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        ring_nf
  have hGradient :
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          nablaR c a d e b * P c d e) -
        (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          nablaRic c d e * nablaR d c a e b) =
      ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
        nablaR e a c d b * nablaRic e c d := by
    have hThird :
        (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            nablaR c a d e b * P c d e) =
          (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            nablaR c a d e b * nablaRic c d e) -
          ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            nablaR c a d e b * nablaRic d c e := by
      simp only [P, hamiltonPComponent, mul_sub,
        Finset.sum_sub_distrib]
    have hFourth :
        (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            nablaRic c d e * nablaR d c a e b) =
          -(∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            nablaR c a d e b * nablaRic d c e) := by
      calc
        (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            nablaRic c d e * nablaR d c a e b) =
          ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            nablaRic d c e * nablaR c d a e b :=
          sum_swap_two (fun c d =>
            ∑ e : Idx, nablaRic c d e * nablaR d c a e b)
        _ = ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            -(nablaR c a d e b * nablaRic d c e) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          refine Finset.sum_congr rfl fun d _ => ?_
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hNablaRSkewFirst c d a e b]
          ring_nf
        _ = _ := by simp only [Finset.sum_neg_distrib]
    calc
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          nablaR c a d e b * P c d e) -
          (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            nablaRic c d e * nablaR d c a e b) =
        ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          nablaR c a d e b * nablaRic c d e := by
            rw [hThird, hFourth]
            ring_nf
      _ = _ := sum_cycle_three
        (fun c d e => nablaR c a d e b * nablaRic c d e)
  simp only [P] at hFirst hSecond hGradient
  linear_combination (norm := ring_nf) hFirst + hSecond + 2 * hGradient

theorem hamilton_divP_nablaP_reaction_regroup
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric divP : Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (hRm : Rm04Symm R)
    (hTrace : forall a d, (∑ e : Idx, R e a d e) = Ric a d)
    (hDivP : forall a b, (∑ c : Idx, nablaP c c a b) = divP a b)
    (a b : Idx) :
    2 * ((∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
        R c d e a * nablaP c d e b) +
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
        R c d e b * nablaP c d a e) +
      ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
        R a d e b * nablaP c c d e) +
      (∑ c : Idx,
        curvatureSlotActionContraction R
          (fun e (slots : Fin 3 -> Idx) =>
            nablaP e (slots 0) (slots 1) (slots 2)) c
          (fun q : Fin 3 => if q = 0 then c else if q = 1 then a else b)) =
      2 * ∑ c : Idx, ∑ d : Idx, R a c d b * divP c d +
      2 * ∑ c : Idx, ∑ d : Idx, Ric c d * nablaP c d a b := by
  classical
  have hCancelA :
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          R c d e a * nablaP c d e b) +
        (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
          R c e d a * nablaP e c d b) = 0 := by
    have hswap :
        (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
            R c e d a * nablaP e c d b) =
          -(∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            R c d e a * nablaP c d e b) := by
      calc
        (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
            R c e d a * nablaP e c d b) =
          ∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
            R c e d a * nablaP e c d b := Finset.sum_comm
        _ = ∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
            -(R e c d a * nablaP e c d b) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          refine Finset.sum_congr rfl fun c _ => ?_
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [hRm.swap12 e c d a]
          ring_nf
        _ = -(∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            R c d e a * nablaP c d e b) := by
          simp only [Finset.sum_neg_distrib]
    rw [hswap]
    ring_nf
  have hCancelB :
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          R c d e b * nablaP c d a e) +
        (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
          R c e d b * nablaP e c a d) = 0 := by
    have hswap :
        (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
            R c e d b * nablaP e c a d) =
          -(∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            R c d e b * nablaP c d a e) := by
      calc
        (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
            R c e d b * nablaP e c a d) =
          ∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
            R c e d b * nablaP e c a d := Finset.sum_comm
        _ = ∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
            -(R e c d b * nablaP e c a d) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          refine Finset.sum_congr rfl fun c _ => ?_
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [hRm.swap12 e c d b]
          ring_nf
        _ = -(∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            R c d e b * nablaP c d a e) := by
          simp only [Finset.sum_neg_distrib]
    rw [hswap]
    ring_nf
  have hTraceTerm :
      (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
          R c e d c * nablaP e d a b) =
        ∑ c : Idx, ∑ d : Idx, Ric c d * nablaP c d a b := by
    calc
      (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
          R c e d c * nablaP e d a b) =
        ∑ e : Idx, ∑ d : Idx,
          (∑ c : Idx, R c e d c) * nablaP e d a b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_mul]
      _ = _ := by
        refine Finset.sum_congr rfl fun e _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hTrace e d]
  have hDivTerm :
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          R a d e b * nablaP c c d e) =
        ∑ c : Idx, ∑ d : Idx, R a c d b * divP c d := by
    calc
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          R a d e b * nablaP c c d e) =
        ∑ d : Idx, ∑ e : Idx,
          R a d e b * (∑ c : Idx, nablaP c c d e) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum]
      _ = _ := by
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hDivP d e]
  have hSlots :
      (∑ c : Idx,
          curvatureSlotActionContraction R
            (fun e (slots : Fin 3 -> Idx) =>
              nablaP e (slots 0) (slots 1) (slots 2)) c
            (fun q : Fin 3 => if q = 0 then c else if q = 1 then a else b)) =
        2 * ((∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
            R c e d c * nablaP e d a b) +
          (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
            R c e d a * nablaP e c d b) +
          ∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
            R c e d b * nablaP e c a d) := by
    simp only [curvatureSlotActionContraction, Fin.sum_univ_three,
      Function.update_apply]
    simp
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hSlots, hDivTerm, hTraceTerm]
  linear_combination (norm := ring_nf) 2 * hCancelA + 2 * hCancelB

def hamiltonNablaPEvolutionReactionComponent
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nabla2R : Idx -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (q a b c : Idx) : Real :=
  2 * ∑ d : Idx, ∑ e : Idx,
      (nablaR q a d e b * hamiltonPComponent nablaRic d e c +
        R a d e b * nablaP q d e c) +
    2 * ∑ d : Idx, ∑ e : Idx,
      (nablaR q a d e c * hamiltonPComponent nablaRic d b e +
        R a d e c * nablaP q d b e) +
    2 * ∑ d : Idx, ∑ e : Idx,
      (nablaR q b d e c * hamiltonPComponent nablaRic a d e +
        R b d e c * nablaP q a d e) -
    2 * ∑ d : Idx, ∑ e : Idx,
      (nablaRic q d e * nablaR d a b e c +
        Ric d e * nabla2R q d a b e c)

def uhlenbeckHeatNablaPComponent
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (nablaDtP : Idx -> Idx -> Idx -> Idx -> Real)
    (nabla3P : Idx -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (q a b c : Idx) : Real :=
  uhlenbeckTimeDerivativeOfCovariantDerivative Ric nablaRic
      (fun slots : Fin 3 -> Idx =>
        hamiltonPComponent nablaRic (slots 0) (slots 1) (slots 2))
      (fun e (slots : Fin 3 -> Idx) =>
        nablaP e (slots 0) (slots 1) (slots 2))
      (fun e (slots : Fin 3 -> Idx) =>
        nablaDtP e (slots 0) (slots 1) (slots 2)) q
      (fun r : Fin 3 => if r = 0 then a else if r = 1 then b else c) -
    roughLaplacianCovariantDerivativeComponents
      (fun e f d (slots : Fin 3 -> Idx) =>
        nabla3P e f d (slots 0) (slots 1) (slots 2)) q
      (fun r : Fin 3 => if r = 0 then a else if r = 1 then b else c)

def uhlenbeckNablaHeatPComponent
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (nablaDtP : Idx -> Idx -> Idx -> Idx -> Real)
    (nabla3P : Idx -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (q a b c : Idx) : Real :=
  uhlenbeckCovariantDerivativeOfTimeDerivative Ric nablaRic
      (fun slots : Fin 3 -> Idx =>
        hamiltonPComponent nablaRic (slots 0) (slots 1) (slots 2))
      (fun e (slots : Fin 3 -> Idx) =>
        nablaP e (slots 0) (slots 1) (slots 2))
      (fun e (slots : Fin 3 -> Idx) =>
        nablaDtP e (slots 0) (slots 1) (slots 2)) q
      (fun r : Fin 3 => if r = 0 then a else if r = 1 then b else c) -
    covariantDerivativeRoughLaplacianComponents
      (fun e f d (slots : Fin 3 -> Idx) =>
        nabla3P e f d (slots 0) (slots 1) (slots 2)) q
      (fun r : Fin 3 => if r = 0 then a else if r = 1 then b else c)

section

variable [DecidableEq Idx]

theorem hamiltonP_heat_covariantDerivative_commutator_slots
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (nablaDtP : Idx -> Idx -> Idx -> Idx -> Real)
    (nabla3P : Idx -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (hdiff : differentiatedTensorRicciIdentityComponents R nablaR
      (fun slots : Fin 3 -> Idx =>
        hamiltonPComponent nablaRic (slots 0) (slots 1) (slots 2))
      (fun e (slots : Fin 3 -> Idx) =>
        nablaP e (slots 0) (slots 1) (slots 2))
      (fun e f d (slots : Fin 3 -> Idx) =>
        nabla3P e f d (slots 0) (slots 1) (slots 2)))
    (hgrad : tensorGradientRicciIdentityComponents R
      (fun e (slots : Fin 3 -> Idx) =>
        nablaP e (slots 0) (slots 1) (slots 2))
      (fun e f d (slots : Fin 3 -> Idx) =>
        nabla3P e f d (slots 0) (slots 1) (slots 2)))
    (hcontract : contractedCurvatureDerivativeComponents nablaR nablaRic)
    (hskewFirst : forall a e c d, R a e c d = -R e a c d)
    (hskewLast : forall a e c d, R a e c d = -R a e d c)
    (htrace : curvatureRicciTraceComponents R Ric)
    (a : Idx) (slots : Fin 3 -> Idx) :
    (uhlenbeckHeatNablaPComponent Ric nablaRic nablaP nablaDtP nabla3P a
        (slots 0) (slots 1) (slots 2) -
      uhlenbeckNablaHeatPComponent Ric nablaRic nablaP nablaDtP nabla3P a
        (slots 0) (slots 1) (slots 2)) =
      curvatureSlotActionContraction R
        (fun e (s : Fin 3 -> Idx) => nablaP e (s 0) (s 1) (s 2)) a slots := by
  have h := uhlenbeck_heat_covariantDerivative_commutator_slots
    R nablaR Ric nablaRic
    (fun s : Fin 3 -> Idx =>
      hamiltonPComponent nablaRic (s 0) (s 1) (s 2))
    (fun e (s : Fin 3 -> Idx) => nablaP e (s 0) (s 1) (s 2))
    (fun e (s : Fin 3 -> Idx) => nablaDtP e (s 0) (s 1) (s 2))
    (fun e f d (s : Fin 3 -> Idx) => nabla3P e f d (s 0) (s 1) (s 2))
    hdiff hgrad hcontract hskewFirst hskewLast htrace a slots
  have hslots :
      (fun r : Fin 3 => if r = 0 then slots 0 else if r = 1 then slots 1 else slots 2) =
        slots := by
    funext r
    fin_cases r <;> simp
  simpa [uhlenbeckHeatNablaPComponent, uhlenbeckNablaHeatPComponent,
    curvatureSlotActionContraction, Function.update_apply, hslots] using h

end

def hamiltonDivPHeatComponent
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (nablaDtP : Idx -> Idx -> Idx -> Idx -> Real)
    (nabla3P : Idx -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (a b : Idx) : Real :=
  ∑ c : Idx,
    uhlenbeckHeatNablaPComponent Ric nablaRic nablaP nablaDtP nabla3P c c a b

def hamiltonDivPEvolutionComponent
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (divP : Idx -> Idx -> Real)
    (a b : Idx) : Real :=
  2 * ∑ c : Idx, ∑ d : Idx, R a c d b * divP c d +
    2 * ∑ c : Idx, ∑ d : Idx,
      Ric c d * (nablaP c d a b + nablaP c d b a) +
    (∑ c : Idx, ∑ d : Idx,
      hamiltonPComponent nablaRic c d a * hamiltonPComponent nablaRic c d b) -
    2 * ∑ c : Idx, ∑ d : Idx,
      hamiltonPComponent nablaRic a c d * hamiltonPComponent nablaRic b d c +
    2 * ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
      Ric c d * Ric c e * R a d e b +
    2 * ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
      nablaR e a c d b * nablaRic e c d +
    2 * ∑ c : Idx, ∑ d : Idx,
      Ric c d *
        (hamiltonBComponent R a b c d + hamiltonBComponent R a c b d -
          hamiltonBComponent R a c d b - hamiltonBComponent R a d c b)

section

variable [DecidableEq Idx]

theorem hamiltonDivP_evolution
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nabla2R : Idx -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (divP : Idx -> Idx -> Real)
    (nablaDtP : Idx -> Idx -> Idx -> Idx -> Real)
    (nabla3P : Idx -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (hdiff : differentiatedTensorRicciIdentityComponents R nablaR
      (fun slots : Fin 3 -> Idx =>
        hamiltonPComponent nablaRic (slots 0) (slots 1) (slots 2))
      (fun e (slots : Fin 3 -> Idx) =>
        nablaP e (slots 0) (slots 1) (slots 2))
      (fun e f d (slots : Fin 3 -> Idx) =>
        nabla3P e f d (slots 0) (slots 1) (slots 2)))
    (hgrad : tensorGradientRicciIdentityComponents R
      (fun e (slots : Fin 3 -> Idx) =>
        nablaP e (slots 0) (slots 1) (slots 2))
      (fun e f d (slots : Fin 3 -> Idx) =>
        nabla3P e f d (slots 0) (slots 1) (slots 2)))
    (hcontract : contractedCurvatureDerivativeComponents nablaR nablaRic)
    (hRm : Rm04Symm R)
    (hRic : forall a b, Ric a b = Ric b a)
    (hNablaRic : forall a b c, nablaRic a b c = nablaRic a c b)
    (hTrace : curvatureRicciTraceComponents R Ric)
    (hNablaRSkewFirst : forall d a b c e,
      nablaR d a b c e = -nablaR d b a c e)
    (hSecondComm : covariantTensorSecondDerivativeCommutatorComponents R
      (fun slots : Fin 4 -> Idx => R (slots 0) (slots 1) (slots 2) (slots 3))
      (fun c d (slots : Fin 4 -> Idx) =>
        nabla2R c d (slots 0) (slots 1) (slots 2) (slots 3)))
    (hDifferentiatedDiv : differentiatedCurvatureDivergenceComponents nabla2R nablaP)
    (hNablaPSkew : forall d a b c, nablaP d a b c = -nablaP d b a c)
    (hDivP : forall a b, (∑ c : Idx, nablaP c c a b) = divP a b)
    (hPReactionDerivative : forall q a b c,
      uhlenbeckNablaHeatPComponent Ric nablaRic nablaP nablaDtP nabla3P q a b c =
        hamiltonNablaPEvolutionReactionComponent R Ric nablaR nablaRic
          nabla2R nablaP q a b c)
    (a b : Idx) :
    hamiltonDivPHeatComponent Ric nablaRic nablaP nablaDtP nabla3P a b =
      hamiltonDivPEvolutionComponent R Ric nablaR nablaRic nablaP divP a b := by
  classical
  have hCommAt (c : Idx) :
      uhlenbeckHeatNablaPComponent Ric nablaRic nablaP nablaDtP nabla3P c c a b =
        hamiltonNablaPEvolutionReactionComponent R Ric nablaR nablaRic
            nabla2R nablaP c c a b +
          curvatureSlotActionContraction R
            (fun e (slots : Fin 3 -> Idx) =>
              nablaP e (slots 0) (slots 1) (slots 2)) c
            (fun q : Fin 3 => if q = 0 then c else if q = 1 then a else b) := by
    have h := uhlenbeck_heat_covariantDerivative_commutator R nablaR Ric nablaRic
      (fun slots : Fin 3 -> Idx =>
        hamiltonPComponent nablaRic (slots 0) (slots 1) (slots 2))
      (fun e (slots : Fin 3 -> Idx) =>
        nablaP e (slots 0) (slots 1) (slots 2))
      (fun e (slots : Fin 3 -> Idx) =>
        nablaDtP e (slots 0) (slots 1) (slots 2))
      (fun e f d (slots : Fin 3 -> Idx) =>
        nabla3P e f d (slots 0) (slots 1) (slots 2))
      hdiff hgrad hcontract hRm.swap12 hRm.swap34 hTrace c
      (fun q : Fin 3 => if q = 0 then c else if q = 1 then a else b)
    change
      uhlenbeckHeatNablaPComponent Ric nablaRic nablaP nablaDtP nabla3P c c a b -
        uhlenbeckNablaHeatPComponent Ric nablaRic nablaP nablaDtP nabla3P c c a b =
      curvatureSlotActionContraction R
        (fun e (slots : Fin 3 -> Idx) =>
          nablaP e (slots 0) (slots 1) (slots 2)) c
        (fun q : Fin 3 => if q = 0 then c else if q = 1 then a else b) at h
    rw [hPReactionDerivative c c a b] at h
    linarith
  have hHeatRaw :
      hamiltonDivPHeatComponent Ric nablaRic nablaP nablaDtP nabla3P a b =
        ∑ c : Idx,
          (hamiltonNablaPEvolutionReactionComponent R Ric nablaR nablaRic
              nabla2R nablaP c c a b +
            curvatureSlotActionContraction R
              (fun e (slots : Fin 3 -> Idx) =>
                nablaP e (slots 0) (slots 1) (slots 2)) c
              (fun q : Fin 3 => if q = 0 then c else if q = 1 then a else b)) := by
    rw [hamiltonDivPHeatComponent]
    refine Finset.sum_congr rfl fun c _ => hCommAt c
  have hGradient := hamilton_divP_gradient_reaction_regroup
    nablaR nablaRic hNablaRic hNablaRSkewFirst hcontract a b
  have hNablaP := hamilton_divP_nablaP_reaction_regroup
    R Ric divP nablaP hRm hTrace hDivP a b
  have hSecond := hamilton_contracted_nabla2_curvature
    R Ric nabla2R nablaP hRm hRic hTrace hSecondComm hDifferentiatedDiv
      hNablaPSkew a b
  have hBSplit :
      (∑ c : Idx, ∑ d : Idx,
          Ric c d *
            (hamiltonBComponent R a b c d + hamiltonBComponent R a c b d -
              hamiltonBComponent R a c d b - hamiltonBComponent R a d c b)) =
        (∑ c : Idx, ∑ d : Idx, Ric c d * hamiltonBComponent R a b c d) +
          (∑ c : Idx, ∑ d : Idx, Ric c d * hamiltonBComponent R a c b d) -
          (∑ c : Idx, ∑ d : Idx, Ric c d * hamiltonBComponent R a c d b) -
          ∑ c : Idx, ∑ d : Idx, Ric c d * hamiltonBComponent R a d c b := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  rw [hHeatRaw]
  simp only [hamiltonNablaPEvolutionReactionComponent,
    hamiltonDivPEvolutionComponent, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination (norm := skip) hGradient + hNablaP + hSecond
  simp only [← Finset.mul_sum]
  rw [hBSplit]
  ring_nf

end

def hamiltonRmReactionComponent
    (R : Idx -> Idx -> Idx -> Idx -> Real) (a b c d : Idx) : Real :=
  2 * (hamiltonBComponent R a b c d - hamiltonBComponent R a b d c +
    hamiltonBComponent R a c b d - hamiltonBComponent R a d b c)

def hamiltonRicciReactionComponent
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real) (a b : Idx) : Real :=
  2 * ∑ c : Idx, ∑ d : Idx, R a c d b * Ric c d

def hamiltonCurvatureRicciComponent
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real) (a b : Idx) : Real :=
  ∑ c : Idx, ∑ d : Idx, R a c d b * Ric c d

def hamiltonCurvatureRicciHeatComponent
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (a b : Idx) : Real :=
  ∑ c : Idx, ∑ d : Idx,
    (hamiltonRmReactionComponent R a c d b * Ric c d +
      R a c d b * hamiltonRicciReactionComponent R Ric c d -
      2 * ∑ e : Idx, nablaR e a c d b * nablaRic e c d)

def hamiltonCurvatureRicciEvolutionComponent
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (a b : Idx) : Real :=
  2 * ∑ c : Idx, ∑ d : Idx, ∑ e : Idx, ∑ f : Idx,
      R a c d b * R c e f d * Ric e f -
    2 * ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
      nablaR e a c d b * nablaRic e c d +
    2 * ∑ c : Idx, ∑ d : Idx,
      Ric c d *
        (hamiltonBComponent R a c d b - hamiltonBComponent R a c b d +
          hamiltonBComponent R a d c b - hamiltonBComponent R a b c d)

theorem hamiltonCurvatureRicci_evolution
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (a b : Idx) :
    hamiltonCurvatureRicciHeatComponent R Ric nablaR nablaRic a b =
      hamiltonCurvatureRicciEvolutionComponent R Ric nablaR nablaRic a b := by
  classical
  have hB :
      (∑ c : Idx, ∑ d : Idx,
        (2 * hamiltonBComponent R a c d b -
            2 * hamiltonBComponent R a c b d +
            2 * hamiltonBComponent R a d c b -
            2 * hamiltonBComponent R a b c d) * Ric c d) =
        2 * ∑ c : Idx, ∑ d : Idx,
          Ric c d *
            (hamiltonBComponent R a c d b - hamiltonBComponent R a c b d +
              hamiltonBComponent R a d c b - hamiltonBComponent R a b c d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring_nf
  have hCubic :
      (∑ c : Idx, ∑ d : Idx,
          R a c d b *
            (2 * ∑ e : Idx, ∑ f : Idx, R c e f d * Ric e f)) =
        2 * ∑ c : Idx, ∑ d : Idx, ∑ e : Idx, ∑ f : Idx,
          R a c d b * R c e f d * Ric e f := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Finset.mul_sum]
    ring_nf
  have hGradient :
      (∑ c : Idx, ∑ d : Idx,
          2 * ∑ e : Idx, nablaR e a c d b * nablaRic e c d) =
        2 * ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          nablaR e a c d b * nablaRic e c d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
  have hBSplit :
      2 * (∑ c : Idx, ∑ d : Idx,
          Ric c d *
            (hamiltonBComponent R a c d b - hamiltonBComponent R a c b d +
              hamiltonBComponent R a d c b - hamiltonBComponent R a b c d)) =
        2 * (∑ c : Idx, ∑ d : Idx,
          Ric c d * hamiltonBComponent R a c d b) -
        2 * (∑ c : Idx, ∑ d : Idx,
          Ric c d * hamiltonBComponent R a c b d) +
        2 * (∑ c : Idx, ∑ d : Idx,
          Ric c d * hamiltonBComponent R a d c b) -
        2 * (∑ c : Idx, ∑ d : Idx,
          Ric c d * hamiltonBComponent R a b c d) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  simp only [hamiltonCurvatureRicciHeatComponent,
    hamiltonCurvatureRicciEvolutionComponent, hamiltonRmReactionComponent,
    hamiltonRicciReactionComponent, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hB, hCubic, hGradient, hBSplit]
  ring_nf

def hamiltonMComponent
    (clock : HarnackClock)
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric divP : Idx -> Idx -> Real) (a b : Idx) : Real :=
  divP a b + hamiltonCurvatureRicciComponent R Ric a b +
    (1 / (2 * clock.elapsed)) * Ric a b

def hamiltonShiftedRicciHeatComponent
    (clock : HarnackClock)
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real) (a b : Idx) : Real :=
  (1 / (2 * clock.elapsed)) * hamiltonRicciReactionComponent R Ric a b -
    (1 / (2 * clock.elapsed ^ 2)) * Ric a b

def hamiltonShiftedRicciEvolutionComponent
    (clock : HarnackClock)
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric divP : Idx -> Idx -> Real) (a b : Idx) : Real :=
  2 * ∑ c : Idx, ∑ d : Idx,
      R a c d b *
        (hamiltonMComponent clock R Ric divP c d - divP c d -
          hamiltonCurvatureRicciComponent R Ric c d) -
    (1 / (2 * clock.elapsed ^ 2)) * Ric a b

theorem hamiltonShiftedRicci_evolution
    (clock : HarnackClock)
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric divP : Idx -> Idx -> Real) (a b : Idx) :
    hamiltonShiftedRicciHeatComponent clock R Ric a b =
      hamiltonShiftedRicciEvolutionComponent clock R Ric divP a b := by
  classical
  have hinside :
      (∑ c : Idx, ∑ d : Idx,
          R a c d b *
            (hamiltonMComponent clock R Ric divP c d - divP c d -
              hamiltonCurvatureRicciComponent R Ric c d)) =
        ∑ c : Idx, ∑ d : Idx,
          R a c d b * ((1 / (2 * clock.elapsed)) * Ric c d) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [hamiltonMComponent]
    ring_nf
  have hscale :
      (1 / (2 * clock.elapsed)) *
          (2 * ∑ c : Idx, ∑ d : Idx, R a c d b * Ric c d) =
        2 * ∑ c : Idx, ∑ d : Idx,
          R a c d b * ((1 / (2 * clock.elapsed)) * Ric c d) := by
    have hscaleInner :
        (1 / (2 * clock.elapsed)) *
            (∑ c : Idx, ∑ d : Idx, R a c d b * Ric c d) =
          ∑ c : Idx, ∑ d : Idx,
            R a c d b * ((1 / (2 * clock.elapsed)) * Ric c d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring_nf
    rw [show
      (1 / (2 * clock.elapsed)) *
          (2 * ∑ c : Idx, ∑ d : Idx, R a c d b * Ric c d) =
        2 * ((1 / (2 * clock.elapsed)) *
          (∑ c : Idx, ∑ d : Idx, R a c d b * Ric c d)) by ring_nf]
    rw [hscaleInner]
  rw [hamiltonShiftedRicciHeatComponent,
    hamiltonShiftedRicciEvolutionComponent, hamiltonRicciReactionComponent,
    hinside, hscale]

def hamiltonMHeatComponent
    (clock : HarnackClock)
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (nablaDtP : Idx -> Idx -> Idx -> Idx -> Real)
    (nabla3P : Idx -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (a b : Idx) : Real :=
  hamiltonDivPHeatComponent Ric nablaRic nablaP nablaDtP nabla3P a b +
    hamiltonCurvatureRicciHeatComponent R Ric nablaR nablaRic a b +
    hamiltonShiftedRicciHeatComponent clock R Ric a b

def hamiltonMEvolutionReactionComponent
    (clock : HarnackClock)
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (divP : Idx -> Idx -> Real)
    (a b : Idx) : Real :=
  2 * ∑ c : Idx, ∑ d : Idx,
      R a c d b * hamiltonMComponent clock R Ric divP c d +
    2 * ∑ c : Idx, ∑ d : Idx,
      Ric c d * (nablaP c d a b + nablaP c d b a) +
    (∑ c : Idx, ∑ d : Idx,
      hamiltonPComponent nablaRic c d a * hamiltonPComponent nablaRic c d b) -
    2 * ∑ c : Idx, ∑ d : Idx,
      hamiltonPComponent nablaRic a c d * hamiltonPComponent nablaRic b d c +
    2 * ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
      Ric c d * Ric c e * R a d e b -
    (1 / (2 * clock.elapsed ^ 2)) * Ric a b

section

variable [DecidableEq Idx]

theorem hamiltonM_evolution
    (clock : HarnackClock)
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nabla2R : Idx -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (divP : Idx -> Idx -> Real)
    (nablaDtP : Idx -> Idx -> Idx -> Idx -> Real)
    (nabla3P : Idx -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (hdiff : differentiatedTensorRicciIdentityComponents R nablaR
      (fun slots : Fin 3 -> Idx =>
        hamiltonPComponent nablaRic (slots 0) (slots 1) (slots 2))
      (fun e (slots : Fin 3 -> Idx) =>
        nablaP e (slots 0) (slots 1) (slots 2))
      (fun e f d (slots : Fin 3 -> Idx) =>
        nabla3P e f d (slots 0) (slots 1) (slots 2)))
    (hgrad : tensorGradientRicciIdentityComponents R
      (fun e (slots : Fin 3 -> Idx) =>
        nablaP e (slots 0) (slots 1) (slots 2))
      (fun e f d (slots : Fin 3 -> Idx) =>
        nabla3P e f d (slots 0) (slots 1) (slots 2)))
    (hcontract : contractedCurvatureDerivativeComponents nablaR nablaRic)
    (hRm : Rm04Symm R)
    (hRic : forall a b, Ric a b = Ric b a)
    (hNablaRic : forall a b c, nablaRic a b c = nablaRic a c b)
    (hTrace : curvatureRicciTraceComponents R Ric)
    (hNablaRSkewFirst : forall d a b c e,
      nablaR d a b c e = -nablaR d b a c e)
    (hSecondComm : covariantTensorSecondDerivativeCommutatorComponents R
      (fun slots : Fin 4 -> Idx => R (slots 0) (slots 1) (slots 2) (slots 3))
      (fun c d (slots : Fin 4 -> Idx) =>
        nabla2R c d (slots 0) (slots 1) (slots 2) (slots 3)))
    (hDifferentiatedDiv : differentiatedCurvatureDivergenceComponents nabla2R nablaP)
    (hNablaPSkew : forall d a b c, nablaP d a b c = -nablaP d b a c)
    (hDivP : forall a b, (∑ c : Idx, nablaP c c a b) = divP a b)
    (hPReactionDerivative : forall q a b c,
      uhlenbeckNablaHeatPComponent Ric nablaRic nablaP nablaDtP nabla3P q a b c =
        hamiltonNablaPEvolutionReactionComponent R Ric nablaR nablaRic
          nabla2R nablaP q a b c)
    (a b : Idx) :
    hamiltonMHeatComponent clock R Ric nablaR nablaRic nablaP
        nablaDtP nabla3P a b =
      hamiltonMEvolutionReactionComponent clock R Ric nablaRic nablaP divP a b := by
  classical
  have hDivPEvolution := hamiltonDivP_evolution R Ric nablaR nablaRic
    nabla2R nablaP divP nablaDtP nabla3P hdiff hgrad hcontract hRm hRic
    hNablaRic hTrace hNablaRSkewFirst hSecondComm hDifferentiatedDiv
    hNablaPSkew hDivP hPReactionDerivative a b
  have hBCancel :
      (∑ c : Idx, ∑ d : Idx,
          Ric c d *
            (hamiltonBComponent R a b c d + hamiltonBComponent R a c b d -
              hamiltonBComponent R a c d b - hamiltonBComponent R a d c b)) +
        (∑ c : Idx, ∑ d : Idx,
          Ric c d *
            (hamiltonBComponent R a c d b - hamiltonBComponent R a c b d +
              hamiltonBComponent R a d c b - hamiltonBComponent R a b c d)) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro c _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro d _
    ring_nf
  have hCurvature :
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx, ∑ f : Idx,
          R a c d b * R c e f d * Ric e f) =
        ∑ c : Idx, ∑ d : Idx,
          R a c d b * hamiltonCurvatureRicciComponent R Ric c d := by
    simp only [hamiltonCurvatureRicciComponent]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    ring_nf
  have hMCombine :
      (∑ c : Idx, ∑ d : Idx, R a c d b * divP c d) +
          (∑ c : Idx, ∑ d : Idx,
            R a c d b * hamiltonCurvatureRicciComponent R Ric c d) +
          (∑ c : Idx, ∑ d : Idx,
            R a c d b *
              (hamiltonMComponent clock R Ric divP c d - divP c d -
                hamiltonCurvatureRicciComponent R Ric c d)) =
        ∑ c : Idx, ∑ d : Idx,
          R a c d b * hamiltonMComponent clock R Ric divP c d := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring_nf
  rw [hamiltonMHeatComponent, hDivPEvolution,
    hamiltonCurvatureRicci_evolution R Ric nablaR nablaRic a b,
    hamiltonShiftedRicci_evolution clock R Ric divP a b]
  simp only [hamiltonDivPEvolutionComponent,
    hamiltonCurvatureRicciEvolutionComponent,
    hamiltonShiftedRicciEvolutionComponent,
    hamiltonMEvolutionReactionComponent]
  rw [hCurvature]
  linear_combination (norm := ring_nf) 2 * hBCancel + 2 * hMCombine

end

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/MEvolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/BlockEvolution.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open scoped BigOperators

variable {Idx : Type*} [Fintype Idx]

def hamiltonBlockHeatProduct
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (LK : Idx -> Idx -> Idx -> Idx -> Real)
    (LP : Idx -> Idx -> Idx -> Real)
    (LM : Idx -> Idx -> Real)
    (DK : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (DP : Idx -> Idx -> Idx -> Idx -> Real)
    (DM : Idx -> Idx -> Idx -> Real)
    (DU : Idx -> Idx -> Idx -> Real)
    (DW : Idx -> Real)
    (LU : Idx -> Idx -> Real)
    (LW : Idx -> Real)
    (U : Idx -> Idx -> Real)
    (W : Idx -> Real) : Real :=
  (∑ a, ∑ b, ∑ c, ∑ d, LK a b c d * U a b * U c d) +
    2 * (∑ a, ∑ b, ∑ c, ∑ d, K a b c d * LU a b * U c d) -
    4 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      DK e a b c d * DU e a b * U c d) -
    2 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      K a b c d * DU e a b * DU e c d) +
    2 * (∑ a, ∑ b, ∑ c, LP a b c * U a b * W c) +
    2 * (∑ a, ∑ b, ∑ c, P a b c * LU a b * W c) +
    2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * LW c) -
    4 * (∑ e, ∑ a, ∑ b, ∑ c,
      DP e a b c * DU e a b * W c) -
    4 * (∑ e, ∑ a, ∑ b, ∑ c,
      DP e a b c * U a b * DW e) -
    4 * (∑ e, ∑ a, ∑ b, ∑ c,
      P a b c * DU e a b * DW e) +
    (∑ a, ∑ b, LM a b * W a * W b) +
    (∑ a, ∑ b, M a b * LW a * W b) +
    (∑ a, ∑ b, M a b * W a * LW b) -
    2 * (∑ e, ∑ a, ∑ b, DM e a b * DW e * W b) -
    2 * (∑ e, ∑ a, ∑ b, M a b * DW e * DW e)

def hamiltonBlockRawProduct
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (LK : Idx -> Idx -> Idx -> Idx -> Real)
    (LP : Idx -> Idx -> Idx -> Real)
    (LM : Idx -> Idx -> Real)
    (DK : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (DP : Idx -> Idx -> Idx -> Idx -> Real)
    (DU : Idx -> Idx -> Idx -> Real)
    (LW : Idx -> Real)
    (U : Idx -> Idx -> Real)
    (W : Idx -> Real) : Real :=
  (∑ a, ∑ b, ∑ c, ∑ d,
      LK a b c d * U a b * U c d) +
    2 * (∑ a, ∑ b, ∑ c,
      LP a b c * U a b * W c) +
    2 * (∑ a, ∑ b, ∑ c,
      P a b c * U a b * LW c) -
    4 * (∑ e, ∑ a, ∑ b, ∑ c,
      DP e a b c * DU e a b * W c) +
    (∑ a, ∑ b, LM a b * W a * W b) +
      2 * (∑ a, ∑ b, M a b * LW a * W b) -
    4 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      DK e a b c d * DU e a b * U c d) -
    2 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      K a b c d * DU e a b * DU e c d)

def hamiltonBlockRawKProduct
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (LK : Idx -> Idx -> Idx -> Idx -> Real)
    (DK : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (DU : Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) : Real :=
  (∑ a, ∑ b, ∑ c, ∑ d,
      LK a b c d * U a b * U c d) -
    4 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      DK e a b c d * DU e a b * U c d) -
    2 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      K a b c d * DU e a b * DU e c d)

def hamiltonBlockRawPProduct
    (P : Idx -> Idx -> Idx -> Real)
    (LP : Idx -> Idx -> Idx -> Real)
    (DP : Idx -> Idx -> Idx -> Idx -> Real)
    (DU : Idx -> Idx -> Idx -> Real)
    (LW : Idx -> Real)
    (U : Idx -> Idx -> Real)
    (W : Idx -> Real) : Real :=
  2 * (∑ a, ∑ b, ∑ c,
    LP a b c * U a b * W c) +
  2 * (∑ a, ∑ b, ∑ c,
    P a b c * U a b * LW c) -
  4 * (∑ e, ∑ a, ∑ b, ∑ c,
    DP e a b c * DU e a b * W c)

def hamiltonBlockRawMProduct
    (M : Idx -> Idx -> Real)
    (LM : Idx -> Idx -> Real)
    (LW : Idx -> Real)
    (W : Idx -> Real) : Real :=
  (∑ a, ∑ b, LM a b * W a * W b) +
    2 * (∑ a, ∑ b, M a b * LW a * W b)

theorem hamiltonBlockRawProduct_eq_split
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (LK : Idx -> Idx -> Idx -> Idx -> Real)
    (LP : Idx -> Idx -> Idx -> Real)
    (LM : Idx -> Idx -> Real)
    (DK : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (DP : Idx -> Idx -> Idx -> Idx -> Real)
    (DU : Idx -> Idx -> Idx -> Real)
    (LW : Idx -> Real)
    (U : Idx -> Idx -> Real)
    (W : Idx -> Real) :
    hamiltonBlockRawProduct K P M LK LP LM DK DP DU LW U W =
      hamiltonBlockRawKProduct K LK DK DU U +
        hamiltonBlockRawPProduct P LP DP DU LW U W +
        hamiltonBlockRawMProduct M LM LW W := by
  unfold hamiltonBlockRawProduct hamiltonBlockRawKProduct
    hamiltonBlockRawPProduct hamiltonBlockRawMProduct
  ring

theorem hamiltonBlock_heat_product_eq_raw
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (LK : Idx -> Idx -> Idx -> Idx -> Real)
    (LP : Idx -> Idx -> Idx -> Real)
    (LM : Idx -> Idx -> Real)
    (DK : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (DP : Idx -> Idx -> Idx -> Idx -> Real)
    (DM : Idx -> Idx -> Idx -> Real)
    (DU : Idx -> Idx -> Idx -> Real)
    (DW : Idx -> Real)
    (LU : Idx -> Idx -> Real)
    (LW : Idx -> Real)
    (U : Idx -> Idx -> Real)
    (W : Idx -> Real)
    (hDW : ∀ e, DW e = 0)
    (hLU : ∀ a b, LU a b = 0)
    (hM : ∀ a b, M a b = M b a) :
    hamiltonBlockHeatProduct K P M LK LP LM DK DP DM DU DW LU LW U W =
      hamiltonBlockRawProduct K P M LK LP LM DK DP DU LW U W := by
  simp only [hamiltonBlockHeatProduct, hamiltonBlockRawProduct, hDW, hLU,
    zero_mul, mul_zero, Finset.sum_const_zero, sub_zero, add_zero]
  have hswap :
      (∑ a, ∑ b, M a b * W a * LW b) =
        ∑ a, ∑ b, M a b * LW a * W b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hM]
    ring
  rw [hswap]
  ring

theorem hamiltonBlock_heat_product_eq_split
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (LK : Idx -> Idx -> Idx -> Idx -> Real)
    (LP : Idx -> Idx -> Idx -> Real)
    (LM : Idx -> Idx -> Real)
    (DK : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (DP : Idx -> Idx -> Idx -> Idx -> Real)
    (DM : Idx -> Idx -> Idx -> Real)
    (DU : Idx -> Idx -> Idx -> Real)
    (DW : Idx -> Real)
    (LU : Idx -> Idx -> Real)
    (LW : Idx -> Real)
    (U : Idx -> Idx -> Real)
    (W : Idx -> Real)
    (hDW : ∀ e, DW e = 0)
    (hLU : ∀ a b, LU a b = 0)
    (hM : ∀ a b, M a b = M b a) :
    hamiltonBlockHeatProduct K P M LK LP LM DK DP DM DU DW LU LW U W =
      hamiltonBlockRawKProduct K LK DK DU U +
        hamiltonBlockRawPProduct P LP DP DU LW U W +
        hamiltonBlockRawMProduct M LM LW W := by
  rw [hamiltonBlock_heat_product_eq_raw K P M LK LP LM DK DP DM DU DW LU LW U W
    hDW hLU hM, hamiltonBlockRawProduct_eq_split]

def hamiltonBlockSigmaSquare
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) : Real :=
  ∑ a, ∑ b, (hamiltonBlockSigma K P U W a b) ^ 2

def hamiltonBlockSigmaSquareExpanded
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) : Real :=
  ∑ a, ∑ b,
    ((∑ c, P a b c * W c) ^ 2 +
      2 * (∑ c, P a b c * W c) * (∑ d, ∑ e, K a b d e * U d e) +
      (∑ c, ∑ d, K a b c d * U c d) ^ 2)

theorem hamiltonBlock_sigma_square_expand
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) :
    hamiltonBlockSigmaSquare K P U W =
      hamiltonBlockSigmaSquareExpanded K P U W := by
  unfold hamiltonBlockSigmaSquare hamiltonBlockSigma
    hamiltonBlockSigmaSquareExpanded
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/BlockEvolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/BlockReaction.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open scoped BigOperators

variable {Idx : Type*} [Fintype Idx]

def hamiltonBlockJ
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) : Real :=
  2 * (∑ a, ∑ b, ∑ c, ∑ d,
    K a c b d * M c d * W a * W b) -
  2 * (∑ a, ∑ b, ∑ c, ∑ d,
    P a c d * P b d c * W a * W b) +
  8 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    K a d c e * P d b e * U a b * W c) +
  4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
    K a e c f * K b e d f * U a b * U c d)

def hamiltonBlockPreSquare
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) : Real :=
  hamiltonBlockJ K P M U W +
    hamiltonBlockSigmaSquareExpanded K P U W

def hamiltonBlockPreSquareK
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) : Real :=
  4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
    K a e c f * K b e d f * U a b * U c d) +
    ∑ a, ∑ b, (∑ c, ∑ d, K a b c d * U c d) ^ 2

def hamiltonBlockPreSquareP
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) : Real :=
  8 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    K a d c e * P d b e * U a b * W c) +
    2 * (∑ a, ∑ b,
      (∑ c, P a b c * W c) * (∑ d, ∑ e, K a b d e * U d e))

def hamiltonBlockPreSquareM
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (W : Idx -> Real) : Real :=
  2 * (∑ a, ∑ b, ∑ c, ∑ d,
    K a c b d * M c d * W a * W b) -
  2 * (∑ a, ∑ b, ∑ c, ∑ d,
    P a c d * P b d c * W a * W b) +
  ∑ a, ∑ b, (∑ c, P a b c * W c) ^ 2

theorem hamiltonBlockJ_add_blocks
    (K dK : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M dM : Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) :
    hamiltonBlockJ (fun a b c d => K a b c d + dK a b c d) P
        (fun a b => M a b + dM a b) U W =
      hamiltonBlockJ K P M U W +
        2 * (∑ a, ∑ b, ∑ c, ∑ d,
          K a c b d * dM c d * W a * W b) +
        2 * (∑ a, ∑ b, ∑ c, ∑ d,
          dK a c b d * M c d * W a * W b) +
        2 * (∑ a, ∑ b, ∑ c, ∑ d,
          dK a c b d * dM c d * W a * W b) +
        8 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
          dK a d c e * P d b e * U a b * W c) +
        4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
          K a e c f * dK b e d f * U a b * U c d) +
        4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
          dK a e c f * K b e d f * U a b * U c d) +
        4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
          dK a e c f * dK b e d f * U a b * U c d) := by
  unfold hamiltonBlockJ
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem hamiltonBlockPreSquare_eq_split
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) :
    hamiltonBlockPreSquare K P M U W =
      hamiltonBlockPreSquareK K U +
        hamiltonBlockPreSquareP K P U W +
        hamiltonBlockPreSquareM K P M W := by
  unfold hamiltonBlockPreSquare hamiltonBlockJ
    hamiltonBlockSigmaSquareExpanded hamiltonBlockPreSquareK
    hamiltonBlockPreSquareP hamiltonBlockPreSquareM
  simp only [Finset.sum_add_distrib]
  have hmix :
      (∑ a, ∑ b,
        (2 * ∑ c, P a b c * W c) *
            (∑ d, ∑ e, K a b d e * U d e)) =
        2 * (∑ a, ∑ b,
          (∑ c, P a b c * W c) *
            (∑ d, ∑ e, K a b d e * U d e)) := by
    calc
      (∑ a, ∑ b,
          (2 * ∑ c, P a b c * W c) *
              (∑ d, ∑ e, K a b d e * U d e)) =
          ∑ a, ∑ b, 2 *
            ((∑ c, P a b c * W c) *
              (∑ d, ∑ e, K a b d e * U d e)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      _ = 2 * (∑ a, ∑ b,
          (∑ c, P a b c * W c) *
            (∑ d, ∑ e, K a b d e * U d e)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
  rw [hmix]
  ring

theorem hamiltonBlock_pre_square_eq_j_add_sigma_square
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) :
    hamiltonBlockPreSquare K P M U W =
      hamiltonBlockJ K P M U W + hamiltonBlockSigmaSquare K P U W := by
  unfold hamiltonBlockPreSquare
  rw [hamiltonBlock_sigma_square_expand]

theorem hamiltonBlockJ_eq_reaction_polynomial_of_gram
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ -> ι -> ι -> Real) (X : κ -> ι -> Real)
    (U : ι -> ι -> Real) (W : ι -> Real) :
    hamiltonBlockJ
        (DifferentialGeometry.Analysis.Spectral.hamiltonGramK Y)
        (DifferentialGeometry.Analysis.Spectral.hamiltonGramP Y X)
        (DifferentialGeometry.Analysis.Spectral.hamiltonGramM X) U W =
      DifferentialGeometry.Analysis.Spectral.hamiltonReactionPolynomial
        (DifferentialGeometry.Analysis.Spectral.hamiltonGramK Y)
        (DifferentialGeometry.Analysis.Spectral.hamiltonGramP Y X)
        (DifferentialGeometry.Analysis.Spectral.hamiltonGramM X) U W := by
  rfl

theorem hamiltonBlockJ_nonneg_of_gram
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ -> ι -> ι -> Real) (X : κ -> ι -> Real)
    (U : ι -> ι -> Real) (W : ι -> Real)
    (hY : ∀ r a b, Y r a b = -Y r b a)
    (hU : ∀ a b, U a b = -U b a) :
    0 ≤ hamiltonBlockJ
      (DifferentialGeometry.Analysis.Spectral.hamiltonGramK Y)
      (DifferentialGeometry.Analysis.Spectral.hamiltonGramP Y X)
      (DifferentialGeometry.Analysis.Spectral.hamiltonGramM X) U W := by
  rw [hamiltonBlockJ_eq_reaction_polynomial_of_gram]
  exact DifferentialGeometry.Analysis.Spectral.hamiltonReactionPolynomial_nonneg_of_gram
    Y X U W hY hU

theorem hamiltonBlock_pre_square_nonneg_of_gram
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ -> ι -> ι -> Real) (X : κ -> ι -> Real)
    (U : ι -> ι -> Real) (W : ι -> Real)
    (hY : ∀ r a b, Y r a b = -Y r b a)
    (hU : ∀ a b, U a b = -U b a) :
    0 ≤ hamiltonBlockPreSquare
      (DifferentialGeometry.Analysis.Spectral.hamiltonGramK Y)
      (DifferentialGeometry.Analysis.Spectral.hamiltonGramP Y X)
      (DifferentialGeometry.Analysis.Spectral.hamiltonGramM X) U W := by
  rw [hamiltonBlock_pre_square_eq_j_add_sigma_square]
  exact add_nonneg
    (hamiltonBlockJ_nonneg_of_gram Y X U W hY hU)
    (by
      unfold hamiltonBlockSigmaSquare
      exact Finset.sum_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg _)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/BlockReaction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/PreSquareEvolution.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open scoped BigOperators

namespace UQuadratic

variable {Idx : Type*} [Fintype Idx]

private theorem sumSix_swap_cd
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b d c e f := by
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

private theorem sumTwo_swap
    (F : Idx -> Idx -> Real) :
    (∑ a, ∑ b, F a b) = ∑ a, ∑ b, F b a := by
  rw [Finset.sum_comm]

private theorem sumSix_lastTwo_first
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f) =
      ∑ e, ∑ f, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d e f := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f) =
        ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, ∑ f, F a b c d e f := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ e, ∑ f, ∑ d, F a b c d e f := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ e, ∑ c, ∑ f, ∑ d, F a b c d e f := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ e, ∑ f, ∑ c, ∑ d, F a b c d e f := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ a, ∑ e, ∑ b, ∑ f, ∑ c, ∑ d, F a b c d e f := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ e, ∑ f, ∑ b, ∑ c, ∑ d, F a b c d e f := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ f, ∑ b, ∑ c, ∑ d, F a b c d e f := Finset.sum_comm
    _ = ∑ e, ∑ f, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d e f := by
      refine Finset.sum_congr rfl fun e _ => Finset.sum_comm

private theorem sumSix_neg
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, -F a b c d e f) =
      -(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f) := by
  simp only [Finset.sum_neg_distrib]

private theorem sumTwo_neg (F : Idx -> Idx -> Real) :
    (∑ a, ∑ b, -F a b) = -(∑ a, ∑ b, F a b) := by
  simp only [Finset.sum_neg_distrib]

private theorem sumFour_mul (F : Idx -> Idx -> Idx -> Idx -> Real) (r : Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d * r) =
      (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) * r := by
  simp only [Finset.sum_mul]

private theorem curvature_reaction_contraction
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real)
    (hRm : Rm04Symm R)
    (hU : forall a b, U a b = -U b a) :
    (∑ a, ∑ b, ∑ c, ∑ d,
      hamiltonRmReactionComponent R a b d c * U a b * U c d) =
      4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
        R a e f c * R b e f d * U a b * U c d) +
      ∑ a, ∑ b, (∑ c, ∑ d, R a b d c * U c d) ^ 2 := by
  classical
  let T := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
    R a e b f * R c e d f * U a b * U c d
  let E := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
    R a e c f * R b e d f * U a b * U c d
  let C := fun e f => ∑ a, ∑ b, R a b e f * U a b
  have hfirst :
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
        R a e b f * R d e c f * U a b * U c d) = -T := by
    rw [sumSix_swap_cd]
    unfold T
    rw [← sumSix_neg (fun a b c d e f =>
      R a e b f * R c e d f * U a b * U c d)]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hU d c]
    ring
  have hthird :
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
        R a e d f * R b e c f * U a b * U c d) = -E := by
    rw [sumSix_swap_cd]
    unfold E
    rw [← sumSix_neg (fun a b c d e f =>
      R a e c f * R b e d f * U a b * U c d)]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hU d c]
    ring
  have hfirst' :
      (∑ a, ∑ b, ∑ c, ∑ d,
        (∑ e, ∑ f, R a e b f * R d e c f) * U a b * U c d) = -T := by
    rw [← hfirst]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
  have hthird' :
      (∑ a, ∑ b, ∑ c, ∑ d,
        (∑ e, ∑ f, R a e d f * R b e c f) * U a b * U c d) = -E := by
    rw [← hthird]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
  have hsecond' :
      (∑ a, ∑ b, ∑ c, ∑ d,
        (∑ e, ∑ f, R a e b f * R c e d f) * U a b * U c d) = T := by
    unfold T
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
  have hfourth' :
      (∑ a, ∑ b, ∑ c, ∑ d,
        (∑ e, ∑ f, R a e c f * R b e d f) * U a b * U c d) = E := by
    unfold E
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
  have hE :
      E = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
        R a e f c * R b e f d * U a b * U c d := by
    unfold E
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hRm.swap34 a e c f, hRm.swap34 b e d f]
    ring
  have hC (e f : Idx) :
      (∑ a, ∑ b, R a e b f * U a b) = (1 / 2 : Real) * C e f := by
    have hzero :
        (∑ a, ∑ b,
          (R a e b f + R e b a f + R b a e f) * U a b) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro b _
      rw [hRm.bianchi a e b f]
      ring
    have hsecond :
        (∑ a, ∑ b, R e b a f * U a b) =
          ∑ a, ∑ b, R a e b f * U a b := by
      calc
        (∑ a, ∑ b, R e b a f * U a b) =
            ∑ a, ∑ b, R e a b f * U b a := by
          simpa only using sumTwo_swap (fun a b => R e b a f * U a b)
        _ = ∑ a, ∑ b, R a e b f * U a b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hU b a, hRm.swap12 e a b f]
          ring
    have hlast :
        (∑ a, ∑ b, R b a e f * U a b) = -C e f := by
      unfold C
      calc
        (∑ a, ∑ b, R b a e f * U a b) =
            ∑ a, ∑ b, -(R a b e f * U a b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hRm.swap12 b a e f]
          ring
        _ = -∑ a, ∑ b, R a b e f * U a b := by
          simp only [Finset.sum_neg_distrib]
    simp only [add_mul, Finset.sum_add_distrib] at hzero
    rw [hsecond, hlast] at hzero
    linear_combination (norm := ring_nf) (1 / 2 : Real) * hzero
  have hT : T = (1 / 4 : Real) * ∑ e, ∑ f, (C e f) ^ 2 := by
    unfold T
    calc
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
          R a e b f * R c e d f * U a b * U c d) =
          ∑ e, ∑ f,
            (∑ a, ∑ b, R a e b f * U a b) *
              (∑ c, ∑ d, R c e d f * U c d) := by
        rw [sumSix_lastTwo_first]
        refine Finset.sum_congr rfl fun e _ => ?_
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
      _ = (1 / 4 : Real) * ∑ e, ∑ f, (C e f) ^ 2 := by
        simp_rw [hC]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        ring
  have hSquare :
      (∑ a, ∑ b, (∑ c, ∑ d, R a b d c * U c d) ^ 2) =
        ∑ e, ∑ f, (C e f) ^ 2 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold C
    have hinner :
      (∑ c, ∑ d, R e f d c * U c d) = -∑ c, ∑ d, R c d e f * U c d := by
      rw [← sumTwo_neg (fun c d => R c d e f * U c d)]
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hRm.swap34 e f d c, hRm.pair e f c d]
      ring
    rw [hinner]
    ring
  have hReaction :
      (∑ a, ∑ b, ∑ c, ∑ d,
        hamiltonRmReactionComponent R a b d c * U a b * U c d) =
        4 * T + 4 * E := by
    calc
      (∑ a, ∑ b, ∑ c, ∑ d,
          hamiltonRmReactionComponent R a b d c * U a b * U c d) =
          ∑ a, ∑ b, ∑ c, ∑ d,
            ((-2 : Real) *
                ((∑ e, ∑ f, R a e b f * R d e c f) * U a b * U c d) +
              2 * ((∑ e, ∑ f, R a e b f * R c e d f) * U a b * U c d) -
              2 * ((∑ e, ∑ f, R a e d f * R b e c f) * U a b * U c d) +
              2 * ((∑ e, ∑ f, R a e c f * R b e d f) * U a b * U c d)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold hamiltonRmReactionComponent hamiltonBComponent
        ring
      _ = -2 * (∑ a, ∑ b, ∑ c, ∑ d,
            (∑ e, ∑ f, R a e b f * R d e c f) * U a b * U c d) +
          2 * (∑ a, ∑ b, ∑ c, ∑ d,
            (∑ e, ∑ f, R a e b f * R c e d f) * U a b * U c d) -
          2 * (∑ a, ∑ b, ∑ c, ∑ d,
            (∑ e, ∑ f, R a e d f * R b e c f) * U a b * U c d) +
          2 * (∑ a, ∑ b, ∑ c, ∑ d,
            (∑ e, ∑ f, R a e c f * R b e d f) * U a b * U c d) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp only [← Finset.mul_sum]
      _ = 4 * T + 4 * E := by
        rw [hfirst', hsecond', hthird', hfourth']
        ring
  rw [hReaction, hE, hT, hSquare]
  ring

end UQuadratic

namespace Mixed

variable {Idx : Type*} [Fintype Idx]

private theorem sumTwo_swap
    (F : Idx -> Idx -> Real) :
    (∑ a, ∑ b, F a b) = ∑ a, ∑ b, F b a := by
  rw [Finset.sum_comm]

private theorem sumFive_swap_ab
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F b a c d e := by
  rw [Finset.sum_comm]

private theorem sumFive_rotate_blocks
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F d e c a b := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) =
        ∑ a, ∑ b, ∑ d, ∑ c, ∑ e, F a b c d e := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, ∑ e, F a b c d e := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, ∑ e, F a b c d e := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ e, ∑ c, F a b c d e := by
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ e, ∑ b, ∑ c, F a b c d e := by
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ e, ∑ a, ∑ b, ∑ c, F a b c d e := by
      refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ d, ∑ e, ∑ c, ∑ a, ∑ b, F a b c d e := by
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun e _ => ?_
      calc
        (∑ a, ∑ b, ∑ c, F a b c d e) =
            ∑ a, ∑ c, ∑ b, F a b c d e := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ c, ∑ a, ∑ b, F a b c d e := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F d e c a b := by rfl

private theorem sumFive_neg
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, -F a b c d e) =
      -(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) := by
  simp only [Finset.sum_neg_distrib]

private theorem sumFive_swap_second_third
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, F e a b c d) =
      ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, F e b a c d := by
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]

private theorem sumFour_first_last
    (F : Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) =
      ∑ b, ∑ c, ∑ d, ∑ a, F a b c d := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) =
        ∑ b, ∑ a, ∑ c, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, F a b c d := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ a, F a b c d := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => Finset.sum_comm

private theorem sumThree_cycle
    (F : Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ a, ∑ b, ∑ c, F b c a := by
  calc
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ a, ∑ c, ∑ b, F a b c := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, F b c a := by rfl

private theorem sumFour_swap_ab
    (F : Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) =
      ∑ a, ∑ b, ∑ c, ∑ d, F b a c d := by
  rw [Finset.sum_comm]

private theorem sumFour_neg
    (F : Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, -F a b c d) =
      -(∑ a, ∑ b, ∑ c, ∑ d, F a b c d) := by
  simp only [Finset.sum_neg_distrib]

private theorem sumFive_first_last
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, F e a b c d) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F e a b c d := by
  calc
    (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, F e a b c d) =
        ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, F e a b c d := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, F e a b c d := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, F e a b c d := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F e a b c d := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => Finset.sum_comm

private theorem pre_square_mixed_contraction
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real)
    (hRm : Rm04Symm R)
    (hP : forall a b c, P a b c = -P b a c)
    (hU : forall a b, U a b = -U b a) :
    4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
        (R a d e b * P d e c + R a d e c * P d b e +
          R b d e c * P a d e) * U a b * W c) =
      hamiltonBlockPreSquareP (fun a b c d => R a b d c) P U W := by
  classical
  let L1 := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    R a d e b * P d e c * U a b * W c
  let L2 := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    R a d e c * P d b e * U a b * W c
  let L3 := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    R b d e c * P a d e * U a b * W c
  let C := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    R d e a b * P a b c * U d e * W c
  have hL3 : L3 = L2 := by
    unfold L3 L2
    rw [sumFive_swap_ab]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hU b a, hP b d e]
    ring
  have hCurv (a b : Idx) :
      (∑ d, ∑ e, R d a b e * U d e) =
        -(1 / 2 : Real) * ∑ d, ∑ e, R d e a b * U d e := by
    have hzero :
        (∑ d, ∑ e,
          (R d a e b + R a e d b + R e d a b) * U d e) = 0 := by
      apply Finset.sum_eq_zero
      intro d _
      apply Finset.sum_eq_zero
      intro e _
      rw [hRm.bianchi d a e b]
      ring
    have hsecond :
        (∑ d, ∑ e, R a e d b * U d e) =
          ∑ d, ∑ e, R d a e b * U d e := by
      calc
        (∑ d, ∑ e, R a e d b * U d e) =
            ∑ d, ∑ e, R a d e b * U e d := by
          simpa only using sumTwo_swap (fun d e => R a e d b * U d e)
        _ = ∑ d, ∑ e, R d a e b * U d e := by
          refine Finset.sum_congr rfl fun d _ => ?_
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hU e d, hRm.swap12 a d e b]
          ring
    have hlast :
        (∑ d, ∑ e, R e d a b * U d e) =
          -∑ d, ∑ e, R d e a b * U d e := by
      calc
        (∑ d, ∑ e, R e d a b * U d e) =
            ∑ d, ∑ e, -(R d e a b * U d e) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hRm.swap12 e d a b]
          ring
        _ = _ := by simp only [Finset.sum_neg_distrib]
    simp only [add_mul, Finset.sum_add_distrib] at hzero
    rw [hsecond, hlast] at hzero
    have hbase :
        (∑ d, ∑ e, R d a e b * U d e) =
          (1 / 2 : Real) * ∑ d, ∑ e, R d e a b * U d e := by
      linear_combination (norm := ring_nf) (1 / 2 : Real) * hzero
    calc
      (∑ d, ∑ e, R d a b e * U d e) =
          -∑ d, ∑ e, R d a e b * U d e := by
        calc
          (∑ d, ∑ e, R d a b e * U d e) =
              ∑ d, ∑ e, -(R d a e b * U d e) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [hRm.swap34 d a b e]
            ring
          _ = _ := by simp only [Finset.sum_neg_distrib]
      _ = _ := by rw [hbase]; ring
  have hL1 : L1 = -(1 / 2 : Real) * C := by
    unfold L1 C
    rw [sumFive_rotate_blocks]
    calc
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
          R d a b e * P a b c * U d e * W c) =
          ∑ a, ∑ b, ∑ c,
            (∑ d, ∑ e, R d a b e * U d e) * P a b c * W c := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
      _ = ∑ a, ∑ b, ∑ c,
          (-(1 / 2 : Real) * ∑ d, ∑ e, R d e a b * U d e) *
            P a b c * W c := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hCurv]
      _ = -(1 / 2 : Real) *
          ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
            R d e a b * P a b c * U d e * W c := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        ring_nf
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
  have hCross :
      (∑ a, ∑ b,
        (∑ c, P a b c * W c) * (∑ d, ∑ e, R a b e d * U d e)) =
        2 * L1 := by
    calc
      (∑ a, ∑ b,
          (∑ c, P a b c * W c) * (∑ d, ∑ e, R a b e d * U d e)) =
          ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
            P a b c * W c * R a b e d * U d e := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
      _ = -C := by
        unfold C
        rw [← sumFive_neg (fun a b c d e =>
          R d e a b * P a b c * U d e * W c)]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hRm.swap34 a b e d, hRm.pair a b d e]
        ring
      _ = 2 * L1 := by rw [hL1]; ring
  have hLeft :
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
        (R a d e b * P d e c + R a d e c * P d b e +
          R b d e c * P a d e) * U a b * W c) = L1 + L2 + L3 := by
    unfold L1 L2 L3
    simp only [add_mul, Finset.sum_add_distrib]
  rw [hLeft]
  change 4 * (L1 + L2 + L3) = 8 * L2 +
    2 * (∑ a, ∑ b,
      (∑ c, P a b c * W c) * (∑ d, ∑ e, R a b e d * U d e))
  rw [hL3, hCross]
  ring

variable [DecidableEq Idx]

private theorem mixed_evolution_contraction
    (clock : HarnackClock)
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real)
    (hRm : Rm04Symm R)
    (hNablaRm : forall e, Rm04PairSymm (nablaR e))
    (hNablaRic : forall a b c, nablaRic a b c = nablaRic a c b)
    (hContract : contractedCurvatureDerivativeComponents nablaR nablaRic)
    (hU : forall a b, U a b = -U b a) :
    2 * (∑ a, ∑ b, ∑ c,
        hamiltonPEvolutionReactionComponent R Ric nablaR nablaRic a b c *
          U a b * W c) +
      2 * (∑ a, ∑ b, ∑ c,
        hamiltonPComponent nablaRic a b c * U a b *
          ((1 / clock.elapsed) * W c)) -
      4 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
        nablaR e a b d c *
          hamiltonTestJetDU clock Ric
            (fun i j => if i = j then 1 else 0) W e a b * U c d) =
      hamiltonBlockPreSquareP
        (fun a b c d => R a b d c)
        (hamiltonPComponent nablaRic) U W := by
  classical
  let P := hamiltonPComponent nablaRic
  let D := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    Ric d e * nablaR d a b e c * U a b * W c
  let F := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    nablaR a b c e d * Ric a b * W c * U d e
  let F2 := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    nablaR a b c e d * Ric a c * W b * U d e
  let G := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    nablaR a b c e d *
      ((1 / 2 : Real) * (Ric a b * W c - Ric a c * W b)) * U d e
  have hP (a b c : Idx) : P a b c = -P b a c := by
    unfold P hamiltonPComponent
    ring
  have hD : D = -F := by
    unfold D F
    rw [sumFive_rotate_blocks]
    rw [← sumFive_neg (fun a b c d e =>
      nablaR a b c e d * Ric a b * W c * U d e)]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [(hNablaRm a).pair d e b c, (hNablaRm a).swap34 b c e d]
    ring
  have hF2 : F2 = -F := by
    unfold F2 F
    rw [sumFive_swap_second_third]
    rw [← sumFive_neg (fun a b c d e =>
      nablaR a b c e d * Ric a b * W c * U d e)]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [(hNablaRm a).swap12 c b e d]
    ring
  have hG : G = F := by
    have hExpand : G = (1 / 2 : Real) * F - (1 / 2 : Real) * F2 := by
      unfold G F F2
      calc
        (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
            nablaR a b c e d *
              ((1 / 2 : Real) * (Ric a b * W c - Ric a c * W b)) * U d e) =
            ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
              ((1 / 2 : Real) *
                  (nablaR a b c e d * Ric a b * W c * U d e) -
                (1 / 2 : Real) *
                  (nablaR a b c e d * Ric a c * W b * U d e)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun c _ => ?_
          refine Finset.sum_congr rfl fun d _ => ?_
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
        _ = (1 / 2 : Real) *
              (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
                nablaR a b c e d * Ric a b * W c * U d e) -
            (1 / 2 : Real) *
              (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
                nablaR a b c e d * Ric a c * W b * U d e) := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hExpand, hF2]
    ring
  let Q := ∑ a, ∑ b, ∑ c, P a b c * U a b * W c
  let H1 := ∑ a, ∑ b, ∑ c, ∑ d,
    nablaR a a b d c * W b * U c d
  let H2 := ∑ a, ∑ b, ∑ c, ∑ d,
    nablaR b a b d c * W a * U c d
  let H := ∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
    nablaR e a b d c *
      ((if e = a then (1 : Real) else 0) * W b -
        (if e = b then (1 : Real) else 0) * W a) * U c d
  have hDiv (b d c : Idx) :
      (∑ a, nablaR a a b d c) = P c d b := by
    unfold P hamiltonPComponent
    rw [hContract b c d, hNablaRic c b d, hNablaRic d b c]
  have hH2 : H2 = -H1 := by
    unfold H2 H1
    rw [sumFour_swap_ab]
    rw [← sumFour_neg (fun a b c d =>
      nablaR a a b d c * W b * U c d)]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [(hNablaRm a).swap12 b a d c]
    ring
  have hH1 : H1 = Q := by
    unfold H1 Q
    rw [sumFour_first_last]
    conv_rhs => rw [sumThree_cycle]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, hDiv]
    ring
  have hH : H = 2 * Q := by
    have hDelta : H = H1 - H2 := by
      unfold H H1 H2
      rw [sumFive_first_last]
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite,
        ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
    rw [hDelta, hH2, hH1]
    ring
  let A := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    (R a d e b * P d e c + R a d e c * P d b e +
      R b d e c * P a d e) * U a b * W c
  have hLP :
      (∑ a, ∑ b, ∑ c,
        hamiltonPEvolutionReactionComponent R Ric nablaR nablaRic a b c *
          U a b * W c) = 2 * A - 2 * D := by
    unfold A D P hamiltonPEvolutionReactionComponent hamiltonPComponent
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring_nf
    simp only [Finset.sum_mul]
    ring_nf
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    ring_nf
  have hLW :
      (∑ a, ∑ b, ∑ c,
        P a b c * U a b * ((1 / clock.elapsed) * W c)) =
        (1 / clock.elapsed) * Q := by
    calc
      (∑ a, ∑ b, ∑ c,
          P a b c * U a b * ((1 / clock.elapsed) * W c)) =
          ∑ a, ∑ b, ∑ c,
            (1 / clock.elapsed) * (P a b c * U a b * W c) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
      _ = (1 / clock.elapsed) * Q := by
        unfold Q
        simp only [Finset.mul_sum]
  have hDK :
      (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
        nablaR e a b d c *
          hamiltonTestJetDU clock Ric
            (fun i j => if i = j then 1 else 0) W e a b * U c d) =
        G + (1 / (4 * clock.elapsed) : Real) * H := by
    unfold G H hamiltonTestJetDU
    calc
      (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
          nablaR e a b d c *
            ((1 / 2 : Real) * (Ric e a * W b - Ric e b * W a) +
              (1 / (4 * clock.elapsed) : Real) *
                ((if e = a then (1 : Real) else 0) * W b -
                  (if e = b then (1 : Real) else 0) * W a)) * U c d) =
          ∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
            (nablaR e a b d c *
                ((1 / 2 : Real) * (Ric e a * W b - Ric e b * W a)) * U c d +
              (1 / (4 * clock.elapsed) : Real) *
                (nablaR e a b d c *
                  ((if e = a then (1 : Real) else 0) * W b -
                    (if e = b then (1 : Real) else 0) * W a) * U c d)) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
      _ = (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
              nablaR e a b d c *
                ((1 / 2 : Real) * (Ric e a * W b - Ric e b * W a)) * U c d) +
            (1 / (4 * clock.elapsed) : Real) *
              (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
                nablaR e a b d c *
                  ((if e = a then (1 : Real) else 0) * W b -
                    (if e = b then (1 : Real) else 0) * W a) * U c d) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by rfl
  have hReduced :
      2 * (∑ a, ∑ b, ∑ c,
          hamiltonPEvolutionReactionComponent R Ric nablaR nablaRic a b c *
            U a b * W c) +
        2 * (∑ a, ∑ b, ∑ c,
          P a b c * U a b * ((1 / clock.elapsed) * W c)) -
        4 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
          nablaR e a b d c *
            hamiltonTestJetDU clock Ric
              (fun i j => if i = j then 1 else 0) W e a b * U c d) =
        4 * A := by
    rw [hLP, hLW, hDK, hD, hG, hH]
    field_simp [HarnackClock.elapsed_ne_zero clock]
    ring
  change
    2 * (∑ a, ∑ b, ∑ c,
        hamiltonPEvolutionReactionComponent R Ric nablaR nablaRic a b c *
          U a b * W c) +
      2 * (∑ a, ∑ b, ∑ c,
        P a b c * U a b * ((1 / clock.elapsed) * W c)) -
      4 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
        nablaR e a b d c *
          hamiltonTestJetDU clock Ric
            (fun i j => if i = j then 1 else 0) W e a b * U c d) =
      hamiltonBlockPreSquareP (fun a b c d => R a b d c) P U W
  rw [hReduced]
  exact pre_square_mixed_contraction R P U W hRm hP hU

end Mixed

namespace Covector

variable {Idx : Type*} [Fintype Idx]

private theorem sumFour_swap12
    (F : Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) =
      ∑ a, ∑ b, ∑ c, ∑ d, F b a c d := by
  rw [Finset.sum_comm]

private theorem sumFour_swap23
    (F : Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) =
      ∑ a, ∑ b, ∑ c, ∑ d, F a c b d := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

private theorem sumFour_rotate_pairs
    (F : Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) =
      ∑ a, ∑ b, ∑ c, ∑ d, F c d a b := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) =
        ∑ a, ∑ c, ∑ b, ∑ d, F a b c d := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := by
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ d, F c d a b := by rfl

private theorem sumFour_neg
    (F : Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, -F a b c d) =
      -(∑ a, ∑ b, ∑ c, ∑ d, F a b c d) := by
  simp only [Finset.sum_neg_distrib]

variable [DecidableEq Idx]

private theorem hamilton_w2_derivative_terms
    (clock : HarnackClock)
    (Ric : Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (W : Idx -> Real)
    (hNablaPSkew : forall e a b c, nablaP e a b c = -nablaP e b a c) :
    2 * (∑ a, ∑ b, ∑ c, ∑ d,
        Ric c d * (nablaP c d a b + nablaP c d b a) * W a * W b) +
      2 * (1 / clock.elapsed) *
        (∑ a, ∑ b, (∑ e, nablaP e e a b) * W a * W b) -
      4 * (∑ e, ∑ a, ∑ b, ∑ c,
        nablaP e a b c *
          hamiltonTestJetDU clock Ric
            (fun i j => if i = j then 1 else 0) W e a b * W c) = 0 := by
  classical
  let AR := ∑ e, ∑ a, ∑ b, ∑ c,
    nablaP e a b c * Ric e a * W b * W c
  let AR' := ∑ e, ∑ a, ∑ b, ∑ c,
    nablaP e a b c * Ric e b * W a * W c
  let AD := ∑ e, ∑ a, ∑ b, ∑ c,
    nablaP e a b c * (if e = a then (1 : Real) else 0) * W b * W c
  let AD' := ∑ e, ∑ a, ∑ b, ∑ c,
    nablaP e a b c * (if e = b then (1 : Real) else 0) * W a * W c
  let D := ∑ a, ∑ b, (∑ e, nablaP e e a b) * W a * W b
  have hAR' : AR' = -AR := by
    unfold AR' AR
    rw [sumFour_swap23]
    rw [← sumFour_neg (fun e a b c =>
      nablaP e a b c * Ric e a * W b * W c)]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hNablaPSkew e b a c]
    ring
  have hAD' : AD' = -AD := by
    unfold AD' AD
    rw [sumFour_swap23]
    rw [← sumFour_neg (fun e a b c =>
      nablaP e a b c * (if e = a then (1 : Real) else 0) * W b * W c)]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hNablaPSkew e b a c]
    ring
  have hAD : AD = D := by
    unfold AD D
    calc
      (∑ e, ∑ a, ∑ b, ∑ c,
          nablaP e a b c * (if e = a then (1 : Real) else 0) * W b * W c) =
          ∑ e, ∑ b, ∑ c, nablaP e e b c * W b * W c := by
        refine Finset.sum_congr rfl fun e _ => ?_
        let G : Idx -> Real := fun a => ∑ b, ∑ c,
          nablaP e a b c * (if e = a then (1 : Real) else 0) * W b * W c
        change (∑ a, G a) = ∑ b, ∑ c, nablaP e e b c * W b * W c
        calc
          (∑ a, G a) = G e := by
            refine Finset.sum_eq_single e ?_ ?_
            · intro a _ ha
              unfold G
              simp [ha.symm]
            · simp
          _ = ∑ b, ∑ c, nablaP e e b c * W b * W c := by simp [G]
      _ = ∑ a, ∑ b, ∑ e, nablaP e e a b * W a * W b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
      _ = ∑ a, ∑ b, (∑ e, nablaP e e a b) * W a * W b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
  have hReaction :
      (∑ a, ∑ b, ∑ c, ∑ d,
        Ric c d * (nablaP c d a b + nablaP c d b a) * W a * W b) =
        2 * AR := by
    have hFirst :
        (∑ a, ∑ b, ∑ c, ∑ d,
          Ric c d * nablaP c d a b * W a * W b) = AR := by
      unfold AR
      rw [sumFour_rotate_pairs]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    have hSecond :
        (∑ a, ∑ b, ∑ c, ∑ d,
          Ric c d * nablaP c d b a * W a * W b) = AR := by
      rw [sumFour_swap12]
      calc
        (∑ a, ∑ b, ∑ c, ∑ d,
            Ric c d * nablaP c d a b * W b * W a) =
            ∑ a, ∑ b, ∑ c, ∑ d,
              Ric c d * nablaP c d a b * W a * W b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun c _ => ?_
          refine Finset.sum_congr rfl fun d _ => ?_
          ring
        _ = AR := hFirst
    rw [show
      (∑ a, ∑ b, ∑ c, ∑ d,
        Ric c d * (nablaP c d a b + nablaP c d b a) * W a * W b) =
        (∑ a, ∑ b, ∑ c, ∑ d,
          Ric c d * nablaP c d a b * W a * W b) +
        (∑ a, ∑ b, ∑ c, ∑ d,
          Ric c d * nablaP c d b a * W a * W b) by
        simp only [mul_add, add_mul, Finset.sum_add_distrib]]
    rw [hFirst, hSecond]
    ring
  have hJet :
      (∑ e, ∑ a, ∑ b, ∑ c,
        nablaP e a b c *
          hamiltonTestJetDU clock Ric
            (fun i j => if i = j then 1 else 0) W e a b * W c) =
        AR + (1 / (2 * clock.elapsed)) * D := by
    unfold hamiltonTestJetDU
    have hRicExpand :
        (∑ e, ∑ a, ∑ b, ∑ c,
          nablaP e a b c *
            ((1 / 2 : Real) * (Ric e a * W b - Ric e b * W a)) * W c) =
          (1 / 2 : Real) * AR - (1 / 2 : Real) * AR' := by
      calc
        (∑ e, ∑ a, ∑ b, ∑ c,
            nablaP e a b c *
              ((1 / 2 : Real) * (Ric e a * W b - Ric e b * W a)) * W c) =
            ∑ e, ∑ a, ∑ b, ∑ c,
              ((1 / 2 : Real) *
                  (nablaP e a b c * Ric e a * W b * W c) -
                (1 / 2 : Real) *
                  (nablaP e a b c * Ric e b * W a * W c)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun c _ => ?_
          ring
        _ = (1 / 2 : Real) * AR - (1 / 2 : Real) * AR' := by
          unfold AR AR'
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hDeltaExpand :
        (∑ e, ∑ a, ∑ b, ∑ c,
          nablaP e a b c *
            ((1 / (4 * clock.elapsed) : Real) *
              ((if e = a then (1 : Real) else 0) * W b -
                (if e = b then (1 : Real) else 0) * W a)) * W c) =
          (1 / (4 * clock.elapsed) : Real) * AD -
            (1 / (4 * clock.elapsed) : Real) * AD' := by
      calc
        (∑ e, ∑ a, ∑ b, ∑ c,
            nablaP e a b c *
              ((1 / (4 * clock.elapsed) : Real) *
                ((if e = a then (1 : Real) else 0) * W b -
                  (if e = b then (1 : Real) else 0) * W a)) * W c) =
            ∑ e, ∑ a, ∑ b, ∑ c,
              ((1 / (4 * clock.elapsed) : Real) *
                  (nablaP e a b c *
                    (if e = a then (1 : Real) else 0) * W b * W c) -
                (1 / (4 * clock.elapsed) : Real) *
                  (nablaP e a b c *
                    (if e = b then (1 : Real) else 0) * W a * W c)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun c _ => ?_
          ring
        _ = (1 / (4 * clock.elapsed) : Real) * AD -
              (1 / (4 * clock.elapsed) : Real) * AD' := by
          unfold AD AD'
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show
      (∑ e, ∑ a, ∑ b, ∑ c,
          nablaP e a b c *
            ((1 / 2 : Real) * (Ric e a * W b - Ric e b * W a) +
              (1 / (4 * clock.elapsed) : Real) *
                ((if e = a then (1 : Real) else 0) * W b -
                  (if e = b then (1 : Real) else 0) * W a)) * W c) =
        (∑ e, ∑ a, ∑ b, ∑ c,
          nablaP e a b c *
            ((1 / 2 : Real) * (Ric e a * W b - Ric e b * W a)) * W c) +
        (∑ e, ∑ a, ∑ b, ∑ c,
          nablaP e a b c *
            ((1 / (4 * clock.elapsed) : Real) *
              ((if e = a then (1 : Real) else 0) * W b -
                (if e = b then (1 : Real) else 0) * W a)) * W c) by
          simp only [mul_add, add_mul, Finset.sum_add_distrib]]
    rw [hRicExpand, hDeltaExpand, hAR', hAD', hAD]
    ring
  rw [hReaction, hJet]
  unfold D
  field_simp [HarnackClock.elapsed_ne_zero clock]
  ring

omit [DecidableEq Idx] in
private theorem sumFive_swap12
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F b a c d e := by
  rw [Finset.sum_comm]

omit [DecidableEq Idx] in
private theorem sumFive_swap23
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a c b d e := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq Idx] in
private theorem sumFive_swap34
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b d c e := by
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq Idx] in
private theorem sumFive_swap45
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c e d := by
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq Idx] in
private theorem sumFive_neg
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, -F a b c d e) =
      -(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) := by
  simp only [Finset.sum_neg_distrib]

omit [DecidableEq Idx] in
private theorem hamilton_triangular_curvature_contraction
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (S : Idx -> Idx -> Real) (W : Idx -> Real)
    (hRm : Rm04Symm R) :
    (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      R a b d c *
        ((1 / 2 : Real) * (S e a * W b - S e b * W a)) *
        ((1 / 2 : Real) * (S e c * W d - S e d * W c))) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
        R a d e b * S c d * S c e * W a * W b := by
  classical
  let T := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    R a d e b * S c d * S c e * W a * W b
  let T1 := ∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
    R a b d c * S e a * W b * S e c * W d
  let T2 := ∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
    R a b d c * S e a * W b * S e d * W c
  let T3 := ∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
    R a b d c * S e b * W a * S e c * W d
  let T4 := ∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
    R a b d c * S e b * W a * S e d * W c
  have hT1 : T1 = T := by
    unfold T1 T
    rw [sumFive_swap45, sumFive_swap34, sumFive_swap23,
      sumFive_swap34, sumFive_swap45, sumFive_swap12, sumFive_swap23]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hRm.pair e b a d]
    ring
  have hT2 : T2 = -T := by
    unfold T2 T
    rw [sumFive_swap23, sumFive_swap34, sumFive_swap12, sumFive_swap23]
    rw [← sumFive_neg (fun a b c d e =>
      R a d e b * S c d * S c e * W a * W b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hRm.swap12 d a e b]
    ring
  have hT3 : T3 = -T := by
    unfold T3 T
    rw [sumFive_swap45, sumFive_swap34, sumFive_swap12, sumFive_swap23]
    rw [← sumFive_neg (fun a b c d e =>
      R a d e b * S c d * S c e * W a * W b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hRm.swap34 a d b e]
    ring
  have hT4 : T4 = T := by
    unfold T4 T
    rw [sumFive_swap34, sumFive_swap12, sumFive_swap23]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have hExpand :
      (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
        R a b d c *
          ((1 / 2 : Real) * (S e a * W b - S e b * W a)) *
          ((1 / 2 : Real) * (S e c * W d - S e d * W c))) =
        (1 / 4 : Real) * (T1 - T2 - T3 + T4) := by
    unfold T1 T2 T3 T4
    calc
      (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
          R a b d c *
            ((1 / 2 : Real) * (S e a * W b - S e b * W a)) *
            ((1 / 2 : Real) * (S e c * W d - S e d * W c))) =
          ∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
            (1 / 4 : Real) *
              (R a b d c * S e a * W b * S e c * W d -
                R a b d c * S e a * W b * S e d * W c -
                R a b d c * S e b * W a * S e c * W d +
                R a b d c * S e b * W a * S e d * W c) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
      _ = (1 / 4 : Real) *
          ((∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
              R a b d c * S e a * W b * S e c * W d) -
            (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
              R a b d c * S e a * W b * S e d * W c) -
            (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
              R a b d c * S e b * W a * S e c * W d) +
            (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
              R a b d c * S e b * W a * S e d * W c)) := by
        simp only [mul_add, mul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hExpand, hT1, hT2, hT3, hT4]
  ring

private theorem hamilton_w2_curvature_contraction
    (clock : HarnackClock)
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (W : Idx -> Real)
    (hRm : Rm04Symm R)
    (hRic : forall a b, Ric a b = Ric b a)
    (hTrace : curvatureRicciTraceComponents R Ric) :
    (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      R a b d c *
        hamiltonTestJetDU clock Ric
          (fun i j => if i = j then 1 else 0) W e a b *
        hamiltonTestJetDU clock Ric
          (fun i j => if i = j then 1 else 0) W e c d) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
        R a d e b * Ric c d * Ric c e * W a * W b) +
      (1 / clock.elapsed) *
        (∑ a, ∑ b, ∑ c, ∑ d,
          R a c d b * Ric c d * W a * W b) +
      (1 / (4 * clock.elapsed ^ 2)) *
        ∑ a, ∑ b, Ric a b * W a * W b := by
  classical
  let q : Real := 1 / (2 * clock.elapsed)
  let S : Idx -> Idx -> Real := fun a b =>
    Ric a b + q * if a = b then 1 else 0
  let RR := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    R a d e b * Ric c d * Ric c e * W a * W b
  let C := ∑ a, ∑ b, ∑ c, ∑ d,
    R a c d b * Ric c d * W a * W b
  let T := ∑ a, ∑ b, Ric a b * W a * W b
  let Q1 := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    R a d e b * Ric c d * (if c = e then (1 : Real) else 0) * W a * W b
  let Q2 := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    R a d e b * (if c = d then (1 : Real) else 0) * Ric c e * W a * W b
  let Q0 := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    R a d e b * (if c = d then (1 : Real) else 0) *
      (if c = e then (1 : Real) else 0) * W a * W b
  have hDU (e a b : Idx) :
      hamiltonTestJetDU clock Ric
          (fun i j => if i = j then 1 else 0) W e a b =
        (1 / 2 : Real) * (S e a * W b - S e b * W a) := by
    unfold hamiltonTestJetDU S q
    field_simp [HarnackClock.elapsed_ne_zero clock]
    ring
  have hQ1 : Q1 = C := by
    unfold Q1 C
    calc
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
          R a d e b * Ric c d * (if c = e then (1 : Real) else 0) * W a * W b) =
          ∑ a, ∑ b, ∑ c, ∑ d, R a d c b * Ric c d * W a * W b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        let G : Idx -> Real := fun e =>
          R a d e b * Ric c d * (if c = e then (1 : Real) else 0) * W a * W b
        change (∑ e, G e) = R a d c b * Ric c d * W a * W b
        calc
          (∑ e, G e) = G c := by
            refine Finset.sum_eq_single c ?_ ?_
            · intro e _ he
              unfold G
              simp [he.symm]
            · simp
          _ = _ := by simp [G]
      _ = ∑ a, ∑ b, ∑ c, ∑ d,
          R a c d b * Ric c d * W a * W b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hRic d c]
  have hQ2 : Q2 = C := by
    unfold Q2 C
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    let G : Idx -> Real := fun d => ∑ e,
      R a d e b * (if c = d then (1 : Real) else 0) * Ric c e * W a * W b
    change (∑ d, G d) = ∑ d, R a c d b * Ric c d * W a * W b
    calc
      (∑ d, G d) = G c := by
        refine Finset.sum_eq_single c ?_ ?_
        · intro d _ hd
          unfold G
          simp [hd.symm]
        · simp
      _ = ∑ d, R a c d b * Ric c d * W a * W b := by simp [G]
  have hQ0 : Q0 = T := by
    unfold Q0 T
    calc
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
          R a d e b * (if c = d then (1 : Real) else 0) *
            (if c = e then (1 : Real) else 0) * W a * W b) =
          ∑ a, ∑ b, ∑ c, R a c c b * W a * W b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        let G : Idx -> Real := fun d => ∑ e,
          R a d e b * (if c = d then (1 : Real) else 0) *
            (if c = e then (1 : Real) else 0) * W a * W b
        change (∑ d, G d) = R a c c b * W a * W b
        calc
          (∑ d, G d) = G c := by
            refine Finset.sum_eq_single c ?_ ?_
            · intro d _ hd
              unfold G
              simp [hd.symm]
            · simp
          _ = R a c c b * W a * W b := by
            unfold G
            simp
      _ = ∑ a, ∑ b, Ric a b * W a * W b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        rw [show (∑ c, R a c c b) = Ric a b by
          calc
            (∑ c, R a c c b) = ∑ c, R c b a c := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [hRm.pair c b a c]
            _ = Ric b a := hTrace b a
            _ = Ric a b := hRic b a]
  have hTri :
      (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
        R a b d c *
          hamiltonTestJetDU clock Ric
            (fun i j => if i = j then 1 else 0) W e a b *
          hamiltonTestJetDU clock Ric
            (fun i j => if i = j then 1 else 0) W e c d) =
        ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
          R a d e b * S c d * S c e * W a * W b := by
    simp_rw [hDU]
    exact hamilton_triangular_curvature_contraction R S W hRm
  have hExpand :
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
        R a d e b * S c d * S c e * W a * W b) =
        RR + q * Q1 + q * Q2 + q ^ 2 * Q0 := by
    unfold S
    calc
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
          R a d e b *
            (Ric c d + q * if c = d then 1 else 0) *
            (Ric c e + q * if c = e then 1 else 0) * W a * W b) =
          ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
            (R a d e b * Ric c d * Ric c e * W a * W b +
              q * (R a d e b * Ric c d *
                (if c = e then (1 : Real) else 0) * W a * W b) +
              q * (R a d e b * (if c = d then (1 : Real) else 0) *
                Ric c e * W a * W b) +
              q ^ 2 * (R a d e b * (if c = d then (1 : Real) else 0) *
                (if c = e then (1 : Real) else 0) * W a * W b)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
      _ = RR + q * Q1 + q * Q2 + q ^ 2 * Q0 := by
        unfold RR Q1 Q2 Q0
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hTri, hExpand, hQ1, hQ2, hQ0]
  unfold RR C T q
  field_simp [HarnackClock.elapsed_ne_zero clock]
  ring

omit [DecidableEq Idx] in
private theorem hamilton_w2_p_square
    (P : Idx -> Idx -> Idx -> Real) (W : Idx -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d,
      P c d a * P c d b * W a * W b) =
      ∑ a, ∑ b, (∑ c, P a b c * W c) ^ 2 := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d,
        P c d a * P c d b * W a * W b) =
        ∑ a, ∑ b, ∑ c, ∑ d,
          P a b c * W c * (P a b d * W d) := by
      rw [sumFour_rotate_pairs]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    _ = ∑ a, ∑ b, (∑ c, P a b c * W c) ^ 2 := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]

private theorem covector_evolution_contraction
    (clock : HarnackClock)
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (W : Idx -> Real)
    (hRm : Rm04Symm R)
    (hRic : forall a b, Ric a b = Ric b a)
    (hTrace : curvatureRicciTraceComponents R Ric)
    (hNablaPSkew : forall e a b c, nablaP e a b c = -nablaP e b a c) :
    (∑ a, ∑ b,
        hamiltonMEvolutionReactionComponent clock R Ric nablaRic nablaP
          (fun i j => ∑ e, nablaP e e i j) a b * W a * W b) +
      2 * (∑ a, ∑ b,
        hamiltonMComponent clock R Ric (fun i j => ∑ e, nablaP e e i j) a b *
          ((1 / clock.elapsed) * W a) * W b) -
      4 * (∑ e, ∑ a, ∑ b, ∑ c,
        nablaP e a b c *
          hamiltonTestJetDU clock Ric
            (fun i j => if i = j then 1 else 0) W e a b * W c) -
      2 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
        R a b d c *
          hamiltonTestJetDU clock Ric
            (fun i j => if i = j then 1 else 0) W e a b *
          hamiltonTestJetDU clock Ric
            (fun i j => if i = j then 1 else 0) W e c d) =
      hamiltonBlockPreSquareM
        (fun a b c d => R a b d c)
        (hamiltonPComponent nablaRic)
        (hamiltonMComponent clock R Ric
          (fun i j => ∑ e, nablaP e e i j)) W := by
  classical
  let P := hamiltonPComponent nablaRic
  let divP : Idx -> Idx -> Real := fun a b => ∑ e, nablaP e e a b
  let M := hamiltonMComponent clock R Ric divP
  let RM := ∑ a, ∑ b, ∑ c, ∑ d,
    R a c d b * M c d * W a * W b
  let D := ∑ a, ∑ b, divP a b * W a * W b
  let C := ∑ a, ∑ b, ∑ c, ∑ d,
    R a c d b * Ric c d * W a * W b
  let T := ∑ a, ∑ b, Ric a b * W a * W b
  let Der := ∑ a, ∑ b, ∑ c, ∑ d,
    Ric c d * (nablaP c d a b + nablaP c d b a) * W a * W b
  let PS := ∑ a, ∑ b, ∑ c, ∑ d,
    P c d a * P c d b * W a * W b
  let PP := ∑ a, ∑ b, ∑ c, ∑ d,
    P a c d * P b d c * W a * W b
  let RR := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    R a d e b * Ric c d * Ric c e * W a * W b
  let J := ∑ e, ∑ a, ∑ b, ∑ c,
    nablaP e a b c *
      hamiltonTestJetDU clock Ric
        (fun i j => if i = j then 1 else 0) W e a b * W c
  let A := ∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
    R a b d c *
      hamiltonTestJetDU clock Ric
        (fun i j => if i = j then 1 else 0) W e a b *
      hamiltonTestJetDU clock Ric
        (fun i j => if i = j then 1 else 0) W e c d
  have hReaction :
      (∑ a, ∑ b,
        hamiltonMEvolutionReactionComponent clock R Ric nablaRic nablaP divP a b *
          W a * W b) =
        2 * RM + 2 * Der + PS - 2 * PP + 2 * RR -
          (1 / (2 * clock.elapsed ^ 2)) * T := by
    have hShift :
        (∑ a, ∑ b,
          (1 / (2 * clock.elapsed ^ 2)) * Ric a b * W a * W b) =
          (1 / (2 * clock.elapsed ^ 2)) * T := by
      unfold T
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    unfold hamiltonMEvolutionReactionComponent RM Der PS PP RR P M
    calc
      (∑ a, ∑ b,
          (2 * ∑ c, ∑ d,
                R a c d b * hamiltonMComponent clock R Ric divP c d +
            2 * ∑ c, ∑ d,
                Ric c d * (nablaP c d a b + nablaP c d b a) +
            (∑ c, ∑ d,
              hamiltonPComponent nablaRic c d a *
                hamiltonPComponent nablaRic c d b) -
            2 * ∑ c, ∑ d,
              hamiltonPComponent nablaRic a c d *
                hamiltonPComponent nablaRic b d c +
            2 * ∑ c, ∑ d, ∑ e,
              Ric c d * Ric c e * R a d e b -
            (1 / (2 * clock.elapsed ^ 2)) * Ric a b) * W a * W b) =
          ∑ a, ∑ b, (
            (2 * ∑ c, ∑ d,
                R a c d b * hamiltonMComponent clock R Ric divP c d * W a * W b) +
            (2 * ∑ c, ∑ d,
                Ric c d * (nablaP c d a b + nablaP c d b a) * W a * W b) +
            (∑ c, ∑ d,
              hamiltonPComponent nablaRic c d a *
                hamiltonPComponent nablaRic c d b * W a * W b) -
            (2 * ∑ c, ∑ d,
              hamiltonPComponent nablaRic a c d *
                hamiltonPComponent nablaRic b d c * W a * W b) +
            (2 * ∑ c, ∑ d, ∑ e,
              R a d e b * Ric c d * Ric c e * W a * W b) -
            (1 / (2 * clock.elapsed ^ 2)) * Ric a b * W a * W b) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        have hRRPoint :
            (∑ c, ∑ d, ∑ e,
              Ric c d * Ric c e * R a d e b) =
              ∑ c, ∑ d, ∑ e,
                R a d e b * Ric c d * Ric c e := by
          refine Finset.sum_congr rfl fun c _ => ?_
          refine Finset.sum_congr rfl fun d _ => ?_
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
        rw [hRRPoint]
        simp only [← Finset.sum_mul]
        ring
      _ =
          2 * (∑ a, ∑ b, ∑ c, ∑ d,
            R a c d b * hamiltonMComponent clock R Ric divP c d * W a * W b) +
          2 * (∑ a, ∑ b, ∑ c, ∑ d,
            Ric c d * (nablaP c d a b + nablaP c d b a) * W a * W b) +
          (∑ a, ∑ b, ∑ c, ∑ d,
            hamiltonPComponent nablaRic c d a *
              hamiltonPComponent nablaRic c d b * W a * W b) -
          2 * (∑ a, ∑ b, ∑ c, ∑ d,
            hamiltonPComponent nablaRic a c d *
              hamiltonPComponent nablaRic b d c * W a * W b) +
          2 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
            R a d e b * Ric c d * Ric c e * W a * W b) -
          (1 / (2 * clock.elapsed ^ 2)) * T := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        rw [hShift]
  have hClock :
      2 * (∑ a, ∑ b,
        M a b * ((1 / clock.elapsed) * W a) * W b) =
        2 * (1 / clock.elapsed) * D +
          2 * (1 / clock.elapsed) * C +
          (1 / clock.elapsed ^ 2) * T := by
    have hCGrouped :
        (∑ a, ∑ b,
          (∑ c, ∑ d, R a c d b * Ric c d) * W a * W b) = C := by
      unfold C
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
    have hPoint (a b : Idx) :
        M a b * ((1 / clock.elapsed) * W a) * W b =
          (1 / clock.elapsed) * (divP a b * W a * W b) +
          (1 / clock.elapsed) *
            ((∑ c, ∑ d, R a c d b * Ric c d) * W a * W b) +
          (1 / (2 * clock.elapsed ^ 2)) * (Ric a b * W a * W b) := by
      unfold M divP hamiltonMComponent hamiltonCurvatureRicciComponent
      field_simp [HarnackClock.elapsed_ne_zero clock]
    calc
      2 * (∑ a, ∑ b, M a b * ((1 / clock.elapsed) * W a) * W b) =
          2 * (∑ a, ∑ b,
            ((1 / clock.elapsed) * (divP a b * W a * W b) +
              (1 / clock.elapsed) *
                ((∑ c, ∑ d, R a c d b * Ric c d) * W a * W b) +
              (1 / (2 * clock.elapsed ^ 2)) *
                (Ric a b * W a * W b))) := by
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        exact hPoint a b
      _ =
          2 * (1 / clock.elapsed) *
              (∑ a, ∑ b, divP a b * W a * W b) +
            2 * (1 / clock.elapsed) *
              (∑ a, ∑ b,
                (∑ c, ∑ d, R a c d b * Ric c d) * W a * W b) +
            (1 / clock.elapsed ^ 2) *
              ∑ a, ∑ b, Ric a b * W a * W b := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        field_simp [HarnackClock.elapsed_ne_zero clock]
      _ = 2 * (1 / clock.elapsed) * D +
            2 * (1 / clock.elapsed) * C +
            (1 / clock.elapsed ^ 2) * T := by
        rw [hCGrouped]
  have hDerivative : 2 * Der + 2 * (1 / clock.elapsed) * D - 4 * J = 0 := by
    unfold Der D J divP
    exact hamilton_w2_derivative_terms clock Ric nablaP W hNablaPSkew
  have hCurvature :
      A = RR + (1 / clock.elapsed) * C +
        (1 / (4 * clock.elapsed ^ 2)) * T := by
    unfold A RR C T
    exact hamilton_w2_curvature_contraction clock R Ric W hRm hRic hTrace
  have hPS : PS = ∑ a, ∑ b, (∑ c, P a b c * W c) ^ 2 := by
    unfold PS
    exact hamilton_w2_p_square P W
  change
    (∑ a, ∑ b,
        hamiltonMEvolutionReactionComponent clock R Ric nablaRic nablaP divP a b *
          W a * W b) +
      2 * (∑ a, ∑ b, M a b * ((1 / clock.elapsed) * W a) * W b) -
      4 * J - 2 * A =
      2 * RM - 2 * PP + (∑ a, ∑ b, (∑ c, P a b c * W c) ^ 2)
  rw [hReaction, hClock, hCurvature, hPS]
  linear_combination hDerivative

end Covector

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

theorem hamiltonBlockRawProduct_eq_pre_square
    (clock : HarnackClock)
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real)
    (hRm : Rm04Symm R)
    (hNablaRm : forall e, Rm04PairSymm (nablaR e))
    (hRic : forall a b, Ric a b = Ric b a)
    (hNablaRic : forall a b c, nablaRic a b c = nablaRic a c b)
    (hTrace : curvatureRicciTraceComponents R Ric)
    (hContract : contractedCurvatureDerivativeComponents nablaR nablaRic)
    (hNablaPSkew : forall e a b c, nablaP e a b c = -nablaP e b a c)
    (hU : forall a b, U a b = -U b a) :
    hamiltonBlockRawProduct
        (fun a b c d => R a b d c)
        (hamiltonPComponent nablaRic)
        (hamiltonMComponent clock R Ric (fun a b => ∑ e, nablaP e e a b))
        (fun a b c d => hamiltonRmReactionComponent R a b d c)
        (hamiltonPEvolutionReactionComponent R Ric nablaR nablaRic)
        (hamiltonMEvolutionReactionComponent clock R Ric nablaRic nablaP
          (fun a b => ∑ e, nablaP e e a b))
        (fun e a b c d => nablaR e a b d c) nablaP
        (hamiltonTestJetDU clock Ric (fun a b => if a = b then 1 else 0) W)
        (fun a => (1 / clock.elapsed) * W a) U W =
      hamiltonBlockPreSquare
        (fun a b c d => R a b d c)
        (hamiltonPComponent nablaRic)
        (hamiltonMComponent clock R Ric (fun a b => ∑ e, nablaP e e a b)) U W := by
  let K := fun a b c d => R a b d c
  let P := hamiltonPComponent nablaRic
  let M := hamiltonMComponent clock R Ric (fun a b => ∑ e, nablaP e e a b)
  let LK := fun a b c d => hamiltonRmReactionComponent R a b d c
  let LP := hamiltonPEvolutionReactionComponent R Ric nablaR nablaRic
  let LM := hamiltonMEvolutionReactionComponent clock R Ric nablaRic nablaP
    (fun a b => ∑ e, nablaP e e a b)
  let DK := fun e a b c d => nablaR e a b d c
  let DU := hamiltonTestJetDU clock Ric (fun a b => if a = b then 1 else 0) W
  let LW := fun a => (1 / clock.elapsed) * W a
  let U2 := ∑ a, ∑ b, ∑ c, ∑ d, LK a b c d * U a b * U c d
  let UW :=
    2 * (∑ a, ∑ b, ∑ c, LP a b c * U a b * W c) +
    2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * LW c) -
    4 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      DK e a b c d * DU e a b * U c d)
  let W2 :=
    (∑ a, ∑ b, LM a b * W a * W b) +
    2 * (∑ a, ∑ b, M a b * LW a * W b) -
    4 * (∑ e, ∑ a, ∑ b, ∑ c,
      nablaP e a b c * DU e a b * W c) -
    2 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      K a b c d * DU e a b * DU e c d)
  have hU2 : U2 = hamiltonBlockPreSquareK K U := by
    unfold U2 LK K hamiltonBlockPreSquareK
    exact UQuadratic.curvature_reaction_contraction R U hRm hU
  have hUW : UW = hamiltonBlockPreSquareP K P U W := by
    unfold UW LP P LW DU K DK
    exact Mixed.mixed_evolution_contraction clock R Ric nablaR nablaRic U W hRm
      hNablaRm hNablaRic hContract hU
  have hW2 : W2 = hamiltonBlockPreSquareM K P M W := by
    unfold W2 LM M LW DU K P
    exact Covector.covector_evolution_contraction clock R Ric nablaRic nablaP W
      hRm hRic hTrace hNablaPSkew
  change hamiltonBlockRawProduct K P M LK LP LM DK nablaP DU LW U W =
    hamiltonBlockPreSquare K P M U W
  calc
    hamiltonBlockRawProduct K P M LK LP LM DK nablaP DU LW U W =
        U2 + UW + W2 := by
      unfold hamiltonBlockRawProduct U2 UW W2
      ring
    _ = hamiltonBlockPreSquareK K U +
        hamiltonBlockPreSquareP K P U W +
        hamiltonBlockPreSquareM K P M W := by rw [hU2, hUW, hW2]
    _ = hamiltonBlockPreSquare K P M U W :=
      (hamiltonBlockPreSquare_eq_split K P M U W).symm

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/PreSquareEvolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/ExactBlockEvolution.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

private theorem sum_fin_three_fun {A : Type*} [Fintype A]
    {B : Type*} [AddCommMonoid B] (F : (Fin 3 -> A) -> B) :
    (∑ slots : Fin 3 -> A, F slots) =
      ∑ a, ∑ b, ∑ c, F ![a, b, c] := by
  rw [Tensor0SBundle.sum_fin_succ_fun 2]
  apply Finset.sum_congr rfl
  intro a _
  rw [Tensor0SBundle.sum_fin_succ_fun 1]
  apply Finset.sum_congr rfl
  intro b _
  rw [Tensor0SBundle.sum_fin_one_fun]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem sum_fin_two_fun {A : Type*} [Fintype A]
    {B : Type*} [AddCommMonoid B] (F : (Fin 2 -> A) -> B) :
    (∑ slots : Fin 2 -> A, F slots) = ∑ a, ∑ b, F ![a, b] := by
  rw [Tensor0SBundle.sum_fin_succ_fun 1]
  apply Finset.sum_congr rfl
  intro a _
  rw [Tensor0SBundle.sum_fin_one_fun]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem sum_fin_four_fun {A : Type*} [Fintype A]
    {B : Type*} [AddCommMonoid B] (F : (Fin 4 -> A) -> B) :
    (∑ slots : Fin 4 -> A, F slots) =
      ∑ a, ∑ b, ∑ c, ∑ d, F ![a, b, c, d] := by
  rw [Tensor0SBundle.sum_fin_succ_fun 3]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_fin_three_fun]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  rfl

private theorem hamiltonBlockRawKProduct_eq_inner0S
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : N} (g : SmoothRiemannianMetric I N)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : forall i j, g.inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (K LK : Tensor0SSpace 4 I x) (DK : Tensor0SSpace 5 I x)
    (DU : Tensor0SSpace 3 I x) (U : Tensor0SSpace 2 I x) :
    hamiltonBlockRawKProduct
        (fun a b c d => K (vec4 (basis a) (basis b) (basis c) (basis d)))
        (fun a b c d => LK (vec4 (basis a) (basis b) (basis c) (basis d)))
        (fun e a b c d =>
          DK (vec5 (basis e) (basis a) (basis b) (basis c) (basis d)))
        (fun e a b => DU (vec3 (basis e) (basis a) (basis b)))
        (fun a b => U (vec2 (basis a) (basis b))) =
      inner0S (I := I) g x 4 LK (U.product U) -
        4 * ∑ e : Idx, inner0S (I := I) g x 4
          (tensor0SCurry (I := I) (M := N) 4 x DK (basis e))
          ((tensor0SCurry (I := I) (M := N) 2 x DU (basis e)).product U) -
        2 * ∑ e : Idx, inner0S (I := I) g x 4 K
          ((tensor0SCurry (I := I) (M := N) 2 x DU (basis e)).product
            (tensor0SCurry (I := I) (M := N) 2 x DU (basis e))) := by
  have hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Idx)) :=
    metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
  have hvec4 (a b c d : Idx) :
      (fun i => basis (![a, b, c, d] i)) =
        vec4 (basis a) (basis b) (basis c) (basis d) := by
    funext i
    fin_cases i <;> rfl
  have hcons4 (e a b c d : Idx) :
      Fin.cons (basis e) (fun i => basis (![a, b, c, d] i)) =
        vec5 (basis e) (basis a) (basis b) (basis c) (basis d) := by
    funext i
    fin_cases i <;> rfl
  have happly4 (A : Tensor0SSpace 4 I x) (a b c d : Idx) :
      A (fun i => basis (![a, b, c, d] i)) =
        A (vec4 (basis a) (basis b) (basis c) (basis d)) :=
    congrArg A (hvec4 a b c d)
  have happlyCons4 (A : Tensor0SSpace 5 I x) (e a b c d : Idx) :
      A (Fin.cons (basis e) (fun i => basis (![a, b, c, d] i))) =
        A (vec5 (basis e) (basis a) (basis b) (basis c) (basis d)) :=
    congrArg A (hcons4 e a b c d)
  have hUU (a b c d : Idx) :
      (U.product U) (vec4 (basis a) (basis b) (basis c) (basis d)) =
        U (vec2 (basis a) (basis b)) * U (vec2 (basis c) (basis d)) := by
    rw [Tensor0SSpace.product_apply]
    congr 1 <;> apply congrArg U <;> funext i <;> fin_cases i <;> rfl
  have hDUU (e a b c d : Idx) :
      ((tensor0SCurry (I := I) (M := N) 2 x DU (basis e)).product U)
          (vec4 (basis a) (basis b) (basis c) (basis d)) =
        DU (vec3 (basis e) (basis a) (basis b)) *
          U (vec2 (basis c) (basis d)) := by
    rw [Tensor0SSpace.product_apply, tensor0S_curry_apply_cons]
    congr 1
    · apply congrArg DU
      funext i
      fin_cases i <;> rfl
    · apply congrArg U
      funext i
      fin_cases i <;> rfl
  have hKDU (e a b c d : Idx) :
      ((tensor0SCurry (I := I) (M := N) 2 x DU (basis e)).product
          (tensor0SCurry (I := I) (M := N) 2 x DU (basis e)))
          (vec4 (basis a) (basis b) (basis c) (basis d)) =
        DU (vec3 (basis e) (basis a) (basis b)) *
          DU (vec3 (basis e) (basis c) (basis d)) := by
    rw [Tensor0SSpace.product_apply, tensor0S_curry_apply_cons,
      tensor0S_curry_apply_cons]
    congr 1 <;> apply congrArg DU <;> funext i <;> fin_cases i <;> rfl
  rw [DifferentialGeometry.Tensor0SBundle.inner0S_identity_eq_sum (I := I) g x 4 basis hinv]
  simp_rw [DifferentialGeometry.Tensor0SBundle.inner0S_identity_eq_sum (I := I) g x 4 basis hinv]
  rw [sum_fin_four_fun]
  simp_rw [sum_fin_four_fun]
  unfold hamiltonBlockRawKProduct
  simp only [component0S_apply, tensor0S_curry_apply_cons]
  simp_rw [happly4, happlyCons4]
  simp_rw [hUU, hDUU, hKDU]
  ring_nf

private theorem hamiltonBlockRawPProduct_eq_inner0S
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : N} (g : SmoothRiemannianMetric I N)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : forall i j, g.inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (P LP : Tensor0SSpace 3 I x) (DP : Tensor0SSpace 4 I x)
    (DU : Tensor0SSpace 3 I x) (LW W : Tensor0SSpace 1 I x)
    (U : Tensor0SSpace 2 I x) :
    hamiltonBlockRawPProduct
        (fun a b c => P (vec3 (basis a) (basis b) (basis c)))
        (fun a b c => LP (vec3 (basis a) (basis b) (basis c)))
        (fun e a b c => DP (vec4 (basis e) (basis a) (basis b) (basis c)))
        (fun e a b => DU (vec3 (basis e) (basis a) (basis b)))
        (fun a => LW (fun _ => basis a))
        (fun a b => U (vec2 (basis a) (basis b)))
        (fun a => W (fun _ => basis a)) =
      2 * inner0S (I := I) g x 3 LP (U.product W) +
        2 * inner0S (I := I) g x 3 P (U.product LW) -
        4 * ∑ e : Idx, inner0S (I := I) g x 3
          (tensor0SCurry (I := I) (M := N) 3 x DP (basis e))
          ((tensor0SCurry (I := I) (M := N) 2 x DU (basis e)).product W) := by
  have hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Idx)) :=
    metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
  have hvec3 (a b c : Idx) :
      (fun i => basis (![a, b, c] i)) =
        vec3 (basis a) (basis b) (basis c) := by
    funext i
    fin_cases i <;> rfl
  have hcons3 (e a b c : Idx) :
      Fin.cons (basis e) (fun i => basis (![a, b, c] i)) =
        vec4 (basis e) (basis a) (basis b) (basis c) := by
    funext i
    fin_cases i <;> rfl
  have happly3 (A : Tensor0SSpace 3 I x) (a b c : Idx) :
      A (fun i => basis (![a, b, c] i)) =
        A (vec3 (basis a) (basis b) (basis c)) :=
    congrArg A (hvec3 a b c)
  have happlyCons3 (A : Tensor0SSpace 4 I x) (e a b c : Idx) :
      A (Fin.cons (basis e) (fun i => basis (![a, b, c] i))) =
        A (vec4 (basis e) (basis a) (basis b) (basis c)) :=
    congrArg A (hcons3 e a b c)
  have hUW (a b c : Idx) :
      (U.product W) (vec3 (basis a) (basis b) (basis c)) =
        U (vec2 (basis a) (basis b)) * W (fun _ => basis c) := by
    rw [Tensor0SSpace.product_apply]
    congr 1
    · apply congrArg U
      funext i
      fin_cases i <;> rfl
    · apply congrArg W
      funext i
      fin_cases i
      rfl
  have hULW (a b c : Idx) :
      (U.product LW) (vec3 (basis a) (basis b) (basis c)) =
        U (vec2 (basis a) (basis b)) * LW (fun _ => basis c) := by
    rw [Tensor0SSpace.product_apply]
    congr 1
    · apply congrArg U
      funext i
      fin_cases i <;> rfl
    · apply congrArg LW
      funext i
      fin_cases i
      rfl
  have hDUW (e a b c : Idx) :
      ((tensor0SCurry (I := I) (M := N) 2 x DU (basis e)).product W)
          (vec3 (basis a) (basis b) (basis c)) =
        DU (vec3 (basis e) (basis a) (basis b)) * W (fun _ => basis c) := by
    rw [Tensor0SSpace.product_apply, tensor0S_curry_apply_cons]
    congr 1
    · apply congrArg DU
      funext i
      fin_cases i <;> rfl
    · apply congrArg W
      funext i
      fin_cases i
      rfl
  rw [DifferentialGeometry.Tensor0SBundle.inner0S_identity_eq_sum (I := I) g x 3 basis hinv]
  rw [DifferentialGeometry.Tensor0SBundle.inner0S_identity_eq_sum (I := I) g x 3 basis hinv]
  simp_rw [DifferentialGeometry.Tensor0SBundle.inner0S_identity_eq_sum (I := I) g x 3 basis hinv]
  rw [sum_fin_three_fun, sum_fin_three_fun]
  simp_rw [sum_fin_three_fun]
  unfold hamiltonBlockRawPProduct
  simp only [component0S_apply, tensor0S_curry_apply_cons]
  simp_rw [happly3, happlyCons3]
  simp_rw [hUW, hULW, hDUW]
  ring_nf

private theorem hamiltonBlockRawMProduct_eq_inner0S
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : N} (g : SmoothRiemannianMetric I N)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : forall i j, g.inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (M LM : Tensor0SSpace 2 I x) (LW W : Tensor0SSpace 1 I x) :
    hamiltonBlockRawMProduct
        (fun a b => M (vec2 (basis a) (basis b)))
        (fun a b => LM (vec2 (basis a) (basis b)))
        (fun a => LW (fun _ => basis a))
        (fun a => W (fun _ => basis a)) =
      inner0S (I := I) g x 2 LM (W.product W) +
        2 * inner0S (I := I) g x 2 M (LW.product W) := by
  have hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Idx)) :=
    metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
  have hvec2 (a b : Idx) :
      (fun i => basis (![a, b] i)) = vec2 (basis a) (basis b) := by
    funext i
    fin_cases i <;> rfl
  have happly2 (A : Tensor0SSpace 2 I x) (a b : Idx) :
      A (fun i => basis (![a, b] i)) = A (vec2 (basis a) (basis b)) :=
    congrArg A (hvec2 a b)
  have hWW (a b : Idx) :
      (W.product W) (vec2 (basis a) (basis b)) =
        W (fun _ => basis a) * W (fun _ => basis b) := by
    rw [Tensor0SSpace.product_apply]
    congr 1 <;> apply congrArg W <;> funext i <;> fin_cases i <;> rfl
  have hLWW (a b : Idx) :
      (LW.product W) (vec2 (basis a) (basis b)) =
        LW (fun _ => basis a) * W (fun _ => basis b) := by
    rw [Tensor0SSpace.product_apply]
    congr 1
    · apply congrArg LW
      funext i
      fin_cases i
      rfl
    · apply congrArg W
      funext i
      fin_cases i
      rfl
  rw [DifferentialGeometry.Tensor0SBundle.inner0S_identity_eq_sum (I := I) g x 2 basis hinv]
  rw [DifferentialGeometry.Tensor0SBundle.inner0S_identity_eq_sum (I := I) g x 2 basis hinv]
  rw [sum_fin_two_fun, sum_fin_two_fun]
  unfold hamiltonBlockRawMProduct
  simp only [component0S_apply]
  simp_rw [happly2]
  simp_rw [hWW, hLWW]
  ring_nf

theorem hamiltonBlockRawProduct_eq_inner0S
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : N} (g : SmoothRiemannianMetric I N)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : forall i j, g.inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (K LK : Tensor0SSpace 4 I x)
    (P LP : Tensor0SSpace 3 I x)
    (M LM : Tensor0SSpace 2 I x)
    (DK : Tensor0SSpace 5 I x) (DP : Tensor0SSpace 4 I x)
    (DU : Tensor0SSpace 3 I x) (LW W : Tensor0SSpace 1 I x)
    (U : Tensor0SSpace 2 I x) :
    hamiltonBlockRawProduct
        (fun a b c d => K (vec4 (basis a) (basis b) (basis c) (basis d)))
        (fun a b c => P (vec3 (basis a) (basis b) (basis c)))
        (fun a b => M (vec2 (basis a) (basis b)))
        (fun a b c d => LK (vec4 (basis a) (basis b) (basis c) (basis d)))
        (fun a b c => LP (vec3 (basis a) (basis b) (basis c)))
        (fun a b => LM (vec2 (basis a) (basis b)))
        (fun e a b c d =>
          DK (vec5 (basis e) (basis a) (basis b) (basis c) (basis d)))
        (fun e a b c => DP (vec4 (basis e) (basis a) (basis b) (basis c)))
        (fun e a b => DU (vec3 (basis e) (basis a) (basis b)))
        (fun a => LW (fun _ => basis a))
        (fun a b => U (vec2 (basis a) (basis b)))
        (fun a => W (fun _ => basis a)) =
      inner0S (I := I) g x 4 LK (U.product U) +
        2 * inner0S (I := I) g x 3 LP (U.product W) +
        2 * inner0S (I := I) g x 3 P (U.product LW) -
        4 * ∑ e : Idx, inner0S (I := I) g x 3
          (tensor0SCurry (I := I) (M := N) 3 x DP (basis e))
          ((tensor0SCurry (I := I) (M := N) 2 x DU (basis e)).product W) +
        inner0S (I := I) g x 2 LM (W.product W) +
        2 * inner0S (I := I) g x 2 M (LW.product W) -
        4 * ∑ e : Idx, inner0S (I := I) g x 4
          (tensor0SCurry (I := I) (M := N) 4 x DK (basis e))
          ((tensor0SCurry (I := I) (M := N) 2 x DU (basis e)).product U) -
        2 * ∑ e : Idx, inner0S (I := I) g x 4 K
          ((tensor0SCurry (I := I) (M := N) 2 x DU (basis e)).product
            (tensor0SCurry (I := I) (M := N) 2 x DU (basis e))) := by
  rw [hamiltonBlockRawProduct_eq_split]
  rw [hamiltonBlockRawKProduct_eq_inner0S g basis horth]
  rw [hamiltonBlockRawPProduct_eq_inner0S g basis horth]
  rw [hamiltonBlockRawMProduct_eq_inner0S g basis horth]
  ring_nf

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

theorem hamiltonBlock_heat_product_eq_pre_square
    (clock : HarnackClock)
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (nablaM : Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real)
    (hRm : Rm04Symm R)
    (hNablaRm : forall e, Rm04PairSymm (nablaR e))
    (hRic : forall a b, Ric a b = Ric b a)
    (hNablaRic : forall a b c, nablaRic a b c = nablaRic a c b)
    (hTrace : curvatureRicciTraceComponents R Ric)
    (hContract : contractedCurvatureDerivativeComponents nablaR nablaRic)
    (hNablaPSkew : forall e a b c, nablaP e a b c = -nablaP e b a c)
    (hM : forall a b,
      hamiltonMComponent clock R Ric (fun i j => ∑ e, nablaP e e i j) a b =
        hamiltonMComponent clock R Ric (fun i j => ∑ e, nablaP e e i j) b a)
    (hU : forall a b, U a b = -U b a) :
    hamiltonBlockHeatProduct
        (fun a b c d => R a b d c)
        (hamiltonPComponent nablaRic)
        (hamiltonMComponent clock R Ric (fun a b => ∑ e, nablaP e e a b))
        (fun a b c d => hamiltonRmReactionComponent R a b d c)
        (hamiltonPEvolutionReactionComponent R Ric nablaR nablaRic)
        (hamiltonMEvolutionReactionComponent clock R Ric nablaRic nablaP
          (fun a b => ∑ e, nablaP e e a b))
        (fun e a b c d => nablaR e a b d c) nablaP nablaM
        (hamiltonTestJetDU clock Ric (fun a b => if a = b then 1 else 0) W)
        (fun _ => 0) (fun _ _ => 0)
        (fun a => (1 / clock.elapsed) * W a) U W =
      hamiltonBlockPreSquare
        (fun a b c d => R a b d c)
        (hamiltonPComponent nablaRic)
        (hamiltonMComponent clock R Ric (fun a b => ∑ e, nablaP e e a b)) U W := by
  rw [hamiltonBlock_heat_product_eq_raw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simp) (by simp) hM]
  exact hamiltonBlockRawProduct_eq_pre_square clock R Ric nablaR nablaRic nablaP U W
    hRm hNablaRm hRic hNablaRic hTrace hContract hNablaPSkew hU

theorem hamiltonBlock_heat_product_eq_j_add_sigma_square
    (clock : HarnackClock)
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (nablaR : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (nablaM : Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real)
    (hRm : Rm04Symm R)
    (hNablaRm : forall e, Rm04PairSymm (nablaR e))
    (hRic : forall a b, Ric a b = Ric b a)
    (hNablaRic : forall a b c, nablaRic a b c = nablaRic a c b)
    (hTrace : curvatureRicciTraceComponents R Ric)
    (hContract : contractedCurvatureDerivativeComponents nablaR nablaRic)
    (hNablaPSkew : forall e a b c, nablaP e a b c = -nablaP e b a c)
    (hM : forall a b,
      hamiltonMComponent clock R Ric (fun i j => ∑ e, nablaP e e i j) a b =
        hamiltonMComponent clock R Ric (fun i j => ∑ e, nablaP e e i j) b a)
    (hU : forall a b, U a b = -U b a) :
    hamiltonBlockHeatProduct
        (fun a b c d => R a b d c)
        (hamiltonPComponent nablaRic)
        (hamiltonMComponent clock R Ric (fun a b => ∑ e, nablaP e e a b))
        (fun a b c d => hamiltonRmReactionComponent R a b d c)
        (hamiltonPEvolutionReactionComponent R Ric nablaR nablaRic)
        (hamiltonMEvolutionReactionComponent clock R Ric nablaRic nablaP
          (fun a b => ∑ e, nablaP e e a b))
        (fun e a b c d => nablaR e a b d c) nablaP nablaM
        (hamiltonTestJetDU clock Ric (fun a b => if a = b then 1 else 0) W)
        (fun _ => 0) (fun _ _ => 0)
        (fun a => (1 / clock.elapsed) * W a) U W =
      hamiltonBlockJ
          (fun a b c d => R a b d c)
          (hamiltonPComponent nablaRic)
          (hamiltonMComponent clock R Ric (fun a b => ∑ e, nablaP e e a b)) U W +
        hamiltonBlockSigmaSquare
          (fun a b c d => R a b d c) (hamiltonPComponent nablaRic) U W := by
  rw [hamiltonBlock_heat_product_eq_pre_square clock R Ric nablaR nablaRic nablaP
    nablaM U W hRm hNablaRm hRic hNablaRic hTrace hContract hNablaPSkew hM hU]
  exact hamiltonBlock_pre_square_eq_j_add_sigma_square _ _ _ U W

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/ExactBlockEvolution.lean ======
