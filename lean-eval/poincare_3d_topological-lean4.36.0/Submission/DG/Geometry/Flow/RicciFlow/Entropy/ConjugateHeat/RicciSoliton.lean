-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/RicciSoliton/TensorForm.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/PerelmanBracket.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/HamiltonJacobi.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/RicciSoliton.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.RicciSoliton.Models
import Submission.DG.Geometry.Curvature.Metric.LeviCivita
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Hessian
import Submission.DG.Geometry.Metric.RicciSoliton.Identities
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.W.Variation.Flow
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.W.Potential.DensityInverse
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.PerelmanV

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/TensorForm.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

open Connection Curvature Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

omit [SigmaCompactSpace M] in
theorem hessianSec_metricCov_eq_hessFun
    (g : SmoothRiemannianMetric I M) {f : M -> Real}
    (hf : ContMDiff I 𝓘(Real, Real) ∞ f) (x : M) (v w : TangentSpace I x) :
    hessianSec (I := I) (metricCov (I := I) g) (metricCov_smooth (I := I) g)
      f hf x (vec2 (I := I) v w) = hessFun (I := I) g f x v w := by
  rw [hessSec_inner_cov (I := I) (cov := metricCov (I := I) g)
      (metricCov_smooth (I := I) g) g
      (leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g) f hf x v w,
    hessFun_eq_cov_grad (I := I) g hf x v w]
  rfl

omit [SigmaCompactSpace M] in
theorem metricRicciAt_add_hessianSec_eq_iff_gradientRicciSoliton
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (sigma : Real) :
    (∀ x (v w : TangentSpace I x),
      metricRicciAt (I := I) g x (vec2 (I := I) v w) +
        hessianSec (I := I) (metricCov (I := I) g) (metricCov_smooth (I := I) g)
          (f : M -> Real) (f.contMDiff) x (vec2 (I := I) v w) =
        (sigma / 2) * g.inner x v w) ↔
      gradientRicciSoliton (I := I) g f sigma := by
  constructor
  · intro h x v w
    simpa only [hessianSec_metricCov_eq_hessFun (I := I) g f.contMDiff x v w,
      metricRicciAt_apply_eq_ricciTensor (I := I) g x v w] using h x v w
  · intro h x v w
    simpa only [hessianSec_metricCov_eq_hessFun (I := I) g f.contMDiff x v w,
      metricRicciAt_apply_eq_ricciTensor (I := I) g x v w] using h x v w

section Round

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace Real A]
  [FiniteDimensional Real A]
variable {n : Nat} [Fact (Module.finrank Real A = n + 1)]

omit [FiniteDimensional Real A] in
theorem roundSphereShrinker_metricRicciAt_add_hessianSec_eq
    (hn : 2 ≤ n) :
    ∀ (x : Metric.sphere (0 : A) 1) (v w : TangentSpace (𝓡 n) x),
      metricRicciAt (I := 𝓡 n) (roundSphereShrinkerMetric (A := A) hn) x
          (vec2 (I := 𝓡 n) v w) +
        hessianSec (I := 𝓡 n)
          (metricCov (I := 𝓡 n) (roundSphereShrinkerMetric (A := A) hn))
          (metricCov_smooth (I := 𝓡 n) (roundSphereShrinkerMetric (A := A) hn))
          ((roundSphereShrinkerPotential (A := A) (n := n) :
            Metric.sphere (0 : A) 1 -> Real))
          (roundSphereShrinkerPotential (A := A) (n := n)).contMDiff x
          (vec2 (I := 𝓡 n) v w) =
        (1 / 2) * (roundSphereShrinkerMetric (A := A) hn).inner x v w := by
  have h := (metricRicciAt_add_hessianSec_eq_iff_gradientRicciSoliton (I := 𝓡 n)
    (roundSphereShrinkerMetric (A := A) hn)
    (roundSphereShrinkerPotential (A := A) (n := n)) 1).mpr
    (gradientRicciSoliton_roundSphere (A := A) hn)
  intro x v w
  simpa only [one_div] using h x v w

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem vec2_apply_zero {x : M} (v w : TangentSpace I x) :
    vec2 (I := I) v w 0 = v := rfl

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem vec2_apply_one {x : M} (v w : TangentSpace I x) :
    vec2 (I := I) v w 1 = w := rfl

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem tensor0S_eq_zero_iff_vec2 {x : M}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    T = 0 ↔ ∀ v w : TangentSpace I x, T (vec2 (I := I) v w) = 0 := by
  constructor
  · intro h v w
    rw [h]
    simp
  · intro h
    refine ext0S_basis (I := I) (𝕜 := Real) (s := 2) (x := x)
      (Module.finBasis Real (TangentSpace I x)) ?_
    intro slots
    have hslots :
        (fun a : Fin 2 => Module.finBasis Real (TangentSpace I x) (slots a)) =
          vec2 (I := I) (Module.finBasis Real (TangentSpace I x) (slots 0))
            (Module.finBasis Real (TangentSpace I x) (slots 1)) := by
      funext a
      fin_cases a <;> rfl
    rw [component0S_apply, hslots, h]
    simp

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem metricRicciAt_add_hessianSec_eq_smul_metricTensor0S_iff
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (s : Real) :
    (∀ x : M,
      metricRicciAt (I := I) g x +
        hessianSec (I := I) (metricCov (I := I) g) (metricCov_smooth (I := I) g)
          (f : M -> Real) (f.contMDiff) x =
        (1 / (2 * s)) • metricTensor0S (I := I) g x) ↔
    ∀ x (v w : TangentSpace I x),
      metricRicciAt (I := I) g x (vec2 (I := I) v w) +
        hessianSec (I := I) (metricCov (I := I) g) (metricCov_smooth (I := I) g)
          (f : M -> Real) (f.contMDiff) x (vec2 (I := I) v w) =
        (1 / (2 * s)) * g.inner x v w := by
  constructor
  · intro h x v w
    have hv := congrArg
      (fun T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x =>
        T (vec2 (I := I) v w)) (h x)
    simpa only [Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply,
      metricTensor0S_apply, vec2_apply_zero, vec2_apply_one, smul_eq_mul] using hv
  · intro h x
    refine sub_eq_zero.mp ((tensor0S_eq_zero_iff_vec2 (I := I) _).mpr ?_)
    intro v w
    rw [Tensor0SSpace.sub_apply, Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply,
      metricTensor0S_apply, vec2_apply_zero, vec2_apply_one, h x v w]
    simp

omit [FiniteDimensional Real A] in
theorem roundSphereShrinker_metricRicciAt_add_hessianSec_eq_smul_metricTensor0S
    (hn : 2 ≤ n) :
    ∀ (x : Metric.sphere (0 : A) 1),
      metricRicciAt (I := 𝓡 n) (roundSphereShrinkerMetric (A := A) hn) x +
        hessianSec (I := 𝓡 n)
          (metricCov (I := 𝓡 n) (roundSphereShrinkerMetric (A := A) hn))
          (metricCov_smooth (I := 𝓡 n) (roundSphereShrinkerMetric (A := A) hn))
          ((roundSphereShrinkerPotential (A := A) (n := n) :
            Metric.sphere (0 : A) 1 -> Real))
          (roundSphereShrinkerPotential (A := A) (n := n)).contMDiff x =
        (1 / (2 * (1 : Real))) • metricTensor0S (I := 𝓡 n)
          (roundSphereShrinkerMetric (A := A) hn) x :=
  (metricRicciAt_add_hessianSec_eq_smul_metricTensor0S_iff (I := 𝓡 n)
    (roundSphereShrinkerMetric (A := A) hn)
    (roundSphereShrinkerPotential (A := A) (n := n)) 1).mpr
    (by
      intro x v w
      simpa only [mul_one] using
        roundSphereShrinker_metricRicciAt_add_hessianSec_eq (A := A) (n := n) hn x v w)

end Round

section Gaussian

theorem gaussian_metricRicciAt_add_hessianSec_eq (n : Nat) :
    ∀ (x : EuclideanSpace Real (Fin n))
        (v w : TangentSpace (𝓘(Real, EuclideanSpace Real (Fin n))) x),
      metricRicciAt (I := 𝓘(Real, EuclideanSpace Real (Fin n)))
          (euclideanMetric (E := EuclideanSpace Real (Fin n))) x
          (vec2 (I := 𝓘(Real, EuclideanSpace Real (Fin n))) v w) +
        hessianSec (I := 𝓘(Real, EuclideanSpace Real (Fin n)))
          (metricCov (I := 𝓘(Real, EuclideanSpace Real (Fin n)))
            (euclideanMetric (E := EuclideanSpace Real (Fin n))))
          (metricCov_smooth (I := 𝓘(Real, EuclideanSpace Real (Fin n)))
            (euclideanMetric (E := EuclideanSpace Real (Fin n))))
          ((gaussianPotential (E := EuclideanSpace Real (Fin n)) :
            EuclideanSpace Real (Fin n) -> Real))
          (gaussianPotential (E := EuclideanSpace Real (Fin n))).contMDiff x
          (vec2 (I := 𝓘(Real, EuclideanSpace Real (Fin n))) v w) =
        (1 / 2) *
          (euclideanMetric (E := EuclideanSpace Real (Fin n))).inner x v w :=
  (metricRicciAt_add_hessianSec_eq_iff_gradientRicciSoliton
    (I := 𝓘(Real, EuclideanSpace Real (Fin n)))
    (euclideanMetric (E := EuclideanSpace Real (Fin n)))
    (gaussianPotential (E := EuclideanSpace Real (Fin n))) 1).mpr
    (gradientRicciSoliton_gaussian (E := EuclideanSpace Real (Fin n)))

end Gaussian

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/TensorForm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/PerelmanBracket.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry

open Curvature Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem gradientRicciSoliton_iff_normSq0S_eq_zero
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (sigma : ℝ) :
    gradientRicciSoliton (I := I) g f sigma ↔
      ∀ x, normSq0S (I := I) g x 2
        (metricRicciAt (I := I) g x +
          hessianSec (I := I) (metricCov (I := I) g) (metricCov_smooth (I := I) g)
            (f : M → ℝ) f.contMDiff x -
          (sigma / 2) • metricTensor0S (I := I) g x) = 0 := by
  rw [← metricRicciAt_add_hessianSec_eq_iff_gradientRicciSoliton]
  constructor
  · intro h x
    apply (normSq0S_eq_zero_iff (I := I) g x 2 _).mpr
    apply (tensor0S_eq_zero_iff_vec2 (I := I) _).mpr
    intro v w
    simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.add_apply,
      Tensor0SSpace.smul_apply, metricTensor0S_apply, smul_eq_mul]
    change metricRicciAt (I := I) g x (vec2 v w) +
      hessianSec (I := I) (metricCov (I := I) g) (metricCov_smooth (I := I) g)
        (f : M → ℝ) f.contMDiff x (vec2 v w) - (sigma / 2) * g.inner x v w = 0
    exact sub_eq_zero.mpr (h x v w)
  · intro h x v w
    have hx := (normSq0S_eq_zero_iff (I := I) g x 2 _).mp (h x)
    have hv := (tensor0S_eq_zero_iff_vec2 (I := I) _).mp hx v w
    simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.add_apply,
      Tensor0SSpace.smul_apply, metricTensor0S_apply, smul_eq_mul] at hv
    exact sub_eq_zero.mp hv

theorem gradientRicciSoliton_perelman_bracket
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {tau : ℝ}
    (htau : tau ≠ 0) (hsol : gradientRicciSoliton (I := I) g f (1 / tau)) (x : M) :
    tau * (2 * ΔG (I := I) g f x - normGradSqFun (I := I) g f x +
      metricScalarAt (I := I) g x) + f x - (Module.finrank ℝ E : ℝ) =
      f x - tau * (metricScalarAt (I := I) g x + normGradSqFun (I := I) g f x) := by
  have htrace := gradientRicciSoliton_trace hsol x
  have htrace' : tau * (metricScalarAt (I := I) g x + ΔG (I := I) g f x) =
      (Module.finrank ℝ E : ℝ) / 2 := by
    rw [htrace]
    field_simp
  nlinarith

theorem gradientRicciSoliton_hamiltonNormalized_iff_perelman_bracket_eq_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {tau : ℝ}
    (htau : tau ≠ 0) (hsol : gradientRicciSoliton (I := I) g f (1 / tau)) :
    hamiltonNormalized (I := I) g f (1 / tau) ↔
      ∀ x, tau * (2 * ΔG (I := I) g f x - normGradSqFun (I := I) g f x +
        metricScalarAt (I := I) g x) + f x - (Module.finrank ℝ E : ℝ) = 0 := by
  constructor
  · intro h x
    rw [gradientRicciSoliton_perelman_bracket htau hsol x]
    have hx := h x
    change metricScalarAt (I := I) g x + normGradSqFun (I := I) g f x =
      (1 / tau) * f x at hx
    rw [hx]
    field_simp
    ring
  · intro h x
    have hx := h x
    rw [gradientRicciSoliton_perelman_bracket htau hsol x] at hx
    change metricScalarAt (I := I) g x + normGradSqFun (I := I) g f x =
      (1 / tau) * f x
    field_simp
    nlinarith

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/PerelmanBracket.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/HamiltonJacobi.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem perelman_bracket_eq_zero_of_hamilton_jacobi
    (D : RealTimeInterval) (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (R u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn D G (fun s x => -R s x) u)
    {s : ℝ} (hs : s ∈ D.regular) (hspos : 0 < s)
    (hpos : ∀ y : M, 0 < u s y) (x : M)
    (hHJ : 2 * deriv (fun r => perelmanPotential (Module.finrank ℝ E) r (u r) x) s +
      (G.metric s).inner x
        (gradientFun (I := I) (G.metric s) (perelmanPotential (Module.finrank ℝ E) s (u s)) x)
        (gradientFun (I := I) (G.metric s) (perelmanPotential (Module.finrank ℝ E) s (u s)) x) -
      R s x + perelmanPotential (Module.finrank ℝ E) s (u s) x / s = 0) :
    s * (2 * laplacianAt (I := I) G s (perelmanPotential (Module.finrank ℝ E) s (u s)) x -
      (G.metric s).inner x
        (gradientFun (I := I) (G.metric s) (perelmanPotential (Module.finrank ℝ E) s (u s)) x)
        (gradientFun (I := I) (G.metric s) (perelmanPotential (Module.finrank ℝ E) s (u s)) x) +
      R s x) + perelmanPotential (Module.finrank ℝ E) s (u s) x -
        (Module.finrank ℝ E : ℝ) = 0 := by
  have hpde := (potential_pde D G (fun r y => -R r y) u (Module.finrank ℝ E)
    hu hs hspos hpos x).deriv
  rw [hpde] at hHJ
  field_simp [ne_of_gt hspos] at hHJ ⊢
  nlinarith

theorem perelman_bracket_eq_zero_of_conjugate_density_and_hamilton_jacobi
    (D : RealTimeInterval) (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (R f : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn D G (fun s x => -R s x)
      (fun s => perelmanDensity (Module.finrank ℝ E) s (f s)))
    {s : ℝ} (hs : s ∈ D.regular) (hspos : 0 < s) (x : M)
    (hHJ : 2 * deriv (fun r => f r x) s +
      (G.metric s).inner x (gradientFun (I := I) (G.metric s) (f s) x)
        (gradientFun (I := I) (G.metric s) (f s) x) -
      R s x + f s x / s = 0) :
    s * (2 * laplacianAt (I := I) G s (f s) x -
      (G.metric s).inner x (gradientFun (I := I) (G.metric s) (f s) x)
        (gradientFun (I := I) (G.metric s) (f s) x) + R s x) + f s x -
        (Module.finrank ℝ E : ℝ) = 0 := by
  have hpos : ∀ y : M, 0 < perelmanDensity (Module.finrank ℝ E) s (f s) y := by
    intro y
    exact mul_pos (prefactor_pos (Module.finrank ℝ E) hspos) (Real.exp_pos _)
  have hsame :
      (fun r => perelmanPotential (Module.finrank ℝ E) r
        (perelmanDensity (Module.finrank ℝ E) r (f r)) x) =ᶠ[nhds s] (fun r => f r x) := by
    filter_upwards [eventually_gt_nhds hspos] with r hr
    rw [potential_density (Module.finrank ℝ E) hr]
  have hd := hsame.deriv_eq
  have h := perelman_bracket_eq_zero_of_hamilton_jacobi D G R
    (fun r => perelmanDensity (Module.finrank ℝ E) r (f r)) hu hs hspos hpos x
  simp only [potential_density (Module.finrank ℝ E) hspos, hd] at h
  exact h hHJ

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/HamiltonJacobi.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/RicciSoliton.lean ======
section


set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem gradientRicciSoliton_and_hamiltonNormalized_of_hamilton_jacobi
    [I.Boundaryless] [T2Space M]
    {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r, r ∈ Dr.regular ∩ Set.Ioi (0 : ℝ) → ∀ x, 0 < u r x)
    {t : ℝ} (ht : t ∈ Dr.regular) (htpos : 0 < t)
    (hTt : T - t ∈ D.regular)
    (hHJ : ∀ r, r ∈ Dr.regular → 0 < r → ∀ x : M,
      2 * deriv (fun q => perelmanPotential (Module.finrank ℝ E) q (u q) x) r +
        ((reverseFamily (flowG S) T).metric r).inner x
          (gradientFun (I := I) ((reverseFamily (flowG S) T).metric r)
            (perelmanPotential (Module.finrank ℝ E) r (u r)) x)
          (gradientFun (I := I) ((reverseFamily (flowG S) T).metric r)
            (perelmanPotential (Module.finrank ℝ E) r (u r)) x) -
        S.scalar (T - r) x + perelmanPotential (Module.finrank ℝ E) r (u r) x / r = 0) :
    let G := reverseFamily (flowG S) T
    let f := perelmanPotential (Module.finrank ℝ E) t (u t)
    let hf := potential_slice Dr G (fun r x => -S.scalar (T - r) x) u
      (Module.finrank ℝ E) hu ht htpos (hpos t ⟨ht, htpos⟩)
    gradientRicciSoliton (I := I) (G.metric t) ⟨f, hf⟩ (1 / t) ∧
      hamiltonNormalized (I := I) (G.metric t) ⟨f, hf⟩ (1 / t) := by
  let G := reverseFamily (flowG S) T
  let f := perelmanPotential (Module.finrank ℝ E) t (u t)
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f :=
    potential_slice Dr G (fun r x => -S.scalar (T - r) x) u
      (Module.finrank ℝ E) hu ht htpos (hpos t ⟨ht, htpos⟩)
  have hVzero : ∀ r, r ∈ Dr.regular → 0 < r → ∀ y : M,
      perelmanV G (fun q z => S.scalar (T - q) z) u r y = 0 := by
    intro r hr hrpos y
    have hb := perelman_bracket_eq_zero_of_hamilton_jacobi
      Dr G (fun q z => S.scalar (T - q) z) u hu hr hrpos
      (hpos r ⟨hr, hrpos⟩) y (hHJ r hr hrpos y)
    dsimp only [perelmanV, gradientAt]
    rw [hb, zero_mul]
  have hVevent : ∀ y : M,
      (fun r => perelmanV G (fun q z => S.scalar (T - q) z) u r y) =ᶠ[𝓝 t]
        (fun _ => 0) := by
    intro y
    filter_upwards [Dr.regular_isOpen.mem_nhds ht, eventually_gt_nhds htpos] with r hr hrpos
    exact hVzero r hr hrpos y
  have hnorm_at (y : M) : normSq0S (G.metric t) y 2
      (metricRicciAt (G.metric t) y +
        hessianSec (metricCov (G.metric t)) (metricCov_smooth (G.metric t)) f hf y -
        (1 / (2 * t)) • metricTensor0S (G.metric t) y) = 0 := by
    have he := (perelman_v_evolution S hS T u hu hpos ht htpos hTt y).deriv
    change deriv (fun r => perelmanV G (fun q z => S.scalar (T - q) z) u r y) t =
      laplacianAt G t (perelmanV G (fun q z => S.scalar (T - q) z) u t) y -
      S.scalar (T - t) y * perelmanV G (fun q z => S.scalar (T - q) z) u t y -
      2 * t * normSq0S (G.metric t) y 2
        (metricRicciAt (G.metric t) y +
          hessianSec (metricCov (G.metric t)) (metricCov_smooth (G.metric t)) f hf y -
          (1 / (2 * t)) • metricTensor0S (G.metric t) y) * u t y at he
    have hd : deriv (fun r => perelmanV G (fun q z => S.scalar (T - q) z) u r y) t = 0 := by
      simpa only [deriv_const] using (hVevent y).deriv_eq
    have hvfield : (perelmanV G (fun q z => S.scalar (T - q) z) u t) = fun _ : M => 0 := by
      funext z
      exact hVzero t ht htpos z
    rw [hd, hvfield] at he
    simp only [laplacianAt, laplacian_const, mul_zero, sub_zero, zero_sub] at he
    have hu0 := hpos t ⟨ht, htpos⟩ y
    have hcoeff : 2 * t * u t y ≠ 0 := ne_of_gt (by positivity)
    have hz : (2 * t * u t y) * normSq0S (G.metric t) y 2
        (metricRicciAt (G.metric t) y +
          hessianSec (metricCov (G.metric t)) (metricCov_smooth (G.metric t)) f hf y -
          (1 / (2 * t)) • metricTensor0S (G.metric t) y) = 0 := by nlinarith
    exact (mul_eq_zero.mp hz).resolve_left hcoeff
  have hsol : gradientRicciSoliton (I := I) (G.metric t) ⟨f, hf⟩ (1 / t) :=
    (DifferentialGeometry.Geometry.gradientRicciSoliton_iff_normSq0S_eq_zero
      (I := I) (G.metric t) ⟨f, hf⟩ (1 / t)).mpr (by
      intro y
      change normSq0S (G.metric t) y 2
        (metricRicciAt (G.metric t) y +
          hessianSec (metricCov (G.metric t)) (metricCov_smooth (G.metric t)) f hf y -
          ((1 / t) / 2) • metricTensor0S (G.metric t) y) = 0
      rw [div_div, mul_comm t 2]
      exact hnorm_at y)
  have hbracket : ∀ y : M,
      t * (2 * ΔG (I := I) (G.metric t) ⟨f, hf⟩ y - normGradSqFun (I := I) (G.metric t) f y +
        metricScalarAt (I := I) (G.metric t) y) + f y - (Module.finrank ℝ E : ℝ) = 0 := by
    intro y
    have hb := perelman_bracket_eq_zero_of_hamilton_jacobi
      Dr G (fun q z => S.scalar (T - q) z) u hu ht htpos
      (hpos t ⟨ht, htpos⟩) y (hHJ t ht htpos y)
    have hlap : laplacianAt G t f y = ΔG (I := I) (G.metric t) ⟨f, hf⟩ y :=
      laplacian_levi_eq (G.metric t) hf y
    change t * (2 * laplacianAt G t f y -
      (G.metric t).inner y (gradientFun (I := I) (G.metric t) f y)
        (gradientFun (I := I) (G.metric t) f y) +
        metricScalarAt (G.metric t) y) + f y - (Module.finrank ℝ E : ℝ) = 0 at hb
    simpa only [hlap, normGradSqFun_def, gradient_eq_gradFun] using hb
  have hham := (DifferentialGeometry.Geometry.gradientRicciSoliton_hamiltonNormalized_iff_perelman_bracket_eq_zero
    (I := I) (g := G.metric t) (f := ⟨f, hf⟩) htpos.ne' hsol).mpr hbracket
  exact ⟨hsol, hham⟩

theorem gradientRicciSoliton_and_hamiltonNormalized_of_conjugate_density_and_hamilton_jacobi
    [I.Boundaryless] [T2Space M]
    {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (f : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x)
      (fun r => perelmanDensity (Module.finrank ℝ E) r (f r)))
    {t : ℝ} (ht : t ∈ Dr.regular) (htpos : 0 < t)
    (hTt : T - t ∈ D.regular)
    (hHJ : ∀ r, r ∈ Dr.regular → 0 < r → ∀ x : M,
      2 * deriv (fun q => f q x) r +
        ((reverseFamily (flowG S) T).metric r).inner x
          (gradientFun (I := I) ((reverseFamily (flowG S) T).metric r) (f r) x)
          (gradientFun (I := I) ((reverseFamily (flowG S) T).metric r) (f r) x) -
        S.scalar (T - r) x + f r x / r = 0) :
    ∃ hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t),
      gradientRicciSoliton (I := I) ((reverseFamily (flowG S) T).metric t)
        ⟨f t, hf⟩ (1 / t) ∧
      hamiltonNormalized (I := I) ((reverseFamily (flowG S) T).metric t)
        ⟨f t, hf⟩ (1 / t) := by
  let u := fun r => perelmanDensity (Module.finrank ℝ E) r (f r)
  have hpos : ∀ r, r ∈ Dr.regular ∩ Set.Ioi (0 : ℝ) → ∀ x, 0 < u r x := by
    intro r hr x
    exact mul_pos (prefactor_pos (Module.finrank ℝ E) hr.2) (Real.exp_pos _)
  have hHJ' : ∀ r, r ∈ Dr.regular → 0 < r → ∀ x : M,
      2 * deriv (fun q => perelmanPotential (Module.finrank ℝ E) q (u q) x) r +
        ((reverseFamily (flowG S) T).metric r).inner x
          (gradientFun (I := I) ((reverseFamily (flowG S) T).metric r)
            (perelmanPotential (Module.finrank ℝ E) r (u r)) x)
          (gradientFun (I := I) ((reverseFamily (flowG S) T).metric r)
            (perelmanPotential (Module.finrank ℝ E) r (u r)) x) -
        S.scalar (T - r) x + perelmanPotential (Module.finrank ℝ E) r (u r) x / r = 0 := by
    intro r hr hrpos x
    have he : (fun q => perelmanPotential (Module.finrank ℝ E) q (u q) x) =ᶠ[𝓝 r]
        (fun q => f q x) := by
      filter_upwards [eventually_gt_nhds hrpos] with q hq
      exact congrFun (potential_density (Module.finrank ℝ E) hq (f q)) x
    have hd := he.deriv_eq
    simpa only [hd, u, potential_density (Module.finrank ℝ E) hrpos] using hHJ r hr hrpos x
  have h := gradientRicciSoliton_and_hamiltonNormalized_of_hamilton_jacobi
    S hS T u hu hpos ht htpos hTt hHJ'
  have he : perelmanPotential (Module.finrank ℝ E) t (u t) = f t :=
    potential_density (Module.finrank ℝ E) htpos (f t)
  have hf := potential_slice Dr (reverseFamily (flowG S) T)
    (fun r x => -S.scalar (T - r) x) u (Module.finrank ℝ E) hu ht htpos (hpos t ⟨ht, htpos⟩)
  have hf' : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t) := he ▸ hf
  refine ⟨hf', ?_⟩
  have hb : (⟨perelmanPotential (Module.finrank ℝ E) t (u t), hf⟩ :
      ContMDiffMap I 𝓘(ℝ, ℝ) M ℝ ∞) = ⟨f t, hf'⟩ := by
    ext x
    exact congrFun he x
  change gradientRicciSoliton (I := I) ((reverseFamily (flowG S) T).metric t)
      ⟨perelmanPotential (Module.finrank ℝ E) t (u t), hf⟩ (1 / t) ∧
    hamiltonNormalized (I := I) ((reverseFamily (flowG S) T).metric t)
      ⟨perelmanPotential (Module.finrank ℝ E) t (u t), hf⟩ (1 / t) at h
  rw [hb] at h
  exact h

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/RicciSoliton.lean ======
