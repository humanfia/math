-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/LeviCivita/Variation/Trace.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Product.lean, DifferentialGeometry/Geometry/Operator/Hessian/TimeDerivative.lean, DifferentialGeometry/Geometry/Operator/Laplacian/TimeDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/Laplacian.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/PerelmanV.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.Metric.Defs
import Submission.DG.Geometry.Connection.TensorNabla.Iterated.Linearity
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization
import Submission.DG.Geometry.Connection.LeviCivita.Variation.MetricDerivative
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.W.Potential.GradientIdentities
import Submission.DG.Geometry.Operator.Family.Basic
import Submission.DG.Geometry.Coordinates.Calculus.FixedBaseDerivative
import Submission.DG.Bundle.PartialMfderiv.Basic
import Submission.DG.Geometry.Curvature.Metric.LeviCivita
import Submission.DG.Geometry.Operator.MetricTraceTimeDerivative
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.W.Variation.Flow
import Submission.DG.Geometry.Metric.Family.Regularity.Pair
import Submission.DG.Geometry.Operator.LaplacianRegularity
import Submission.DG.Geometry.Operator.Gradient.NormSquared
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift
import Submission.DG.Geometry.Curvature.Bochner.Scalar.TensorFormula

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Variation/Trace.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private def ricciVariationContraction {y : M}
    (NRy : Tensor0SSpace (𝕜 := ℝ) (I := I) 3 y)
    (u w v : TangentSpace I y) : ℝ :=
  -NRy (vec3 u w v) - NRy (vec3 w u v) + NRy (vec3 v u w)

private theorem ricciVariationContraction_trace_eq_zero
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx ℝ (TangentSpace I x)) (gInv : Idx → Idx → ℝ)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv) (v : TangentSpace I x) :
    ∑ i, ∑ j, gInv i j * ricciVariationContraction (I := I)
      (metricNablaRic (I := I) g x) (basis i) (basis j) v = 0 := by
  classical
  obtain ⟨nRm, hsecond, hsymm, hric, hscalar⟩ :=
    exists_levi_civita_bianchi_trace_identities (I := I) g basis gInv hinv
  have hinvSymm := hinv.symmetric (I := I) g x basis gInv
  have hc := contracted_bianchi_of_second (I := I) basis gInv nRm _ _
    (contractOfSecond (I := I) basis gInv nRm _ _ hsymm hric hscalar hinvSymm) hsecond v
  have hs := hscalar v
  change (∑ i, ∑ j, gInv i j * metricNablaRic (I := I) g x
      (vec3 (basis i) (basis j) v)) = _ at hc
  change _ = ∑ i, ∑ j, gInv i j * metricNablaRic (I := I) g x
      (vec3 v (basis i) (basis j)) at hs
  have hswap : (∑ i, ∑ j, gInv i j * metricNablaRic (I := I) g x
      (vec3 (basis j) (basis i) v)) = ∑ i, ∑ j, gInv i j * metricNablaRic (I := I) g x
      (vec3 (basis i) (basis j) v) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hinvSymm i j]
  simp only [ricciVariationContraction, mul_add, mul_sub, mul_neg,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hswap]
  linarith

theorem metricTracePair0SAt_connectionDifferenceOutput_leviCivitaVariation_eq_zero_of_ricci_deriv
    [BoundarylessManifold I M]
    (g : ℝ → SmoothRiemannianMetric I M) (c t : ℝ)
    (hderiv : ∀ y v w, HasDerivAt (fun s => (g s).inner y v w)
      (c * metricRicci (I := I) (g t) y (vec2 v w)) t)
    (hsmooth : ∀ (Y Z : ContMDiffSection I E ∞ (TangentSpace I)), ∀ y,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, y))
    (x : M) (α : Tensor0SSpace (I := I) 1 x) :
    metricTracePair0SAt (I := I) (g t)
      (bilinearCovectorComp (I := I) (leviCivitaVariation g t x) α) = 0 := by
  classical
  let basis := Module.finBasis ℝ (TangentSpace I x)
  let B := basisInvMetric (I := I) (g t) x basis
  have hB := basisInvMetric_isInverse (I := I) (g t) x basis
  rw [metricTracePair0SAt_eq_sum_basis (g t) basis B hB]
  have hA (i j) : bilinearCovectorComp (I := I)
      (leviCivitaVariation g t x) α (vec2 (basis i) (basis j)) =
        α (fun _ : Fin 1 => (leviCivitaVariation g t x (basis j) (basis i))) := by
    change Tensor0SSpace.eval (bilinearCovectorComp (I := I)
      (leviCivitaVariation g t x) α) (vec2 (basis i) (basis j)) = _
    rw [bilinearCovectorComp_apply]
    rfl
  simp only [hA]
  have hzero : ∑ i, ∑ j, B i j • leviCivitaVariation g t x (basis j) (basis i) = 0 := by
    apply metricFlatLinear_injective (g t) x
    ext v
    change (g t).inner x
      (∑ i, ∑ j, B i j • leviCivitaVariation g t x (basis j) (basis i)) v =
      (g t).inner x 0 v
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, map_zero, zero_apply]
    let h : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2 :=
      c • metricRicci (I := I) (g t)
    have he (i j) : (g t).inner x (leviCivitaVariation g t x (basis j) (basis i)) v =
        (-c / 2) * ricciVariationContraction (I := I)
          (metricNablaRic (I := I) (g t) x) (basis i) (basis j) v := by
      have hk := leviCivita_variation_koszul g h t hderiv hsmooth x
        (basis i) (basis j) v
      simp only [h, totalNabla0SFun_smul, Tensor0SSpace.smul_apply, smul_eq_mul] at hk
      have hslots (a b d : TangentSpace I x) : Fin.cons a (vec2 b d) = vec3 a b d := by
        funext k
        fin_cases k <;> rfl
      simp only [hslots] at hk
      unfold ricciVariationContraction
      change 2 * (g t).inner x (leviCivitaVariation g t x (basis j) (basis i)) v =
        c * metricNablaRic (I := I) (g t) x (vec3 (basis i) (basis j) v) +
        c * metricNablaRic (I := I) (g t) x (vec3 (basis j) (basis i) v) -
        c * metricNablaRic (I := I) (g t) x (vec3 v (basis i) (basis j)) at hk
      linarith
    simp only [he]
    have hc := ricciVariationContraction_trace_eq_zero (g t) basis B hB v
    calc
      _ = (-c / 2) * ∑ i, ∑ j, B i j * ricciVariationContraction (I := I)
          (metricNablaRic (I := I) (g t) x) (basis i) (basis j) v := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hc, mul_zero]
  have hα := congrArg (cotangentToDual (I := I) α) hzero
  simpa only [map_sum, map_smul, smul_eq_mul, map_zero, cotangentToDual_apply] using hα

end DifferentialGeometry.Geometry.Connection

end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Variation/Trace.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Product.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem potential_grad_at
    (g : SmoothRiemannianMetric I M) (n : ℕ) {tau : ℝ}
    {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x)
    (hpos : 0 < u x) (htau : 0 < tau) :
    gradientFun g (perelmanPotential n tau u) x =
      (-(u x)⁻¹) • gradientFun g u x := by
  let p := perelmanDensityPrefactor n tau
  have hp : 0 < p := prefactor_pos n htau
  have hphi : HasDerivAt (fun z : ℝ => -Real.log (z / p))
      (-(u x)⁻¹) (u x) := by
    have h := (((hasDerivAt_id (u x)).div_const p).log
      (div_ne_zero hpos.ne' hp.ne')).neg
    apply h.congr_deriv
    simp only [id_eq]
    field_simp [hpos.ne', hp.ne']
  exact gradientFun_comp g hphi.differentiableAt hu |>.trans (by rw [hphi.deriv])

theorem conjugate_heat_mul_eq_potential_drift
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (R A u : ℝ → M → ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : M)
    (hA : DifferentiableAt ℝ (fun s => A s x) t)
    (hu : HasDerivAt (fun s => u s x)
      (laplacianAt G t (u t) x - R t x * u t x) t)
    (hAs : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (A t) x)
    (hus : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (u t) x)
    (hpos : 0 < u t x) :
    deriv (fun s => A s x * u s x) t -
        laplacianAt G t (fun y => A t y * u t y) x +
        R t x * (A t x * u t x) =
      u t x * (deriv (fun s => A s x) t - laplacianAt G t (A t) x +
        2 * (G.metric t).inner x
          (gradientAt G t (perelmanPotential n t (u t)) x)
          (gradientAt G t (A t) x)) := by
  have hAd : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (A t) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
      (hAs.of_le (by simp))).mono fun y hy => hy.mdifferentiableAt (by simp)
  have hud : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
      (hus.of_le (by simp))).mono fun y hy => hy.mdifferentiableAt (by simp)
  have hAg := (gradientFun_contMDiffAt_one (G.metric t) hAs).mdifferentiableAt (by simp)
  have hug := (gradientFun_contMDiffAt_one (G.metric t) hus).mdifferentiableAt (by simp)
  have hlap := laplacian_mul_at (G.connection t) (G.metric t) hAd hud hAg hug
  rw [deriv_fun_mul hA hu.differentiableAt, hu.deriv]
  change _ - laplacian (G.connection t) (G.metric t) _ x + _ = _
  rw [hlap]
  simp only [gradientAt, potential_grad_at (G.metric t) n (hus.mdifferentiableAt (by simp)) hpos ht,
    map_smul, smul_apply, smul_eq_mul]
  rw [(G.metric t).symm x (gradientFun (G.metric t) (u t) x)
    (gradientFun (G.metric t) (A t) x)]
  unfold laplacianAt
  field_simp [hpos.ne']
  ring

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Product.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Hessian/TimeDerivative.lean ======
section


set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Operator

open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem mvfderiv_hasDerivAt_of_joint
    [I.Boundaryless]
    {f : Real → M → Real} {ft : M → Real} {t : Real}
    (hfs : ∀ r, MDifferentiable I 𝓘(Real, Real) (f r))
    (hft : MDifferentiable I 𝓘(Real, Real) ft)
    (hf : ∀ y, ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 2
      (fun p : Real × M => f p.1 p.2) (t, y))
    (ht : ∀ y, HasDerivAt (fun r => f r y) (ft y) t)
    (x : M) (v : TangentSpace I x) :
    HasDerivAt (fun r => mvfderiv (I := I) (f r) x v)
      (mvfderiv (I := I) ft x v) t := by
  have h := fixedBaseOnRegularity_of_timeDerivWithin
    (I := I) (timeSet := Set.univ) (regularSet := {t}) (u := Set.univ)
    (F := f) (Ft := fun _ => ft)
    (by simp) (by intro r hr; exact Filter.univ_mem)
    (by intro r hr y hy; rcases Set.mem_singleton_iff.mp hr with rfl; exact hf y)
    (by intro r hr y hy; exact hfs r y)
    (by intro r hr y hy; exact hft y)
    (by intro r hr y; rcases Set.mem_singleton_iff.mp hr with rfl
        exact (ht y).hasDerivWithinAt)
  exact (h t (Set.mem_singleton t) x (Set.mem_univ x) v).hasDerivAt Filter.univ_mem

variable [FiniteDimensional Real E] [IsManifold I ∞ M] [T2Space M]

private theorem hessianSec_eval_sections
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (f : M → Real) (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f)
    (X Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (x : M) :
    hessianSec (I := I) cov hcov f hf x (vec2 (I := I) (X x) (Y x)) =
      mvfderiv (I := I) (fun y => mvfderiv (I := I) f y (Y y)) x (X x) -
        mvfderiv (I := I) f x (cov (fun y => Y y) x (X x)) := by
  rw [(hessianSec_nabla (I := I) cov hcov f hf) x X (Y x)]
  have heval := DifferentialGeometry.Tensor.Coordinates.nabla0SFun_one_eval_smooth_slots (I := I) cov X Y
    (duSec (I := I) f hf) x
  simpa only [nablaDuAt, duSec_apply, differential1FormFun_apply_eq_mvfderiv] using heval

theorem hessianSec_hasDerivAt
    [I.Boundaryless]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (f : Real → M → Real) (hfs : ∀ r, ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) (f r))
    (ft : M → Real) (hft : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) ft)
    {t : Real}
    (hf : ∀ y, ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun p : Real × M => f p.1 p.2) (t, y))
    (ht : ∀ y, HasDerivAt (fun r => f r y) (ft y) t)
    (x : M) (v w : TangentSpace I x) :
    HasDerivAt
      (fun r => hessianSec (I := I) cov hcov (f r) (hfs r) x (vec2 (I := I) v w))
      (hessianSec (I := I) cov hcov ft hft x (vec2 (I := I) v w)) t := by
  classical
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x w
  have hfirst (y : M) (z : TangentSpace I y) :
      HasDerivAt (fun r => mvfderiv (I := I) (f r) y z)
        (mvfderiv (I := I) ft y z) t :=
    mvfderiv_hasDerivAt_of_joint
      (fun r => (hfs r).mdifferentiable (by simp))
      (hft.mdifferentiable (by simp))
      (fun y => (hf y).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) ht y z
  have hsecond := mvfderiv_hasDerivAt_of_joint
    (I := I) (f := fun r y => mvfderiv (I := I) (f r) y (Y y))
    (ft := fun y => mvfderiv (I := I) ft y (Y y))
    (fun r => (dphi_apply_smooth (I := I) (f r) (hfs r) Y).mdifferentiable (by simp))
    ((dphi_apply_smooth (I := I) ft hft Y).mdifferentiable (by simp))
    (fun y => (contMDiffAt_partial_mvfderiv_apply_infty (I := I) (hf y) Y.contMDiff.contMDiffAt).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (fun y => hfirst y (Y y)) x (X x)
  have hsub := hsecond.sub (hfirst x (cov (fun y => Y y) x (X x)))
  have hvalue (u : M → Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u) :
      hessianSec (I := I) cov hcov u hu x (vec2 (I := I) v w) =
        mvfderiv (I := I) (fun y => mvfderiv (I := I) u y (Y y)) x (X x) -
          mvfderiv (I := I) u x (cov (fun y => Y y) x (X x)) := by
    rw [← hX, ← hY]
    exact hessianSec_eval_sections cov hcov u hu X Y x
  rw [← hvalue ft hft] at hsub
  exact hsub.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r => hvalue (f r) (hfs r))

end DifferentialGeometry.Geometry.Operator

end

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Operator

open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

theorem hessianSec_leviCivita_hasDerivAt
    (g : Real → SmoothRiemannianMetric I M)
    (h : Tensor0SField (𝕜 := Real) (I := I) (M := M) (n := ∞) 2) (t : Real)
    (hg : ∀ x v w, HasDerivAt (fun r => (g r).inner x v w) (h x (vec2 v w)) t)
    (hgs : ∀ (Y Z : ContMDiffSection I E ∞ (TangentSpace I)), ∀ x,
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 2
        (fun p : Real × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    (f : Real → M → Real) (hfs : ∀ r, ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) (f r))
    (ft : M → Real) (hft : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) ft)
    (hf : ∀ y, ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun p : Real × M => f p.1 p.2) (t, y))
    (ht : ∀ y, HasDerivAt (fun r => f r y) (ft y) t)
    (x : M) (slots : Fin 2 → TangentSpace I x) :
    HasDerivAt
      (fun r => hessianSec (I := I) (LeviCivita (g r))
        (leviCivita_contMDiffCovariantDerivativeLocally (g r)) (f r) (hfs r) x slots)
      ((hessianSec (I := I) (LeviCivita (g t))
          (leviCivita_contMDiffCovariantDerivativeLocally (g t)) ft hft x -
        bilinearCovectorComp (I := I) (leviCivitaVariation g t x)
          (duSec (I := I) (f t) (hfs t) x)) slots) t := by
  let cov := fun r => LeviCivita (I := I) (g r)
  let hcov := fun r => leviCivita_contMDiffCovariantDerivativeLocally (I := I) (g r)
  let A := fun r => CovariantDerivative.difference (cov r) (cov t) x
  have hdf : HasDerivAt (fun r => mvfderiv (I := I) (f r) x)
      (mvfderiv (I := I) ft x) t := by
    apply hasDerivAt_clm_apply.mpr
    intro v
    have hd := fixedBaseOnRegularity_of_timeDerivWithin
      (I := I) (timeSet := Set.univ) (regularSet := {t}) (u := Set.univ)
      (F := f) (Ft := fun _ => ft)
      (by simp) (by intro r hr; exact Filter.univ_mem)
      (by intro r hr y hy; rcases Set.mem_singleton_iff.mp hr with rfl
          exact (hf y).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
      (by intro r hr y hy; exact (hfs r).mdifferentiable (by simp) y)
      (by intro r hr y hy; exact hft.mdifferentiable (by simp) y)
      (by intro r hr y; rcases Set.mem_singleton_iff.mp hr with rfl
          exact (ht y).hasDerivWithinAt)
    exact (hd t (Set.mem_singleton t) x (Set.mem_univ x) v).hasDerivAt Filter.univ_mem
  have hA : HasDerivAt A (leviCivitaVariation g t x) t :=
    leviCivita_difference_hasDerivAt g h t hg hgs x
  have hA0 : A t (slots 1) (slots 0) = 0 := by
    obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (slots 1)
    rw [← hY]
    change (IsCovariantDerivativeOn.difference _ _ x) (Y x) (slots 0) = 0
    rw [IsCovariantDerivativeOn.difference_apply _ _ (Set.mem_univ x) Y.mdifferentiableAt]
    simp
  have hAeval := (hA.clm_apply (hasDerivAt_const t (slots 1))).clm_apply
    (hasDerivAt_const t (slots 0))
  simp only [ContinuousLinearMap.map_zero, add_zero] at hAeval
  have hcorrection := hdf.clm_apply hAeval
  simp only [hA0, ContinuousLinearMap.map_zero, zero_add] at hcorrection
  have hslots : slots = vec2 (I := I) (slots 0) (slots 1) := by
    funext a
    fin_cases a <;> rfl
  have hfixed := hessianSec_hasDerivAt (I := I) (cov t) (hcov t) f hfs ft hft
    hf ht x (slots 0) (slots 1)
  rw [← hslots] at hfixed
  have hresult := hfixed.sub hcorrection
  have hvalue (r : Real) :
      hessianSec (I := I) (cov r) (hcov r) (f r) (hfs r) x slots =
        hessianSec (I := I) (cov t) (hcov t) (f r) (hfs r) x slots -
          mvfderiv (I := I) (f r) x (A r (slots 1) (slots 0)) := by
    have heq := congrArg (fun T => T slots)
      (hess_sub_conn (I := I) (cov r) (cov t) (hcov r) (hcov t) (f r) (hfs r) x)
    change hessianSec (I := I) (cov r) (hcov r) (f r) (hfs r) x slots -
        hessianSec (I := I) (cov t) (hcov t) (f r) (hfs r) x slots =
      -(bilinearCovectorComp (I := I) (A r) (duSec (I := I) (f r) (hfs r) x) slots)
      at heq
    have hout :
        bilinearCovectorComp (I := I) (A r) (duSec (I := I) (f r) (hfs r) x) slots =
          mvfderiv (I := I) (f r) x (A r (slots 1) (slots 0)) := by
      rw [← Tensor0SSpace.eval_eq, bilinearCovectorComp_apply]
      exact differential1FormFun_apply_eq_mvfderiv (I := I) (f r) x _
    rw [hout] at heq
    linarith
  have hout :
      (bilinearCovectorComp (I := I) (leviCivitaVariation g t x)
        (duSec (I := I) (f t) (hfs t) x)) slots =
      mvfderiv (I := I) (f t) x (leviCivitaVariation g t x (slots 1) (slots 0)) := by
    rw [← Tensor0SSpace.eval_eq, bilinearCovectorComp_apply]
    exact differential1FormFun_apply_eq_mvfderiv (I := I) (f t) x _
  change HasDerivAt _
    (hessianSec (I := I) (cov t) (hcov t) ft hft x slots -
      bilinearCovectorComp (I := I) (leviCivitaVariation g t x)
        (duSec (I := I) (f t) (hfs t) x) slots) t
  rw [hout]
  exact hresult.congr_of_eventuallyEq (Filter.Eventually.of_forall hvalue)

end DifferentialGeometry.Geometry.Operator

end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Hessian/TimeDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Laplacian/TimeDerivative.lean ======
section


noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

theorem laplacian_leviCivita_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric I M)
    (h : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2) (t : ℝ)
    (hg : ∀ x v w, HasDerivAt (fun r => (g r).inner x v w) (h x (vec2 v w)) t)
    (hgs : ∀ (Y Z : ContMDiffSection I E ∞ (TangentSpace I)), ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    (f : ℝ → M → ℝ) (hfs : ∀ r, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f r))
    (ft : M → ℝ) (hft : ContMDiff I 𝓘(ℝ, ℝ) ∞ ft)
    (hf : ∀ y, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (t, y))
    (ht : ∀ y, HasDerivAt (fun r => f r y) (ft y) t) (x : M) :
    HasDerivAt (fun r => laplacian (LeviCivita (g r)) (g r) (f r) x)
      (laplacian (LeviCivita (g t)) (g t) ft x -
        inner0S (g t) x 2 (h x)
          (hessianSec (LeviCivita (g t))
            (leviCivita_contMDiffCovariantDerivativeLocally (g t)) (f t) (hfs t) x) -
        metricTracePair0SAt (g t)
          (bilinearCovectorComp (leviCivitaVariation g t x) (duSec (f t) (hfs t) x))) t := by
  let H := fun r => hessianSec (I := I) (LeviCivita (g r))
    (leviCivita_contMDiffCovariantDerivativeLocally (g r)) (f r) (hfs r) x
  let Ht := hessianSec (I := I) (LeviCivita (g t))
    (leviCivita_contMDiffCovariantDerivativeLocally (g t)) ft hft x
  let C := bilinearCovectorComp (I := I) (leviCivitaVariation g t x)
    (duSec (I := I) (f t) (hfs t) x)
  have hH := hessianSec_leviCivita_hasDerivAt g h t hg hgs f hfs ft hft hf ht x
  have hmain := hasDerivAt_metricTracePair0SAt (I := I) g (h x) H (Ht - C) (hg x) hH
  have heq (r : ℝ) : laplacian (LeviCivita (g r)) (g r) (f r) x =
      metricTracePair0SAt (g r) (H r) :=
    (scalarLap_smooth (LeviCivita (g r)) (leviCivita_contMDiffCovariantDerivativeLocally (g r))
      (g r) (leviCivitaConnectionOfMetric_isMetricCompatible (g r)) (f r) (hfs r)).eq_trace
  have htEq : laplacian (LeviCivita (g t)) (g t) ft x =
      metricTracePair0SAt (g t) Ht :=
    (scalarLap_smooth (LeviCivita (g t)) (leviCivita_contMDiffCovariantDerivativeLocally (g t))
      (g t) (leviCivitaConnectionOfMetric_isMetricCompatible (g t)) ft hft).eq_trace
  apply (hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).congr_deriv
  rw [metricTracePair0SAt_sub, ← htEq]
  dsimp only [H, C]
  ring

end DifferentialGeometry.Geometry.Operator

end

noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

theorem laplacian_leviCivita_hasDerivAt_of_ricci_deriv
    (g : ℝ → SmoothRiemannianMetric I M)
    (c t : ℝ)
    (hg : ∀ x v w, HasDerivAt (fun r => (g r).inner x v w) (c * metricRicci (g t) x (vec2 v w)) t)
    (hgs : ∀ (Y Z : ContMDiffSection I E ∞ (TangentSpace I)), ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    (f : ℝ → M → ℝ) (hfs : ∀ r, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f r))
    (ft : M → ℝ) (hft : ContMDiff I 𝓘(ℝ, ℝ) ∞ ft)
    (hf : ∀ y, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (t, y))
    (ht : ∀ y, HasDerivAt (fun r => f r y) (ft y) t) (x : M) :
    HasDerivAt (fun r => laplacian (LeviCivita (g r)) (g r) (f r) x)
      (laplacian (LeviCivita (g t)) (g t) ft x -
        c * inner0S (g t) x 2 (metricRicci (g t) x)
          (hessianSec (LeviCivita (g t))
            (leviCivita_contMDiffCovariantDerivativeLocally (g t)) (f t) (hfs t) x)) t := by
  let h : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2 := c • metricRicci (g t)
  have hd (y : M) (v w : TangentSpace I y) :
      HasDerivAt (fun r => (g r).inner y v w) (h y (vec2 v w)) t := by
    change HasDerivAt (fun r => (g r).inner y v w) (c * metricRicci (g t) y (vec2 v w)) t
    exact hg y v w
  have hl := laplacian_leviCivita_hasDerivAt g h t hd hgs f hfs ft hft hf ht x
  have hz := metricTracePair0SAt_connectionDifferenceOutput_leviCivitaVariation_eq_zero_of_ricci_deriv
    g c t hg hgs x (duSec (I := I) (f t) (hfs t) x)
  rw [hz, sub_zero] at hl
  change HasDerivAt _ (laplacian (LeviCivita (g t)) (g t) ft x -
    inner0S (g t) x 2 (c • metricRicci (g t) x) _) t at hl
  simpa only [_root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_left] using hl

end DifferentialGeometry.Geometry.Operator

end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Laplacian/TimeDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/Laplacian.lean ======
section


noncomputable section
open Bundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem reverseMetric_pair_contMDiffAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (T t : ℝ) (ht : T - t ∈ D.regular)
    (Y Z : ContMDiffSection I E ∞ (TangentSpace I)) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (S.base.metric (T - p.1)).inner p.2 (Y p.2) (Z p.2)) (t, x) := by
  have hp := hS.smoothMetric.pairSmoothAt (x := x) (D.regular_isOpen.mem_nhds ht) ![Y, Z]
  have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (T - p.1, p.2)) (t, x) :=
    (contMDiffAt_const.sub contMDiffAt_fst).prodMk contMDiffAt_snd
  exact hp.comp (t, x) hmap

end DifferentialGeometry.PDE.RicciFlow.Entropy

end

noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open Bundle Filter Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem revLaplacianPotential_time
    [I.Boundaryless] [T2Space M]
    {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r, r ∈ Dr.regular ∩ Set.Ioi (0 : ℝ) → ∀ x, 0 < u r x)
    {t : ℝ} (ht : t ∈ Dr.regular) (htpos : 0 < t)
    (hTt : T - t ∈ D.regular) (x : M) :
    let G := reverseFamily (flowG S) T
    let f := fun r => perelmanPotential (Module.finrank ℝ E) r (u r)
    let hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t) :=
      potential_slice Dr G (fun r x => -S.scalar (T - r) x) u
        (Module.finrank ℝ E) hu ht htpos (hpos t ⟨ht, htpos⟩)
    let ft := fun y => laplacianAt G t (f t) y -
      (G.metric t).inner y (gradientAt G t (f t) y) (gradientAt G t (f t) y) +
      S.scalar (T - t) y - (Module.finrank ℝ E : ℝ) / (2 * t)
    HasDerivAt (fun r => laplacianAt G r (f r) x)
      (laplacianAt G t ft x -
        2 * inner0S (G.metric t) x 2 (metricRicciAt (G.metric t) x)
          (hessianSec (metricCov (G.metric t)) (metricCov_smooth (G.metric t))
            (f t) hf x)) t := by
  classical
  dsimp only
  let G := reverseFamily (flowG S) T
  let f : ℝ → M → ℝ := fun r => perelmanPotential (Module.finrank ℝ E) r (u r)
  let U : Set ℝ := Dr.regular ∩ Ioi (0 : ℝ)
  have hU : IsOpen U := Dr.regular_isOpen.inter isOpen_Ioi
  have htU : t ∈ U := ⟨ht, htpos⟩
  have hfs (r : ℝ) (hr : r ∈ U) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f r) :=
    potential_slice Dr G (fun r x => -S.scalar (T - r) x) u
      (Module.finrank ℝ E) hu hr.1 hr.2 (hpos r hr)
  let ft : M → ℝ := fun y => laplacianAt G t (f t) y -
    (G.metric t).inner y (gradientAt G t (f t) y) (gradientAt G t (f t) y) +
    S.scalar (T - t) y - (Module.finrank ℝ E : ℝ) / (2 * t)
  have hft : ContMDiff I 𝓘(ℝ, ℝ) ∞ ft := by
    have hl : ContMDiff I 𝓘(ℝ, ℝ) ∞ (laplacianAt G t (f t)) :=
      contMDiff_laplacian_leviCivita (G.metric t) (hfs t htU)
    have hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => (G.metric t).inner y
        (gradientAt G t (f t) y) (gradientAt G t (f t) y)) := by
      exact normGradSqFun_contMDiff (G.metric t) (hfs t htU)
    have hR : ContMDiff I 𝓘(ℝ, ℝ) ∞ (S.scalar (T - t)) :=
      metricScalar_smooth (G.metric t)
    exact ((hl.sub hq).add hR).sub contMDiff_const
  have hf : ∀ y, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (t, y) := by
    intro y
    exact (potential_joint Dr G (fun r x => -S.scalar (T - r) x) u
      (Module.finrank ℝ E) hu hpos).contMDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨htU, mem_univ y⟩)
  have hd (y : M) : HasDerivAt (fun r => f r y) (ft y) t := by
    have h := potential_pde Dr G (fun r x => -S.scalar (T - r) x) u
      (Module.finrank ℝ E) hu ht htpos (hpos t htU) y
    simpa only [ft, f, gradientAt, sub_neg_eq_add] using h
  let F : ℝ → M → ℝ := fun r => if r ∈ U then f r else fun _ => 0
  have hFeq : F =ᶠ[𝓝 t] f := by
    filter_upwards [hU.mem_nhds htU] with r hr
    simp only [F, ite_eq_left hr]
  have hFs (r : ℝ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (F r) := by
    by_cases hr : r ∈ U
    · simpa only [F, ite_eq_left hr] using hfs r hr
    · simp only [F, ite_eq_right hr]
      exact contMDiff_const
  have hFj (y : M) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (t, y) := by
    apply (hf y).congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst : ContinuousAt (fun p : ℝ × M => p.1) (t, y)).eventually hFeq]
      with p hp
    exact congrFun hp p.2
  have hFd (y : M) : HasDerivAt (fun r => F r y) (ft y) t :=
    (hd y).congr_of_eventuallyEq (hFeq.mono fun r hr => congrFun hr y)
  have hg (y : M) (v w : TangentSpace I y) :
      HasDerivAt (fun r => (G.metric r).inner y v w)
        (2 * metricRicci (G.metric t) y (vec2 v w)) t := by
    have hsub : HasDerivAt (fun r : ℝ => T - r) (-1) t := by
      have h := (hasDerivAt_const (x := t) (c := T)).sub (hasDerivAt_id (x := t))
      have hfun : (fun _ : ℝ => T) - id = fun r : ℝ => T - r := by
        funext r
        rfl
      rw [hfun] at h
      simpa only [zero_sub] using h
    have h := (metricDerivAt S hS ⟨T - t, hTt⟩ y v w).comp t hsub
    have he : ((-2 : ℝ) * S.ricciAt (T - t) y (vec2 v w)) * (-1) =
        2 * metricRicci (G.metric t) y (vec2 v w) := by
      change ((-2 : ℝ) * S.ricciAt (T - t) y (vec2 v w)) * (-1) =
        2 * S.ricciAt (T - t) y (vec2 v w)
      ring
    exact h.congr_deriv he
  have hgs (Y Z : ContMDiffSection I E ∞ (TangentSpace I)) (y : M) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (G.metric p.1).inner p.2 (Y p.2) (Z p.2)) (t, y) :=
    (reverseMetric_pair_contMDiffAt S hS T t hTt Y Z y).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hmain := laplacian_leviCivita_hasDerivAt_of_ricci_deriv
    G.metric 2 t hg hgs F hFs ft hft hFj hFd x
  have heq : (fun r => laplacianAt G r (f r) x) =ᶠ[𝓝 t]
      (fun r => laplacian (LeviCivita (G.metric r)) (G.metric r) (F r) x) := by
    filter_upwards [hFeq] with r hr
    rw [hr]
    rfl
  have hres := hmain.congr_of_eventuallyEq heq
  have hsimp := hres
  simp only [F, ite_eq_left htU, metricRicci_apply] at hsimp
  have hh : hessianSec (LeviCivita (G.metric t))
      (leviCivita_contMDiffCovariantDerivativeLocally (G.metric t)) (f t) (hfs t htU) x =
      hessianSec (metricCov (G.metric t)) (metricCov_smooth (G.metric t))
        (f t) (hfs t htU) x := rfl
  rw [hh] at hsimp
  exact hsimp

end DifferentialGeometry.PDE.RicciFlow.Entropy

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/Laplacian.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/PerelmanV.lean ======
section


set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem laplacian_smooth_linear_combination
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (t : ℝ)
    (a b c d : ℝ) (f h k : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k) (x : M) :
    laplacianAt G t (fun y => a * f y + b * h y + c * k y + d) x =
      a * laplacianAt G t f x + b * laplacianAt G t h x + c * laplacianAt G t k x := by
  let fd := hf.mdifferentiable (by simp)
  let hd := hh.mdifferentiable (by simp)
  let kd := hk.mdifferentiable (by simp)
  have hfa : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => a * f y) := contMDiff_const.mul hf
  have hhb : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => b * h y) := contMDiff_const.mul hh
  have hkc : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => c * k y) := contMDiff_const.mul hk
  unfold laplacianAt
  rw [show (fun y => a * f y + b * h y + c * k y + d) =
      (fun y => d + (a * f y + b * h y + c * k y)) by funext y; ring]
  rw [laplacian_add_const (G.connection t) (G.metric t) d
    (f := fun y => a * f y + b * h y + c * k y)
    (Filter.Eventually.of_forall (((hfa.add hhb).add hkc).mdifferentiable (by simp)))
    (gradientFun_mdiffAt (G.metric t) ((hfa.add hhb).add hkc) x)]
  rw [laplacian_add_at (G.connection t) (G.metric t)
    (f := fun y => a * f y + b * h y) (h := fun y => c * k y)
    (Filter.Eventually.of_forall ((hfa.add hhb).mdifferentiable (by simp)))
    (Filter.Eventually.of_forall (hkc.mdifferentiable (by simp)))
    (gradientFun_mdiffAt (G.metric t) (hfa.add hhb) x)
    (gradientFun_mdiffAt (G.metric t) hkc x)]
  rw [laplacian_add_at (G.connection t) (G.metric t)
    (f := fun y => a * f y) (h := fun y => b * h y)
    (Filter.Eventually.of_forall (hfa.mdifferentiable (by simp)))
    (Filter.Eventually.of_forall (hhb.mdifferentiable (by simp)))
    (gradientFun_mdiffAt (G.metric t) hfa x)
    (gradientFun_mdiffAt (G.metric t) hhb x)]
  change laplacian (G.connection t) (G.metric t) (a • f) x +
    laplacian (G.connection t) (G.metric t) (b • h) x +
    laplacian (G.connection t) (G.metric t) (c • k) x = _
  rw [laplacian_const_smul (G.connection t) (G.metric t) a fd
    (gradientFun_mdiffAt (G.metric t) hf x),
    laplacian_const_smul (G.connection t) (G.metric t) b hd
    (gradientFun_mdiffAt (G.metric t) hh x),
    laplacian_const_smul (G.connection t) (G.metric t) c kd
    (gradientFun_mdiffAt (G.metric t) hk x)]

private theorem gradient_smooth_linear_combination
    (g : SmoothRiemannianMetric I M) (a b c d : ℝ) (f h k : M → ℝ) {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x)
    (hk : MDifferentiableAt I 𝓘(ℝ, ℝ) k x) :
    gradientFun g (fun y => a * f y + b * h y + c * k y + d) x =
      a • gradientFun g f x + b • gradientFun g h x + c • gradientFun g k x := by
  have hfa : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => a * f y) x :=
    mdifferentiableAt_const.mul hf
  have hhb : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => b * h y) x :=
    mdifferentiableAt_const.mul hh
  have hkc : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => c * k y) x :=
    mdifferentiableAt_const.mul hk
  rw [gradientFun_add g (f := fun y => a * f y + b * h y + c * k y)
    (h := fun _ => d) (((hfa.add hhb).add hkc)) mdifferentiableAt_const,
    gradientFun_const, add_zero]
  rw [gradientFun_add g (f := fun y => a * f y + b * h y)
    (h := fun y => c * k y) (hfa.add hhb) hkc,
    gradientFun_add g (f := fun y => a * f y) (h := fun y => b * h y) hfa hhb]
  change gradientFun g (a • f) x + gradientFun g (b • h) x + gradientFun g (c • k) x = _
  rw [gradientFun_const_smul g a hf, gradientFun_const_smul g b hh,
    gradientFun_const_smul g c hk]

def perelmanV
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (R u : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  let f := perelmanPotential (Module.finrank ℝ E) t (u t)
  (t * (2 * laplacianAt G t f x -
    (G.metric t).inner x (gradientAt G t f x) (gradientAt G t f x) + R t x) +
      f x - (Module.finrank ℝ E : ℝ)) * u t x

theorem perelman_v_evolution
    [I.Boundaryless] [T2Space M]
    {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r, r ∈ Dr.regular ∩ Set.Ioi (0 : ℝ) → ∀ x, 0 < u r x)
    {t : ℝ} (ht : t ∈ Dr.regular) (htpos : 0 < t)
    (hTt : T - t ∈ D.regular) (x : M) :
    let G := reverseFamily (flowG S) T
    let f := perelmanPotential (Module.finrank ℝ E) t (u t)
    let hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f :=
      potential_slice Dr G (fun r x => -S.scalar (T - r) x) u
        (Module.finrank ℝ E) hu ht htpos (hpos t ⟨ht, htpos⟩)
    let v := perelmanV G (fun r => S.scalar (T - r)) u
    HasDerivAt (fun r => v r x)
      (laplacianAt G t (v t) x - S.scalar (T - t) x * v t x -
        2 * t * normSq0S (G.metric t) x 2
          (metricRicciAt (G.metric t) x +
            hessianSec (metricCov (G.metric t)) (metricCov_smooth (G.metric t)) f hf x -
            (1 / (2 * t)) • metricTensor0S (G.metric t) x) * u t x) t := by
  classical
  dsimp only
  let G := reverseFamily (flowG S) T
  let n : ℝ := Module.finrank ℝ E
  let f := fun r => perelmanPotential (Module.finrank ℝ E) r (u r)
  let g := G.metric t
  let R := fun r => S.scalar (T - r)
  let q := fun r y => (G.metric r).inner y
    (gradientFun (G.metric r) (f r) y) (gradientFun (G.metric r) (f r) y)
  let L := fun r y => laplacianAt G r (f r) y
  let B := fun r y => 2 * L r y - q r y + R r y
  let A := fun r y => r * B r y + f r y - n
  let ft := fun y => L t y - q t y + R t y - n / (2 * t)
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t) :=
    potential_slice Dr G (fun r y => -R r y) u (Module.finrank ℝ E)
      hu ht htpos (hpos t ⟨ht, htpos⟩)
  have hconn : G.connection t = LeviCivita g := rfl
  have hLf : L t = ΔG g ⟨f t, hf⟩ := by
    funext y
    exact laplacianAt_eq_delta G t hf hconn y
  have hLs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (L t) := by
    rw [hLf]
    exact Δ_g_contMDiff g ⟨f t, hf⟩
  have hqf : q t = normGradSqFun g (f t) := by
    funext y
    simp only [q, g, normGradSqFun_def, gradient_eq_gradFun]
  have hqs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (q t) := by
    rw [hqf]
    exact normGradSqFun_contMDiff g hf
  have hRs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (R t) := metricScalar_smooth g
  have hBs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (B t) :=
    (contMDiff_const.mul hLs |>.sub hqs).add hRs
  have hAs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (A t) :=
    (contMDiff_const.mul hBs |>.add hf).sub contMDiff_const
  have hfts : ContMDiff I 𝓘(ℝ, ℝ) ∞ ft :=
    (hLs.sub hqs |>.add hRs).sub contMDiff_const
  have hfT : HasDerivAt (fun r => f r x) (ft x) t := by
    convert potential_pde Dr G (fun r y => -R r y) u
      (Module.finrank ℝ E) hu ht htpos (hpos t ⟨ht, htpos⟩) x using 1
    simp only [f, ft, q, L, n, sub_neg_eq_add]
  have hLT := revLaplacianPotential_time S hS T u hu hpos ht htpos hTt x
  change HasDerivAt (fun r => L r x)
    (laplacianAt G t ft x - 2 * inner0S g x 2 (metricRicciAt g x)
      (hessianSec (metricCov g) (metricCov_smooth g) (f t) hf x)) t at hLT
  have hqT := revGradSq_time S hS T (fun r y => -R r y) u
    (Module.finrank ℝ E) hu hpos ht htpos hTt x
  simp only [sub_neg_eq_add] at hqT
  change HasDerivAt (fun r => q r x)
    (-2 * metricRicciAt g x (vec2 (gradientFun g (f t) x) (gradientFun g (f t) x)) +
      2 * g.inner x (gradientFun g ft x) (gradientFun g (f t) x)) t at hqT
  have hRT := revScalar_time S hS T t hTt x
  change HasDerivAt (fun r => R r x)
    (-(laplacianAt G t (R t) x + 2 * normSq0S g x 2 (metricRicciAt g x))) t at hRT
  have hAT := (((hasDerivAt_id t).mul (((hLT.const_mul 2).sub hqT).add hRT)).add hfT).sub_const n
  change HasDerivAt (fun r => A r x) _ t at hAT
  have hLapFt : laplacianAt G t ft x =
      laplacianAt G t (L t) x - laplacianAt G t (q t) x + laplacianAt G t (R t) x := by
    simpa only [ft, one_mul, neg_one_mul, sub_eq_add_neg, neg_div] using
      laplacian_smooth_linear_combination G t 1 (-1) 1 (-n / (2 * t))
        (L t) (q t) (R t) hLs hqs hRs x
  have hGradFt : gradientFun g ft x =
      gradientFun g (L t) x - gradientFun g (q t) x + gradientFun g (R t) x := by
    simpa only [ft, one_mul, neg_one_mul, one_smul, neg_one_smul, sub_eq_add_neg,
      neg_div] using gradient_smooth_linear_combination g 1 (-1) 1 (-n / (2 * t))
        (L t) (q t) (R t) (hLs.mdifferentiable (by simp) x)
          (hqs.mdifferentiable (by simp) x) (hRs.mdifferentiable (by simp) x)
  have hLapB : laplacianAt G t (B t) x =
      2 * laplacianAt G t (L t) x - laplacianAt G t (q t) x + laplacianAt G t (R t) x := by
    simpa only [B, one_mul, neg_one_mul, add_zero, sub_eq_add_neg] using
      laplacian_smooth_linear_combination G t 2 (-1) 1 0
        (L t) (q t) (R t) hLs hqs hRs x
  have hGradB : gradientFun g (B t) x =
      (2 : ℝ) • gradientFun g (L t) x - gradientFun g (q t) x + gradientFun g (R t) x := by
    simpa only [B, one_mul, neg_one_mul, one_smul, neg_one_smul, add_zero, sub_eq_add_neg]
      using gradient_smooth_linear_combination g 2 (-1) 1 0
        (L t) (q t) (R t) (hLs.mdifferentiable (by simp) x)
          (hqs.mdifferentiable (by simp) x) (hRs.mdifferentiable (by simp) x)
  have hLapA : laplacianAt G t (A t) x = t * laplacianAt G t (B t) x + L t x := by
    simpa only [A, L, one_mul, zero_mul, add_zero, sub_eq_add_neg] using
      laplacian_smooth_linear_combination G t t 1 0 (-n)
        (B t) (f t) (R t) hBs hf hRs x
  have hGradA : gradientFun g (A t) x =
      t • gradientFun g (B t) x + gradientFun g (f t) x := by
    simpa only [A, one_mul, zero_mul, add_zero, one_smul, zero_smul, sub_eq_add_neg]
      using gradient_smooth_linear_combination g t 1 0 (-n)
        (B t) (f t) (R t) (hBs.mdifferentiable (by simp) x)
          (hf.mdifferentiable (by simp) x) (hRs.mdifferentiable (by simp) x)
  have hBochner := laplacian_gradient_norm_sq_eq g hf x
  have hqnative : (fun y => g.inner y (gradientFun g (f t) y) (gradientFun g (f t) y)) = q t := rfl
  have hLnative : (fun y => laplacian (metricCov g) g (f t) y) = L t := rfl
  rw [hqnative, hLnative] at hBochner
  change laplacianAt G t (q t) x = _ at hBochner
  have hTraceH : metricTracePair0SAt g
      (hessianSec (metricCov g) (metricCov_smooth g) (f t) hf x) = L t x := by
    exact (scalarLap_smooth (metricCov g) (metricCov_smooth g) g
      (leviCivitaConnectionOfMetric_isMetricCompatible g) (f t) hf).eq_trace.symm
  have hTraceR : metricTracePair0SAt g (metricRicciAt g x) = R t x := rfl
  let Hf := hessianSec (metricCov g) (metricCov_smooth g) (f t) hf x
  let Rc := metricRicciAt g x
  have hSq := normSq0S_sub_smul_metricTensor0S g x (Rc + Hf) (1 / (2 * t))
  rw [_root_.DifferentialGeometry.Tensor0SBundle.normSq0S_add, metricTracePair0SAt_add, hTraceR, hTraceH] at hSq
  have hDrift : deriv (fun r => A r x) t - laplacianAt G t (A t) x +
      2 * g.inner x (gradientFun g (f t) x) (gradientFun g (A t) x) =
      -2 * t * normSq0S g x 2 (Rc + Hf - (1 / (2 * t)) • metricTensor0S g x) := by
    rw [hAT.deriv, hLapA, hLapB, hLapFt, hGradA, hGradB, hGradFt, hBochner, hSq]
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_eq_mul]
    rw [g.symm x (gradientFun g (L t) x) (gradientFun g (f t) x),
      g.symm x (gradientFun g (q t) x) (gradientFun g (f t) x),
      g.symm x (gradientFun g (R t) x) (gradientFun g (f t) x)]
    dsimp only [B, ft, q, Hf, Rc, n, g, id, Pi.add_apply, Pi.sub_apply]
    field_simp [htpos.ne']
    ring
  have hus := hu.sliceSmooth t (Dr.regular_subset ht)
  have huT : HasDerivAt (fun r => u r x) (laplacianAt G t (u t) x - R t x * u t x) t := by
    convert hu.equation t ht x using 1
    change _ = _ + (-R t x) * u t x
    ring
  have hProduct := conjugate_heat_mul_eq_potential_drift G R A u
    (Module.finrank ℝ E) htpos x hAT.differentiableAt huT
    ((hAs x).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) ((hus x).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) (hpos t ⟨ht, htpos⟩ x)
  change deriv (fun r => A r x * u r x) t -
      laplacianAt G t (fun y => A t y * u t y) x + R t x * (A t x * u t x) =
      u t x * (deriv (fun r => A r x) t - laplacianAt G t (A t) x +
        2 * g.inner x (gradientFun g (f t) x) (gradientFun g (A t) x)) at hProduct
  rw [hDrift] at hProduct
  have hVT := hAT.mul huT
  apply hVT.congr_deriv
  rw [← hVT.deriv]
  change deriv (fun r => A r x * u r x) t =
    laplacianAt G t (fun y => A t y * u t y) x - R t x * (A t x * u t x) -
      2 * t * normSq0S g x 2 (Rc + Hf - (1 / (2 * t)) • metricTensor0S g x) * u t x
  linarith

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/PerelmanV.lean ======
