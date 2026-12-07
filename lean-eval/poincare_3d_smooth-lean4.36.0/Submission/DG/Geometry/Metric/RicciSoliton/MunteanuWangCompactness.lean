-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/WeightedTensorMinimum.lean, DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Sublevel.lean, DifferentialGeometry/Analysis/ODE/GradientFlow.lean, DifferentialGeometry/Geometry/Comparison/Volume/InfiniteVolume.lean, DifferentialGeometry/Geometry/Metric/QuadraticBounds/Compact.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/Reciprocal.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/PotentialIntegralCurve.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/MunteanuWang.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/MunteanuWangCompactness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.Tensor.FirstNull.Basic
import Submission.DG.Geometry.Operator.WeightedLaplacian
import Submission.DG.Geometry.Metric.QuadraticBounds.Unit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Submission.DG.Analysis.Calculus.Cutoff.Profile
import Submission.DG.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
import Submission.DG.Geometry.Operator.Laplacian.Basic
import Submission.DG.Analysis.ODE.Flow.CompactSupport
import Submission.DG.Geometry.Operator.Scalar.Calculus
import Submission.DG.Geometry.Comparison.HopfRinow.Proper
import Submission.DG.Geometry.Comparison.Volume.Segment.Ball.EuclideanUpper
import Submission.DG.Analysis.Integration.Measure.Riemannian.Properties
import Submission.DG.Geometry.Metric.RicciSoliton.Normalized
import Submission.DG.Geometry.Operator.Laplacian.LeviCivitaIdentification
import Submission.DG.Geometry.Metric.RicciSoliton.Identities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Submission.DG.Geometry.Metric.RicciSoliton.PotentialGrowth
import Submission.DG.Geometry.Metric.RicciSoliton.ScalarRigidity
import Submission.DG.Geometry.Metric.RicciSoliton.WeightedRicci
import Submission.DG.Geometry.Comparison.BonnetMyers.SectionalRicci

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WeightedTensorMinimum.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem weightedRoughLaplacian0S_quad_nonnegative_at_unit_global_min
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (x : M) (v : TangentSpace I x)
    (hvunit : g.inner x v v = 1)
    (hsym : ∀ y : M, ∀ u w : TangentSpace I y,
      A y (vec2 (I := I) u w) = A y (vec2 (I := I) w u))
    (hmin : ∀ y : M, ∀ w : TangentSpace I y,
      g.inner y w w = 1 →
        quad02 (I := I) (M := M) (A x) v ≤
          quad02 (I := I) (M := M) (A y) w) :
    0 ≤ quad02 (I := I) (M := M)
      (weightedRoughLaplacian0S (I := I) g f A x) v := by
  classical
  let κ : Real := quad02 (I := I) (M := M) (A x) v
  let metric := metricTensorField (I := I) g
  let B := A - κ • metric
  have hBpsd : ∀ y : M, ∀ w : TangentSpace I y,
      0 ≤ quad02 (I := I) (M := M) (B y) w := by
    intro y w
    by_cases hw : w = 0
    · subst hw
      have hzero : quad02 (I := I) (M := M) (B y) (0 : TangentSpace I y) = 0 := by
        with_unfolding_all exact (B y).map_coord_zero (0 : Fin 2) rfl
      rw [hzero]
    · have hrpos : 0 < g.inner y w w := g.pos y w hw
      let r : Real := Real.sqrt (g.inner y w w)
      have hrpos' : 0 < r := Real.sqrt_pos.mpr hrpos
      have hrne : r ≠ 0 := ne_of_gt hrpos'
      have hrr : r * r = g.inner y w w := by
        simpa [r, sq] using Real.sq_sqrt hrpos.le
      set u : TangentSpace I y := r⁻¹ • w with hu_def
      have huunit : g.inner y u u = 1 := by
        rw [hu_def, metric_smul2]
        field_simp [hrne]
        linarith [hrr]
      have hκu : κ ≤ quad02 (I := I) (M := M) (A y) u :=
        hmin y u huunit
      have hwu : r • u = w := by
        simp [hu_def, hrne]
      have hAw : quad02 (I := I) (M := M) (A y) w =
          r * r * quad02 (I := I) (M := M) (A y) u := by
        rw [← hwu, tensor02_smul2]
      have hmul := mul_le_mul_of_nonneg_right hκu
        (by positivity : (0 : Real) ≤ r * r)
      change 0 ≤
        quad02 (I := I) (M := M) (A y) w - κ * g.inner y w w
      rw [hAw, ← hrr]
      nlinarith
  have hBnull : quad02 (I := I) (M := M) (B x) v = 0 := by
    change quad02 (I := I) (M := M) (A x) v - κ * g.inner x v v = 0
    rw [hvunit]
    simp [κ]
  have hBsym : ∀ y : M, ∀ u w : TangentSpace I y,
      eval02 (I := I) (M := M) (B y) u w =
        eval02 (I := I) (M := M) (B y) w u := by
    intro y u w
    change A y (vec2 (I := I) u w) - κ * g.inner y u w =
      A y (vec2 (I := I) w u) - κ * g.inner y w u
    rw [hsym y u w, g.symm y u w]
  have hkerL : ∀ w : TangentSpace I x,
      B x (vec2 (I := I) v w) = 0 := by
    intro w
    change eval02 (I := I) (M := M) (B x) v w = 0
    exact psd_null_left (I := I) (M := M) (B x) (hBsym x)
      (hBpsd x) hBnull w
  have hkerR : ∀ w : TangentSpace I x,
      B x (vec2 (I := I) w v) = 0 := by
    intro w
    change eval02 (I := I) (M := M) (B x) w v = 0
    exact psd_null_right (I := I) (M := M) (B x) (hBsym x)
      (hBpsd x) hBnull w
  let cov := LeviCivita (I := I) g
  let hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞ := by
    simpa [cov, LeviCivita] using
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g)
  have hmc : IsMetricCompatible (I := I) cov g := by
    simpa [cov, LeviCivita] using
      (leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g)
  obtain ⟨V, hV, hcovV⟩ :=
    TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x v
  let phi : M → Real := fun y => B y (vec2 (I := I) (V y) (V y))
  have hphi : ContMDiff I 𝓘(Real, Real) ∞ phi := by
    let Slots : Fin 2 →
        ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := fun _ => V
    have hraw := TensorMultilinear.contMDiff_tensor0SField_apply
      (I := I) (M := M) B Slots
    simpa [phi, Slots, PDE.RicciFlow.vec2_self_eq_const] using hraw
  have hphix : phi x = 0 := by
    simpa [phi, hV, quad02, PDE.RicciFlow.vec2_self_eq_const] using hBnull
  have hlocalmin : IsLocalMin phi x := by
    refine Filter.Eventually.of_forall ?_
    intro y
    rw [hphix]
    simpa [phi, quad02, PDE.RicciFlow.vec2_self_eq_const] using hBpsd y (V y)
  let du : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := ∞) 1 := duSec (I := I) phi hphi
  let Hess : (y : M) →
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y :=
    fun y => hessianSec (I := I) cov hcov phi hphi y
  let nablaB := totalNabla0S (I := I) 2 cov B
    (totalNabla0S_regularity (I := I) 2 cov hcov B)
  let nabla2B := totalNabla0S (I := I) 3 cov nablaB
    (totalNabla0S_regularity (I := I) 3 cov hcov nablaB)
  have hreal1 : TotalNabla0SRealizes (I := I) 2 cov B nablaB :=
    totalNabla0S_realizes (I := I) 2 cov B _
  have hreal2 : TotalNabla0SRealizes (I := I) 3 cov nablaB nabla2B :=
    totalNabla0S_realizes (I := I) 3 cov nablaB _
  have hdu : DuFieldRealizes (I := I) phi du := by
    simpa [du] using duSec_realizes (I := I) phi hphi
  have hHess : HessianRealizesNablaDuAt (I := I) cov du Hess x := by
    simpa [du, Hess] using hessianSec_realizesAt (I := I) cov hcov phi hphi x
  have hlap : ScalarLaplacianRealizesTraceAt (I := I) cov g phi (Hess x) := by
    simpa [Hess] using scalarLap_smooth (I := I) cov hcov g hmc phi hphi
  have hAreg : ∀ Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _),
      ContMDiffAt I (I.prod 𝓘(Real, E)) 1
        (fun p : M =>
          (⟨p, ((cov (fun q : M => V q) p) (Y p))⟩ :
            TotalSpace E (TangentSpace I : M → Type _))) x := by
    intro Y
    simpa using CovariantDerivative.smoothSections_cov_contMDiffAt_one
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) cov
      (by
        simpa [cov, LeviCivita] using
          (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally_one
            (I := I) (M := M) g)) Y V x
  have hslots : ∀ U W : TangentSpace I x,
      nabla2B x (metricTraceInput (I := I) U W (vec2 (I := I) v v)) =
        Hess x (vec2 (I := I) U W) :=
    PDE.RicciFlow.nabla2Eval_hess_slots (I := I) (M := M) hreal1 hreal2 V hV
      hcovV hkerL hkerR hdu hHess hAreg
  have hlap_nonneg : 0 ≤ laplacian (I := I) cov g phi x := by
    exact laplacian_nonneg_at_spatial_min_of_metricCompatible
      (I := I) cov g hmc hlocalmin
      (hphi.contMDiffAt.mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun y =>
        hphi.contMDiffAt.mdifferentiableAt (by simp))
      (gradientFun_mdiffAt (I := I) g hphi x)
  have htrace : 0 ≤ metricTraceFirstTwo0SAt (I := I) g (nabla2B x)
      (vec2 (I := I) v v) := by
    rw [lapTrace_of_slots (I := I) cov g phi (nabla2B x)
      (vec2 (I := I) v v) (Hess x) hlap hslots]
    exact hlap_nonneg
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x
      (gradFun (I := I) g f x)
  have hphideriv : mvfderiv (I := I) phi x (X x) = 0 := by
    have hzero := mfderiv_eq_zero_at_spatial_min (I := I) hlocalmin
      (hphi.contMDiffAt.mdifferentiableAt (by simp))
    rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv, hzero]
    rfl
  have hdrift : nablaB x
      (Fin.cons (gradFun (I := I) g f x) (vec2 (I := I) v v)) = 0 := by
    have hz := PDE.RicciFlow.nablaEval_zero (I := I) (M := M) hreal1 X
      (fun _ : Fin 2 => V) (fun _ => hV)
      (by simpa [phi, PDE.RicciFlow.vec2_self_eq_const] using hphideriv)
      (fun _ => hcovV X)
    simpa [hX, phi, PDE.RicciFlow.vec2_self_eq_const] using hz
  have hweightedB : 0 ≤ quad02 (I := I) (M := M)
      (weightedRoughLaplacian0S (I := I) g f B x) v := by
    rw [weightedRoughLaplacian0S]
    unfold quad02
    rw [Tensor0SSpace.sub_apply, roughLap0STensor_apply,
      tensor0S_curry_apply_cons]
    rw [show (fun _ : Fin 2 => v) = vec2 (I := I) v v by
      exact (PDE.RicciFlow.vec2_self_eq_const (I := I) (M := M) v).symm]
    change 0 ≤ metricTraceFirstTwo0SAt (I := I) g (nabla2B x)
        (vec2 (I := I) v v) -
      nablaB x (Fin.cons (gradFun (I := I) g f x) (vec2 (I := I) v v))
    rw [hdrift, sub_zero]
    exact htrace
  rw [weightedRoughLaplacian0S_sub_const_smul_metric
    (I := I) g f A κ x] at hweightedB
  exact hweightedB

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WeightedTensorMinimum.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Sublevel.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_laplacian_nonneg_on_lt_sublevel_of_compact
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (t : Real)
    (hcompact : IsCompact {x : M | f x ≤ t}) :
    0 ≤ ∫ x in {x : M | f x < t},
      ΔG (I := I) g f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  let mu : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  let K : Set M := {x : M | f x ≤ t}
  let U : Set M := {x : M | f x < t}
  let a : Nat → Real := fun n => n + 1
  let u : Nat → M → Real := fun n x => 2 + a n * (f x - t)
  let chi : Nat → M → Real := fun n x => CutoffProfile.value (u n x)
  have ha_pos (n : Nat) : 0 < a n := by
    dsimp only [a]
    positivity
  have hu_smooth (n : Nat) : ContMDiff I 𝓘(Real) ∞ (u n) := by
    dsimp only [u, a]
    exact contMDiff_const.add
      (contMDiff_const.mul (f.contMDiff.sub contMDiff_const))
  have hchi_smooth (n : Nat) : ContMDiff I 𝓘(Real) ∞ (chi n) := by
    exact CutoffProfile.contDiff.comp_contMDiff (hu_smooth n)
  have hchi_range (n : Nat) (x : M) : chi n x ∈ Set.Icc (0 : Real) 1 :=
    CutoffProfile.mem_Icc _
  have hchi_zero (n : Nat) {x : M} (hx : t ≤ f x) : chi n x = 0 := by
    apply CutoffProfile.zero_of_two_le
    dsimp only [chi, u]
    nlinarith [ha_pos n]
  have hchi_support (n : Nat) : Function.support (chi n) ⊆ U := by
    intro x hx
    change f x < t
    by_contra hnot
    exact hx (hchi_zero n (le_of_not_gt hnot))
  have hchi_cs (n : Nat) : HasCompactSupport (chi n) := by
    refine HasCompactSupport.of_support_subset_isCompact hcompact ?_
    intro x hx
    have hxU := hchi_support n hx
    change f x < t at hxU
    exact hxU.le
  let X : Nat → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun n =>
    smoothSmul (I := I) (chi n) (hchi_smooth n) (gradG (I := I) g f)
  have hX_cs (n : Nat) : HasCompactSupport (X n) := by
    refine HasCompactSupport.of_support_subset_isCompact (hchi_cs n : IsCompact (tsupport (chi n))) ?_
    intro x hx
    apply subset_tsupport
    intro hzero
    apply hx
    change chi n x • gradFun (I := I) g f x = 0
    rw [hzero, zero_smul]
  have hgrad_chi (n : Nat) (x : M) :
      gradFun (I := I) g (chi n) x =
        (deriv CutoffProfile.value (u n x) * a n) •
          gradFun (I := I) g f x := by
    let affine : Real → Real := fun s => 2 + a n * (s - t)
    let profile : Real → Real := fun s => CutoffProfile.value (affine s)
    have haffine : HasDerivAt affine (a n) (f x) := by
      have h := (hasDerivAt_const (f x) (2 : Real)).add
        ((hasDerivAt_const (f x) (a n)).mul
          ((hasDerivAt_id (f x)).sub_const t))
      exact (h.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    have hvalue : HasDerivAt CutoffProfile.value
        (deriv CutoffProfile.value (affine (f x))) (affine (f x)) :=
      (CutoffProfile.contDiff.differentiable (by simp) _).hasDerivAt
    have hprofile : HasDerivAt profile
        (deriv CutoffProfile.value (affine (f x)) * a n) (f x) := by
      exact (hvalue.comp (f x) haffine).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    have hgradient := gradFun_comp (I := I) g hprofile.differentiableAt
      (f.contMDiff.mdifferentiable (by simp) x)
    have hfun : chi n = fun y => profile (f y) := by
      rfl
    rw [hfun]
    simpa only [profile, affine, u, hprofile.deriv] using hgradient
  have haction_nonpos (n : Nat) (x : M) :
      tangentSectionAction (I := I) (gradG (I := I) g f) (chi n) x ≤ 0 := by
    rw [tangentSectionAction_def]
    rw [grad_g_apply]
    rw [← inner_gradFun_right (I := I) g (chi n) x (gradFun (I := I) g f x)]
    rw [hgrad_chi]
    rw [map_smul, smul_eq_mul]
    have hnorm : 0 ≤ g.inner x (gradFun (I := I) g f x)
        (gradFun (I := I) g f x) := by
      let v : TangentSpace I x := gradFun (I := I) g f x
      change 0 ≤ g.inner x v v
      by_cases hv : v = 0
      · rw [hv]
        simp
      · exact (g.pos x v hv).le
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (CutoffProfile.deriv_nonpos _) (ha_pos n).le)
      hnorm
  have hweighted_nonneg (n : Nat) :
      0 ≤ ∫ x, chi n x * ΔG (I := I) g f x ∂mu := by
    have hdiv := integral_divergence_eq_zero_of_hasCompactSupport
      (I := I) g (X n) (hX_cs n)
    have hpoint (x : M) :
        divergenceG (I := I) g (X n) x =
          chi n x * ΔG (I := I) g f x +
            tangentSectionAction (I := I) (gradG (I := I) g f) (chi n) x := by
      exact divergence_g_smoothSmul (I := I) g (chi n) (hchi_smooth n)
        (gradG (I := I) g f) x
    have hmul_cont : Continuous (fun x : M => chi n x * ΔG (I := I) g f x) :=
      (hchi_smooth n).continuous.mul (Δ_g_contMDiff (I := I) g f).continuous
    have hmul_cs : HasCompactSupport (fun x : M => chi n x * ΔG (I := I) g f x) :=
      (hchi_cs n).mul_right
    have hact_cont : Continuous
        (tangentSectionAction (I := I) (gradG (I := I) g f) (chi n)) :=
      (tangentSectionAction_contMDiff (I := I) (gradG (I := I) g f)
        (hchi_smooth n)).continuous
    have hact_cs : HasCompactSupport
        (tangentSectionAction (I := I) (gradG (I := I) g f) (chi n)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hchi_cs n : IsCompact (tsupport (chi n))) ?_
      intro x hx
      by_contra hxnot
      apply hx
      have heq : chi n =ᶠ[𝓝 x] fun _ : M => (0 : Real) := by
        filter_upwards [(isClosed_tsupport (chi n)).isOpen_compl.mem_nhds hxnot] with y hy
        exact Function.notMem_support.mp (fun h => hy (subset_tsupport _ h))
      rw [tangentSectionAction_def, heq.mfderiv_eq, mfderiv_const]
      rfl
    have hmul_int : Integrable (fun x : M => chi n x * ΔG (I := I) g f x) mu :=
      Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
        (I := I) g hmul_cont hmul_cs
    have hact_int : Integrable
        (tangentSectionAction (I := I) (gradG (I := I) g f) (chi n)) mu :=
      Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
        (I := I) g hact_cont hact_cs
    have hsum :
        (∫ x, chi n x * ΔG (I := I) g f x ∂mu) +
          ∫ x, tangentSectionAction (I := I) (gradG (I := I) g f) (chi n) x ∂mu = 0 := by
      rw [← integral_add hmul_int hact_int]
      rw [← integral_congr_ae (Filter.Eventually.of_forall hpoint)]
      exact hdiv
    have hact_le :
        ∫ x, tangentSectionAction (I := I) (gradG (I := I) g f) (chi n) x ∂mu ≤ 0 :=
      integral_nonpos (haction_nonpos n)
    linarith
  have hmu_finite : IsFiniteMeasureOnCompacts mu :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  let _ : IsFiniteMeasureOnCompacts mu := hmu_finite
  let lap : M → Real := ΔG (I := I) g f
  let bound : M → Real := K.indicator fun x => |lap x|
  have hbound_int : Integrable bound mu := by
    apply IntegrableOn.integrable_indicator
    · exact ((Δ_g_contMDiff (I := I) g f).continuous.abs.continuousOn.integrableOn_compact
        hcompact)
    · exact hcompact.measurableSet
  have hF_meas : ∀ n : Nat, AEStronglyMeasurable (fun x => chi n x * lap x) mu := by
    intro n
    exact ((hchi_smooth n).continuous.mul
      (Δ_g_contMDiff (I := I) g f).continuous).aestronglyMeasurable
  have hF_bound : ∀ n : Nat, ∀ x : M, ‖chi n x * lap x‖ ≤ bound x := by
    intro n x
    by_cases hx : x ∈ K
    · rw [show bound x = |lap x| by simp [bound, hx]]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (by
        rw [abs_of_nonneg (hchi_range n x).1]
        exact (hchi_range n x).2)
    · have htx : t < f x := lt_of_not_ge hx
      rw [hchi_zero n htx.le]
      simp [bound, hx]
  have hlimit (x : M) : Tendsto (fun n : Nat => chi n x * lap x) atTop
      (nhds (U.indicator lap x)) := by
    by_cases hx : x ∈ U
    · have hcoeff : Tendsto a atTop atTop := by
        simpa only [a, Nat.cast_add, Nat.cast_one] using
          tendsto_atTop_add_const_right atTop (1 : Real) tendsto_natCast_atTop_atTop
      have harg : Tendsto (fun n : Nat => u n x) atTop atBot := by
        dsimp only [u]
        exact tendsto_atBot_add_const_left atTop 2
          (hcoeff.atTop_mul_const_of_neg (sub_neg.mpr hx))
      have hev : ∀ᶠ n : Nat in atTop, u n x ≤ 1 :=
        (tendsto_atBot.1 harg 1)
      have hchi_one : (fun n : Nat => chi n x) =ᶠ[atTop] fun _ => (1 : Real) := by
        filter_upwards [hev] with n hn
        exact CutoffProfile.one_of_le_one hn
      have hprod : (fun n : Nat => chi n x * lap x) =ᶠ[atTop]
          fun _ => lap x := by
        filter_upwards [hchi_one] with n hn
        rw [hn, one_mul]
      rw [Set.indicator_of_mem hx]
      exact tendsto_const_nhds.congr' hprod.symm
    · have htx : t ≤ f x := le_of_not_gt hx
      have hzero : ∀ n : Nat, chi n x * lap x = 0 := by
        intro n
        rw [hchi_zero n htx, zero_mul]
      rw [Set.indicator_of_notMem hx]
      simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : Nat => (0 : Real)) atTop (nhds 0))
  have htendsto := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (μ := mu) (F := fun n x => chi n x * lap x)
    (f := U.indicator lap) (bound := bound)
    (Filter.Eventually.of_forall hF_meas)
    (Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall (hF_bound n))
    hbound_int (Filter.Eventually.of_forall hlimit)
  have hlim_nonneg : 0 ≤ ∫ x, U.indicator lap x ∂mu :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htendsto
      (Filter.Eventually.of_forall hweighted_nonneg)
  have hUmeas : MeasurableSet U := by
    exact (isOpen_lt f.contMDiff.continuous continuous_const).measurableSet
  simpa only [MeasureTheory.integral_indicator hUmeas, lap, U, mu] using hlim_nonneg

end DifferentialGeometry.Integral.DivergenceTheorem
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Sublevel.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/GradientFlow.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.ODE

open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem hasDerivAt_comp_integralCurve_gradientFun
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (f : M → Real)
    (hf : ContMDiff I (modelWithCornersSelf Real Real) ∞ f)
    {γ : Real → M}
    (hγ : IsMIntegralCurve γ (fun x ↦ gradientFun (I := I) g f x))
    (t : Real) :
    HasDerivAt (f ∘ γ)
      (g.inner (γ t) (gradientFun (I := I) g f (γ t))
        (gradientFun (I := I) g f (γ t))) t := by
  have h := hasDerivAt_df_comp_integralCurve
    (I := I) f hf (fun x ↦ gradientFun (I := I) g f x) hγ t
  change HasDerivAt (f ∘ γ)
    (mvfderiv (I := I) f (γ t) (gradientFun (I := I) g f (γ t))) t at h
  convert h using 1
  exact inner_gradientFun (I := I) g f (γ t)
    (gradientFun (I := I) g f (γ t))

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/GradientFlow.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Volume/InfiniteVolume.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open BonnetMyers
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [ConnectedSpace M] [NoncompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianVolumeMeasure_univ_eq_top_of_complete_noncompact_ricci_nonnegative
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hRic : RicciBoundedBelow (I := I) g 0) :
    riemannianVolumeMeasure (I := I) (M := M) g Set.univ = ⊤ := by
  classical
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let _ : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := hcomplete.complete
  let _ : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro x v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  let _ : ProperSpace M :=
    HopfRinow.properSpace_riemMetric (I := I) (M := M)
      hcomplete.complete g hEnorm
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let mu : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  let _ : mu.IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  let n : Nat := Module.finrank Real E
  let p : M := Classical.choice (inferInstance : Nonempty M)
  have hunbounded : ¬ Bornology.IsBounded (Set.univ : Set M) := by
    intro hbounded
    have hcompact : IsCompact (Set.univ : Set M) :=
      (Metric.isCompact_iff_isClosed_bounded).2 ⟨isClosed_univ, hbounded⟩
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace M)) ⟨hcompact⟩
  have hfar (R : Real) : ∃ y : M, R < dist y p := by
    by_contra hnot
    have hbound : ∀ y : M, dist y p ≤ R := by
      intro y
      exact le_of_not_gt (fun hy => hnot ⟨y, hy⟩)
    apply hunbounded
    rw [Metric.isBounded_iff_subset_closedBall p]
    refine ⟨R, ?_⟩
    intro y _hy
    rw [Metric.mem_closedBall]
    simpa [dist_comm] using hbound y
  let d : Nat → Real := fun j => (4 : Real) ^ (j + 1)
  have hd_pos (j : Nat) : 0 < d j := by
    dsimp only [d]
    positivity
  have hexact (j : Nat) : ∃ q : M, dist q p = d j := by
    obtain ⟨y, hy⟩ := hfar (d j)
    exact HopfRinow.intermediateDist_riemMetric (I := I) (M := M)
      hcomplete.complete g hEnorm p y (d j) (hd_pos j).le hy.le
  choose q hq using hexact
  let r : Nat → Real := fun j => d j / 4
  have hr_pos (j : Nat) : 0 < r j := div_pos (hd_pos j) (by norm_num)
  have hdisj_of_lt {j k : Nat} (hjk : j < k) :
      Disjoint (Metric.ball (q j) (r j)) (Metric.ball (q k) (r k)) := by
    have hscale : 4 * d j ≤ d k := by
      dsimp only [d]
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hdist : d k - d j ≤ dist (q j) (q k) := by
      have htriangle := dist_triangle (q k) (q j) p
      rw [hq k, hq j, dist_comm (q k) (q j)] at htriangle
      linarith
    apply Metric.ball_disjoint_ball
    have hrsum : r j + r k ≤ d k - d j := by
      dsimp only [r]
      nlinarith [hd_pos j]
    exact hrsum.trans hdist
  have hdisj : Pairwise (fun j k : Nat =>
      Disjoint (Metric.ball (q j) (r j)) (Metric.ball (q k) (r k))) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with hjk' | hkj'
    · exact hdisj_of_lt hjk'
    · exact (hdisj_of_lt hkj').symm
  have hball_eq (x : M) {R : Real} :
      {y : M | riemannianEDist I x y < ENNReal.ofReal R} = Metric.ball x R := by
    ext y
    rw [Metric.mem_ball]
    change riemannianEDist I x y < ENNReal.ofReal R ↔ dist y x < R
    rw [ENNReal.lt_ofReal_iff_toReal_lt
      (Exponential.riemannianEDist_ne_top (I := I) x y)]
    rw [← HopfRinow.riemMetric_dist_eq (I := I) (M := M) x y]
    exact iff_of_eq (congrArg (fun z : Real => z < R) (dist_comm x y))
  have hbase_pos : 0 < mu (Metric.ball p 1) :=
    Metric.measure_ball_pos mu p (by norm_num)
  let C : ENNReal := ENNReal.ofReal ((8 : Real) ^ n)
  have hC_pos : 0 < C := ENNReal.ofReal_pos.mpr (by positivity)
  have hC_top : C ≠ ⊤ := ENNReal.ofReal_ne_top
  let eps : ENNReal := mu (Metric.ball p 1) / C
  have heps_pos : 0 < eps := ENNReal.div_pos hbase_pos.ne' hC_top
  have hlower (j : Nat) : eps ≤ mu (Metric.ball (q j) (r j)) := by
    let R : Real := d j + 1
    have hd_one : 1 ≤ d j := by
      dsimp only [d]
      exact one_le_pow₀ (by norm_num)
    have hR_pos : 0 < R := by dsimp only [R]; linarith [hd_pos j]
    have hrR : r j ≤ R := by
      dsimp only [r, R]
      linarith [hd_pos j]
    have hBG := segmentBall_vol_pow (I := I) g hEnorm (q j)
      (s := r j) (R := R) (hr_pos j) hrR hRic
    rw [hball_eq (q j), hball_eq (q j)] at hBG
    have hbase_subset : Metric.ball p 1 ⊆ Metric.ball (q j) R := by
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      have htriangle := dist_triangle y p (q j)
      have hpq : dist p (q j) = d j := by
        rw [dist_comm]
        exact hq j
      rw [hpq] at htriangle
      dsimp only [R]
      linarith
    have hbase_le : mu (Metric.ball p 1) ≤ mu (Metric.ball (q j) R) :=
      measure_mono hbase_subset
    have hscaled :
        mu (Metric.ball p 1) * ENNReal.ofReal ((r j) ^ n) ≤
          ENNReal.ofReal (R ^ n) * mu (Metric.ball (q j) (r j)) :=
      (by
        have hbase_scaled :=
          mul_le_mul_right hbase_le (ENNReal.ofReal ((r j) ^ n))
        have hbase_scaled' :
            mu (Metric.ball p 1) * ENNReal.ofReal ((r j) ^ n) ≤
              mu (Metric.ball (q j) R) * ENNReal.ofReal ((r j) ^ n) := by
          simpa only [mul_comm] using hbase_scaled
        exact hbase_scaled'.trans hBG)
    have hRs : R ≤ 8 * r j := by
      dsimp only [R, r]
      linarith
    have hRpow : ENNReal.ofReal (R ^ n) ≤
        C * ENNReal.ofReal ((r j) ^ n) := by
      rw [← ENNReal.ofReal_mul (pow_nonneg (by norm_num) n)]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_pow]
      exact pow_le_pow_left₀ hR_pos.le hRs n
    have hscaled' :
        mu (Metric.ball p 1) * ENNReal.ofReal ((r j) ^ n) ≤
          C * ENNReal.ofReal ((r j) ^ n) * mu (Metric.ball (q j) (r j)) :=
      (by
        have hR_scaled :=
          mul_le_mul_right hRpow (mu (Metric.ball (q j) (r j)))
        have hR_scaled' :
            ENNReal.ofReal (R ^ n) * mu (Metric.ball (q j) (r j)) ≤
              C * ENNReal.ofReal ((r j) ^ n) *
                mu (Metric.ball (q j) (r j)) := by
          simpa only [mul_assoc, mul_left_comm, mul_comm] using hR_scaled
        exact hscaled.trans hR_scaled')
    have hrpow_pos : 0 < ENNReal.ofReal ((r j) ^ n) :=
      ENNReal.ofReal_pos.mpr (pow_pos (hr_pos j) n)
    have hbase_C : mu (Metric.ball p 1) ≤
        C * mu (Metric.ball (q j) (r j)) := by
      apply (ENNReal.mul_le_mul_iff_right hrpow_pos.ne' ENNReal.ofReal_ne_top).mp
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hscaled'
    exact (ENNReal.div_le_iff' hC_pos.ne' hC_top).2 hbase_C
  apply top_unique
  calc
    ⊤ = ∑' _j : Nat, eps :=
      (ENNReal.tsum_const_eq_top_of_ne_zero heps_pos.ne').symm
    _ ≤ ∑' j : Nat, mu (Metric.ball (q j) (r j)) :=
      ENNReal.tsum_le_tsum hlower
    _ ≤ mu Set.univ :=
      tsum_measure_le_measure_univ
        (fun j => (Metric.isOpen_ball.measurableSet).nullMeasurableSet)
        (fun j k hjk => (hdisj hjk).aedisjoint)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Volume/InfiniteVolume.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/QuadraticBounds/Compact.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle DifferentialGeometry.Tensor0SBundle Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
variable [IsManifold I ∞ M]

theorem tensor02_lower_on_of_positive_definite
    {K : Set M} (hK : IsCompact K) (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := ∞) 2)
    (hA : ∀ x : M, x ∈ K → ∀ v : TangentSpace I x, v ≠ 0 →
      0 < quad02 (I := I) (M := M) (A x) v) :
    ∃ c : Real, 0 < c ∧
      ∀ (x : M), x ∈ K → ∀ v : TangentSpace I x,
        c * g.inner x v v ≤ quad02 (I := I) (M := M) (A x) v := by
  classical
  let q : MetricUnitTangent (I := I) (M := M) g → Real := fun p =>
    quad02 (I := I) (M := M)
      (A (MetricUnitTangent.base (I := I) (M := M) p))
      (MetricUnitTangent.vec (I := I) (M := M) p)
  have hq_cont : Continuous q :=
    metricUnit_quadCont (I := I) (M := M) g A
  have hcompact : IsCompact {p : MetricUnitTangent (I := I) (M := M) g |
      MetricUnitTangent.base (I := I) (M := M) p ∈ K} :=
    metricUnitOn_compact (I := I) (M := M) g hK
  have : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    change IsManifold I ∞ M
    infer_instance
  by_cases hne : {p : MetricUnitTangent (I := I) (M := M) g |
      MetricUnitTangent.base (I := I) (M := M) p ∈ K}.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ :=
      hcompact.exists_isMinOn hne hq_cont.continuousOn
    let c : Real := q p₀
    have hc : 0 < c := by
      apply hA _ hp₀
      intro hz
      have hu := MetricUnitTangent.unit (I := I) (M := M) p₀
      rw [hz] at hu
      simp at hu
    refine ⟨c, hc, ?_⟩
    intro x hx v
    by_cases hv : v = 0
    · subst hv
      have hzero : quad02 (I := I) (M := M) (A x) (0 : TangentSpace I x) = 0 := by
        with_unfolding_all exact (A x).map_coord_zero (0 : Fin 2) rfl
      rw [hzero, (g.inner x).map_zero]
      simp
    · have hrpos : 0 < g.inner x v v := g.pos x v hv
      let s : Real := Real.sqrt (g.inner x v v)
      have hspos : 0 < s := Real.sqrt_pos.mpr hrpos
      have hsne : s ≠ 0 := ne_of_gt hspos
      have hss : s * s = g.inner x v v := by
        simpa [s, sq] using Real.sq_sqrt hrpos.le
      set u : TangentSpace I x := s⁻¹ • v with hu_def
      have hunit : g.inner x u u = 1 := by
        rw [hu_def, metric_smul2]
        field_simp [hsne]
        linarith [hss]
      let p : MetricUnitTangent (I := I) (M := M) g :=
        ⟨(⟨x, u⟩ : TangentBundle I M), hunit⟩
      have hpK : MetricUnitTangent.base (I := I) (M := M) p ∈ K := by
        simpa [p, MetricUnitTangent.base] using hx
      have hqp : c ≤ q p := (isMinOn_iff.mp hmin) p hpK
      have hqp_eq : q p = s⁻¹ * s⁻¹ * quad02 (I := I) (M := M) (A x) v := by
        change quad02 (I := I) (M := M) (A x) u = _
        rw [hu_def, tensor02_smul2]
      rw [hqp_eq] at hqp
      have hkey : c * (s * s) ≤ quad02 (I := I) (M := M) (A x) v := by
        have hmul := mul_le_mul_of_nonneg_right hqp
          (by positivity : (0 : Real) ≤ s * s)
        calc
          c * (s * s) ≤
              (s⁻¹ * s⁻¹ * quad02 (I := I) (M := M) (A x) v) *
                (s * s) := hmul
          _ = quad02 (I := I) (M := M) (A x) v := by
            field_simp
      rw [hss] at hkey
      exact hkey
  · refine ⟨1, one_pos, ?_⟩
    intro x hx v
    by_cases hv : v = 0
    · subst hv
      have hzero : quad02 (I := I) (M := M) (A x) (0 : TangentSpace I x) = 0 := by
        with_unfolding_all exact (A x).map_coord_zero (0 : Fin 2) rfl
      rw [hzero, (g.inner x).map_zero]
      simp
    · exfalso
      have hrpos : 0 < g.inner x v v := g.pos x v hv
      let s : Real := Real.sqrt (g.inner x v v)
      have hspos : 0 < s := Real.sqrt_pos.mpr hrpos
      have hunit : g.inner x (s⁻¹ • v) (s⁻¹ • v) = 1 := by
        rw [metric_smul2]
        have hss : s * s = g.inner x v v := by
          simpa [s, sq] using Real.sq_sqrt hrpos.le
        field_simp [ne_of_gt hspos]
        linarith [hss]
      exact hne ⟨⟨(⟨x, s⁻¹ • v⟩ : TangentBundle I M), hunit⟩, by
        change x ∈ K
        exact hx⟩

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/QuadraticBounds/Compact.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/Reciprocal.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open Curvature Operator
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
    [I.Boundaryless] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] in
private theorem contMDiff_rpow_of_pos
    {f : C^∞⟮I, M; Real⟯} {p : Real} (hpos : ∀ y : M, 0 < f y) :
    ContMDiff I 𝓘(Real, Real) ∞ (fun y : M => f y ^ p) := by
  intro y
  exact (Real.contDiffAt_rpow_const_of_ne (p := p) (hpos y).ne').comp_contMDiffAt
    (f.contMDiff.contMDiffAt)

noncomputable def reciprocalPotentialBarrier
    (f : C^∞⟮I, M; Real⟯) (hpos : ∀ y : M, 0 < f y) :
    C^∞⟮I, M; Real⟯ :=
  ⟨fun y : M => f y ^ (-1 : Real) +
      (Module.finrank Real E : Real) * f y ^ (-2 : Real),
    (contMDiff_rpow_of_pos (I := I) (p := (-1 : Real)) hpos).add
      (contMDiff_const.mul
        (contMDiff_rpow_of_pos (I := I) (p := (-2 : Real)) hpos))⟩

omit [NeZero (Module.finrank Real E)] in
theorem normalizedGradientRicciSoliton_weightedLaplacian_rpow_at
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (p : Real) {x : M} (hx : 0 < f x) :
    laplacian (I := I) (LeviCivita (I := I) g) g (fun y => f y ^ p) x -
        g.inner x (gradientFun (I := I) g f x)
          (gradientFun (I := I) g (fun y => f y ^ p) x) =
      (p * f x ^ (p - 1)) * ((Module.finrank Real E : Real) / 2 - f x) +
        (p * (p - 1) * f x ^ (p - 2)) *
          g.inner x (gradientFun (I := I) g f x)
            (gradientFun (I := I) g f x) := by
  have hf : ∀ y : M, MDifferentiableAt I 𝓘(Real, Real) (f : M → Real) y :=
    fun y => (f.contMDiff y).mdifferentiableAt (by simp)
  have hgrad : MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x :=
    (gradientFun_contMDiffAt (I := I) g (f.contMDiff x)).mdifferentiableAt (by simp)
  have hpotential := normalizedGradientRicciSoliton_weightedLaplacian_potential h x
  have hbridge : laplacian (I := I) (LeviCivita (I := I) g) g f x = ΔG g f x :=
    laplacian_levi_eq (I := I) g f.contMDiff x
  rw [weightedLaplacian_apply, ← hbridge,
    ← Connection.gradient_eq_gradFun] at hpotential
  rw [laplacian_rpow_at (I := I) (LeviCivita (I := I) g) g p
      (Filter.Eventually.of_forall hf) hx hgrad,
    gradientFun_rpow (I := I) g p (hf x) hx]
  simp only [map_smul, smul_eq_mul]
  rw [← hpotential]
  ring

omit [NeZero (Module.finrank Real E)] in
theorem normalizedGradientRicciSoliton_weightedLaplacian_inv_at
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    {x : M} (hx : 0 < f x) :
    laplacian (I := I) (LeviCivita (I := I) g) g
        (fun y => f y ^ (-1 : Real)) x -
        g.inner x (gradientFun (I := I) g f x)
          (gradientFun (I := I) g (fun y => f y ^ (-1 : Real)) x) =
      f x ^ (-1 : Real) - (Module.finrank Real E : Real) / 2 * f x ^ (-2 : Real) +
        2 * g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g f x) *
          f x ^ (-3 : Real) := by
  rw [normalizedGradientRicciSoliton_weightedLaplacian_rpow_at h (-1) hx]
  have hpow : f x ^ (-2 : Real) * f x = f x ^ (-1 : Real) := by
    calc
      f x ^ (-2 : Real) * f x = f x ^ (-2 : Real) * f x ^ (1 : Real) := by
        rw [Real.rpow_one]
      _ = f x ^ ((-2 : Real) + 1) := (Real.rpow_add hx _ _).symm
      _ = f x ^ (-1 : Real) := by norm_num
  rw [Connection.gradient_eq_gradFun]
  norm_num only [show (-1 : Real) - 1 = -2 by norm_num,
    show (-1 : Real) - 2 = -3 by norm_num]
  nlinarith [hpow]

omit [NeZero (Module.finrank Real E)] in
theorem normalizedGradientRicciSoliton_weightedLaplacian_inv_sq_at
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    {x : M} (hx : 0 < f x) :
    laplacian (I := I) (LeviCivita (I := I) g) g
        (fun y => f y ^ (-2 : Real)) x -
        g.inner x (gradientFun (I := I) g f x)
          (gradientFun (I := I) g (fun y => f y ^ (-2 : Real)) x) =
      2 * f x ^ (-2 : Real) - (Module.finrank Real E : Real) * f x ^ (-3 : Real) +
        6 * g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g f x) *
          f x ^ (-4 : Real) := by
  rw [normalizedGradientRicciSoliton_weightedLaplacian_rpow_at h (-2) hx]
  have hpow : f x ^ (-3 : Real) * f x = f x ^ (-2 : Real) := by
    calc
      f x ^ (-3 : Real) * f x = f x ^ (-3 : Real) * f x ^ (1 : Real) := by
        rw [Real.rpow_one]
      _ = f x ^ ((-3 : Real) + 1) := (Real.rpow_add hx _ _).symm
      _ = f x ^ (-2 : Real) := by norm_num
  rw [Connection.gradient_eq_gradFun]
  norm_num only [show (-2 : Real) - 1 = -3 by norm_num,
    show (-2 : Real) - 2 = -4 by norm_num]
  nlinarith [hpow]

omit [NeZero (Module.finrank Real E)] in
theorem normalizedGradientRicciSoliton_weightedLaplacian_reciprocalPotentialBarrier_at
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    {x : M} (hx : 0 < f x) :
    let B : M → Real := fun y =>
      f y ^ (-1 : Real) + (Module.finrank Real E : Real) * f y ^ (-2 : Real)
    laplacian (I := I) (LeviCivita (I := I) g) g B x -
        g.inner x (gradientFun (I := I) g f x) (gradientFun (I := I) g B x) =
      B x + (Module.finrank Real E : Real) * f x ^ (-3 : Real) *
          (f x / 2 - (Module.finrank Real E : Real)) +
        2 * g.inner x (gradFun (I := I) g f x)
            (gradFun (I := I) g f x) * f x ^ (-3 : Real) +
        6 * (Module.finrank Real E : Real) *
          g.inner x (gradFun (I := I) g f x)
            (gradFun (I := I) g f x) * f x ^ (-4 : Real) := by
  let u : M → Real := fun y => f y ^ (-1 : Real)
  let v : M → Real := fun y => f y ^ (-2 : Real)
  let n : Real := Module.finrank Real E
  have hnear : ∀ᶠ y in nhds x, 0 < f y :=
    f.contMDiff.continuous.continuousAt.eventually (lt_mem_nhds hx)
  have hu : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real) u y := by
    filter_upwards [hnear] with y hy
    exact mdifferentiableAt_rpow (I := I) (-1)
      ((f.contMDiff y).mdifferentiableAt (by simp)) hy
  have hv : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real) v y := by
    filter_upwards [hnear] with y hy
    exact mdifferentiableAt_rpow (I := I) (-2)
      ((f.contMDiff y).mdifferentiableAt (by simp)) hy
  have hw : ∀ᶠ y in nhds x,
      MDifferentiableAt I 𝓘(Real, Real) (n • v) y := by
    filter_upwards [hv] with y hy
    exact mdifferentiableAt_const.mul hy
  have hus : ContMDiffAt I 𝓘(Real, Real) ∞ u x :=
    (Real.contDiffAt_rpow_const_of_ne (p := (-1 : Real)) hx.ne').comp_contMDiffAt
      f.contMDiff.contMDiffAt
  have hvs : ContMDiffAt I 𝓘(Real, Real) ∞ v x :=
    (Real.contDiffAt_rpow_const_of_ne (p := (-2 : Real)) hx.ne').comp_contMDiffAt
      f.contMDiff.contMDiffAt
  have hgu : MDiffAt (T% fun y => gradientFun (I := I) g u y) x :=
    (gradientFun_contMDiffAt (I := I) g hus).mdifferentiableAt (by simp)
  have hgv : MDiffAt (T% fun y => gradientFun (I := I) g v y) x :=
    (gradientFun_contMDiffAt (I := I) g hvs).mdifferentiableAt (by simp)
  have hgw : MDiffAt (T% fun y => gradientFun (I := I) g (n • v) y) x :=
    (gradientFun_contMDiffAt (I := I) g (contMDiffAt_const.mul hvs)).mdifferentiableAt
      (by simp)
  have hlinear :
      laplacian (I := I) (LeviCivita (I := I) g) g (fun y => u y + (n • v) y) x -
          g.inner x (gradientFun (I := I) g f x)
            (gradientFun (I := I) g (fun y => u y + (n • v) y) x) =
        (laplacian (I := I) (LeviCivita (I := I) g) g u x -
          g.inner x (gradientFun (I := I) g f x) (gradientFun (I := I) g u x)) +
        n * (laplacian (I := I) (LeviCivita (I := I) g) g v x -
          g.inner x (gradientFun (I := I) g f x) (gradientFun (I := I) g v x)) := by
    rw [laplacian_add_at (I := I) (LeviCivita (I := I) g) g hu hw hgu hgw,
      laplacian_smul_at (I := I) (LeviCivita (I := I) g) g n hv hgv,
      gradientFun_add (I := I) g hu.self_of_nhds hw.self_of_nhds,
      gradientFun_const_smul (I := I) g n hv.self_of_nhds]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  change laplacian (I := I) (LeviCivita (I := I) g) g (fun y => u y + (n • v) y) x -
    g.inner x (gradientFun (I := I) g f x)
      (gradientFun (I := I) g (fun y => u y + (n • v) y) x) = _
  rw [hlinear,
    normalizedGradientRicciSoliton_weightedLaplacian_inv_at h hx,
    normalizedGradientRicciSoliton_weightedLaplacian_inv_sq_at h hx]
  have hpow : f x ^ (-3 : Real) * f x = f x ^ (-2 : Real) := by
    calc
      f x ^ (-3 : Real) * f x = f x ^ (-3 : Real) * f x ^ (1 : Real) := by
        rw [Real.rpow_one]
      _ = f x ^ ((-3 : Real) + 1) := (Real.rpow_add hx _ _).symm
      _ = f x ^ (-2 : Real) := by norm_num
  dsimp only [u, v, n]
  nlinarith [congrArg (fun r : Real => (Module.finrank Real E : Real) * r) hpow]

omit [NeZero (Module.finrank Real E)] in
theorem normalizedGradientRicciSoliton_weightedLaplacian_reciprocalPotentialBarrier_ge_at
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    {x : M} (hx : 0 < f x) (hlarge : 2 * (Module.finrank Real E : Real) ≤ f x) :
    let B : M → Real := fun y =>
      f y ^ (-1 : Real) + (Module.finrank Real E : Real) * f y ^ (-2 : Real)
    B x ≤ laplacian (I := I) (LeviCivita (I := I) g) g B x -
      g.inner x (gradientFun (I := I) g f x) (gradientFun (I := I) g B x) := by
  change _ ≤ _
  rw [normalizedGradientRicciSoliton_weightedLaplacian_reciprocalPotentialBarrier_at h hx]
  have hn : 0 ≤ (Module.finrank Real E : Real) := by positivity
  have hf : 0 ≤ f x / 2 - (Module.finrank Real E : Real) := by linarith
  have hgrad : 0 ≤ g.inner x (gradFun (I := I) g f x)
      (gradFun (I := I) g f x) := by
    simpa only [normGradSqFun_def] using
      normGradSqFun_nonneg (I := I) g (f : M → Real) x
  have hp3 : 0 ≤ f x ^ (-3 : Real) := (Real.rpow_pos_of_pos hx _).le
  have hp4 : 0 ≤ f x ^ (-4 : Real) := (Real.rpow_pos_of_pos hx _).le
  have hterm1 : 0 ≤ (Module.finrank Real E : Real) *
      f x ^ (-3 : Real) * (f x / 2 - (Module.finrank Real E : Real)) := by positivity
  have hterm2 : 0 ≤ 2 * g.inner x (gradFun (I := I) g f x)
      (gradFun (I := I) g f x) * f x ^ (-3 : Real) := by positivity
  have hterm3 : 0 ≤ 6 * (Module.finrank Real E : Real) *
      g.inner x (gradFun (I := I) g f x)
        (gradFun (I := I) g f x) * f x ^ (-4 : Real) := by positivity
  linarith

omit [NeZero (Module.finrank Real E)] in
theorem normalizedGradientRicciSoliton_weightedLaplacian_inv
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hpos : ∀ y : M, 0 < f y) (x : M) :
    let u : C^∞⟮I, M; 𝓘(Real, Real), Real⟯ :=
      ⟨fun y : M => f y ^ (-1 : Real), contMDiff_rpow_of_pos (I := I) hpos⟩
    weightedLaplacian (I := I) g f u x =
      f x ^ (-1 : Real) - (Module.finrank Real E : Real) / 2 * f x ^ (-2 : Real) +
        2 * g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g f x) *
          f x ^ (-3 : Real) := by
  let u : C^∞⟮I, M; 𝓘(Real, Real), Real⟯ :=
    ⟨fun y : M => f y ^ (-1 : Real), contMDiff_rpow_of_pos (I := I) hpos⟩
  change weightedLaplacian (I := I) g f u x = _
  have hbridge : laplacian (I := I) (LeviCivita (I := I) g) g u x = ΔG g u x :=
    laplacian_levi_eq (I := I) g u.contMDiff x
  rw [weightedLaplacian_apply, ← hbridge]
  simpa only [u, ContMDiffMap.coeFn_mk, Connection.gradient_eq_gradFun] using
    normalizedGradientRicciSoliton_weightedLaplacian_inv_at h (hpos x)

omit [NeZero (Module.finrank Real E)] in
theorem normalizedGradientRicciSoliton_weightedLaplacian_inv_sq
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hpos : ∀ y : M, 0 < f y) (x : M) :
    let u : C^∞⟮I, M; 𝓘(Real, Real), Real⟯ :=
      ⟨fun y : M => f y ^ (-2 : Real), contMDiff_rpow_of_pos (I := I) hpos⟩
    weightedLaplacian (I := I) g f u x =
      2 * f x ^ (-2 : Real) - (Module.finrank Real E : Real) * f x ^ (-3 : Real) +
        6 * g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g f x) *
          f x ^ (-4 : Real) := by
  let u : C^∞⟮I, M; 𝓘(Real, Real), Real⟯ :=
    ⟨fun y : M => f y ^ (-2 : Real), contMDiff_rpow_of_pos (I := I) hpos⟩
  change weightedLaplacian (I := I) g f u x = _
  have hbridge : laplacian (I := I) (LeviCivita (I := I) g) g u x = ΔG g u x :=
    laplacian_levi_eq (I := I) g u.contMDiff x
  rw [weightedLaplacian_apply, ← hbridge]
  simpa only [u, ContMDiffMap.coeFn_mk, Connection.gradient_eq_gradFun] using
    normalizedGradientRicciSoliton_weightedLaplacian_inv_sq_at h (hpos x)

omit [NeZero (Module.finrank Real E)] in
theorem normalizedGradientRicciSoliton_weightedLaplacian_reciprocalPotentialBarrier
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hpos : ∀ y : M, 0 < f y) (x : M) :
    weightedLaplacian (I := I) g f
        (reciprocalPotentialBarrier (I := I) f hpos) x =
      reciprocalPotentialBarrier (I := I) f hpos x +
        (Module.finrank Real E : Real) * f x ^ (-3 : Real) *
          (f x / 2 - (Module.finrank Real E : Real)) +
        2 * g.inner x (gradFun (I := I) g f x)
            (gradFun (I := I) g f x) * f x ^ (-3 : Real) +
        6 * (Module.finrank Real E : Real) *
          g.inner x (gradFun (I := I) g f x)
            (gradFun (I := I) g f x) * f x ^ (-4 : Real) := by
  have hbridge :
      laplacian (I := I) (LeviCivita (I := I) g) g
          (reciprocalPotentialBarrier (I := I) f hpos) x =
        ΔG g (reciprocalPotentialBarrier (I := I) f hpos) x :=
    laplacian_levi_eq (I := I) g (reciprocalPotentialBarrier (I := I) f hpos).contMDiff x
  rw [weightedLaplacian_apply, ← hbridge]
  simpa only [reciprocalPotentialBarrier, ContMDiffMap.coeFn_mk,
    Connection.gradient_eq_gradFun] using
    normalizedGradientRicciSoliton_weightedLaplacian_reciprocalPotentialBarrier_at h (hpos x)

omit [NeZero (Module.finrank Real E)] in
theorem normalizedGradientRicciSoliton_weightedLaplacian_reciprocalPotentialBarrier_ge
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hpos : ∀ y : M, 0 < f y) (x : M)
    (hx : 2 * (Module.finrank Real E : Real) ≤ f x) :
    reciprocalPotentialBarrier (I := I) f hpos x ≤
      weightedLaplacian (I := I) g f
        (reciprocalPotentialBarrier (I := I) f hpos) x := by
  have hbridge :
      laplacian (I := I) (LeviCivita (I := I) g) g
          (reciprocalPotentialBarrier (I := I) f hpos) x =
        ΔG g (reciprocalPotentialBarrier (I := I) f hpos) x :=
    laplacian_levi_eq (I := I) g (reciprocalPotentialBarrier (I := I) f hpos).contMDiff x
  rw [weightedLaplacian_apply, ← hbridge]
  simpa only [reciprocalPotentialBarrier, ContMDiffMap.coeFn_mk,
    Connection.gradient_eq_gradFun] using
    normalizedGradientRicciSoliton_weightedLaplacian_reciprocalPotentialBarrier_ge_at
      h (hpos x) hx

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/Reciprocal.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/PotentialIntegralCurve.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open Curvature Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem gradientRicciSoliton_hasDerivAt_scalar_comp_integralCurve
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {σ : Real}
    (h : gradientRicciSoliton (I := I) g f σ)
    {γ : Real → M}
    (hγ : IsMIntegralCurve γ (fun x ↦ gradFun (I := I) g f x))
    (t : Real) :
    HasDerivAt ((fun x : M ↦ metricScalarAt (I := I) g x) ∘ γ)
      (2 * ricciTensor (I := I) g (γ t)
        (gradFun (I := I) g f (γ t)) (gradFun (I := I) g f (γ t))) t := by
  have hsmooth := metricScalar_smooth (I := I) (M := M) g
  have hraw := DifferentialGeometry.Analysis.ODE.hasDerivAt_df_comp_integralCurve
    (I := I) (fun x : M ↦ metricScalarAt (I := I) g x) hsmooth
    (fun x ↦ gradFun (I := I) g f x) hγ t
  change HasDerivAt ((fun x : M ↦ metricScalarAt (I := I) g x) ∘ γ)
    (mvfderiv (I := I) (fun x : M ↦ metricScalarAt (I := I) g x) (γ t)
      (gradFun (I := I) g f (γ t))) t at hraw
  convert hraw using 1
  rw [← differential1FormFun_apply_eq_mvfderiv]
  exact (gradientRicciSoliton_differential_scalar (I := I) h (γ t)
    (gradFun (I := I) g f (γ t))).symm

theorem gradientRicciSoliton_scalar_comp_integralCurve_monotone_of_ricci_nonneg
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {σ : Real}
    (h : gradientRicciSoliton (I := I) g f σ)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ ricciTensor (I := I) g x v v)
    {γ : Real → M}
    (hγ : IsMIntegralCurve γ (fun x ↦ gradFun (I := I) g f x)) :
    Monotone ((fun x : M ↦ metricScalarAt (I := I) g x) ∘ γ) := by
  apply monotone_of_hasDerivAt_nonneg
    (fun t ↦ gradientRicciSoliton_hasDerivAt_scalar_comp_integralCurve
      (I := I) h hγ t)
  intro t
  exact mul_nonneg (by norm_num) (hRic (γ t) (gradFun (I := I) g f (γ t)))

variable [SigmaCompactSpace M]

theorem normalizedGradientRicciSoliton_exp_neg_mul_potential_comp_integralCurve_antitone
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    {γ : Real → M}
    (hγ : IsMIntegralCurve γ (fun x ↦ gradFun (I := I) g f x)) :
    Antitone (fun s : Real ↦ Real.exp (-s) * f (γ s)) := by
  let q : Real → Real := fun s ↦ Real.exp (-s) * f (γ s)
  let q' : Real → Real := fun s ↦
    -Real.exp (-s) * metricScalarAt (I := I) g (γ s)
  have hF : ∀ s : Real, HasDerivAt ((f : M → Real) ∘ γ)
      (g.inner (γ s) (gradFun (I := I) g f (γ s))
        (gradFun (I := I) g f (γ s))) s := fun s ↦
    DifferentialGeometry.Analysis.ODE.hasDerivAt_comp_integralCurve_gradientFun
      (I := I) g (f : M → Real) f.contMDiff hγ s
  have hq : ∀ s : Real, HasDerivAt q (q' s) s := by
    intro s
    have hexp : HasDerivAt (fun r : Real ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa only [mul_neg, mul_one] using!
        (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    have hmul : HasDerivAt q
        ((-Real.exp (-s)) * f (γ s) + Real.exp (-s) *
          g.inner (γ s) (gradFun (I := I) g f (γ s))
            (gradFun (I := I) g f (γ s))) s := by
      simpa only [q, Function.comp_apply] using! hexp.mul (hF s)
    convert hmul using 1
    dsimp only [q']
    have hpot := normalizedGradientRicciSoliton_potential_equation (I := I) h (γ s)
    rw [← hpot]
    ring
  refine antitone_of_hasDerivAt_nonpos hq ?_
  intro s
  change -Real.exp (-s) * metricScalarAt (I := I) g (γ s) ≤ 0
  have hR := normalizedGradientRicciSoliton_scalar_nonneg (I := I) h (γ s)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) hR

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/PotentialIntegralCurve.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/MunteanuWang.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

open Connection Curvature Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [ConnectedSpace M]

theorem normalizedGradientRicciSoliton_potential_pos_of_ricci_pos
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hRic : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < ricciTensor (I := I) g x v v) (x : M) :
    0 < f x := by
  have hf_nonneg := normalizedGradientRicciSoliton_potential_nonneg (I := I) h x
  by_contra hnot
  have hf_zero : f x = 0 := le_antisymm (le_of_not_gt hnot) hf_nonneg
  have hscalar_nonneg := normalizedGradientRicciSoliton_scalar_nonneg (I := I) h x
  have hgrad_nonneg :
      0 ≤ g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g f x) := by
    simpa only [normGradSqFun_def] using
      normGradSqFun_nonneg (I := I) g (f : M → Real) x
  have hpotential := normalizedGradientRicciSoliton_potential_equation (I := I) h x
  have hscalar_zero : metricScalarAt (I := I) g x = 0 := by
    linarith
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E)))
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let L := tangentSpaceModelContinuousLinearEquiv (I := I) x
  let v : TangentSpace I x := L.symm e
  have hv : v ≠ 0 := by
    intro hvzero
    have hLe := congrArg L hvzero
    have hleft : L v = e := by
      change L (L.symm e) = e
      exact L.apply_symm_apply e
    have hright : L (0 : TangentSpace I x) = 0 := map_zero L
    exact he (hleft.symm.trans (hLe.trans hright))
  have hzero := normalizedGradientRicciSoliton_ricciTensor_eq_zero_of_scalar_eq_zero
    (I := I) h hscalar_zero x v v
  have hpositive := hRic x v hv
  rw [hzero] at hpositive
  exact (lt_irrefl 0) hpositive

theorem normalizedGradientRicciSoliton_exists_ricci_reciprocalPotentialBarrier_lower_on_sublevel
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hRic : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < ricciTensor (I := I) g x v v)
    (p : M) (F : Real) (hp : f p ≤ F) :
    ∃ c : Real, 0 < c ∧ ∀ (x : M), f x ≤ F → ∀ v : TangentSpace I x,
      c * reciprocalPotentialBarrier (I := I) f
          (normalizedGradientRicciSoliton_potential_pos_of_ricci_pos
            (I := I) h hRic) x * g.inner x v v ≤
        ricciTensor (I := I) g x v v := by
  classical
  let hpos : ∀ x : M, 0 < f x :=
    normalizedGradientRicciSoliton_potential_pos_of_ricci_pos
      (I := I) h hRic
  let B : C^∞⟮I, M; Real⟯ := reciprocalPotentialBarrier (I := I) f hpos
  let K : Set M := {x | f x ≤ F}
  have hK_eq : K = (f : M → Real) ⁻¹' Set.Icc 0 F := by
    ext x
    simp only [K, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
    exact (and_iff_right (hpos x).le).symm
  have hKcompact : IsCompact K := by
    rw [hK_eq]
    exact (normalizedGradientRicciSoliton_potential_isProperMap (I := I) h).isCompact_preimage
      isCompact_Icc
  have hpK : p ∈ K := hp
  have hBpos (x : M) : 0 < B x := by
    change 0 < f x ^ (-1 : Real) + (Module.finrank Real E : Real) * f x ^ (-2 : Real)
    have h1 : 0 < f x ^ (-1 : Real) := Real.rpow_pos_of_pos (hpos x) _
    have h2 : 0 < f x ^ (-2 : Real) := Real.rpow_pos_of_pos (hpos x) _
    have hn : 0 ≤ (Module.finrank Real E : Real) := by positivity
    positivity
  obtain ⟨z, hzK, hzmax⟩ :=
    hKcompact.exists_isMaxOn ⟨p, hpK⟩ B.contMDiff.continuous.continuousOn
  have hRicQuad : ∀ (x : M), x ∈ K → ∀ (v : TangentSpace I x), v ≠ 0 →
      0 < quad02 (I := I) (M := M)
        (metricRicci (I := I) (M := M) g x) v := by
    intro x _hx v hv
    have hslots : (fun _ : Fin 2 => v) = vec2 (I := I) v v := by
      funext i
      fin_cases i <;> rfl
    change 0 < metricRicciAt (I := I) (M := M) g x (fun _ : Fin 2 => v)
    rw [hslots, metricRicciAt_apply_eq_ricciTensor]
    exact hRic x v hv
  obtain ⟨a, ha, haLower⟩ :=
    tensor02_lower_on_of_positive_definite
      (I := I) (M := M) hKcompact g
      (metricRicci (I := I) (M := M) g) hRicQuad
  let c : Real := a / B z
  have hc : 0 < c := div_pos ha (hBpos z)
  refine ⟨c, hc, ?_⟩
  intro x hx v
  have hxK : x ∈ K := hx
  have hB_le : B x ≤ B z := hzmax hxK
  have hcoef : c * B x ≤ a := by
    have hmul : c * B x ≤ c * B z :=
      mul_le_mul_of_nonneg_left hB_le hc.le
    have hcancel : c * B z = a := by
      dsimp only [c]
      exact div_mul_cancel₀ a (hBpos z).ne'
    exact hmul.trans_eq hcancel
  have hg : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · subst hv
      simp
    · exact (g.pos x v hv).le
  have hscaled : c * B x * g.inner x v v ≤ a * g.inner x v v :=
    mul_le_mul_of_nonneg_right hcoef hg
  have hquad := hscaled.trans (haLower x hxK v)
  have hslots : (fun _ : Fin 2 => v) = vec2 (I := I) v v := by
    funext i
    fin_cases i <;> rfl
  change c * B x * g.inner x v v ≤
    metricRicciAt (I := I) (M := M) g x (fun _ : Fin 2 => v) at hquad
  rw [hslots, metricRicciAt_apply_eq_ricciTensor] at hquad
  simpa [B, hpos] using hquad

theorem normalizedGradientRicciSoliton_exists_ricci_reciprocalPotentialBarrier_lower
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hsec : ∀ x : M, metricRm04At (I := I) (M := M) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (hRic : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < ricciTensor (I := I) g x v v) :
    ∃ c : Real, 0 < c ∧ ∀ (x : M) (v : TangentSpace I x),
      c * reciprocalPotentialBarrier (I := I) f
          (normalizedGradientRicciSoliton_potential_pos_of_ricci_pos
            (I := I) h hRic) x * g.inner x v v ≤
        ricciTensor (I := I) g x v v := by
  classical
  let hpos : ∀ x : M, 0 < f x :=
    normalizedGradientRicciSoliton_potential_pos_of_ricci_pos
      (I := I) h hRic
  let B : C^∞⟮I, M; Real⟯ := reciprocalPotentialBarrier (I := I) f hpos
  let n : Real := Module.finrank Real E
  let p : M := Classical.choice (inferInstance : Nonempty M)
  let F : Real := max (f p) (2 * n + 1)
  have hpF : f p ≤ F := le_max_left _ _
  obtain ⟨c, hc, hcK⟩ :=
    normalizedGradientRicciSoliton_exists_ricci_reciprocalPotentialBarrier_lower_on_sublevel
      (I := I) h hRic p F hpF
  refine ⟨c, hc, ?_⟩
  by_contra hbound
  simp only [not_forall, not_le] at hbound
  obtain ⟨y, w, hyw⟩ := hbound
  let cB : C^∞⟮I, M; Real⟯ := c • B
  let metric := metricTensorField (I := I) g
  let U : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
    tensor0SFieldSmulByFun (I := I) (n := (∞ : WithTop ℕ∞)) (s := 2)
      (cB : M → Real) cB.contMDiff metric
  let T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
    metricRicci (I := I) (M := M) g - U
  have hTquad (x : M) (v : TangentSpace I x) :
      quad02 (I := I) (M := M) (T x) v =
        ricciTensor (I := I) g x v v - c * B x * g.inner x v v := by
    have hslots : (fun _ : Fin 2 => v) = vec2 (I := I) v v := by
      funext i
      fin_cases i <;> rfl
    change metricRicciAt (I := I) (M := M) g x (fun _ : Fin 2 => v) -
        cB x * metric x (fun _ : Fin 2 => v) = _
    rw [hslots, metricRicciAt_apply_eq_ricciTensor, metricTensorField_apply]
    rfl
  have hw : w ≠ 0 := by
    intro hwzero
    subst hwzero
    simp at hyw
  have hrpos : 0 < g.inner y w w := g.pos y w hw
  let r : Real := Real.sqrt (g.inner y w w)
  have hrpos' : 0 < r := Real.sqrt_pos.mpr hrpos
  have hrne : r ≠ 0 := hrpos'.ne'
  have hrr : r * r = g.inner y w w := by
    simpa [r, sq] using Real.sq_sqrt hrpos.le
  let u : TangentSpace I y := r⁻¹ • w
  have huunit : g.inner y u u = 1 := by
    rw [show u = r⁻¹ • w by rfl, metric_smul2]
    field_simp [hrne]
    linarith [hrr]
  have hru : r • u = w := by
    simp [u, hrne]
  have hyTneg : quad02 (I := I) (M := M) (T y) u < 0 := by
    have hywT : quad02 (I := I) (M := M) (T y) w < 0 := by
      rw [hTquad]
      exact sub_neg.mpr (by simpa [B, hpos] using hyw)
    have hscale : quad02 (I := I) (M := M) (T y) w =
        r * r * quad02 (I := I) (M := M) (T y) u := by
      rw [← hru, tensor02_smul2]
    rw [hscale] at hywT
    nlinarith [mul_pos hrpos' hrpos']
  let p₀ : MetricUnitTangent (I := I) (M := M) g :=
    ⟨(⟨y, u⟩ : TangentBundle I M), huunit⟩
  let q : MetricUnitTangent (I := I) (M := M) g → Real := fun z =>
    quad02 (I := I) (M := M)
      (T (MetricUnitTangent.base (I := I) (M := M) z))
      (MetricUnitTangent.vec (I := I) (M := M) z)
  have hp₀neg : q p₀ < 0 := by
    simpa [q, p₀] using hyTneg
  have hlim1 : Tendsto (fun t : Real => t ^ (-1 : Real)) atTop (nhds 0) := by
    simpa using tendsto_rpow_neg_atTop (show (0 : Real) < 1 by norm_num)
  have hlim2 : Tendsto (fun t : Real => t ^ (-2 : Real)) atTop (nhds 0) := by
    simpa using tendsto_rpow_neg_atTop (show (0 : Real) < 2 by norm_num)
  have hlim : Tendsto
      (fun t : Real => c * (t ^ (-1 : Real) + n * t ^ (-2 : Real)))
      atTop (nhds 0) := by
    have hnlim : Tendsto (fun t : Real => n * t ^ (-2 : Real))
        atTop (nhds 0) := by
      simpa using Tendsto.const_mul n hlim2
    have hsum : Tendsto
        (fun t : Real => t ^ (-1 : Real) + n * t ^ (-2 : Real))
        atTop (nhds 0) := by
      simpa using hlim1.add hnlim
    simpa using Tendsto.const_mul c hsum
  have hsmall : ∀ᶠ t : Real in atTop,
      c * (t ^ (-1 : Real) + n * t ^ (-2 : Real)) < -q p₀ / 2 :=
    (tendsto_order.mp hlim).2 (-q p₀ / 2) (by linarith)
  have hlarge : ∀ᶠ t : Real in atTop, max F (f y) < t :=
    eventually_gt_atTop (max F (f y))
  obtain ⟨R, hRsmall, hRlarge⟩ := (hsmall.and hlarge).exists
  have hFR : F < R := (le_max_left _ _).trans_lt hRlarge
  have hfyR : f y < R := (le_max_right _ _).trans_lt hRlarge
  have hn : 0 ≤ n := by positivity
  have hn1 : 1 ≤ n := by
    dsimp only [n]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (NeZero.ne (Module.finrank Real E))
  have hRpos : 0 < R := by
    have hFlarge : 1 ≤ F := by
      calc
        1 ≤ 2 * n + 1 := by linarith
        _ ≤ F := le_max_right _ _
    linarith
  let L : Set M := {x | f x ≤ R}
  have hL_eq : L = (f : M → Real) ⁻¹' Set.Icc 0 R := by
    ext x
    simp only [L, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
    exact (and_iff_right (hpos x).le).symm
  have hLcompact : IsCompact L := by
    rw [hL_eq]
    exact (normalizedGradientRicciSoliton_potential_isProperMap (I := I) h).isCompact_preimage
      isCompact_Icc
  have hp₀L : MetricUnitTangent.base (I := I) (M := M) p₀ ∈ L := by
    change f y ≤ R
    exact hfyR.le
  have hqcont : Continuous q :=
    metricUnit_quadCont (I := I) (M := M) g T
  have hunitCompact : IsCompact
      {z : MetricUnitTangent (I := I) (M := M) g |
        MetricUnitTangent.base (I := I) (M := M) z ∈ L} :=
    metricUnitOn_compact (I := I) (M := M) g hLcompact
  obtain ⟨z₀, hz₀L, hz₀min⟩ :=
    hunitCompact.exists_isMinOn ⟨p₀, hp₀L⟩ hqcont.continuousOn
  have hout (z : MetricUnitTangent (I := I) (M := M) g)
      (hz : R < f (MetricUnitTangent.base (I := I) (M := M) z)) :
      q p₀ < q z := by
    let x := MetricUnitTangent.base (I := I) (M := M) z
    let v := MetricUnitTangent.vec (I := I) (M := M) z
    have hp1 : f x ^ (-1 : Real) ≤ R ^ (-1 : Real) :=
      Real.rpow_le_rpow_of_nonpos hRpos hz.le (by norm_num)
    have hp2 : f x ^ (-2 : Real) ≤ R ^ (-2 : Real) :=
      Real.rpow_le_rpow_of_nonpos hRpos hz.le (by norm_num)
    have hBx : B x ≤ R ^ (-1 : Real) + n * R ^ (-2 : Real) := by
      change f x ^ (-1 : Real) + n * f x ^ (-2 : Real) ≤ _
      nlinarith
    have hRicnonneg : 0 ≤ ricciTensor (I := I) g x v v :=
      ricciTensor_nonneg_of_sectionalNonnegative (I := I) g x (hsec x) v
    have hunit : g.inner x v v = 1 :=
      MetricUnitTangent.unit (I := I) (M := M) z
    have hcB : c * B x ≤ c *
        (R ^ (-1 : Real) + n * R ^ (-2 : Real)) :=
      mul_le_mul_of_nonneg_left hBx hc.le
    change q p₀ < quad02 (I := I) (M := M) (T x) v
    rw [hTquad, hunit, mul_one]
    nlinarith
  have hz₀global : ∀ z : MetricUnitTangent (I := I) (M := M) g,
      q z₀ ≤ q z := by
    intro z
    by_cases hzL : MetricUnitTangent.base (I := I) (M := M) z ∈ L
    · exact hz₀min hzL
    · have hzR : R < f (MetricUnitTangent.base (I := I) (M := M) z) := by
        change ¬ f (MetricUnitTangent.base (I := I) (M := M) z) ≤ R at hzL
        exact lt_of_not_ge hzL
      exact (hz₀min hp₀L).trans (hout z hzR).le
  let x₀ := MetricUnitTangent.base (I := I) (M := M) z₀
  let v₀ := MetricUnitTangent.vec (I := I) (M := M) z₀
  have hv₀unit : g.inner x₀ v₀ v₀ = 1 :=
    MetricUnitTangent.unit (I := I) (M := M) z₀
  have hz₀neg : q z₀ < 0 := (hz₀min hp₀L).trans_lt hp₀neg
  have hTsym : ∀ (x : M) (v w : TangentSpace I x),
      T x (vec2 (I := I) v w) = T x (vec2 (I := I) w v) := by
    intro x v w
    change metricRicciAt (I := I) (M := M) g x (vec2 (I := I) v w) -
        U x (vec2 (I := I) v w) =
      metricRicciAt (I := I) (M := M) g x (vec2 (I := I) w v) -
        U x (vec2 (I := I) w v)
    rw [metricRicciAt_apply_eq_ricciTensor, metricRicciAt_apply_eq_ricciTensor]
    change ricciTensor (I := I) g x v w - cB x * g.inner x v w =
      ricciTensor (I := I) g x w v - cB x * g.inner x w v
    rw [ricciTensor_symm (I := I) g x v w, g.symm x v w]
  have hminimum : ∀ (x : M) (v : TangentSpace I x),
      g.inner x v v = 1 →
        quad02 (I := I) (M := M) (T x₀) v₀ ≤
          quad02 (I := I) (M := M) (T x) v := by
    intro x v hv
    let z : MetricUnitTangent (I := I) (M := M) g :=
      ⟨(⟨x, v⟩ : TangentBundle I M), hv⟩
    exact hz₀global z
  have hweightedT : 0 ≤ quad02 (I := I) (M := M)
      (weightedRoughLaplacian0S (I := I) g f T x₀) v₀ :=
    weightedRoughLaplacian0S_quad_nonnegative_at_unit_global_min
      (I := I) g f T x₀ v₀ hv₀unit hTsym hminimum
  have hx₀notK : ¬ f x₀ ≤ F := by
    intro hxK
    have hlower := hcK x₀ hxK v₀
    have hTnonneg : 0 ≤ quad02 (I := I) (M := M) (T x₀) v₀ := by
      rw [hTquad]
      simpa [B, hpos] using sub_nonneg.mpr hlower
    change quad02 (I := I) (M := M) (T x₀) v₀ < 0 at hz₀neg
    linarith
  have hx₀large : 2 * (Module.finrank Real E : Real) ≤ f x₀ := by
    have hFx₀ : F < f x₀ := lt_of_not_ge hx₀notK
    change 2 * n ≤ f x₀
    have hFlarge : 2 * n + 1 ≤ F := le_max_right _ _
    linarith
  have hweightedB :=
    normalizedGradientRicciSoliton_weightedLaplacian_reciprocalPotentialBarrier_ge
      (I := I) h hpos x₀ hx₀large
  have hweightedRic :=
    gradientRicciSoliton_weightedRoughLaplacian_ricci
      (I := I) h.2.1 x₀
  have hweightedU := weightedRoughLaplacian0S_smul_metric
    (I := I) g f cB x₀
  have hweightedcB := weightedLaplacian_const_smul
    (I := I) g f B c x₀
  have hcurvnonneg : 0 ≤ curvatureRicciContractionAt
      (I := I) (M := M) g x₀ (vec2 (I := I) v₀ v₀) :=
    curvatureRicciContractionAt_nonneg_of_sectionalNonnegative
      (I := I) g x₀ (hsec x₀) v₀
  rw [show T = metricRicci (I := I) (M := M) g - U by rfl,
    weightedRoughLaplacian0S_sub] at hweightedT
  rw [hweightedRic, hweightedU] at hweightedT
  simp only [one_smul] at hweightedT
  change 0 ≤
    (metricRicciAt (I := I) (M := M) g x₀ -
      2 • curvatureRicciContractionAt (I := I) (M := M) g x₀ -
      weightedLaplacian (I := I) g f cB x₀ • metric x₀)
        (fun _ : Fin 2 => v₀) at hweightedT
  have hv₀slots : (fun _ : Fin 2 => v₀) = vec2 (I := I) v₀ v₀ := by
    funext i
    fin_cases i <;> rfl
  rw [hv₀slots] at hweightedT
  rw [Tensor0SSpace.sub_apply, Tensor0SSpace.sub_apply,
    Tensor0SSpace.smul_apply,
    metricRicciAt_apply_eq_ricciTensor, metricTensorField_apply] at hweightedT
  simp only [smul_eq_mul] at hweightedT
  change weightedLaplacian (I := I) g f B x₀ ≥ B x₀ at hweightedB
  change weightedLaplacian (I := I) g f cB x₀ =
      c * weightedLaplacian (I := I) g f B x₀ at hweightedcB
  rw [hweightedcB] at hweightedT
  change 0 ≤
    ricciTensor (I := I) g x₀ v₀ v₀ -
      (2 • curvatureRicciContractionAt (I := I) (M := M) g x₀)
        (vec2 (I := I) v₀ v₀) -
      c * weightedLaplacian (I := I) g f B x₀ *
        g.inner x₀ v₀ v₀ at hweightedT
  rw [hv₀unit, mul_one] at hweightedT
  have hTneg : ricciTensor (I := I) g x₀ v₀ v₀ - c * B x₀ < 0 := by
    change quad02 (I := I) (M := M) (T x₀) v₀ < 0 at hz₀neg
    rw [hTquad, hv₀unit, mul_one] at hz₀neg
    exact hz₀neg
  have htwo :
      (2 • curvatureRicciContractionAt (I := I) (M := M) g x₀)
          (vec2 (I := I) v₀ v₀) =
        2 * curvatureRicciContractionAt (I := I) (M := M) g x₀
          (vec2 (I := I) v₀ v₀) := by
    rw [two_smul, Tensor0SSpace.add_apply]
    ring
  rw [htwo] at hweightedT
  have hcB_le : c * B x₀ ≤
      c * weightedLaplacian (I := I) g f B x₀ :=
    mul_le_mul_of_nonneg_left hweightedB hc.le
  linarith

theorem normalizedGradientRicciSoliton_ricci_reciprocalPotentialBarrier_lower
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hsec : ∀ x : M, metricRm04At (I := I) (M := M) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (hRic : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < ricciTensor (I := I) g x v v) :
    ∃ c : Real, 0 < c ∧ ∀ (x : M) (v : TangentSpace I x),
      c * reciprocalPotentialBarrier (I := I) f
          (normalizedGradientRicciSoliton_potential_pos_of_ricci_pos
            (I := I) h hRic) x * g.inner x v v ≤
        ricciTensor (I := I) g x v v ∧
      c / f x * g.inner x v v ≤
        c * reciprocalPotentialBarrier (I := I) f
          (normalizedGradientRicciSoliton_potential_pos_of_ricci_pos
            (I := I) h hRic) x * g.inner x v v := by
  obtain ⟨c, hc, hbarrier⟩ :=
    normalizedGradientRicciSoliton_exists_ricci_reciprocalPotentialBarrier_lower
      (I := I) h hsec hRic
  let hpos : ∀ y : M, 0 < f y :=
    normalizedGradientRicciSoliton_potential_pos_of_ricci_pos
      (I := I) h hRic
  refine ⟨c, hc, ?_⟩
  intro x v
  refine ⟨hbarrier x v, ?_⟩
  have hBge : f x ^ (-1 : Real) ≤
      reciprocalPotentialBarrier (I := I) f hpos x := by
    change f x ^ (-1 : Real) ≤
      f x ^ (-1 : Real) + (Module.finrank Real E : Real) * f x ^ (-2 : Real)
    have hn : 0 ≤ (Module.finrank Real E : Real) := by positivity
    have hp : 0 ≤ f x ^ (-2 : Real) :=
      (Real.rpow_pos_of_pos (hpos x) _).le
    exact le_add_of_nonneg_right (mul_nonneg hn hp)
  have hcoef : c / f x ≤ c * reciprocalPotentialBarrier (I := I) f hpos x := by
    have hmul := mul_le_mul_of_nonneg_left hBge hc.le
    simpa only [div_eq_mul_inv, Real.rpow_neg_one] using hmul
  have hmetric : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · subst hv
      simp
    · exact (g.pos x v hv).le
  exact mul_le_mul_of_nonneg_right hcoef hmetric

theorem normalizedGradientRicciSoliton_scalar_lower_bound_by_min_rank_potential
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hsec : ∀ x : M, metricRm04At (I := I) (M := M) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (hRic : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < ricciTensor (I := I) g x v v) :
    ∃ a : Real, 0 < a ∧ ∀ x : M,
      min (Module.finrank Real E : Real) (a * f x) ≤
        metricScalarAt (I := I) g x := by
  classical
  let hpos : ∀ x : M, 0 < f x :=
    normalizedGradientRicciSoliton_potential_pos_of_ricci_pos
      (I := I) h hRic
  let B : C^∞⟮I, M; Real⟯ := reciprocalPotentialBarrier (I := I) f hpos
  obtain ⟨c, hc, hbarrier⟩ :=
    normalizedGradientRicciSoliton_exists_ricci_reciprocalPotentialBarrier_lower
      (I := I) h hsec hRic
  let n : Real := Module.finrank Real E
  let L : Real := n / c
  let a : Real := (1 / 2 : Real) * Real.exp (-L)
  have ha : 0 < a := mul_pos (by norm_num) (Real.exp_pos _)
  refine ⟨a, ha, ?_⟩
  intro x
  have hRicInv (y : M) (v : TangentSpace I y) :
      c / f y * g.inner y v v ≤ ricciTensor (I := I) g y v v := by
    have hBge : (f y)⁻¹ ≤ B y := by
      change (f y)⁻¹ ≤ f y ^ (-1 : Real) + n * f y ^ (-2 : Real)
      rw [Real.rpow_neg_one]
      have hn : 0 ≤ n := by positivity
      have hp2 : 0 ≤ f y ^ (-2 : Real) :=
        (Real.rpow_pos_of_pos (hpos y) _).le
      exact le_add_of_nonneg_right (mul_nonneg hn hp2)
    have hcoef : c / f y ≤ c * B y := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hBge hc.le
    have hmetric : 0 ≤ g.inner y v v := by
      by_cases hv : v = 0
      · subst hv
        simp
      · exact (g.pos y v hv).le
    calc
      c / f y * g.inner y v v ≤ c * B y * g.inner y v v :=
        mul_le_mul_of_nonneg_right hcoef hmetric
      _ ≤ ricciTensor (I := I) g y v v := by
        simpa [B, hpos] using hbarrier y v
  obtain ⟨γ, hγ0, hγ⟩ :=
    gradientRicciSoliton_exists_globalIntegralCurve_potential
      (I := I) g f 1 h.1 h.2.1 x
  let R : Real → Real := (fun y : M => metricScalarAt (I := I) g y) ∘ γ
  let F : Real → Real := (f : M → Real) ∘ γ
  have hRderiv (s : Real) : HasDerivAt R
      (2 * ricciTensor (I := I) g (γ s)
        (gradFun (I := I) g f (γ s)) (gradFun (I := I) g f (γ s))) s := by
    simpa [R] using
      gradientRicciSoliton_hasDerivAt_scalar_comp_integralCurve
        (I := I) h.2.1 hγ s
  have hRicNonneg : ∀ (y : M) (v : TangentSpace I y),
      0 ≤ ricciTensor (I := I) g y v v := by
    intro y v
    exact ricciTensor_nonneg_of_sectionalNonnegative (I := I) g y (hsec y) v
  have hRmono : Monotone R := by
    simpa [R] using
      gradientRicciSoliton_scalar_comp_integralCurve_monotone_of_ricci_nonneg
        (I := I) h.2.1 hRicNonneg hγ
  have hFanti : Antitone (fun s : Real => Real.exp (-s) * F s) := by
    simpa [F] using
      normalizedGradientRicciSoliton_exp_neg_mul_potential_comp_integralCurve_antitone
        (I := I) h hγ
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E))
  have hL : 0 < L := div_pos hn hc
  by_cases hsmall : ∀ s : Real, s ∈ Set.Icc (-L) 0 → R s / F s ≤ 1 / 2
  · let S : Real → Real := R - fun s => c * s
    have hSderiv (s : Real) : HasDerivAt S
        (2 * ricciTensor (I := I) g (γ s)
          (gradFun (I := I) g f (γ s)) (gradFun (I := I) g f (γ s)) - c) s := by
      simpa [S] using (hRderiv s).sub ((hasDerivAt_id s).const_mul c)
    have hderivNonneg (s : Real) (hs : s ∈ Set.Icc (-L) 0) :
        0 ≤ 2 * ricciTensor (I := I) g (γ s)
            (gradFun (I := I) g f (γ s)) (gradFun (I := I) g f (γ s)) - c := by
      let V := gradFun (I := I) g f (γ s)
      let G := g.inner (γ s) V V
      have hpot := normalizedGradientRicciSoliton_potential_equation (I := I) h (γ s)
      change R s + G = F s at hpot
      have hFpos : 0 < F s := hpos (γ s)
      have hratio : 1 / 2 ≤ G / F s := by
        have hsum : R s / F s + G / F s = 1 := by
          field_simp [hFpos.ne']
          linarith
        linarith [hsmall s hs]
      have hcG : c / 2 ≤ c / F s * G := by
        calc
          c / 2 = c * (1 / 2) := by ring
          _ ≤ c * (G / F s) := mul_le_mul_of_nonneg_left hratio hc.le
          _ = c / F s * G := by ring
      have hric := hRicInv (γ s) V
      change c / F s * G ≤ ricciTensor (I := I) g (γ s) V V at hric
      linarith
    have hSdiff : DifferentiableOn Real S (Set.Icc (-L) 0) := by
      intro s hs
      exact (hSderiv s).differentiableAt.differentiableWithinAt
    have hSmono : MonotoneOn S (Set.Icc (-L) 0) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (-L) 0) hSdiff.continuousOn
        (hSdiff.mono interior_subset) (by
          intro s hs
          rw [(hSderiv s).deriv]
          exact hderivNonneg s (interior_subset hs))
    have hnegL : -L ≤ 0 := by linarith
    have hcompare := hSmono (a := -L) (b := 0)
      ⟨le_rfl, hnegL⟩ ⟨hnegL, le_rfl⟩ hnegL
    have hscalarNonneg := normalizedGradientRicciSoliton_scalar_nonneg
      (I := I) h (γ (-L))
    have hcL : c * L = n := by
      dsimp only [L]
      field_simp [hc.ne']
    have hnR : n ≤ R 0 := by
      change R (-L) - c * (-L) ≤ R 0 - c * 0 at hcompare
      rw [mul_zero, sub_zero] at hcompare
      change 0 ≤ R (-L) at hscalarNonneg
      nlinarith [hcL]
    have hR0 : R 0 = metricScalarAt (I := I) g x := by
      simp [R, hγ0]
    rw [hR0] at hnR
    exact (min_le_left n (a * f x)).trans hnR
  · simp only [not_forall, not_le] at hsmall
    obtain ⟨s, hs, hratio⟩ := hsmall
    have hRforward : R s ≤ R 0 := hRmono hs.2
    have hweightedPotential := hFanti hs.2
    have hFs : Real.exp s * F 0 ≤ F s := by
      have hmul := mul_le_mul_of_nonneg_left hweightedPotential (Real.exp_pos s).le
      calc
        Real.exp s * F 0 = Real.exp s * (Real.exp (-0) * F 0) := by simp
        _ ≤ Real.exp s * (Real.exp (-s) * F s) := hmul
        _ = F s := by
          rw [← mul_assoc, ← Real.exp_add]
          simp
    have hexp : Real.exp (-L) ≤ Real.exp s :=
      Real.exp_le_exp.mpr hs.1
    have hF0pos : 0 < F 0 := hpos (γ 0)
    have hFlow : Real.exp (-L) * F 0 ≤ F s :=
      (mul_le_mul_of_nonneg_right hexp hF0pos.le).trans hFs
    have hhalf : (1 / 2 : Real) * F s < R s := by
      exact (lt_div_iff₀ (hpos (γ s))).mp hratio
    have haf : a * f x < R s := by
      have hγf : F 0 = f x := by simp [F, hγ0]
      calc
        a * f x = (1 / 2 : Real) * (Real.exp (-L) * F 0) := by
          rw [hγf]
          simp [a]
          ring
        _ ≤ (1 / 2 : Real) * F s :=
          mul_le_mul_of_nonneg_left hFlow (by norm_num)
        _ < R s := hhalf
    have hR0 : R 0 = metricScalarAt (I := I) g x := by
      simp [R, hγ0]
    rw [hR0] at hRforward
    exact (min_le_right n (a * f x)).trans (haf.le.trans hRforward)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank Real E)] [ConnectedSpace M] in
theorem normalizedGradientRicciSoliton_integral_scalar_le_rank_half_mul_volume_on_lt_sublevel
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f) (t : Real)
    (hcompact : IsCompact {x : M | f x ≤ t}) :
    ∫ x in {x : M | f x < t}, metricScalarAt (I := I) g x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
      (Module.finrank Real E : Real) / 2 *
        (riemannianVolumeMeasure (I := I) (M := M) g).real {x : M | f x < t} := by
  let mu : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  let K : Set M := {x : M | f x ≤ t}
  let U : Set M := {x : M | f x < t}
  let _ : IsFiniteMeasureOnCompacts mu :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hUK : U ⊆ K := by
    intro x hx
    change f x < t at hx
    change f x ≤ t
    exact hx.le
  have hscalar_int : IntegrableOn (metricScalarAt (I := I) g) U mu :=
    ((metricScalar_smooth (I := I) (M := M) g).continuous.continuousOn.integrableOn_compact
      hcompact).mono_set hUK
  have hlap_int : IntegrableOn (ΔG (I := I) g f) U mu :=
    ((Δ_g_contMDiff (I := I) g f).continuous.continuousOn.integrableOn_compact
      hcompact).mono_set hUK
  have htrace_integral :
      (∫ x in U, metricScalarAt (I := I) g x ∂mu) +
          ∫ x in U, ΔG (I := I) g f x ∂mu =
        ∫ _x in U, (Module.finrank Real E : Real) / 2 ∂mu := by
    rw [← integral_add hscalar_int hlap_int]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simpa only [mul_one] using gradientRicciSoliton_trace (I := I) h.2.1 x
  have hlap_nonneg : 0 ≤ ∫ x in U, ΔG (I := I) g f x ∂mu := by
    exact DifferentialGeometry.Integral.DivergenceTheorem.integral_laplacian_nonneg_on_lt_sublevel_of_compact
      (I := I) g f t hcompact
  have hconst :
      ∫ _x in U, (Module.finrank Real E : Real) / 2 ∂mu =
        (Module.finrank Real E : Real) / 2 * mu.real U := by
    rw [MeasureTheory.integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    ring
  rw [hconst] at htrace_integral
  change (∫ x in U, metricScalarAt (I := I) g x ∂mu) ≤ _
  linarith

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/MunteanuWang.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/MunteanuWangCompactness.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ENNReal Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

open Curvature Operator
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem normalizedGradientRicciSoliton_compactSpace_of_sectionalNonnegative_ricci_pos
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hsec : ∀ x : M, metricRm04At (I := I) (M := M) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (hRic : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < ricciTensor (I := I) g x v v) :
    CompactSpace M := by
  by_contra hnoncompact
  let _ : NoncompactSpace M := not_compactSpace_iff.mp hnoncompact
  let mu : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  let _ : IsFiniteMeasureOnCompacts mu :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  let n : Real := Module.finrank Real E
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E))
  have hRicLower : Riemannian.BonnetMyers.RicciBoundedBelow (I := I) g 0 := by
    intro x v
    simpa only [zero_mul] using
      ricciTensor_nonneg_of_sectionalNonnegative (I := I) g x (hsec x) v
  have hmu_top : mu Set.univ = ⊤ := by
    exact Riemannian.VolumeComparison.riemannianVolumeMeasure_univ_eq_top_of_complete_noncompact_ricci_nonnegative
      (I := I) g h.1 hRicLower
  obtain ⟨a, ha, hscalar⟩ :=
    normalizedGradientRicciSoliton_scalar_lower_bound_by_min_rank_potential
      (I := I) h hsec hRic
  let c : Real := n / a
  have hc : 0 < c := div_pos hn ha
  let K : Set M := {x : M | f x ≤ c}
  have hpos : ∀ x : M, 0 < f x :=
    normalizedGradientRicciSoliton_potential_pos_of_ricci_pos (I := I) h hRic
  have sublevel_compact (s : Real) (hs : 0 ≤ s) :
      IsCompact {x : M | f x ≤ s} := by
    have heq : {x : M | f x ≤ s} = (f : M → Real) ⁻¹' Set.Icc 0 s := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
      exact (and_iff_right (hpos x).le).symm
    rw [heq]
    exact (normalizedGradientRicciSoliton_potential_isProperMap (I := I) h).isCompact_preimage
      isCompact_Icc
  have hKcompact : IsCompact K := by
    exact sublevel_compact c hc.le
  have hKmeas : MeasurableSet K := hKcompact.measurableSet
  let A : Nat → Set M := fun j => {x : M | f x < j}
  have hAmono : Monotone A := by
    intro j k hjk x hx
    change f x < (j : Real) at hx
    change f x < (k : Real)
    exact hx.trans_le (Nat.cast_le.mpr hjk)
  have hAunion : (⋃ j : Nat, A j) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, A, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨j, hj⟩ := exists_nat_gt (f x)
    exact ⟨j, hj⟩
  have hsup : (⨆ j : Nat, mu (A j)) = ⊤ := by
    rw [← hmu_top, ← hAunion]
    exact hAmono.measure_iUnion.symm
  let B : Real := 2 * mu.real K
  have hB : 0 ≤ B := mul_nonneg (by norm_num) measureReal_nonneg
  obtain ⟨j, hj⟩ := (iSup_eq_top.mp hsup) (ENNReal.ofReal B) (by simp)
  let t : Real := max (j : Real) (c + 1)
  let U : Set M := {x : M | f x < t}
  have hct : c < t := by
    exact lt_of_lt_of_le (lt_add_one c) (le_max_right _ _)
  have ht : 0 < t := hc.trans hct
  have hUcompact : IsCompact {x : M | f x ≤ t} :=
    sublevel_compact t ht.le
  have hUfinite : mu U ≠ ⊤ := by
    apply ne_of_lt
    exact (measure_mono (by
      intro x hx
      change f x < t at hx
      exact hx.le)).trans_lt hUcompact.measure_lt_top
  have hAjU : A j ⊆ U := by
    intro x hx
    change f x < (j : Real) at hx
    change f x < t
    exact hx.trans_le (le_max_left _ _)
  have hAjfinite : mu (A j) ≠ ⊤ :=
    measure_ne_top_of_subset hAjU hUfinite
  have hBltAj : B < mu.real (A j) := by
    exact (ENNReal.ofReal_lt_iff_lt_toReal hB hAjfinite).mp hj
  have hvolume_large : 2 * mu.real K < mu.real U := by
    exact hBltAj.trans_le (measureReal_mono hAjU hUfinite)
  have hKsubU : K ⊆ U := by
    intro x hx
    change f x ≤ c at hx
    change f x < t
    exact hx.trans_lt hct
  have hUmeas : MeasurableSet U :=
    (isOpen_lt f.contMDiff.continuous continuous_const).measurableSet
  have hscalar_int : IntegrableOn (metricScalarAt (I := I) g) U mu :=
    ((metricScalar_smooth (I := I) (M := M) g).continuous.continuousOn.integrableOn_compact
      hUcompact).mono_set fun x hx => by
        change f x < t at hx
        exact hx.le
  let S : Set M := U \ K
  have hSsubU : S ⊆ U := sdiff_subset
  have hSmeas : MeasurableSet S := hUmeas.diff hKmeas
  have hSfinite : mu S ≠ ⊤ := measure_ne_top_of_subset hSsubU hUfinite
  have hscalar_intS : IntegrableOn (metricScalarAt (I := I) g) S mu :=
    hscalar_int.mono_set hSsubU
  have hscalar_outside (x : M) (hx : x ∈ S) :
      n ≤ metricScalarAt (I := I) g x := by
    have hfc : c < f x := by
      exact lt_of_not_ge hx.2
    have hac : a * c = n := by
      dsimp only [c]
      field_simp [ha.ne']
    have hnaf : n ≤ a * f x := by
      nlinarith
    simpa only [n, min_eq_left hnaf] using hscalar x
  have hlowerS : n * mu.real S ≤
      ∫ x in S, metricScalarAt (I := I) g x ∂mu :=
    setIntegral_ge_of_const_le_real hSmeas hSfinite hscalar_outside hscalar_intS
  have hnonneg : 0 ≤ᵐ[mu.restrict U] metricScalarAt (I := I) g :=
    Filter.Eventually.of_forall fun x =>
      normalizedGradientRicciSoliton_scalar_nonneg (I := I) h x
  have hmonoset :
      (∫ x in S, metricScalarAt (I := I) g x ∂mu) ≤
        ∫ x in U, metricScalarAt (I := I) g x ∂mu :=
    setIntegral_mono_set hscalar_int hnonneg
      (Filter.Eventually.of_forall hSsubU)
  have hdiff : mu.real S = mu.real U - mu.real K := by
    exact measureReal_sdiff hKsubU hKmeas hUfinite
  have hlower : n * (mu.real U - mu.real K) ≤
      ∫ x in U, metricScalarAt (I := I) g x ∂mu := by
    rw [← hdiff]
    exact hlowerS.trans hmonoset
  have hupper :=
    normalizedGradientRicciSoliton_integral_scalar_le_rank_half_mul_volume_on_lt_sublevel
      (I := I) h t hUcompact
  change (∫ x in U, metricScalarAt (I := I) g x ∂mu) ≤
    n / 2 * mu.real U at hupper
  have hgap : 0 < mu.real U - 2 * mu.real K := by
    linarith
  have hpositive := mul_pos hn hgap
  have hstrict : n / 2 * mu.real U < n * (mu.real U - mu.real K) := by
    nlinarith
  linarith

theorem munteanu_wang_compactness
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {sigma : Real}
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma)
    (hsigma : 0 < sigma)
    (hsec : ∀ x : M, metricRm04At (I := I) (M := M) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (hRic : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < ricciTensor (I := I) g x v v) :
    CompactSpace M := by
  obtain ⟨C, hnormalized⟩ :=
    gradientRicciSoliton_exists_normalized
      (I := I) hcomplete hsol hsigma
  let gHat : SmoothRiemannianMetric I M :=
    scaleMetric (I := I) sigma hsigma g
  let fHat : C^∞⟮I, M; Real⟯ :=
    f + ContMDiffMap.const (I := I)
      (I' := modelWithCornersSelf Real Real) (M := M) (n := ∞) (C / sigma)
  have hsecHat : ∀ x : M, metricRm04At (I := I) (M := M) gHat x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M) := by
    intro x
    apply (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff
      (I := I) (M := M) gHat x).mpr
    intro v w
    rw [show gHat = scaleMetric (I := I) sigma hsigma g by rfl,
      Curvature.metricRmStandard_scale]
    exact mul_nonneg hsigma.le
      ((metricRm04At_mem_tensor04SectionalNonnegativeCone_iff
        (I := I) (M := M) g x).mp (hsec x) v w)
  have hRicHat : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < ricciTensor (I := I) gHat x v v := by
    intro x v hv
    rw [show gHat = scaleMetric (I := I) sigma hsigma g by rfl,
      Curvature.ricciTensor_scaleMetric]
    exact hRic x v hv
  exact normalizedGradientRicciSoliton_compactSpace_of_sectionalNonnegative_ricci_pos
    (I := I) (g := gHat) (f := fHat) hnormalized hsecHat hRicHat

theorem positive_sectional_gradientRicciSoliton_compactness
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {sigma : Real}
    (hdim : 2 ≤ Module.finrank Real E)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma)
    (hsigma : 0 < sigma)
    (hsec : ∀ (x : M) (v w : TangentSpace I x),
      LinearIndependent Real (vec2 (I := I) v w) →
        0 < metricRm04StandardAt (I := I) (M := M) g x v w w v) :
    CompactSpace M := by
  apply munteanu_wang_compactness (I := I) hcomplete hsol hsigma
  · intro x
    apply (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff
      (I := I) (M := M) g x).mpr
    intro v w
    by_cases hli : LinearIndependent Real (vec2 (I := I) v w)
    · exact (hsec x v w hli).le
    · by_cases hw : w = 0
      · subst w
        change 0 ≤ metricRm04At (I := I) (M := M) g x
          (vec4 (I := I) v 0 0 v)
        have hzero := (metricRm04At (I := I) (M := M) g x).map_update_zero
          (vec4 (I := I) v 0 0 v) (1 : Fin 4)
        have hupdate : Function.update (vec4 (I := I) v 0 0 v)
            (1 : Fin 4) 0 = vec4 (I := I) v 0 0 v := by
          funext a
          fin_cases a <;> simp [vec4, Function.update]
        rw [hupdate] at hzero
        exact hzero.ge
      · have hdep : ∃ r : Real, r • w = v := by
          rw [linearIndependent_fin2] at hli
          have hli' : ¬ (w ≠ 0 ∧ ∀ r : Real, r • w ≠ v) := by
            simpa [vec2] using hli
          obtain ⟨r, hr⟩ := Classical.not_forall.mp (fun h => hli' ⟨hw, h⟩)
          exact ⟨r, not_ne_iff.mp hr⟩
        obtain ⟨r, hr⟩ := hdep
        have hskew :=
          (mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp
            (metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (M := M) g x)).1 w w w w
        have hzero : metricRm04StandardAt (I := I) (M := M) g x w w w w = 0 := by
          change metricRm04StandardAt (I := I) (M := M) g x w w w w =
            -metricRm04StandardAt (I := I) (M := M) g x w w w w at hskew
          linarith
        rw [← hr]
        change 0 ≤ metricRm04At (I := I) (M := M) g x
          (vec4 (I := I) (r • w) w w (r • w))
        have hsmul0 := (metricRm04At (I := I) (M := M) g x).map_update_smul
          (vec4 (I := I) w w w w) (0 : Fin 4) r w
        have hupdate0 (z : TangentSpace I x) :
            Function.update (vec4 (I := I) w w w w) (0 : Fin 4) z =
              vec4 (I := I) z w w w := by
          funext a
          fin_cases a <;> simp [vec4, Function.update]
        rw [hupdate0, hupdate0] at hsmul0
        have hsmul3 := (metricRm04At (I := I) (M := M) g x).map_update_smul
          (vec4 (I := I) (r • w) w w w) (3 : Fin 4) r w
        have hupdate3 (z : TangentSpace I x) :
            Function.update (vec4 (I := I) (r • w) w w w) (3 : Fin 4) z =
              vec4 (I := I) (r • w) w w z := by
          funext a
          fin_cases a <;> simp [vec4, Function.update]
        rw [hupdate3, hupdate3] at hsmul3
        rw [hsmul3, hsmul0]
        have hzero' : metricRm04At (I := I) (M := M) g x
            (vec4 (I := I) w w w w) = 0 := by
          simpa only [metricRm04StandardAt_apply] using hzero
        simp only [hzero', smul_zero, le_refl]
  · intro x v hv
    apply Riemannian.BonnetMyers.ricci_pos_of_sec
      (I := I) g x (by omega) (fun a b ha hb hab => ?_) hv
    apply hsec x a b
    rw [linearIndependent_fin2]
    simp only [vec2]
    refine ⟨hb, ?_⟩
    intro r hr
    have hinner : r * g.inner x b b = 0 := by
      calc
        r * g.inner x b b = g.inner x (r • b) b := by
          rw [(g.inner x).map_smul, smul_apply, smul_eq_mul]
        _ = g.inner x a b := congrArg (fun z => g.inner x z b) hr
        _ = 0 := hab
    have hbb : 0 < g.inner x b b := g.pos x b hb
    have hrzero : r = 0 := by
      nlinarith
    rw [hrzero, zero_smul] at hr
    exact ha hr.symm

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/MunteanuWangCompactness.lean ======
