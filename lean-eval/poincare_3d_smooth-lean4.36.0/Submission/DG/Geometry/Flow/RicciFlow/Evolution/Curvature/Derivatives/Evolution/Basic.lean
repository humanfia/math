-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/Derivatives/First.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Evolution/Basic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.Scalar.AffineBarrier
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Curvature.NormEvolution
import Submission.DG.Geometry.Flow.RicciFlow.Preservation.ScalarLowerBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.Frame
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Curvature.NormHeatEquation
import Submission.DG.Geometry.Metric.QuadraticBounds.FiniteArrayNorm

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/Derivatives/First.lean ======
section


open DifferentialGeometry.Analysis.Parabolic (scalar_subsolution_affine_bound)

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [T2Space M]

def NablaRm04NormHeatBoundOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (nablaRmNormSq nablaRmNormLap rmNormSq : Real -> M -> Real) (cReact : Real) : Prop :=
  ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
    ∃ d : Real,
      HasDerivWithinAt
        (fun s : Real => nablaRmNormSq s x)
        d
        D.carrier
        (t : Real) ∧
      d <= nablaRmNormLap (t : Real) x +
        cReact * Real.sqrt (rmNormSq (t : Real) x) * nablaRmNormSq (t : Real) x

def bernsteinConstant (cReact alpha : Real) : Real :=
  (1 + cReact * alpha) * (1 + 16 * alpha)

omit [CompleteSpace E] [T2Space M] in
theorem bernstein_first_derivative_estimate
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real) (hT : 0 < T)
    (u v uLap vLap reaction : Real -> M -> Real)
    (cReact K alpha : Real)
    (hcReact : 0 <= cReact) (hK : 0 < K) (halpha : 0 <= alpha)
    (hslab : Set.Icc 0 T ⊆ D.carrier)
    (hregular : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> t ∈ D.regular)
    (hu_nonneg : ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M, 0 <= u t x)
    (hv_nonneg : ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M, 0 <= v t x)
    (hv_bound : ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M, v t x <= K ^ 2)
    (hTK : T <= alpha / K)
    (hu_heat : NablaRm04NormHeatBoundOn (D := D) u uLap v cReact)
    (hv_heat : Rm04NormHeatEquationOn (D := D) v vLap u reaction)
    (hreaction : ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M,
      |reaction t x| <= 16 * (v t x) ^ ((3 : Real) / 2))
    (huLap : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
      DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) G t
        (fun _y : M => (0 : TangentSpace I _y)) (u t) x = uLap t x)
    (hvLap : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
      DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) G t
        (fun _y : M => (0 : TangentSpace I _y)) (v t) x = vLap t x)
    (hu_space : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) y)
    (hu_grad : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (u t) y) x)
    (hv_space : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real) (v t) y)
    (hv_grad : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (v t) y) x)
    (hF_cont : ContinuousOn
      (fun p : Real × M =>
        ((1 + cReact * alpha) * K ^ 2 + ((1 + cReact * alpha) * (16 * K ^ 3)) * p.1) -
          (p.1 * u p.1 p.2 + (1 + cReact * alpha) * v p.1 p.2))
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T))
    (hF_time : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
      DifferentiableWithinAt Real
        (fun s : Real => s * u s x + (1 + cReact * alpha) * v s x) (Set.Icc 0 T) t)
    (hF_space : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun z : M => t * u t z + (1 + cReact * alpha) * v t z) y)
    (hF_grad : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t)
          (fun z : M => t * u t z + (1 + cReact * alpha) * v t z) y) x) :
    ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
      u t x <= bernsteinConstant cReact alpha * K ^ 2 / t := by
  classical
  set β : Real := 1 + cReact * alpha with hβdef
  have hβ_pos : 0 < β := by
    have : 0 <= cReact * alpha := mul_nonneg hcReact halpha
    simp only [hβdef]; linarith
  let F : Real -> M -> Real := fun s y => s * u s y + β * v s y
  let X : Real -> (x : M) -> TangentSpace I x := fun _t x => (0 : TangentSpace I x)
  set a : Real := β * K ^ 2 with hadef
  set b : Real := β * (16 * K ^ 3) with hbdef
  have hK2 : (0 : Real) <= K ^ 2 := by positivity
  have hsqrt_v_le : ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M,
      Real.sqrt (v t x) <= K := by
    intro t ht x
    have hle : v t x <= K ^ 2 := hv_bound t ht x
    have : Real.sqrt (v t x) <= Real.sqrt (K ^ 2) :=
      Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (le_of_lt hK)] at this
  have ht_sqrt_v_le : ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M,
      t * Real.sqrt (v t x) <= alpha := by
    intro t ht x
    have htK : t * K <= alpha := by
      have htle : t <= alpha / K := le_trans ht.2 hTK
      calc t * K <= (alpha / K) * K := by
              exact mul_le_mul_of_nonneg_right htle (le_of_lt hK)
        _ = alpha := by field_simp
    calc t * Real.sqrt (v t x) <= t * K :=
          mul_le_mul_of_nonneg_left (hsqrt_v_le t ht x) ht.1
      _ <= alpha := htK
  have hsub : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
      DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift (I := I) G T X F t x <=
        b := by
    intro t ht htpos x
    let τ : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D :=
      ⟨t, hregular t ht htpos⟩
    obtain ⟨du, hdu_deriv, hdu_le⟩ := hu_heat τ x
    have hdv_deriv :
        HasDerivWithinAt (fun s : Real => v s x)
          (vLap t x + (-2 * u t x + reaction t x)) D.carrier (t : Real) :=
      hv_heat τ x
    have hdu_slab :
        HasDerivWithinAt (fun s : Real => u s x) du (Set.Icc 0 T) t := by
      simpa [τ] using hdu_deriv.mono hslab
    have hdv_slab :
        HasDerivWithinAt (fun s : Real => v s x)
          (vLap t x + (-2 * u t x + reaction t x)) (Set.Icc 0 T) t := by
      simpa [τ] using hdv_deriv.mono hslab
    have huniq : UniqueDiffWithinAt Real (Set.Icc 0 T) t :=
      (uniqueDiffOn_Icc hT).uniqueDiffWithinAt ht
    have hFtime :
        HasDerivWithinAt (fun s : Real => F s x)
          ((u t x + t * du) + β * (vLap t x + (-2 * u t x + reaction t x)))
          (Set.Icc 0 T) t := by
      have hprod :
          HasDerivWithinAt (fun s : Real => s * u s x)
            (u t x + t * du) (Set.Icc 0 T) t := by
        have hid : HasDerivWithinAt (fun s : Real => s) 1 (Set.Icc 0 T) t :=
          hasDerivWithinAt_id t (Set.Icc 0 T)
        have hmul := hid.mul hdu_slab
        have hfun : (fun s : Real => s * u s x) =
            (fun s : Real => s) * fun s : Real => u s x := by
          rfl
        rw [hfun, show u t x + t * du = 1 * u t x + t * du by ring]
        exact hmul
      have hscaled :
          HasDerivWithinAt (fun s : Real => β * v s x)
            (β * (vLap t x + (-2 * u t x + reaction t x))) (Set.Icc 0 T) t :=
        hdv_slab.const_mul β
      exact hprod.add hscaled
    have hderivWithin :
        derivWithin (fun s : Real => F s x) (Set.Icc 0 T) t =
          (u t x + t * du) + β * (vLap t x + (-2 * u t x + reaction t x)) :=
      hFtime.derivWithin huniq
    have hheatF :
        DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) G t
            (fun _y : M => (0 : TangentSpace I _y)) (F t) x =
          t * uLap t x + β * vLap t x := by
      have hcombo :
          DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) G t
              (fun _y : M => (0 : TangentSpace I _y))
              (fun z : M => t * u t z + β * v t z) x =
            t * DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) G t
                (fun _y : M => (0 : TangentSpace I _y)) (u t) x +
              β * DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) G t
                (fun _y : M => (0 : TangentSpace I _y)) (v t) x :=
        by
          simp only [heatOperatorWithDrift_zero_drift, heatOperator_eq_laplacianAt]
          have htu := mdifferentiableAt_gradientFun_const_mul (G.metric t) t
            (Filter.Eventually.of_forall (hu_space t ht htpos)) (hu_grad t ht htpos x)
          have hβv := mdifferentiableAt_gradientFun_const_mul (G.metric t) β
            (Filter.Eventually.of_forall (hv_space t ht htpos)) (hv_grad t ht htpos x)
          calc
            _ = laplacianAt G t (t • u t) x + laplacianAt G t (β • v t) x :=
              laplacianAt_add G t
                (fun z => (hu_space t ht htpos z).const_smul t)
                (fun z => (hv_space t ht htpos z).const_smul β) htu hβv
            _ = _ := by
              rw [laplacianAt_smul G t t (hu_space t ht htpos) (hu_grad t ht htpos x),
                laplacianAt_smul G t β (hv_space t ht htpos) (hv_grad t ht htpos x)]
      have hFt : F t = (fun z : M => t * u t z + β * v t z) := rfl
      rw [hFt, hcombo, huLap t ht htpos x, hvLap t ht htpos x]
    have hParab :
        DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift (I := I) G T X F t x =
          u t x + (t * (du - uLap t x) + β * (-2 * u t x + reaction t x)) := by
      have hXt : X t = (fun _y : M => (0 : TangentSpace I _y)) := rfl
      rw [DifferentialGeometry.Analysis.Parabolic.parabolicOperatorWithDrift_eq, hderivWithin, hXt,
        hheatF]
      ring
    rw [hParab]
    have hdu_diff : du - uLap t x <= cReact * Real.sqrt (v t x) * u t x := by
      have := hdu_le
      simp only [τ] at this
      linarith
    have hu_nn : 0 <= u t x := hu_nonneg t ht x
    have hv_nn : 0 <= v t x := hv_nonneg t ht x
    have hterm_u :
        t * (du - uLap t x) <= (cReact * alpha) * u t x := by
      have h1 : t * (du - uLap t x) <= t * (cReact * Real.sqrt (v t x) * u t x) :=
        mul_le_mul_of_nonneg_left hdu_diff ht.1
      have h2 : t * (cReact * Real.sqrt (v t x) * u t x)
          = cReact * (t * Real.sqrt (v t x)) * u t x := by ring
      have h3 : cReact * (t * Real.sqrt (v t x)) * u t x
          <= cReact * alpha * u t x := by
        have hca : cReact * (t * Real.sqrt (v t x)) <= cReact * alpha :=
          mul_le_mul_of_nonneg_left (ht_sqrt_v_le t ht x) hcReact
        exact mul_le_mul_of_nonneg_right hca hu_nn
      linarith [h1, h2.le, h2.ge, h3]
    have hreact_le : reaction t x <= 16 * K ^ 3 := by
      have habs : |reaction t x| <= 16 * (v t x) ^ ((3 : Real) / 2) := hreaction t ht x
      have hle1 : reaction t x <= 16 * (v t x) ^ ((3 : Real) / 2) :=
        le_trans (le_abs_self _) habs
      have hpow : (v t x) ^ ((3 : Real) / 2) <= K ^ 3 := by
        have hvle : v t x <= K ^ 2 := hv_bound t ht x
        have hbase : (v t x) ^ ((3 : Real) / 2) <= (K ^ 2) ^ ((3 : Real) / 2) :=
          Real.rpow_le_rpow hv_nn hvle (by norm_num)
        have hKpow : (K ^ 2 : Real) ^ ((3 : Real) / 2) = K ^ 3 := by
          rw [← Real.rpow_natCast K 2, ← Real.rpow_mul (le_of_lt hK),
            ← Real.rpow_natCast K 3]
          norm_num
        rw [hKpow] at hbase
        exact hbase
      calc reaction t x <= 16 * (v t x) ^ ((3 : Real) / 2) := hle1
        _ <= 16 * K ^ 3 := by
            exact mul_le_mul_of_nonneg_left hpow (by norm_num)
    have hβ_react' : β * reaction t x <= β * (16 * K ^ 3) :=
      mul_le_mul_of_nonneg_left hreact_le (le_of_lt hβ_pos)
    have hu_cancel :
        u t x + (cReact * alpha) * u t x + β * (-2 * u t x) <= 0 := by
      have heq : u t x + (cReact * alpha) * u t x + β * (-2 * u t x)
          = -(1 + cReact * alpha) * u t x := by
        simp only [hβdef]; ring
      rw [heq]
      have hcoef : 0 <= (1 + cReact * alpha) := by
        have : 0 <= cReact * alpha := mul_nonneg hcReact halpha
        linarith
      have hmul : 0 <= (1 + cReact * alpha) * u t x := mul_nonneg hcoef hu_nn
      linarith
    rw [hbdef]
    calc u t x + (t * (du - uLap t x) + β * (-2 * u t x + reaction t x))
        <= u t x + ((cReact * alpha) * u t x + β * (-2 * u t x + reaction t x)) := by
            linarith [hterm_u]
      _ = (u t x + (cReact * alpha) * u t x + β * (-2 * u t x)) + β * reaction t x := by
            ring
      _ <= 0 + β * (16 * K ^ 3) := by
            linarith [hβ_react', hu_cancel]
      _ = β * (16 * K ^ 3) := by ring
  have hinitF : ∀ x : M, F 0 x <= a := by
    intro x
    have h0mem : (0 : Real) ∈ Set.Icc 0 T := ⟨le_rfl, le_of_lt hT⟩
    have hv0 : v 0 x <= K ^ 2 := hv_bound 0 h0mem x
    change (0 : Real) * u 0 x + β * v 0 x <= a
    rw [hadef]
    have hbv : β * v 0 x <= β * K ^ 2 :=
      mul_le_mul_of_nonneg_left hv0 (le_of_lt hβ_pos)
    simp only [zero_mul, zero_add]
    exact hbv
  have hPartA :
      ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M, F t x <= a + b * t := by
    apply scalar_subsolution_affine_bound (I := I) G T X F a b
    · simpa only [hadef, hbdef, F] using hF_cont
    · intro t ht htpos x; simpa only [F] using hF_time t ht htpos x
    · intro t ht htpos y; simpa only [F] using hF_space t ht htpos y
    · intro t ht htpos x; simpa only [F] using hF_grad t ht htpos x
    · exact hinitF
    · exact hsub
  intro t ht htpos x
  have hFle : F t x <= a + b * t := hPartA t ht x
  have hv_nn : 0 <= v t x := hv_nonneg t ht x
  have htu_le : t * u t x <= a + b * t := by
    have hβv : 0 <= β * v t x := mul_nonneg (le_of_lt hβ_pos) hv_nn
    have : t * u t x + β * v t x <= a + b * t := hFle
    linarith
  have hbt_le : a + b * t <= bernsteinConstant cReact alpha * K ^ 2 := by
    rw [hadef, hbdef, bernsteinConstant, hβdef]
    have htK : t * K <= alpha := by
      have htle : t <= alpha / K := le_trans ht.2 hTK
      calc t * K <= (alpha / K) * K := mul_le_mul_of_nonneg_right htle (le_of_lt hK)
        _ = alpha := by field_simp
    have hβpos' : 0 < (1 + cReact * alpha) := hβ_pos
    have hexpand : (1 + cReact * alpha) * (1 + 16 * alpha) * K ^ 2
        = (1 + cReact * alpha) * K ^ 2 + (1 + cReact * alpha) * (16 * K ^ 2 * alpha) := by
      ring
    rw [hexpand]
    have hKt : 16 * K ^ 3 * t <= 16 * K ^ 2 * alpha := by
      have hKt' : K * t <= alpha := by rw [mul_comm]; exact htK
      have hstep : K ^ 2 * (K * t) <= K ^ 2 * alpha :=
        mul_le_mul_of_nonneg_left hKt' hK2
      nlinarith [hstep]
    have hfactor : (1 + cReact * alpha) * (16 * K ^ 3) * t
        <= (1 + cReact * alpha) * (16 * K ^ 2 * alpha) := by
      have : (1 + cReact * alpha) * (16 * K ^ 3) * t
          = (1 + cReact * alpha) * (16 * K ^ 3 * t) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hKt (le_of_lt hβpos')
    linarith [hfactor]
  have htu_le' : t * u t x <= bernsteinConstant cReact alpha * K ^ 2 :=
    le_trans htu_le hbt_le
  rw [le_div_iff₀ htpos]
  calc u t x * t = t * u t x := by ring
    _ <= bernsteinConstant cReact alpha * K ^ 2 := htu_le'

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/Derivatives/First.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Evolution/Basic.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Tensor0SBundle
open scoped BigOperators

section ComponentAlgebra

variable {Idx : Type*} [Fintype Idx]

def compNormSq5 (T : Idx → Idx → Idx → Idx → Idx → Real) : Real :=
  ∑ m : Idx, ∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx, (T m a b c d) ^ 2

theorem compNormSq5_nonneg (T : Idx → Idx → Idx → Idx → Idx → Real) :
    0 ≤ compNormSq5 T := by
  unfold compNormSq5
  refine Finset.sum_nonneg fun m _ => ?_
  refine Finset.sum_nonneg fun a _ => ?_
  refine Finset.sum_nonneg fun b _ => ?_
  refine Finset.sum_nonneg fun c _ => ?_
  refine Finset.sum_nonneg fun d _ => ?_
  exact sq_nonneg _

theorem sq_le_compNormSq5
    (T : Idx → Idx → Idx → Idx → Idx → Real) (m a b c d : Idx) :
    (T m a b c d) ^ 2 ≤ compNormSq5 T := by
  classical
  unfold compNormSq5
  have hd : (T m a b c d) ^ 2 ≤ ∑ d' : Idx, (T m a b c d') ^ 2 :=
    Finset.single_le_sum (f := fun d' : Idx => (T m a b c d') ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ d)
  have hc : (∑ d' : Idx, (T m a b c d') ^ 2) ≤
      ∑ c' : Idx, ∑ d' : Idx, (T m a b c' d') ^ 2 :=
    Finset.single_le_sum
      (f := fun c' : Idx => ∑ d' : Idx, (T m a b c' d') ^ 2)
      (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  have hb : (∑ c' : Idx, ∑ d' : Idx, (T m a b c' d') ^ 2) ≤
      ∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (T m a b' c' d') ^ 2 :=
    Finset.single_le_sum
      (f := fun b' : Idx => ∑ c' : Idx, ∑ d' : Idx, (T m a b' c' d') ^ 2)
      (fun i _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b)
  have ha : (∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (T m a b' c' d') ^ 2) ≤
      ∑ a' : Idx, ∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (T m a' b' c' d') ^ 2 :=
    Finset.single_le_sum
      (f := fun a' : Idx => ∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (T m a' b' c' d') ^ 2)
      (fun i _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have hm : (∑ a' : Idx, ∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (T m a' b' c' d') ^ 2) ≤
      ∑ m' : Idx, ∑ a' : Idx, ∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (T m' a' b' c' d') ^ 2 :=
    Finset.single_le_sum
      (f := fun m' : Idx =>
        ∑ a' : Idx, ∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (T m' a' b' c' d') ^ 2)
      (fun i _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ m)
  exact le_trans hd (le_trans hc (le_trans hb (le_trans ha hm)))

theorem abs_le_sqrt_compNormSq5
    (T : Idx → Idx → Idx → Idx → Idx → Real) (m a b c d : Idx) :
    |T m a b c d| ≤ Real.sqrt (compNormSq5 T) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_le_compNormSq5 T m a b c d)

def nablaStarRm (R : Idx → Idx → Idx → Idx → Real)
    (T : Idx → Idx → Idx → Idx → Idx → Real)
    (m a b c d : Idx) : Real :=
  ∑ e : Idx, ∑ f : Idx, R a e c f * T m e b f d

theorem abs_nablaStarRm_le
    (R : Idx → Idx → Idx → Idx → Real)
    (T : Idx → Idx → Idx → Idx → Idx → Real)
    (m a b c d : Idx) :
    |nablaStarRm R T m a b c d| ≤
      (Fintype.card Idx : Real) ^ 2 *
        (Real.sqrt (compNormSq4 R) * Real.sqrt (compNormSq5 T)) := by
  classical
  have hStep :
      |nablaStarRm R T m a b c d| ≤
        ∑ e : Idx, ∑ f : Idx, |R a e c f * T m e b f d| := by
    unfold nablaStarRm
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun e _ => ?_
    exact Finset.abs_sum_le_sum_abs _ _
  refine le_trans hStep ?_
  have hsqrtR : 0 ≤ Real.sqrt (compNormSq4 R) := Real.sqrt_nonneg _
  have hsqrtT : 0 ≤ Real.sqrt (compNormSq5 T) := Real.sqrt_nonneg _
  have hTerm : ∀ e f : Idx,
      |R a e c f * T m e b f d| ≤
        Real.sqrt (compNormSq4 R) * Real.sqrt (compNormSq5 T) := by
    intro e f
    rw [abs_mul]
    have hbnd : |R a e c f| ≤ Real.sqrt (compNormSq4 R) :=
      abs_le_sqrt_compNormSq4 R a e c f
    have hbnd2 : |T m e b f d| ≤ Real.sqrt (compNormSq5 T) :=
      abs_le_sqrt_compNormSq5 T m e b f d
    exact mul_le_mul hbnd hbnd2 (abs_nonneg _) hsqrtR
  calc
    (∑ e : Idx, ∑ f : Idx, |R a e c f * T m e b f d|)
        ≤ ∑ e : Idx, ∑ f : Idx,
            Real.sqrt (compNormSq4 R) * Real.sqrt (compNormSq5 T) := by
          refine Finset.sum_le_sum fun e _ => ?_
          exact Finset.sum_le_sum fun f _ => hTerm e f
    _ = (Fintype.card Idx : Real) ^ 2 *
          (Real.sqrt (compNormSq4 R) * Real.sqrt (compNormSq5 T)) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
          ring

def nablaRmReactionDown (R : Idx → Idx → Idx → Idx → Real)
    (T : Idx → Idx → Idx → Idx → Idx → Real) : Real :=
  2 * ∑ m : Idx, ∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx,
    T m a b c d * nablaStarRm R T m a b c d

theorem abs_nablaRmReactionDown_le
    (R : Idx → Idx → Idx → Idx → Real)
    (T : Idx → Idx → Idx → Idx → Idx → Real) :
    |nablaRmReactionDown R T| ≤
      2 * (Fintype.card Idx : Real) ^ 7 *
        (compNormSq5 T * Real.sqrt (compNormSq4 R)) := by
  classical
  set NT : Real := compNormSq5 T with hNT
  set NR : Real := compNormSq4 R with hNR
  have hNTnonneg : 0 ≤ NT := compNormSq5_nonneg T
  have hsqrtT_nonneg : 0 ≤ Real.sqrt NT := Real.sqrt_nonneg _
  have hsqrtR_nonneg : 0 ≤ Real.sqrt NR := Real.sqrt_nonneg _
  have hInner :
      |∑ m : Idx, ∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx,
          T m a b c d * nablaStarRm R T m a b c d| ≤
        ∑ m : Idx, ∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx,
          (Real.sqrt NT *
            ((Fintype.card Idx : Real) ^ 2 * (Real.sqrt NR * Real.sqrt NT))) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun m _ => ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun a _ => ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun b _ => ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun c _ => ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun d _ => ?_
    rw [abs_mul]
    have hbnd1 : |T m a b c d| ≤ Real.sqrt NT := by
      rw [hNT]; exact abs_le_sqrt_compNormSq5 T m a b c d
    have hbnd2 :
        |nablaStarRm R T m a b c d| ≤
          (Fintype.card Idx : Real) ^ 2 * (Real.sqrt NR * Real.sqrt NT) := by
      rw [hNR, hNT]; exact abs_nablaStarRm_le R T m a b c d
    have hnn : (0 : Real) ≤
        (Fintype.card Idx : Real) ^ 2 * (Real.sqrt NR * Real.sqrt NT) :=
      mul_nonneg (by positivity) (mul_nonneg hsqrtR_nonneg hsqrtT_nonneg)
    exact mul_le_mul hbnd1 hbnd2 (abs_nonneg _) hsqrtT_nonneg
  have hConst :
      (∑ m : Idx, ∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx,
          (Real.sqrt NT *
            ((Fintype.card Idx : Real) ^ 2 * (Real.sqrt NR * Real.sqrt NT)))) =
        (Fintype.card Idx : Real) ^ 5 *
          (Real.sqrt NT *
            ((Fintype.card Idx : Real) ^ 2 * (Real.sqrt NR * Real.sqrt NT))) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hsqrtT_sq : Real.sqrt NT * Real.sqrt NT = NT :=
    Real.mul_self_sqrt hNTnonneg
  rw [hNT, hNR] at hInner hConst ⊢
  unfold nablaRmReactionDown
  rw [abs_mul]
  have h2 : |(2 : Real)| = 2 := by norm_num
  rw [h2]
  calc
    2 * |∑ m : Idx, ∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx,
          T m a b c d * nablaStarRm R T m a b c d|
        ≤ 2 * ((Fintype.card Idx : Real) ^ 5 *
            (Real.sqrt (compNormSq5 T) *
              ((Fintype.card Idx : Real) ^ 2 *
                (Real.sqrt (compNormSq4 R) * Real.sqrt (compNormSq5 T))))) := by
          have hInner' := le_trans hInner (le_of_eq hConst)
          exact mul_le_mul_of_nonneg_left hInner' (by norm_num)
    _ = 2 * (Fintype.card Idx : Real) ^ 7 *
          (compNormSq5 T * Real.sqrt (compNormSq4 R)) := by
          have hcollapse :
              Real.sqrt (compNormSq5 T) * Real.sqrt (compNormSq5 T) = compNormSq5 T :=
            Real.mul_self_sqrt (compNormSq5_nonneg T)
          set s : Real := Real.sqrt (compNormSq5 T)
          set r : Real := Real.sqrt (compNormSq4 R)
          set c : Real := (Fintype.card Idx : Real)
          calc
            2 * (c ^ 5 * (s * (c ^ 2 * (r * s))))
                = 2 * c ^ 7 * ((s * s) * r) := by ring
            _ = 2 * c ^ 7 * (compNormSq5 T * r) := by rw [hcollapse]

def nablaRmReactionMulti {k : ℕ}
    (Tk : (Fin (4 + k) → Idx) → Real)
    (star : ℕ → (Fin (4 + k) → Idx) → Real) : Real :=
  ∑ j ∈ Finset.range (k + 1),
    2 * ∑ m : Fin (4 + k) → Idx, Tk m * star j m

theorem abs_nablaRmReactionMulti_le {k : ℕ}
    (Tk : (Fin (4 + k) → Idx) → Real)
    (star : ℕ → (Fin (4 + k) → Idx) → Real)
    (w : ℕ → Real)
    (hwk : compNormSqMulti Tk = w k)
    (hstar : ∀ j ∈ Finset.range (k + 1), ∀ m : Fin (4 + k) → Idx,
      |star j m| ≤
        (Fintype.card Idx : Real) ^ 2 * (Real.sqrt (w j) * Real.sqrt (w (k - j)))) :
    |nablaRmReactionMulti Tk star| ≤
      ∑ j ∈ Finset.range (k + 1),
        (2 * (Fintype.card Idx : Real) ^ (6 + k)) *
          Real.sqrt (w j) * Real.sqrt (w (k - j)) * Real.sqrt (w k) := by
  classical
  unfold nablaRmReactionMulti
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun j hj => ?_
  rw [abs_mul]
  have h2 : |(2 : Real)| = 2 := by norm_num
  rw [h2]
  have hsqrtk : 0 ≤ Real.sqrt (w k) := Real.sqrt_nonneg _
  have hsqrtj : 0 ≤ Real.sqrt (w j) := Real.sqrt_nonneg _
  have hsqrtkj : 0 ≤ Real.sqrt (w (k - j)) := Real.sqrt_nonneg _
  have hinner :
      |∑ m : Fin (4 + k) → Idx, Tk m * star j m| ≤
        ∑ m : Fin (4 + k) → Idx,
          (Real.sqrt (w k) *
            ((Fintype.card Idx : Real) ^ 2 *
              (Real.sqrt (w j) * Real.sqrt (w (k - j))))) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun m _ => ?_
    rw [abs_mul]
    have hTk : |Tk m| ≤ Real.sqrt (w k) := by
      rw [← hwk]; exact abs_le_sqrt_compNormSqMulti Tk m
    have hst : |star j m| ≤
        (Fintype.card Idx : Real) ^ 2 * (Real.sqrt (w j) * Real.sqrt (w (k - j))) :=
      hstar j hj m
    exact mul_le_mul hTk hst (abs_nonneg _) hsqrtk
  have hcardpi :
      (Fintype.card (Fin (4 + k) → Idx) : Real) =
        (Fintype.card Idx : Real) ^ (4 + k) := by
    rw [Fintype.card_pi]
    simp [Finset.prod_const, Finset.card_univ]
  have hcard :
      (∑ m : Fin (4 + k) → Idx,
          (Real.sqrt (w k) *
            ((Fintype.card Idx : Real) ^ 2 *
              (Real.sqrt (w j) * Real.sqrt (w (k - j)))))) =
        (Fintype.card Idx : Real) ^ (4 + k) *
          (Real.sqrt (w k) *
            ((Fintype.card Idx : Real) ^ 2 *
              (Real.sqrt (w j) * Real.sqrt (w (k - j))))) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardpi]
  have hpow :
      (Fintype.card Idx : Real) ^ (4 + k) * (Fintype.card Idx : Real) ^ 2 =
        (Fintype.card Idx : Real) ^ (6 + k) := by
    rw [← pow_add]; congr 1; omega
  calc
    2 * |∑ m : Fin (4 + k) → Idx, Tk m * star j m|
        ≤ 2 * ((Fintype.card Idx : Real) ^ (4 + k) *
            (Real.sqrt (w k) *
              ((Fintype.card Idx : Real) ^ 2 *
                (Real.sqrt (w j) * Real.sqrt (w (k - j)))))) := by
          exact mul_le_mul_of_nonneg_left (le_trans hinner (le_of_eq hcard)) (by norm_num)
    _ = (2 * (Fintype.card Idx : Real) ^ (6 + k)) *
          Real.sqrt (w j) * Real.sqrt (w (k - j)) * Real.sqrt (w k) := by
          rw [← hpow]; ring

end ComponentAlgebra

section Solution

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] in
theorem nablaRm04NormSqInFrame_eq_compNormSq5
    (nablaRm04 : Real -> M -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (t : Real) (x : M)
    (horth : InverseMetricOrthonormalAt (M := M) gInv t x) :
    nablaRm04NormSqInFrame (M := M) nablaRm04 gInv t x =
      compNormSq5 (fun m a b c d : Idx => nablaRm04 t x m a b c d) := by
  classical
  unfold nablaRm04NormSqInFrame compNormSq5
  unfold InverseMetricOrthonormalAt at horth
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single l]
          · simp [horth, sq]
          · intro s _ hs; simp [horth, Ne.symm hs]
          · intro h; exact absurd (Finset.mem_univ l) h
        · intro r _ hr; simp [horth, Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ k) h
      · intro q _ hq; simp [horth, Ne.symm hq]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro p _ hp; simp [horth, Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro b _ hb
    simp [horth, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ a) h

def nablaRmReactionInFrame
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (nablaRm04 : Real -> M -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x) :
    Real -> M -> Real :=
  fun t x =>
    nablaRmReactionDown
      (fun a b c d : Idx =>
        DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 t) frame x a b c d)
      (fun m a b c d : Idx => nablaRm04 t x m a b c d)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem abs_nablaRmReactionInFrame_le
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (nablaRm04 : Real -> M -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M)
    (horth : InverseMetricOrthonormalAt (M := M) gInv t x) :
    |nablaRmReactionInFrame (I := I) Rm04 nablaRm04 frame t x| ≤
      2 * (Fintype.card Idx : Real) ^ 7 *
        (nablaRm04NormSqInFrame (M := M) nablaRm04 gInv t x *
          Real.sqrt (rm04NormSqInFrame (I := I) Rm04 gInv frame t x)) := by
  rw [nablaRmReactionInFrame]
  rw [nablaRm04NormSqInFrame_eq_compNormSq5 (M := M) nablaRm04 gInv t x horth]
  rw [rm04NormSqInFrame_eq_compNormSq4 (I := I) Rm04 gInv frame t x horth]
  exact abs_nablaRmReactionDown_le _ _

def NablaRm04NormHeatEquationOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (nablaRmNormSq nablaRmNormLap nabla2RmNormSq reaction : Real -> M -> Real) : Prop :=
  ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
    HasDerivWithinAt
      (fun s : Real => nablaRmNormSq s x)
      (nablaRmNormLap (t : Real) x +
        (-2 * nabla2RmNormSq (t : Real) x + reaction (t : Real) x))
      D.carrier
      (t : Real)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem nablaRm04NormHeatBoundSharp_of_components
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (nablaRm04 : Real -> M -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (nablaRmNormLap nabla2RmNormSq : Real -> M -> Real)
    (horth : ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      InverseMetricOrthonormalAt (M := M) gInv (t : Real) x)
    (h_heat : NablaRm04NormHeatEquationOn
      (D := D) (nablaRm04NormSqInFrame (M := M) nablaRm04 gInv)
      nablaRmNormLap nabla2RmNormSq
      (nablaRmReactionInFrame (I := I) Rm04 nablaRm04 frame)) :
    ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      ∃ d : Real,
        HasDerivWithinAt
          (fun s : Real => nablaRm04NormSqInFrame (M := M) nablaRm04 gInv s x)
          d D.carrier (t : Real) ∧
        d ≤ nablaRmNormLap (t : Real) x +
          (-2 * nabla2RmNormSq (t : Real) x +
            (2 * (Fintype.card Idx : Real) ^ 7) *
              Real.sqrt (rm04NormSqInFrame (I := I) Rm04 gInv frame (t : Real) x) *
                nablaRm04NormSqInFrame (M := M) nablaRm04 gInv (t : Real) x) := by
  intro t x
  refine ⟨_, h_heat t x, ?_⟩
  set u : Real := nablaRm04NormSqInFrame (M := M) nablaRm04 gInv (t : Real) x with hu
  set v : Real := rm04NormSqInFrame (I := I) Rm04 gInv frame (t : Real) x with hv
  have hreact_le :
      nablaRmReactionInFrame (I := I) Rm04 nablaRm04 frame (t : Real) x ≤
        2 * (Fintype.card Idx : Real) ^ 7 * (u * Real.sqrt v) := by
    have habs := abs_nablaRmReactionInFrame_le (I := I) Rm04 nablaRm04 gInv frame
      (t : Real) x (horth t x)
    rw [← hu, ← hv] at habs
    exact le_trans (le_abs_self _) habs
  have hrewrite :
      2 * (Fintype.card Idx : Real) ^ 7 * (u * Real.sqrt v) =
        (2 * (Fintype.card Idx : Real) ^ 7) * Real.sqrt v * u := by ring
  rw [hrewrite] at hreact_le
  linarith [hreact_le]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem nablaRm04NormHeatBoundOn_of_components
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (nablaRm04 : Real -> M -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (nablaRmNormLap nabla2RmNormSq : Real -> M -> Real)
    (horth : ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      InverseMetricOrthonormalAt (M := M) gInv (t : Real) x)
    (hnabla2_nonneg : ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D)
      (x : M), 0 ≤ nabla2RmNormSq (t : Real) x)
    (h_heat : NablaRm04NormHeatEquationOn
      (D := D) (nablaRm04NormSqInFrame (M := M) nablaRm04 gInv)
      nablaRmNormLap nabla2RmNormSq
      (nablaRmReactionInFrame (I := I) Rm04 nablaRm04 frame)) :
    NablaRm04NormHeatBoundOn
      (D := D) (nablaRm04NormSqInFrame (M := M) nablaRm04 gInv)
      nablaRmNormLap (rm04NormSqInFrame (I := I) Rm04 gInv frame)
      (2 * (Fintype.card Idx : Real) ^ 7) := by
  intro t x
  obtain ⟨d, hderiv, hle⟩ :=
    nablaRm04NormHeatBoundSharp_of_components (I := I) Rm04 nablaRm04 gInv frame
      nablaRmNormLap nabla2RmNormSq horth h_heat t x
  refine ⟨d, hderiv, ?_⟩
  have hdrop : 0 ≤ 2 * nabla2RmNormSq (t : Real) x := by
    have := hnabla2_nonneg t x; linarith
  linarith [hle, hdrop]

end Solution

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Evolution/Basic.lean ======
