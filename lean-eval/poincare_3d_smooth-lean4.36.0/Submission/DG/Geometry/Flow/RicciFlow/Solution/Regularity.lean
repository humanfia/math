-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Ricci/Equation/Norm.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/IntrinsicDerivation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/Regularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.ChristoffelCoordinates
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.Bianchi
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.Commutator
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.CoordinateRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.CoordinateIdentities
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Equation.Lichnerowicz
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Estimate.QuadraticForm
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Scalar.EvolutionEquation
import Submission.DG.Geometry.Connection.MetricTrace.Higher
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Ricci/Equation/Norm.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]

structure TraceFreeRicciNormSqLaplacianRegularity
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [SigmaCompactSpace M] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D) : Prop where
  ricci_space :
    ∀ t : Real, t ∈ D.carrier -> ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real) (ricciNorm (I := I) S t) y
  ricci_grad :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.family.metric t)
          (ricciNorm (I := I) S t) y) x
  scalar_space :
    ∀ t : Real, t ∈ D.carrier -> ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real) (S.scalar t) y
  scalar_grad :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.family.metric t)
          (S.scalar t) y) x
  scalar_sq_space :
    ∀ t : Real, t ∈ D.carrier -> ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun z : M => S.scalar t z ^ 2) y
  scalar_sq_grad :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.family.metric t)
          (fun z : M => S.scalar t z ^ 2) y) x
  scalar_sq_div_space :
    ∀ t : Real, t ∈ D.carrier -> ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun z : M => S.scalar t z ^ 2 / 3) y
  scalar_sq_div_grad :
    ∀ t : Real, t ∈ D.carrier -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.family.metric t)
          (fun z : M => S.scalar t z ^ 2 / 3) y) x

theorem trace_free_ricci_norm_sq_laplacian_regularity
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [SigmaCompactSpace M] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S) :
    TraceFreeRicciNormSqLaplacianRegularity (I := I) S := by
  exact
    { ricci_space := hS.ricciRegular.ricci_norm_space
      ricci_grad := hS.ricciRegular.ricci_norm_grad
      scalar_space := hS.scalarRegular.scalar_space
      scalar_grad := hS.scalarRegular.scalar_grad
      scalar_sq_space := hS.scalarRegular.scalar_sq_space
      scalar_sq_grad := hS.scalarRegular.scalar_sq_grad
      scalar_sq_div_space := hS.scalarRegular.scalar_sq_div_space
      scalar_sq_div_grad := hS.scalarRegular.scalar_sq_div_grad }

theorem trace_free_ricci_norm_sq_laplacian_identity
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [SigmaCompactSpace M] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S) :
    ∀ t, t ∈ D.carrier -> ∀ x,
      DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) (flowG (I := I) S) t
          (fun y : M =>
            ricciNorm (I := I) S t y - S.scalar t y ^ 2 / 3) x =
        ricciNormLap (I := I) S t x -
          (2 * S.scalar t x *
              DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) (flowG (I := I) S) t
                (S.scalar t) x +
            2 * (S.family.metric t).inner x
              (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) (flowG (I := I) S) t
                (S.scalar t) x)
              (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) (flowG (I := I) S) t
                (S.scalar t) x)) / 3 := by
  intro t ht x
  let G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real :=
    flowG (I := I) S
  have hreg := trace_free_ricci_norm_sq_laplacian_regularity (I := I) S hS
  have hsq :
      DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t
          (fun y : M => S.scalar t y ^ 2) x =
        2 * S.scalar t x * DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t
            (S.scalar t) x +
          2 * (G.metric t).inner x
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (S.scalar t) x)
            (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) G t (S.scalar t) x) :=
    DifferentialGeometry.Geometry.Curvature.laplacianAt_sq_of_scalarRegular (I := I) G t
      (hreg.scalar_space t ht) (hreg.scalar_grad t ht)
  have hdivFun :
      (fun y : M => S.scalar t y ^ 2 / 3) =
        ((1 / 3 : Real) • fun y : M => S.scalar t y ^ 2) := by
    funext y
    simp [Pi.smul_apply]
    ring
  have hdiv :
      DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t
          (fun y : M => S.scalar t y ^ 2 / 3) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t
          (fun y : M => S.scalar t y ^ 2) x / 3 := by
    rw [hdivFun]
    rw [DifferentialGeometry.Geometry.Curvature.laplacianAt_smul (I := I) G t (1 / 3 : Real)
      (hreg.scalar_sq_space t ht) (hreg.scalar_sq_grad t ht x)]
    ring
  have hsub :
      DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t
          (fun y : M =>
            ricciNorm (I := I) S t y - S.scalar t y ^ 2 / 3) x =
          DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t (ricciNorm (I := I) S t)
            x -
          DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t
            (fun y : M => S.scalar t y ^ 2 / 3) x :=
    DifferentialGeometry.Geometry.Curvature.laplacianAt_sub (I := I) G t
      (hreg.ricci_space t ht) (hreg.scalar_sq_div_space t ht)
      (hreg.ricci_grad t ht x) (hreg.scalar_sq_div_grad t ht x)
  calc
    DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) (flowG (I := I) S) t
          (fun y : M =>
            ricciNorm (I := I) S t y - S.scalar t y ^ 2 / 3) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t
          (fun y : M =>
            ricciNorm (I := I) S t y - S.scalar t y ^ 2 / 3) x := rfl
    _ = DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t (ricciNorm (I := I) S t) x
      -
          DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G t
            (fun y : M => S.scalar t y ^ 2 / 3) x := hsub
    _ = ricciNormLap (I := I) S t x -
          (2 * S.scalar t x *
              DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) (flowG (I := I) S) t
                (S.scalar t) x +
            2 * (S.family.metric t).inner x
              (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) (flowG (I := I) S) t
                (S.scalar t) x)
              (DifferentialGeometry.Geometry.Curvature.gradientAt (I := I) (flowG (I := I) S) t
                (S.scalar t) x)) / 3 := by
          rw [hdiv, hsq]
          simp [G, ricciNormLap, flowG]

private structure RicciHeatData
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [SigmaCompactSpace M] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D) where
  roughLapInner : Real -> M -> Real
  timeDeriv :
    RicciNormTimeDerivativeComponentsOn
      (D := D) (ricciNorm (I := I) S) roughLapInner (ricciReact (I := I) S)
  laplacian :
    RicciNormLaplacianComponentsOn
      (ricciNormLap (I := I) S) roughLapInner (ricciGradSq (I := I) S)

private theorem ricciHeat_of_data
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [SigmaCompactSpace M] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (h : RicciHeatData (I := I) S) :
    RicciNormHeatEquationOn
      (D := D) (ricciNorm (I := I) S) (ricciNormLap (I := I) S)
      (ricciGradSq (I := I) S) (ricciReact (I := I) S) := by
  exact
    ricciNormHeatEquationOn_of_components
      (D := D)
      (ricciNorm (I := I) S)
      (ricciNormLap (I := I) S)
      h.roughLapInner
      (ricciGradSq (I := I) S)
      (ricciReact (I := I) S)
      h.timeDeriv
      h.laplacian

omit [FiniteDimensional ℝ E] in
@[simp]
theorem ricciPair04_apply {x : M}
    (Ric : DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) (M := M) x)
    (v : Fin 4 -> TangentSpace I x) :
    ricciPair04 (I := I) Ric v =
      Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (v 0) (v 2)) *
        Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (v 1) (v 3)) := by
  unfold ricciPair04
  change (ContinuousMultilinearMap.domDomCongr (Equiv.swap (1 : Fin 4) (2 : Fin 4))
      (Bundle.continuousMultilinearMap.productFun
        (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x Ric)
        (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x Ric))) v = _
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  simp only [tensor0SSpaceFiberContinuousLinearEquiv_apply_apply]
  have hswap0 : (Equiv.swap (1 : Fin 4) (2 : Fin 4)) 0 = 0 := by decide
  have hswap1 : (Equiv.swap (1 : Fin 4) (2 : Fin 4)) 1 = 2 := by decide
  have hswap2 : (Equiv.swap (1 : Fin 4) (2 : Fin 4)) 2 = 1 := by decide
  have hswap3 : (Equiv.swap (1 : Fin 4) (2 : Fin 4)) 3 = 3 := by decide
  congr 2 <;> funext a <;> fin_cases a <;>
    simp [hswap0, hswap1, hswap2, hswap3, DifferentialGeometry.Geometry.Curvature.vec2,
      DifferentialGeometry.Geometry.Curvature.vec2]

private def slot4ikjl {Idx : Type*} (i j k l : Idx) : Fin 4 -> Idx :=
  fun a => if a = 0 then i else if a = 1 then k else if a = 2 then j else l

private def fin4ikjl {Idx : Type*} :
    (Fin 4 -> Idx) ≃ (((Idx × Idx) × Idx) × Idx) where
  toFun u := (((u 0, u 2), u 1), u 3)
  invFun p := slot4ikjl p.1.1.1 p.1.1.2 p.1.2 p.2
  left_inv u := by
    funext a
    fin_cases a <;> simp [slot4ikjl]
  right_inv p := by
    rcases p with ⟨⟨⟨i, j⟩, k⟩, l⟩
    simp [slot4ikjl]

private theorem sumFin4Slot {Idx α : Type*} [Fintype Idx] [AddCommMonoid α]
    (F : (Fin 4 -> Idx) -> α) :
    (∑ u : Fin 4 -> Idx, F u) =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        F (slot4ikjl i j k l) := by
  rw [Fintype.sum_equiv (fin4ikjl (Idx := Idx)) F
    (fun p : (((Idx × Idx) × Idx) × Idx) =>
      F (slot4ikjl p.1.1.1 p.1.1.2 p.1.2 p.2))]
  · repeat rw [Fintype.sum_prod_type]
  · intro u
    congr 1
    exact ((fin4ikjl (Idx := Idx)).left_inv u).symm

private theorem sumPairProd {Idx : Type*} [Fintype Idx]
    (A B : Idx -> Idx -> Real) :
    (∑ a : Idx, ∑ c : Idx, A a c) *
        (∑ b : Idx, ∑ d : Idx, B b d) =
      ∑ a : Idx, ∑ c : Idx, ∑ b : Idx, ∑ d : Idx, A a c * B b d := by
  classical
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

omit [FiniteDimensional ℝ E] in
private theorem pairSum_eq
    {Idx : Type*} [Fintype Idx] {x : M}
    (gInv : Idx -> Idx -> Real)
    (Ric : DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) (M := M) x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (i j k l : Idx) :
    (∑ u : Fin 4 -> Idx,
      (∏ q : Fin 4, gInv (slot4ikjl i j k l q) (u q)) *
        ricciPair04 (I := I) Ric (fun q : Fin 4 => basis (u q))) =
      (∑ a : Idx, ∑ c : Idx,
        gInv i a * gInv j c *
          Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis a) (basis c))) *
      (∑ b : Idx, ∑ d : Idx,
        gInv k b * gInv l d *
          Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis b) (basis d))) := by
  classical
  rw [sumFin4Slot]
  trans
      ∑ a : Idx, ∑ c : Idx, ∑ b : Idx, ∑ d : Idx,
        (gInv i a * gInv j c *
          Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis a) (basis c))) *
        (gInv k b * gInv l d *
          Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis b) (basis d)))
  · refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [slot4ikjl, ricciPair04_apply, Fin.prod_univ_four]
    ring_nf
  · exact (sumPairProd
      (fun a c : Idx =>
        gInv i a * gInv j c *
          Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis a) (basis c)))
      (fun b d : Idx =>
        gInv k b * gInv l d *
          Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis b) (basis d)))).symm

omit [FiniteDimensional ℝ E] in
private theorem coordPair4_eq
    {Idx : Type*} [Fintype Idx] {x : M}
    (gInv : Idx -> Idx -> Real)
    (Ric : DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) (M := M) x)
    (Rm04 : DifferentialGeometry.Geometry.Curvature.Tensor04At (I := I) (M := M) x)
    (basis : Module.Basis Idx Real (TangentSpace I x)) :
    coordInner0S (I := I) (x := x) 4 gInv Rm04
        (ricciPair04 (I := I) Ric) basis =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        Rm04 (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) (basis i) (basis k) (basis j)
          (basis l)) *
          (∑ a : Idx, ∑ c : Idx,
            gInv i a * gInv j c *
              Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis a) (basis c))) *
          (∑ b : Idx, ∑ d : Idx,
            gInv k b * gInv l d *
              Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis b)
                (basis d))) := by
  classical
  unfold coordInner0S tensor0SComponent
  rw [sumFin4Slot]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  calc
    (∑ u : Fin 4 -> Idx,
        ((∏ q : Fin 4, gInv (slot4ikjl i j k l q) (u q)) *
            Rm04 (fun q : Fin 4 => basis (slot4ikjl i j k l q))) *
          ricciPair04 (I := I) Ric (fun q : Fin 4 => basis (u q)))
        =
        Rm04 (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) (basis i) (basis k) (basis j)
          (basis l)) *
          (∑ u : Fin 4 -> Idx,
            (∏ q : Fin 4, gInv (slot4ikjl i j k l q) (u q)) *
              ricciPair04 (I := I) Ric (fun q : Fin 4 => basis (u q))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hRm :
              (fun q : Fin 4 => basis (slot4ikjl i j k l q)) =
                DifferentialGeometry.Geometry.Curvature.vec4 (I := I) (basis i) (basis k) (basis j)
                  (basis l) := by
            funext q
            fin_cases q <;> simp [slot4ikjl, DifferentialGeometry.Geometry.Curvature.vec4,
              DifferentialGeometry.Geometry.Curvature.vec4]
          rw [hRm]
          ring
    _ =
        Rm04 (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) (basis i) (basis k) (basis j)
          (basis l)) *
          ((∑ a : Idx, ∑ c : Idx,
              gInv i a * gInv j c *
                Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis a) (basis c))) *
            (∑ b : Idx, ∑ d : Idx,
              gInv k b * gInv l d *
                Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis b)
                  (basis d)))) := by
          rw [pairSum_eq (I := I) gInv Ric basis i j k l]
    _ =
        Rm04 (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) (basis i) (basis k) (basis j)
          (basis l)) *
          (∑ a : Idx, ∑ c : Idx,
            gInv i a * gInv j c *
              Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis a) (basis c))) *
          (∑ b : Idx, ∑ d : Idx,
            gInv k b * gInv l d *
              Ric (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis b)
                (basis d))) := by
          ring

private def ricciDataOfFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [SigmaCompactSpace M] [T2Space M]
    {Idx : Type*} [Fintype Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame
      (I := I) S Rm04 gInv frame roughLapRic)
    (hInvSym : forall t x i j, gInv t x i j = gInv t x j i)
    (hRicSym : forall t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i)
    (h_lap : DifferentialGeometry.Geometry.Curvature.RicciNormScalarLaplacianExpansionInFrame
      (I := I) (M := M) (Time := Real) (ricciNormLap (I := I) S)
      roughLapRic (ricciTwoTensorField (I := I) S) gInv frame nablaRic)
    (hnorm : forall t x,
      ricciNormSqInFrame (I := I) S gInv frame t x =
        ricciNorm (I := I) S t x)
    (hnabla : forall t x,
      nablaRicciNormSqInFrame (M := M) nablaRic gInv t x =
        ricciGradSq (I := I) S t x)
    (hreact : forall t x,
      ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame t x =
        ricciReact (I := I) S t x) :
    RicciHeatData (I := I) S := by
  refine
    { roughLapInner :=
        roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame
      timeDeriv := ?_
      laplacian := ?_ }
  · have hdt :=
      ricciNormTimeDerivativeComponentsOn_of_ricciEvolution_canonical
        (I := I) S Rm04 gInv frame roughLapRic
        h_inv h_ricci hInvSym hRicSym
    intro t x
    change
      HasDerivWithinAt
        (fun s : Real => ricciNorm (I := I) S s x)
        (2 * roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame
            (t : Real) x +
          4 * ricciReact (I := I) S (t : Real) x)
        D.carrier
        (t : Real)
    have hframeDeriv :=
      (hdt t x).congr_deriv (by
        rw [hreact (t : Real) x])
    refine hframeDeriv.congr_of_eventuallyEq ?_ ?_
    · filter_upwards with s
      exact (hnorm s x).symm
    · exact (hnorm (t : Real) x).symm
  · have hlap :=
      ricciNormLaplacianComponentsOn_of_normSq_laplacian_expansion
        (I := I) S gInv frame roughLapRic (ricciNormLap (I := I) S)
        nablaRic h_lap
    intro t x
    change
      ricciNormLap (I := I) S t x =
        2 * roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame t x +
          2 * ricciGradSq (I := I) S t x
    exact (hlap t x).trans (by
      rw [hnabla t x])

theorem coordReact
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (x0 : M) (t : Real) :
    ricciNormCurvatureReactionInFrame
      (I := I) S S.base.rm04 (coordInv (I := I) S x0)
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0) t x0 =
      ricciReact (I := I) S t x0 := by
  classical
  rw [ricciNormCurvatureReactionInFrame_apply, ricciReact]
  congr 1
  rw [inner0S_eq_coord
    (I := I) (S.base.metric t) x0 4
    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x0)
    (fun i j : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E =>
      coordInv (I := I) S x0 t x0 i j)
    (coordInvReal (I := I) S x0 t)]
  rw [coordPair4_eq]
  unfold curvRicciRicciInFrame raisedRicciCompInFrame
    DifferentialGeometry.Geometry.Curvature.raisedRicciComponentsInFrame ricciTwoTensorField
      DifferentialGeometry.Geometry.Curvature.rm04Comp
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_toBasis_apply]

private def ricciDataAtCoord
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [SigmaCompactSpace M] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (nabla2Ric : forall _x0, Real -> M ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real)
    (hInvEvolution : forall x0,
      InverseMetricEvolutionEquationInFrame
        (I := I) S (coordInv (I := I) S x0)
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0)
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x0))
    (hRicciEvolution : forall x0,
      ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
        (i j : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E),
        HasDerivWithinAt
          (fun s : Real =>
            ricciCompInFrame (I := I) S
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0) s x0 i j)
          (ricciEvolutionRHSInFrame
            (I := I) S S.base.rm04 (coordInv (I := I) S x0)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0)
            (coordRoughRic (I := I) S x0 (nabla2Ric x0))
            (t : Real) x0 i j)
          D.carrier
          (t : Real))
    (hInvSymm : forall x0 t i j,
      coordInv (I := I) S x0 t x0 i j =
        coordInv (I := I) S x0 t x0 j i)
    (hRicciSymm : forall x0 t i j,
      ricciCompInFrame (I := I) S
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0) t x0 i j =
        ricciCompInFrame (I := I) S
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0) t x0 j i)
    (hLap : forall t x,
      ricciNormLap (I := I) S t x =
        2 *
            roughLapRicciInnerInFrame
              (I := I) S (coordRoughRic (I := I) S x (nabla2Ric x))
              (coordInv (I := I) S x)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x) t x +
          2 * ricciGradSq (I := I) S t x) :
    RicciHeatData (I := I) S := by
  refine
    { roughLapInner := fun t x =>
        roughLapRicciInnerInFrame
          (I := I) S (coordRoughRic (I := I) S x (nabla2Ric x))
          (coordInv (I := I) S x)
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x) t x
      timeDeriv := ?_
      laplacian := ?_ }
  · intro t x
    let frame := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
    have hbase :=
      ricciNormSqDerivAt
        (I := I) S S.base.rm04 (coordInv (I := I) S x) frame
        (coordRoughRic (I := I) S x (nabla2Ric x))
        (hInvEvolution x) t x (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_mem (I := I) x)
        (hRicciEvolution x t)
    have hsimplify :=
      ricciDerivSimpAt
        (I := I) S S.base.rm04 (coordInv (I := I) S x) frame
        (coordRoughRic (I := I) S x (nabla2Ric x)) t x
        (fun i j => hInvSymm x (t : Real) i j)
        (fun i j => hRicciSymm x (t : Real) i j)
    have hframe0 :=
      hbase.congr_deriv hsimplify
    have hnorm : forall s : Real,
        ricciNormSqInFrame (I := I) S (coordInv (I := I) S x) frame s x =
          ricciNorm (I := I) S s x := by
      intro s
      have hbasis :
          forall i : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E,
            DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x i = frame i
              x := by
        intro i
        simp [frame, DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_toBasis_apply]
      simpa [ricciNorm] using
        ricciNormSq_basis (I := I) S (coordInv (I := I) S x) frame
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x)
          (coordInvReal (I := I) S x s) hbasis
    change
      HasDerivWithinAt
        (fun s : Real => ricciNorm (I := I) S s x)
        (2 *
            roughLapRicciInnerInFrame
              (I := I) S (coordRoughRic (I := I) S x (nabla2Ric x))
              (coordInv (I := I) S x)
              frame (t : Real) x +
          4 * ricciReact (I := I) S (t : Real) x)
        D.carrier (t : Real)
    have hframeDeriv :=
      hframe0.congr_deriv (by
        rw [coordReact (I := I) S x (t : Real)])
    refine hframeDeriv.congr_of_eventuallyEq ?_ ?_
    · filter_upwards with s
      exact (hnorm s).symm
    · exact (hnorm (t : Real)).symm
  · intro t x
    let frame := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x
    change
      ricciNormLap (I := I) S t x =
        2 *
            roughLapRicciInnerInFrame
              (I := I) S (coordRoughRic (I := I) S x (nabla2Ric x))
              (coordInv (I := I) S x)
              frame t x +
          2 * ricciGradSq (I := I) S t x
    exact hLap t x

private def ricciHeatDataSmooth
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [SigmaCompactSpace M] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S) :
    RicciHeatData (I := I) S := by
  exact
    ricciDataAtCoord (I := I) S (coordNab2Ric (I := I) S)
      (fun x0 => hS.invEvolution x0)
      (fun x0 => hS.ricciEvolution x0)
      (fun x0 => hS.invSymm x0)
      (fun x0 => hS.ricciSymm x0)
      hS.ricciLap

theorem ricciHeatSmooth
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [SigmaCompactSpace M] [T2Space M]
    (S : SolutionOn (I := I) (M := M) D)
    (_hS : IsSmoothSolutionOn (I := I) (M := M) S) :
    RicciNormHeatEquationOn
      (D := D) (ricciNorm (I := I) S) (ricciNormLap (I := I) S)
      (ricciGradSq (I := I) S) (ricciReact (I := I) S) := by
  exact ricciHeat_of_data (I := I) S (ricciHeatDataSmooth (I := I) S _hS)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Ricci/Equation/Norm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/IntrinsicDerivation.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

private theorem sum_swap_four_local
    {Idx : Type*} [Fintype Idx] {R : Type*} [AddCommMonoid R]
    (F : Idx -> Idx -> Idx -> Idx -> R) :
    (∑ i : Idx, ∑ j : Idx, ∑ a : Idx, ∑ b : Idx, F i j a b) =
      ∑ a : Idx, ∑ b : Idx, ∑ i : Idx, ∑ j : Idx, F i j a b := by
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ a : Idx, ∑ b : Idx, F i j a b) =
        ∑ i : Idx, ∑ a : Idx, ∑ j : Idx, ∑ b : Idx, F i j a b := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ a : Idx, ∑ i : Idx, ∑ j : Idx, ∑ b : Idx, F i j a b := by
          rw [Finset.sum_comm]
    _ = ∑ a : Idx, ∑ b : Idx, ∑ i : Idx, ∑ j : Idx, F i j a b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          calc
            (∑ i : Idx, ∑ j : Idx, ∑ b : Idx, F i j a b) =
                ∑ i : Idx, ∑ b : Idx, ∑ j : Idx, F i j a b := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_comm]
            _ = ∑ b : Idx, ∑ i : Idx, ∑ j : Idx, F i j a b := by
                  rw [Finset.sum_comm]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] [T2Space M] in
private theorem connSmoothInf
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (S.family.connection t) (∞ : WithTop ℕ∞) := by
  simpa [SolutionFamily.connection, metricCov] using
    metricCov_smooth (I := I) (M := M) (S.base.metric t)

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] [T2Space M] in
private theorem isMetricCompatibleSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      (S.family.connection t) (S.family.metric t) := by
  simpa [SolutionFamily.connection, SolutionOn.family_metric] using
    DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible
      (I := I) (S.base.metric t)

private def nablaRicField
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3 :=
  totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    2 (S.family.connection t) (S.ricci t)
    (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      2 (S.family.connection t) (connSmoothInf (I := I) S t) (S.ricci t))

private def nabla2RicField
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (x : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
  totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    3 (S.family.connection t) (nablaRicField (I := I) S t) x

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem coordNab2Ric_eq_nabla2RicField
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (x₀ : M) (t : Real)
    (d a i j : CoordinateIdx (𝕜 := Real) E) :
    coordNab2Ric (I := I) S x₀ t x₀ d a i j =
      nabla2RicField (I := I) S t x₀
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
          (coordinateFrameAt (I := I) x₀ d x₀)
          (coordinateFrameAt (I := I) x₀ a x₀)
          (coordinateFrameAt (I := I) x₀ i x₀)
          (coordinateFrameAt (I := I) x₀ j x₀)) := by
  classical
  set cov := S.family.connection t with hcov_def
  set frame := coordinateFrameAt (I := I) x₀ with hframe_def
  set nablaA := nablaRicField (I := I) S t with hnablaA_def
  obtain ⟨Dsec, hDsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x₀ (frame d x₀)
  let slot : Fin 3 -> CoordinateIdx (𝕜 := Real) E :=
    fun q => if q = 0 then a else if q = 1 then i else j
  let V : Fin 3 -> (p : M) -> TangentSpace I p :=
    fun q p => frame (slot q) p
  have hVq : ∀ q : Fin 3, V q = frame (slot q) := fun q => rfl
  have hVslots :
      (fun q : Fin 3 => V q x₀) =
        DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
          (frame a x₀) (frame i x₀) (frame j x₀) := by
    funext q
    fin_cases q <;> simp [V, slot, DifferentialGeometry.Geometry.Curvature.vec3]
  have hV_at : ∀ q : Fin 3,
      ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
        (fun p : M => (⟨p, V q p⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x₀ := by
    intro q
    have hgen : ∀ k : CoordinateIdx (𝕜 := Real) E,
        ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
          (fun p : M => (⟨p, frame k p⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x₀ := by
      intro k
      exact (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
        (coordinateFrameSet_open (I := I) x₀) (coordinateFrameAt_mem (I := I) x₀) k
    fin_cases q <;> simpa [V] using hgen _
  have hV : ∀ q : Fin 3, MDiffAt (T% (V q)) x₀ :=
    fun q => (hV_at q).mdifferentiableAt (by simp)
  have hVmodel : ∀ q : Fin 3,
      DifferentiableWithinAt Real
        (TensorLieDeriv.tangentFieldModelInChart (𝕜 := Real) (I := I) x₀ (V q))
        (Set.range I) (extChartAt I x₀ x₀) :=
    fun q =>
      Tensor0SBundle.tangentFieldModelInChart_differentiableWithinAt_center_of_contMDiffAt
        (I := I) (V q) x₀ (hV_at q)
  have hcoord : ∀ q : Fin 3, ∀ k : Fin (Module.finrank Real E),
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M =>
          (Module.finBasis Real E).coord k
            (TensorLieDeriv.tangentFieldModelInChart (𝕜 := Real) (I := I) x₀ (V q)
              (extChartAt I x₀ p))) x₀ :=
    fun q k =>
      Tensor0SBundle.tangentFieldModelInChart_coord_mdiffAt_center_of_contMDiffAt
        (I := I) (V q) x₀ (hV_at q) k
  have hnablaA_eval : ∀ p : M,
      nablaA p
          (DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
            (frame a p) (frame i p) (frame j p)) =
        nablaRicComp (I := I) S frame t p a i j := by
    intro p
    rfl
  have hpair : MDifferentiableAt I 𝓘(Real, Real)
      (fun p : M => nablaA p (fun q : Fin 3 => V q p)) x₀ := by
    have heq :
        (fun p : M => nablaA p (fun q : Fin 3 => V q p)) =
          fun p : M => nablaRicComp (I := I) S frame t p a i j := by
      funext p
      have : (fun q : Fin 3 => V q p) =
          DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
            (frame a p) (frame i p) (frame j p) := by
        funext q
        fin_cases q <;> simp [V, slot, DifferentialGeometry.Geometry.Curvature.vec3]
      rw [this, hnablaA_eval p]
    rw [heq]
    exact coordNablaRegularity (I := I) S x₀ t a i j
  have hraw := Tensor0SBundle.nabla0SFun_eval_coordFrame_moving
    (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (s := 3) cov Dsec V nablaA x₀ hpair hV hVmodel hcoord
  have hLHS :
      nabla2RicField (I := I) S t x₀
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (frame d x₀) (frame a x₀) (frame i x₀) (frame j x₀)) =
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          3 cov Dsec nablaA x₀ (fun q : Fin 3 => V q x₀) := by
    rw [hVslots]
    have hcons :
        DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (frame d x₀) (frame a x₀) (frame i x₀) (frame j x₀) =
          Fin.cons (Dsec x₀)
            (DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
              (frame a x₀) (frame i x₀) (frame j x₀)) := by
      rw [hDsec]
      rw [DifferentialGeometry.Tensor.RSTensor.metricTrace_finCons_vec3_eq_vec4]
    rw [nabla2RicField, ← hnablaA_def, hcons]
    exact totalNabla0SFun_apply_section
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      3 cov Dsec nablaA x₀
      (DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
        (frame a x₀) (frame i x₀) (frame j x₀))
  rw [coordNab2At (I := I) S x₀ t d a i j]
  rw [hLHS, hraw]
  have hpair_fun :
      (fun p : M => nablaA p (fun q : Fin 3 => V q p)) =
        fun p : M => nablaRicComp (I := I) S frame t p a i j := by
    funext p
    have hVp : (fun q : Fin 3 => V q p) =
        DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
          (frame a p) (frame i p) (frame j p) := by
      funext q
      fin_cases q <;> simp [V, slot, DifferentialGeometry.Geometry.Curvature.vec3]
    rw [hVp, hnablaA_eval p]
  have hcorr :
      (∑ q : Fin 3,
          nablaA x₀
            (Function.update (fun r : Fin 3 => V r x₀) q
              ((cov (V q) x₀) (Dsec x₀)))) =
        (∑ p : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame cov frame
              (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x₀ d a p *
            nablaRicComp (I := I) S frame t x₀ p i j) +
        (∑ p : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame cov frame
              (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x₀ d i p *
            nablaRicComp (I := I) S frame t x₀ a p j) +
        (∑ p : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame cov frame
              (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x₀ d j p *
            nablaRicComp (I := I) S frame t x₀ a i p) := by
    let hcf := coordinateFrameAt_isLocalFrame_one (I := I) x₀
    have hupd : ∀ (q : Fin 3) (p : CoordinateIdx (𝕜 := Real) E),
        nablaA x₀
            (Function.update (fun r : Fin 3 => V r x₀) q (frame p x₀)) =
          nablaRicComp (I := I) S frame t x₀
            (if q = 0 then p else a)
            (if q = 1 then p else i)
            (if q = 2 then p else j) := by
      intro q p
      have hupd_vec :
          Function.update (fun r : Fin 3 => V r x₀) q (frame p x₀) =
            DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
              (frame (if q = 0 then p else a) x₀)
              (frame (if q = 1 then p else i) x₀)
              (frame (if q = 2 then p else j) x₀) := by
        funext r
        fin_cases q <;> fin_cases r <;>
          simp [V, slot, Function.update, DifferentialGeometry.Geometry.Curvature.vec3]
      rw [hupd_vec]
      rfl
    have hchris : ∀ q : Fin 3,
        (cov (V q) x₀) (Dsec x₀) =
          ∑ p : CoordinateIdx (𝕜 := Real) E,
            christoffelSymbolInFrame cov frame hcf x₀ d (slot q) p •
              frame p x₀ := by
      intro q
      rw [hVq q, hDsec]
      exact covariantDerivative_eq_sum_christoffel
        (I := I) cov frame hcf (coordinateFrameAt_mem (I := I) x₀) d (slot q)
    have hterm : ∀ q : Fin 3,
        nablaA x₀
            (Function.update (fun r : Fin 3 => V r x₀) q
              ((cov (V q) x₀) (Dsec x₀))) =
          ∑ p : CoordinateIdx (𝕜 := Real) E,
            christoffelSymbolInFrame cov frame hcf x₀ d (slot q) p *
              nablaRicComp (I := I) S frame t x₀
                (if q = 0 then p else a)
                (if q = 1 then p else i)
                (if q = 2 then p else j) := by
      intro q
      rw [hchris q]
      rw [show
        (nablaA x₀)
            (Function.update (fun r : Fin 3 => V r x₀) q
              (∑ p : CoordinateIdx (𝕜 := Real) E,
                christoffelSymbolInFrame cov frame hcf x₀ d (slot q) p • frame p x₀)) =
          (nablaA x₀).toMultilinearMap
            (Function.update (fun r : Fin 3 => V r x₀) q
              (∑ p : CoordinateIdx (𝕜 := Real) E,
                christoffelSymbolInFrame cov frame hcf x₀ d (slot q) p • frame p x₀)) from rfl]
      rw [MultilinearMap.map_update_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [MultilinearMap.map_update_smul]
      rw [show
        (nablaA x₀).toMultilinearMap
            (Function.update (fun r : Fin 3 => V r x₀) q (frame p x₀)) =
          (nablaA x₀)
            (Function.update (fun r : Fin 3 => V r x₀) q (frame p x₀)) from rfl]
      rw [hupd q p]
      rfl
    rw [Fin.sum_univ_three]
    rw [hterm 0, hterm 1, hterm 2]
    simp only [slot, Fin.isValue, ite_true, reduceIte,
      show ((0 : Fin 3) = 1) = False by simp,
      show ((0 : Fin 3) = 2) = False by simp,
      show ((1 : Fin 3) = 0) = False by simp,
      show ((1 : Fin 3) = 2) = False by simp,
      show ((2 : Fin 3) = 0) = False by simp,
      show ((2 : Fin 3) = 1) = False by simp]
  rw [hpair_fun, hcorr, hDsec]
  unfold DifferentialGeometry.PDE.RicciFlow.ricciSecondCovDerivCompInFrame
  ring

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem scalarLaplacianTraceInFrame_coord_eq_laplacianAt
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (x₀ : M)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) :
    scalarLaplacianTraceInFrame (M := M) (coordInv (I := I) S x₀)
        (coordRoughRic (I := I) S x₀ (coordNab2Ric (I := I) S x₀)) (t : Real) x₀ =
      DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) (flowG (I := I) S)
        (t : Real) (S.scalar (t : Real)) x₀ := by
  classical
  set cov := S.family.connection (t : Real) with hcov_def
  set g := S.family.metric (t : Real) with hg_def
  set frame := coordinateFrameAt (I := I) x₀ with hframe_def
  set basis := coordinateFrameAtToBasis (I := I) x₀ with hbasis_def
  set gInv : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun a b => coordInv (I := I) S x₀ (t : Real) x₀ a b with hgInv_def
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov (∞ : WithTop ℕ∞) :=
    connSmoothInf (I := I) S (t : Real)
  have hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g :=
    isMetricCompatibleSolution (I := I) S (t : Real)
  have hinv :
      Tensor0SBundle.MetricInverseInBasis (I := I) (M := M) g x₀ basis gInv := by
    simpa [hg_def, hbasis_def, hgInv_def] using coordInvReal (I := I) S x₀ (t : Real)
  have hscalar_eq :
      S.scalar (t : Real) = fun y => metricTracePair0SAt (I := I) g (S.ricci (t : Real) y) := by
    funext y
    rw [SolutionOn.scalar_eq_metricTrace, hg_def]
    congr 1
  have hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) (S.scalar (t : Real)) := by
    rw [hscalar_eq]
    exact trace02_smooth (I := I) g (S.ricci (t : Real))
  set nablaA := nablaRicField (I := I) S (t : Real) with hnablaA_def
  have hLapTrace :
      DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) (flowG (I := I) S)
          (t : Real) (S.scalar (t : Real)) x₀ =
        scalarLapTraceAt (I := I) g (hessianSec (I := I) cov hcov (S.scalar (t : Real)) hf x₀) := by
    have hreal := scalarLap_smooth (I := I) cov hcov g hmc (S.scalar (t : Real)) hf
      (x := x₀)
    have := DifferentialGeometry.Geometry.Operator.ScalarLaplacianRealizesTraceAt.eq_trace
      (I := I) cov g (S.scalar (t : Real))
      (hessianSec (I := I) cov hcov (S.scalar (t : Real)) hf x₀) hreal
    simpa [DifferentialGeometry.Geometry.Curvature.laplacianAt, flowG, hcov_def, hg_def]
      using this
  have hHess :
      hessianSec (I := I) cov hcov (S.scalar (t : Real)) hf =
        hessianSec (I := I) cov hcov
          (fun y => metricTracePair0SAt (I := I) g (S.ricci (t : Real) y))
          (trace02_smooth (I := I) g (S.ricci (t : Real))) := by
    congr 1
  have hnab2 := nabla2Trace02 (I := I) (M := M) cov hcov g hmc
    (S.ricci (t : Real)) (Idx := CoordinateIdx (𝕜 := Real) E) (x := x₀)
    basis gInv hinv
  rw [hLapTrace, hHess, scalarLapTraceAt]
  rw [metricTracePair0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  have hRHS_comp : ∀ p q : CoordinateIdx (𝕜 := Real) E,
      hessianSec (I := I) cov hcov
          (fun y => metricTracePair0SAt (I := I) g (S.ricci (t : Real) y))
          (trace02_smooth (I := I) g (S.ricci (t : Real))) x₀
            (DifferentialGeometry.Geometry.Curvature.vec2 (I := I)
              (basis p) (basis q)) =
        ∑ a : CoordinateIdx (𝕜 := Real) E, ∑ b : CoordinateIdx (𝕜 := Real) E,
          gInv a b *
            nabla2RicField (I := I) S (t : Real) x₀
              (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
                (basis p) (basis q) (basis a) (basis b)) := by
    intro p q
    exact hnab2 (basis p) (basis q)
  have hLHS_expand :
      scalarLaplacianTraceInFrame (M := M) (coordInv (I := I) S x₀)
          (coordRoughRic (I := I) S x₀ (coordNab2Ric (I := I) S x₀)) (t : Real) x₀ =
        ∑ i : CoordinateIdx (𝕜 := Real) E, ∑ j : CoordinateIdx (𝕜 := Real) E,
          gInv i j *
            ∑ a : CoordinateIdx (𝕜 := Real) E, ∑ b : CoordinateIdx (𝕜 := Real) E,
              gInv a b *
                nabla2RicField (I := I) S (t : Real) x₀
                  (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
                    (frame a x₀) (frame b x₀) (frame i x₀) (frame j x₀)) := by
    rw [scalarLaplacianTraceInFrame]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coordRoughRic]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coordNab2Ric_eq_nabla2RicField (I := I) S x₀ (t : Real) a b i j]
  rw [hLHS_expand]
  have hRHS_expand :
      (∑ i : CoordinateIdx (𝕜 := Real) E, ∑ j : CoordinateIdx (𝕜 := Real) E,
        gInv i j *
          hessianSec (I := I) cov hcov
            (fun y => metricTracePair0SAt (I := I) g (S.ricci (t : Real) y))
            (trace02_smooth (I := I) g (S.ricci (t : Real))) x₀
              (DifferentialGeometry.Geometry.Curvature.vec2 (I := I)
                (basis i) (basis j))) =
        ∑ i : CoordinateIdx (𝕜 := Real) E, ∑ j : CoordinateIdx (𝕜 := Real) E,
          gInv i j *
            ∑ a : CoordinateIdx (𝕜 := Real) E, ∑ b : CoordinateIdx (𝕜 := Real) E,
              gInv a b *
                nabla2RicField (I := I) S (t : Real) x₀
                  (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
                    (basis i) (basis j) (basis a) (basis b)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hRHS_comp i j]
  rw [hRHS_expand]
  simp only [hbasis_def, coordinateFrameAt_toBasis_apply]
  set N : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
      CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun p q r s =>
      nabla2RicField (I := I) S (t : Real) x₀
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
          (frame p x₀) (frame q x₀) (frame r x₀) (frame s x₀)) with hN_def
  have hLHS4 :
      (∑ i, ∑ j, gInv i j * ∑ a, ∑ b, gInv a b * N a b i j) =
        ∑ i, ∑ j, ∑ a, ∑ b, gInv i j * (gInv a b * N a b i j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  have hRHS4 :
      (∑ i, ∑ j, gInv i j * ∑ a, ∑ b, gInv a b * N i j a b) =
        ∑ i, ∑ j, ∑ a, ∑ b, gInv i j * (gInv a b * N i j a b) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  rw [hLHS4, hRHS4]
  rw [sum_swap_four_local (Idx := CoordinateIdx (𝕜 := Real) E)
    (fun i j a b => gInv i j * (gInv a b * N a b i j))]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem coordScalarRmTrace_center
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (x₀ : M)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) :
    (∑ i : CoordinateIdx (𝕜 := Real) E, ∑ j : CoordinateIdx (𝕜 := Real) E,
        coordInv (I := I) S x₀ (t : Real) x₀ i j *
          rmRicciContractionCompInFrame (I := I) S S.base.rm04
            (coordInv (I := I) S x₀) (coordinateFrameAt (I := I) x₀)
            (t : Real) x₀ i j) =
      -ricciNormSqInFrame (I := I) S (coordInv (I := I) S x₀)
        (coordinateFrameAt (I := I) x₀) (t : Real) x₀ := by
  classical
  set basis := coordinateFrameAtToBasis (I := I) x₀ with hbasis_def
  set gInv : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun a b => coordInv (I := I) S x₀ (t : Real) x₀ a b with hgInv_def
  have hinvAt :
      Tensor0SBundle.MetricInverseInBasis (I := I) (M := M)
        (S.family.metric (t : Real)) x₀ basis gInv := by
    simpa [hbasis_def, hgInv_def] using coordInvReal (I := I) S x₀ (t : Real)
  have hRm13 :
      ∀ τ : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
        DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
          (S.family.connection (τ : Real)) (S.base.rm13 (τ : Real)) := by
    intro τ
    exact rm13OfSolution (I := I) S (τ : Real)
  have hLower :
      ∀ (τ : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (y : M),
        DifferentialGeometry.Geometry.Curvature.Rm04LowersRm13At (I := I)
          (S.family.metric (τ : Real)) y
          (S.base.rm13 (τ : Real) y) (S.base.rm04 (τ : Real) y) := by
    intro τ y
    have h :=
      DifferentialGeometry.Geometry.Curvature.rm04LowersRm13At_of_realizes
        (I := I) (S.base.metric (τ : Real)) (S.base.connection (τ : Real))
        (S.base.rm13 (τ : Real)) (S.base.rm04 (τ : Real))
        (metricCurvatureSections (I := I) (M := M) (S.base.metric (τ : Real))).rm13Realizes
        (metricCurvatureSections (I := I) (M := M) (S.base.metric (τ : Real))).rm04Realizes
        y
    simpa [SolutionOn.family, SolutionFamily.connection, SolutionFamily.rm13,
      SolutionFamily.rm04, metricCov] using h
  have hTrace :
      DifferentialGeometry.Geometry.Curvature.RicciRealizesRm04FirstTraceAt (I := I)
        (S.ricci (t : Real) x₀) (S.base.rm04 (t : Real) x₀) gInv basis :=
    DifferentialGeometry.Geometry.Curvature.ricciFirstTraceAt_of_rm13_section
      (I := I) (S.family.metric (t : Real)) basis gInv hinvAt
      (S.ricci (t : Real)) (S.base.rm13 (t : Real)) (S.base.rm04 (t : Real))
      (ricciTraceOfSolution (I := I) S (t : Real))
      (hLower t x₀)
  have hOutput :
      DifferentialGeometry.Geometry.Curvature.Rm04OutputSkewAt (I := I)
        (S.base.rm04 (t : Real) x₀) :=
    rm04OutputSkew_regular (I := I) S S.base.rm13 S.base.rm04 hRm13 hLower t x₀
  have hFirst :
      DifferentialGeometry.Geometry.Curvature.FirstBianchiAt (I := I)
        (S.base.rm04 (t : Real) x₀) :=
    rm04FirstBianchi_regular (I := I) S S.base.rm13 S.base.rm04 hRm13 hLower t x₀
  have hRicAt : ∀ i j : CoordinateIdx (𝕜 := Real) E,
      (S.ricci (t : Real) x₀)
          (DifferentialGeometry.Geometry.Curvature.vec2 (basis i) (basis j)) =
        (S.ricci (t : Real) x₀)
          (DifferentialGeometry.Geometry.Curvature.vec2 (basis j) (basis i)) := by
    intro i j
    have hsym :=
      DifferentialGeometry.Geometry.Curvature.metricRicciSymm (I := I) (M := M)
        (S.family.metric (t : Real)) basis gInv hinvAt i j
    simpa [SolutionOn.ricciAt, SolutionFamily.ricciAt] using hsym
  have hInvSym : ∀ i j : CoordinateIdx (𝕜 := Real) E, gInv i j = gInv j i :=
    Tensor0SBundle.MetricInverseInBasis.symmetric (I := I) (M := M) (S.family.metric (t : Real))
      x₀ basis gInv hinvAt
  have hmain :=
    DifferentialGeometry.Geometry.Curvature.metricTrace_rm04RicciContractionAt_eq_neg_inner
      (I := I) basis (S.base.rm04 (t : Real) x₀) gInv (S.ricci (t : Real) x₀)
      hTrace hOutput
  simpa [basis, hbasis_def, hgInv_def, coordinateFrameAt_toBasis_apply,
    DifferentialGeometry.Geometry.Curvature.rm04RicciContractionAt,
    DifferentialGeometry.Geometry.Curvature.raised02CompAt,
    rmRicciContractionCompInFrame, raisedRicciCompInFrame,
    DifferentialGeometry.Geometry.Curvature.raisedRicciComponentsInFrame,
    ricciNormSqInFrame, DifferentialGeometry.Geometry.Curvature.rm04Comp,
    ricciCompInFrame, ricciTwoTensorField,
    SolutionOn.ricciAt, SolutionFamily.ricciAt] using hmain

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem coordScalarTraceDerivRHS_center
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (x₀ : M)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) :
    scalarTraceDerivRHSInFrame (I := I) S S.base.rm04 (coordInv (I := I) S x₀)
        (coordinateFrameAt (I := I) x₀)
        (coordRoughRic (I := I) S x₀ (coordNab2Ric (I := I) S x₀)) (t : Real) x₀ =
      scalarLaplacianTraceInFrame (M := M) (coordInv (I := I) S x₀)
          (coordRoughRic (I := I) S x₀ (coordNab2Ric (I := I) S x₀)) (t : Real) x₀ +
        2 * ricciNormSqInFrame (I := I) S (coordInv (I := I) S x₀)
          (coordinateFrameAt (I := I) x₀) (t : Real) x₀ := by
  classical
  set frame := coordinateFrameAt (I := I) x₀ with hframe_def
  set gInv := coordInv (I := I) S x₀ with hgInv_def
  set roughLapRic := coordRoughRic (I := I) S x₀ (coordNab2Ric (I := I) S x₀)
    with hrough_def
  have hbasis : coordinateFrameAtToBasis (I := I) x₀ =
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀).toBasisAt
        (coordinateFrameAt_mem (I := I) x₀) := by
    ext k
    rw [IsLocalFrameOn.toBasisAt_coe, coordinateFrameAt_toBasis_apply]
  have hinvAt :
      Tensor0SBundle.MetricInverseInBasis (I := I) (M := M)
        (S.family.metric (t : Real)) x₀ (coordinateFrameAtToBasis (I := I) x₀)
        (fun a b => gInv (t : Real) x₀ a b) := by
    simpa [hgInv_def] using coordInvReal (I := I) S x₀ (t : Real)
  have hInvSym : ∀ i j : CoordinateIdx (𝕜 := Real) E,
      gInv (t : Real) x₀ i j = gInv (t : Real) x₀ j i :=
    Tensor0SBundle.MetricInverseInBasis.symmetric (I := I) (M := M) (S.family.metric (t : Real))
      x₀ (coordinateFrameAtToBasis (I := I) x₀)
      (fun a b => gInv (t : Real) x₀ a b) hinvAt
  have hRicSym : ∀ i j : CoordinateIdx (𝕜 := Real) E,
      ricciCompInFrame (I := I) S frame (t : Real) x₀ i j =
        ricciCompInFrame (I := I) S frame (t : Real) x₀ j i := by
    intro i j
    have hsym :=
      DifferentialGeometry.Geometry.Curvature.metricRicciSymm (I := I) (M := M)
        (S.family.metric (t : Real)) (coordinateFrameAtToBasis (I := I) x₀)
        (fun a b => gInv (t : Real) x₀ a b) hinvAt i j
    simpa [ricciCompInFrame, SolutionOn.ricciAt, SolutionFamily.ricciAt, frame,
      coordinateFrameAt_toBasis_apply] using hsym
  have hdt :=
    scalarTrace_inverseMetricEvolutionTerm_eq_two_ricciNormSq
      (I := I) S gInv frame (t : Real) x₀
  have hrm := coordScalarRmTrace_center (I := I) S x₀ t
  have hquad :=
    scalarTrace_ricciQuadraticTerm_eq_ricciNormSq_at
      (I := I) S gInv frame (t : Real) x₀ hInvSym hRicSym
  unfold scalarTraceDerivRHSInFrame
  rw [show scalarLaplacianTraceInFrame (M := M) gInv roughLapRic (t : Real) x₀ =
        ∑ i : CoordinateIdx (𝕜 := Real) E, ∑ j : CoordinateIdx (𝕜 := Real) E,
          gInv (t : Real) x₀ i j * roughLapRic (t : Real) x₀ i j from rfl]
  have hsplit :
      (∑ i : CoordinateIdx (𝕜 := Real) E, ∑ j : CoordinateIdx (𝕜 := Real) E,
        (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame (t : Real) x₀ i j *
            ricciCompInFrame (I := I) S frame (t : Real) x₀ i j +
          gInv (t : Real) x₀ i j *
            ricciEvolutionRHSInFrame (I := I) S S.base.rm04 gInv frame roughLapRic
              (t : Real) x₀ i j)) =
        (∑ i : CoordinateIdx (𝕜 := Real) E, ∑ j : CoordinateIdx (𝕜 := Real) E,
          inverseMetricEvolutionRHSInFrame (I := I) S gInv frame (t : Real) x₀ i j *
            ricciCompInFrame (I := I) S frame (t : Real) x₀ i j) +
        (∑ i : CoordinateIdx (𝕜 := Real) E, ∑ j : CoordinateIdx (𝕜 := Real) E,
          gInv (t : Real) x₀ i j * roughLapRic (t : Real) x₀ i j) -
        2 * (∑ i : CoordinateIdx (𝕜 := Real) E, ∑ j : CoordinateIdx (𝕜 := Real) E,
          gInv (t : Real) x₀ i j *
            rmRicciContractionCompInFrame (I := I) S S.base.rm04 gInv frame
              (t : Real) x₀ i j) -
        2 * (∑ i : CoordinateIdx (𝕜 := Real) E, ∑ j : CoordinateIdx (𝕜 := Real) E,
          gInv (t : Real) x₀ i j *
            ricciQuadraticCompInFrame (I := I) S gInv frame (t : Real) x₀ i j) := by
    simp [ricciEvolutionRHSInFrame, sub_eq_add_neg, mul_add,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum,
      Finset.sum_mul]
    ring_nf
  rw [hsplit, hdt, hrm, hquad]
  ring

omit [SigmaCompactSpace M] in
private theorem coordScalarTrace_hasDerivWithinAt_center
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (x₀ : M)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) :
    HasDerivWithinAt
      (fun s : Real =>
        scalarTraceInFrame (I := I) S (coordInv (I := I) S x₀)
          (coordinateFrameAt (I := I) x₀) s x₀)
      (scalarLaplacianTraceInFrame (M := M) (coordInv (I := I) S x₀)
          (coordRoughRic (I := I) S x₀ (coordNab2Ric (I := I) S x₀)) (t : Real) x₀ +
        2 * ricciNormSqInFrame (I := I) S (coordInv (I := I) S x₀)
          (coordinateFrameAt (I := I) x₀) (t : Real) x₀)
      D.carrier
      (t : Real) := by
  classical
  set frame := coordinateFrameAt (I := I) x₀ with hframe_def
  set gInv := coordInv (I := I) S x₀ with hgInv_def
  have hInvEvolution :=
    coordInvEvolution (I := I) S hS x₀
  have hRicEvolution :=
    fun (τ : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
        (i j : CoordinateIdx (𝕜 := Real) E) =>
      coordRicciEvolution (I := I) S hS x₀ τ i j
  have hbase :
      HasDerivWithinAt
        (fun s : Real =>
          scalarTraceInFrame (I := I) S gInv frame s x₀)
        (scalarTraceDerivRHSInFrame (I := I) S S.base.rm04 gInv frame
          (coordRoughRic (I := I) S x₀ (coordNab2Ric (I := I) S x₀)) (t : Real) x₀)
        D.carrier
        (t : Real) := by
    simpa [scalarTraceInFrame, scalarTraceDerivRHSInFrame, Finset.sum_apply] using
      (HasDerivWithinAt.fun_sum
        (u := (Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)))
        (A := fun i s =>
          ∑ j : CoordinateIdx (𝕜 := Real) E,
            gInv s x₀ i j * ricciCompInFrame (I := I) S frame s x₀ i j)
        (A' := fun i =>
          ∑ j : CoordinateIdx (𝕜 := Real) E,
            (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame
                  (t : Real) x₀ i j *
                ricciCompInFrame (I := I) S frame (t : Real) x₀ i j +
              gInv (t : Real) x₀ i j *
                ricciEvolutionRHSInFrame
                  (I := I) S S.base.rm04 gInv frame
                  (coordRoughRic (I := I) S x₀ (coordNab2Ric (I := I) S x₀))
                  (t : Real) x₀ i j))
        (s := D.carrier) (x := (t : Real))
        (fun i _hi =>
          by
            simpa [Finset.sum_apply] using
              (HasDerivWithinAt.fun_sum
                (u := (Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)))
                (A := fun j s =>
                  gInv s x₀ i j * ricciCompInFrame (I := I) S frame s x₀ i j)
                (A' := fun j =>
                  (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame
                        (t : Real) x₀ i j *
                      ricciCompInFrame (I := I) S frame (t : Real) x₀ i j +
                    gInv (t : Real) x₀ i j *
                      ricciEvolutionRHSInFrame
                        (I := I) S S.base.rm04 gInv frame
                        (coordRoughRic (I := I) S x₀ (coordNab2Ric (I := I) S x₀))
                        (t : Real) x₀ i j))
                (s := D.carrier) (x := (t : Real))
                (fun j _hj =>
                  by
                    have hInv :=
                      hInvEvolution t x₀ (coordinateFrameAt_mem (I := I) x₀) i j
                    have hRic := hRicEvolution t i j
                    exact hInv.mul hRic))))
  refine hbase.congr_deriv ?_
  exact coordScalarTraceDerivRHS_center (I := I) S x₀ t

omit [SigmaCompactSpace M] in
theorem scalarEvolution_of_isSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) :
    ∀ (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real),
      (∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
        G.metric (t : Real) = S.family.metric (t : Real)) ->
      (∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
        G.connection (t : Real) = S.family.connection (t : Real)) ->
      ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
        HasDerivWithinAt
          (fun s : Real => S.scalar s x)
          (DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real)
              (S.scalar (t : Real)) x +
            2 * normSq0S (I := I) (S.family.metric (t : Real)) x 2
              (S.ricci (t : Real) x))
          D.carrier
          (t : Real) := by
  classical
  intro G hGm hGc t x
  set frame := coordinateFrameAt (I := I) x with hframe_def
  set gInv := coordInv (I := I) S x with hgInv_def
  have hderiv := coordScalarTrace_hasDerivWithinAt_center (I := I) S hS x t
  have hscalar_eq : ∀ s : Real,
      scalarTraceInFrame (I := I) S gInv frame s x = S.scalar s x := by
    intro s
    rw [scalarTraceInFrame_eq_metricTracePair (I := I) S gInv frame
      (coordinateFrameAt_isLocalFrame_one (I := I) x) (coordInvLocal (I := I) S x) s
      (coordinateFrameAt_mem (I := I) x)]
    rw [SolutionOn.scalar_eq_metricTrace]
    rfl
  have hdiff :=
    scalarLaplacianTraceInFrame_coord_eq_laplacianAt (I := I) S x t
  have hreact :=
    ricciNormSqInFrame_eq_normSq0S (I := I) S gInv frame
      (coordinateFrameAt_isLocalFrame_one (I := I) x) (coordInvLocal (I := I) S x)
      (t : Real) (coordinateFrameAt_mem (I := I) x)
  have hGcong :
      DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real)
          (S.scalar (t : Real)) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) (flowG (I := I) S)
          (t : Real) (S.scalar (t : Real)) x := by
    simp only [DifferentialGeometry.Geometry.Curvature.laplacianAt, hGm t, hGc t,
      flowG, SolutionOn.family_metric, SolutionOn.family_connection]
  have hfun :
      (fun s : Real => scalarTraceInFrame (I := I) S gInv frame s x) =
        fun s : Real => S.scalar s x := by
    funext s
    exact hscalar_eq s
  rw [hfun, hdiff, hreact] at hderiv
  rw [hGcong]
  exact hderiv

omit [SigmaCompactSpace M] in
theorem scalar_curvature_evolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) :
    ScalarEvolutionEquationOn (D := D)
      S.scalar
      (fun t x =>
        DifferentialGeometry.Geometry.Curvature.laplacianAt
          (I := I) (flowG (I := I) S) t (S.scalar t) x)
      (fun t x =>
        normSq0S (I := I) (S.family.metric t) x 2 (S.ricci t x)) := by
  intro t x
  exact scalarEvolution_of_isSolution
    (I := I) S hS (flowG (I := I) S)
      (fun _ => rfl) (fun _ => rfl) t x

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/IntrinsicDerivation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/Regularity.lean ======
section



open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem scalarSmoothOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : Real) :
    ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) (S.scalar t) := by
  change ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
    (fun x => metricScalarAt (I := I) (M := M) (S.family.metric t) x)
  exact metricScalar_smooth (I := I) (M := M) (S.family.metric t)

omit [SigmaCompactSpace M] in
theorem scalarContOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) :
    ContinuousOn (fun q : Real × M => S.scalar q.1 q.2)
      (D.carrier ×ˢ (Set.univ : Set M)) := by
  exact hS.scalarCont

omit [SigmaCompactSpace M] in
theorem scalarTimeOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {K : Set Real} {t : Real} (ht : t ∈ K) (hK : K ⊆ D.carrier)
    (x : M) :
    DifferentiableWithinAt Real (fun s : Real => S.scalar s x) K t := by
  exact hS.scalarTime ht hK x

omit [SigmaCompactSpace M] in
theorem scalarRegularityOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) :
    CanonicalScalarRegularOn (I := I) (M := M) S := by
  classical
  refine
    { scalar_continuousOn := ?_
      scalar_time_within := ?_
      scalar_space := ?_
      scalar_grad := ?_
      scalar_mul_grad := ?_
      scalar_sq_space := ?_
      scalar_sq_grad := ?_
      scalar_sq_div_space := ?_
      scalar_sq_div_grad := ?_
      scalar_grad_sub_const := ?_
      scalar_grad_const_mul_sub_const := ?_ }
  · exact scalarContOfSolution (I := I) S hS
  · intro K t ht hK x
    exact scalarTimeOfSolution (I := I) S hS ht hK x
  · intro t ht x
    exact ((scalarSmoothOfSolution (I := I) S t).contMDiffAt).mdifferentiableAt
      (by simp)
  · intro t ht x
    exact DifferentialGeometry.Geometry.Operator.gradientFun_mdiffAt (I := I) (S.family.metric t)
      (scalarSmoothOfSolution (I := I) S t) x
  · intro t ht x
    have hsmooth := scalarSmoothOfSolution (I := I) S t
    have hspace : ∀ y : M,
        MDifferentiableAt I 𝓘(Real, Real) (S.scalar t) y := by
      intro y
      exact hsmooth.contMDiffAt.mdifferentiableAt (by simp)
    have hgrad : ∀ y : M,
        MDiffAt (T% fun z : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (S.family.metric t)
            (S.scalar t) z) y := by
      intro y
      exact DifferentialGeometry.Geometry.Operator.gradientFun_mdiffAt (I := I)
        (S.family.metric t) hsmooth y
    exact DifferentialGeometry.Geometry.Operator.scalar_mul_grad_mdiffAt (I := I)
      (S.family.metric t)
      hspace hgrad
  · intro t ht x
    have hsmooth := scalarSmoothOfSolution (I := I) S t
    have hsq : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M => S.scalar t y ^ 2) := by
      have hmul : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (fun y : M => S.scalar t y * S.scalar t y) :=
        hsmooth.mul hsmooth
      simpa [pow_two] using hmul
    exact hsq.contMDiffAt.mdifferentiableAt (by simp)
  · intro t ht x
    have hsmooth := scalarSmoothOfSolution (I := I) S t
    have hsq : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M => S.scalar t y ^ 2) := by
      have hmul : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (fun y : M => S.scalar t y * S.scalar t y) :=
        hsmooth.mul hsmooth
      simpa [pow_two] using hmul
    exact DifferentialGeometry.Geometry.Operator.gradientFun_mdiffAt (I := I) (S.family.metric t)
      hsq x
  · intro t ht x
    have hsmooth := scalarSmoothOfSolution (I := I) S t
    have hsq : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M => S.scalar t y ^ 2) := by
      have hmul : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (fun y : M => S.scalar t y * S.scalar t y) :=
        hsmooth.mul hsmooth
      simpa [pow_two] using hmul
    have hsqDiv : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M => S.scalar t y ^ 2 / 3) := by
      have hconst : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (fun _ : M => (3 : Real)⁻¹) := contMDiff_const
      exact (hsq.mul hconst).congr (fun _ => by simp [div_eq_mul_inv])
    exact hsqDiv.contMDiffAt.mdifferentiableAt (by simp)
  · intro t ht x
    have hsmooth := scalarSmoothOfSolution (I := I) S t
    have hsq : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M => S.scalar t y ^ 2) := by
      have hmul : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (fun y : M => S.scalar t y * S.scalar t y) :=
        hsmooth.mul hsmooth
      simpa [pow_two] using hmul
    have hsqDiv : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M => S.scalar t y ^ 2 / 3) := by
      have hconst : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (fun _ : M => (3 : Real)⁻¹) := contMDiff_const
      exact (hsq.mul hconst).congr (fun _ => by simp [div_eq_mul_inv])
    exact DifferentialGeometry.Geometry.Operator.gradientFun_mdiffAt (I := I) (S.family.metric t)
      hsqDiv x
  · intro t ht c x
    have hsmooth := scalarSmoothOfSolution (I := I) S t
    have hshift : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun z : M => S.scalar t z - c) :=
      hsmooth.sub contMDiff_const
    exact DifferentialGeometry.Geometry.Operator.gradientFun_mdiffAt (I := I) (S.family.metric t)
      hshift x
  · intro t ht a c x
    have hsmooth := scalarSmoothOfSolution (I := I) S t
    have hshift : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun z : M => S.scalar t z - c) :=
      hsmooth.sub contMDiff_const
    have hscaled : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun z : M => a * (S.scalar t z - c)) :=
      contMDiff_const.mul hshift
    exact DifferentialGeometry.Geometry.Operator.gradientFun_mdiffAt (I := I) (S.family.metric t)
      hscaled x

omit [SigmaCompactSpace M] in
theorem scalarSTContOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) :
    ScalarSTContOn (I := I) (M := M) S := by
  exact CanonicalScalarRegularOn.toScalarSTCont (I := I) (M := M)
    (scalarRegularityOfSolution (I := I) S hS)

omit [SigmaCompactSpace M] in
theorem ricciRegularityOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) :
    CanonicalRicciRegularOn (I := I) (M := M) S := by
  exact
    { ricci_cont := hS.ricciCont
      rm04_cont := hS.rm04Cont
      ricci_norm_space := hS.ricciNormSpace
      ricci_norm_grad := hS.ricciNormGrad }

omit [SigmaCompactSpace M] in
theorem invEvolutionOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (x0 : M) :
    InverseMetricEvolutionEquationInFrame
      (I := I) S (coordInv (I := I) S x0)
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0)
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x0) := by
  exact coordInvEvolution (I := I) S hS x0

omit [SigmaCompactSpace M] in
theorem ricciEvolutionOfSolution
    [I.Boundaryless]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (x0 : M) (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (i j : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E) :
    HasDerivWithinAt
      (fun s : Real =>
        ricciCompInFrame (I := I) S
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0) s x0 i j)
      (ricciEvolutionRHSInFrame
        (I := I) S S.base.rm04 (coordInv (I := I) S x0)
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0)
        (coordRoughRic (I := I) S x0 (coordNab2Ric (I := I) S x0))
        (t : Real) x0 i j)
      D.carrier
      (t : Real) := by
  exact coordRicciEvolution (I := I) S hS x0 t i j

omit [T2Space M] [SigmaCompactSpace M] in
theorem invSymmOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (x0 : M) :
    ∀ t i j,
      coordInv (I := I) S x0 t x0 i j =
        coordInv (I := I) S x0 t x0 j i := by
  intro t i j
  simpa [coordInv] using
    DifferentialGeometry.Tensor.Coordinates.gInvChart_symm (I := I) (S.family.metric t) x0
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_mem (I := I) x0) i j

omit [SigmaCompactSpace M] in
theorem ricciSymmOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (x0 : M) :
    ∀ t i j,
      ricciCompInFrame (I := I) S
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0) t x0 i j =
        ricciCompInFrame (I := I) S
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0) t x0 j i := by
  intro t i j
  have hinv := coordInvReal (I := I) S x0 t
  have hsym :=
    DifferentialGeometry.Geometry.Curvature.metricRicciSymm (I := I) (M := M) (S.family.metric t)
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x0)
      (fun a b => coordInv (I := I) S x0 t x0 a b) hinv i j
  simpa [ricciCompInFrame, SolutionOn.ricciAt, SolutionFamily.ricciAt] using hsym

omit [SigmaCompactSpace M] in
theorem coordinate_second_ricci_covariant_derivative_of_realization
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : Real) (x0 : M)
    (nablaA :
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 3)
    (nabla2A :
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 4)
    (h2 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) 3 (S.family.connection t) nablaA nabla2A)
    (hnabla : ∀ y a i j,
      nablaA y
          (DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0 a y)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0 i y)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0 j y)) =
        nablaRicComp (I := I) S
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0) t y a i j) :
    ∀ d a i j,
      nabla2A x0
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0 d x0)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0 a x0)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0 i x0)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0 j x0)) =
        coordNab2Ric (I := I) S x0 t x0 d a i j := by
  classical
  intro d a i j
  let Idx := DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E
  let frame : Idx -> (x : M) -> TangentSpace I x :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0
  let hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x0) :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I) x0
  have hx0 : x0 ∈ DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x0 :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_mem (I := I) x0
  let V : Fin 3 -> (x : M) -> TangentSpace I x :=
    fun q y => if q = 0 then frame a y else if q = 1 then frame i y else frame j y
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x0 (frame d x0)).choose
  have hX : X x0 = frame d x0 := by
    dsimp [X]
    exact
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x0 (frame d x0)).choose_spec
  have hframeAt (r : Idx) :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, frame r y⟩ : TotalSpace E (TangentSpace I : M -> Type _)))
        x0 := by
    have htop :
        ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
          (fun y : M =>
            (⟨y, frame r y⟩ : TotalSpace E (TangentSpace I : M -> Type _))) x0 := by
      simpa [frame] using
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame (I := I)
          x0).contMDiffAt
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet_open (I := I) x0)
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_mem (I := I) x0) r
    exact htop.of_le (by simp)
  have hV_at : ∀ q : Fin 3,
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, V q y⟩ : TotalSpace E (TangentSpace I : M -> Type _)))
        x0 := by
    intro q
    fin_cases q
    · simpa [V] using hframeAt a
    · simpa [V] using hframeAt i
    · simpa [V] using hframeAt j
  have hslots3 : ∀ y,
      (fun q : Fin 3 => V q y) =
        DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame a y) (frame i y)
          (frame j y) := by
    intro y
    funext q
    fin_cases q <;> simp [V, DifferentialGeometry.Geometry.Curvature.vec3,
      DifferentialGeometry.Geometry.Curvature.vec3]
  have hslots4 :
      Fin.cons (X x0) (fun q : Fin 3 => V q x0) =
        DifferentialGeometry.Geometry.Curvature.vec4 (I := I) (frame d x0) (frame a x0)
          (frame i x0)
          (frame j x0) := by
    rw [hX, hslots3 x0]
    funext q
    fin_cases q <;> rfl
  have hfun :
      (fun y : M => nablaA y (fun q : Fin 3 => V q y)) =
        fun y : M =>
          nablaRicComp (I := I) S (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt
            (I := I) x0)
            t y a i j := by
    funext y
    rw [hslots3 y]
    simpa [frame] using hnabla y a i j
  have heval :=
    TotalNabla0SRealizes.eval_C1_slots (I := I) h2 X V x0 hV_at
  rw [hslots4, hfun, hX] at heval
  let Γ : Idx -> Idx -> Idx -> Real :=
    fun u v p =>
      DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
        (S.family.connection t) frame hframe x0 u v p
  let N : Idx -> Idx -> Idx -> Real :=
    fun u v w =>
      nablaRicComp (I := I) S (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I)
        x0)
        t x0 u v w
  have hterm0 :
      nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (0 : Fin 3)
            ((S.family.connection t) (V 0) x0 (frame d x0))) =
        ∑ p : Idx, Γ d a p * N p i j := by
    have hV0 : V 0 = frame a := by
      funext y
      simp [V]
    have hcov :
        (S.family.connection t) (V 0) x0 (frame d x0) =
          ∑ p : Idx, Γ d a p • frame p x0 := by
      rw [hV0]
      simpa [Γ] using
        DifferentialGeometry.Tensor.Coordinates.covariantDerivative_eq_sum_christoffel
          (𝕜 := Real) (I := I) (cov := S.family.connection t)
          (frame := frame) (hframe := hframe) hx0 d a
    have hsum := (nablaA x0).toMultilinearMap.map_update_sum
      (Finset.univ : Finset Idx) (0 : Fin 3)
      (fun p : Idx => Γ d a p • frame p x0)
      (fun b : Fin 3 => V b x0)
    calc
      nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (0 : Fin 3)
            ((S.family.connection t) (V 0) x0 (frame d x0))) =
        nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (0 : Fin 3)
            (∑ p : Idx, Γ d a p • frame p x0)) := by
          rw [hcov]
      _ = ∑ p : Idx,
            nablaA x0
              (Function.update (fun b : Fin 3 => V b x0) (0 : Fin 3)
                (Γ d a p • frame p x0)) := by
          exact hsum
      _ = ∑ p : Idx, Γ d a p * N p i j := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [(nablaA x0).map_update_smul]
          have hslot :
              Function.update (fun b : Fin 3 => V b x0) (0 : Fin 3) (frame p x0) =
                DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame p x0) (frame i x0)
                  (frame j x0) := by
            funext q
            fin_cases q <;> simp [V, DifferentialGeometry.Geometry.Curvature.vec3,
              DifferentialGeometry.Geometry.Curvature.vec3]
          rw [hslot]
          rw [hnabla x0 p i j]
          simp [N, smul_eq_mul]
  have hterm1 :
      nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (1 : Fin 3)
            ((S.family.connection t) (V 1) x0 (frame d x0))) =
        ∑ p : Idx, Γ d i p * N a p j := by
    have hV1 : V 1 = frame i := by
      funext y
      simp [V]
    have hcov :
        (S.family.connection t) (V 1) x0 (frame d x0) =
          ∑ p : Idx, Γ d i p • frame p x0 := by
      rw [hV1]
      simpa [Γ] using
        DifferentialGeometry.Tensor.Coordinates.covariantDerivative_eq_sum_christoffel
          (𝕜 := Real) (I := I) (cov := S.family.connection t)
          (frame := frame) (hframe := hframe) hx0 d i
    have hsum := (nablaA x0).toMultilinearMap.map_update_sum
      (Finset.univ : Finset Idx) (1 : Fin 3)
      (fun p : Idx => Γ d i p • frame p x0)
      (fun b : Fin 3 => V b x0)
    calc
      nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (1 : Fin 3)
            ((S.family.connection t) (V 1) x0 (frame d x0))) =
        nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (1 : Fin 3)
            (∑ p : Idx, Γ d i p • frame p x0)) := by
          rw [hcov]
      _ = ∑ p : Idx,
            nablaA x0
              (Function.update (fun b : Fin 3 => V b x0) (1 : Fin 3)
                (Γ d i p • frame p x0)) := by
          exact hsum
      _ = ∑ p : Idx, Γ d i p * N a p j := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [(nablaA x0).map_update_smul]
          have hslot :
              Function.update (fun b : Fin 3 => V b x0) (1 : Fin 3) (frame p x0) =
                DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame a x0) (frame p x0)
                  (frame j x0) := by
            funext q
            fin_cases q <;> simp [V, DifferentialGeometry.Geometry.Curvature.vec3,
              DifferentialGeometry.Geometry.Curvature.vec3]
          rw [hslot]
          rw [hnabla x0 a p j]
          simp [N, smul_eq_mul]
  have hterm2 :
      nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (2 : Fin 3)
            ((S.family.connection t) (V 2) x0 (frame d x0))) =
        ∑ p : Idx, Γ d j p * N a i p := by
    have hV2 : V 2 = frame j := by
      funext y
      simp [V]
    have hcov :
        (S.family.connection t) (V 2) x0 (frame d x0) =
          ∑ p : Idx, Γ d j p • frame p x0 := by
      rw [hV2]
      simpa [Γ] using
        DifferentialGeometry.Tensor.Coordinates.covariantDerivative_eq_sum_christoffel
          (𝕜 := Real) (I := I) (cov := S.family.connection t)
          (frame := frame) (hframe := hframe) hx0 d j
    have hsum := (nablaA x0).toMultilinearMap.map_update_sum
      (Finset.univ : Finset Idx) (2 : Fin 3)
      (fun p : Idx => Γ d j p • frame p x0)
      (fun b : Fin 3 => V b x0)
    calc
      nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (2 : Fin 3)
            ((S.family.connection t) (V 2) x0 (frame d x0))) =
        nablaA x0
          (Function.update (fun b : Fin 3 => V b x0) (2 : Fin 3)
            (∑ p : Idx, Γ d j p • frame p x0)) := by
          rw [hcov]
      _ = ∑ p : Idx,
            nablaA x0
              (Function.update (fun b : Fin 3 => V b x0) (2 : Fin 3)
                (Γ d j p • frame p x0)) := by
          exact hsum
      _ = ∑ p : Idx, Γ d j p * N a i p := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [(nablaA x0).map_update_smul]
          have hslot :
              Function.update (fun b : Fin 3 => V b x0) (2 : Fin 3) (frame p x0) =
                DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame a x0) (frame i x0)
                  (frame p x0) := by
            funext q
            fin_cases q <;> simp [V, DifferentialGeometry.Geometry.Curvature.vec3,
              DifferentialGeometry.Geometry.Curvature.vec3]
          rw [hslot]
          rw [hnabla x0 a i p]
          simp [N, smul_eq_mul]
  have hcorr :
      (∑ q : Fin 3,
          nablaA x0
            (Function.update (fun b : Fin 3 => V b x0) q
            ((S.family.connection t) (V q) x0 (frame d x0)))) =
        (∑ p : Idx, Γ d a p * N p i j) +
          (∑ p : Idx, Γ d i p * N a p j) +
            (∑ p : Idx, Γ d j p * N a i p) := by
    rw [Fin.sum_univ_three]
    rw [hterm0, hterm1, hterm2]
  calc
    nabla2A x0
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) (frame d x0) (frame a x0)
          (frame i x0)
          (frame j x0)) =
        mvfderiv (I := I)
          (fun y : M =>
            nablaRicComp (I := I) S (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt
              (I := I) x0)
              t y a i j) x0 (frame d x0) -
          (∑ q : Fin 3,
            nablaA x0
              (Function.update (fun b : Fin 3 => V b x0) q
                ((S.family.connection t) (V q) x0 (frame d x0)))) := heval
    _ = coordNab2Ric (I := I) S x0 t x0 d a i j := by
          rw [coordNab2Ric]
          dsimp [frame, Γ, N]
          rw [hcorr]
          ring

omit [SigmaCompactSpace M] in
theorem rough_laplacian_ricci_component_of_coordinate_realization
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : Real) (x : M)
    (nabla2A :
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 4)
    (hnab2 : ∀ a b i j,
      nabla2A x
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x a x)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x b x)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x j x)) =
        coordNab2Ric (I := I) S x t x a b i j)
    (i j : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E) :
    DifferentialGeometry.Geometry.Operator.roughLap0STensor (I := I) (S.family.metric t)
      (nabla2A x)
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I)
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x)
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x j x)) =
      coordRoughRic (I := I) S x (coordNab2Ric (I := I) S x) t x i j := by
  classical
  let basis := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x
  let gInv : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E →
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E → Real :=
    fun a b => coordInv (I := I) S x t x a b
  have htrace :=
    DifferentialGeometry.Geometry.Operator.metricTraceFirstTwo0SAt_eq_sum_basis
      (I := I) (S.family.metric t) basis gInv
      (coordInvReal (I := I) S x t) (nabla2A x)
      (DifferentialGeometry.Geometry.Curvature.vec2 (I := I)
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x)
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x j x))
  calc
    DifferentialGeometry.Geometry.Operator.roughLap0STensor (I := I) (S.family.metric t)
      (nabla2A x)
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I)
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x)
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x j x)) =
        DifferentialGeometry.Geometry.Operator.metricTraceFirstTwo0SAt (I := I)
          (S.family.metric t)
          (nabla2A x)
          (DifferentialGeometry.Geometry.Curvature.vec2 (I := I)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x j x)) := by
          rw [DifferentialGeometry.Geometry.Operator.roughLap0STensor_apply]
    _ =
        DifferentialGeometry.Geometry.Operator.metricTrace0S2InBasis (I := I) basis gInv
          (nabla2A x)
          (DifferentialGeometry.Geometry.Curvature.vec2 (I := I)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x j x)) := htrace
    _ = coordRoughRic (I := I) S x (coordNab2Ric (I := I) S x) t x i j := by
          unfold DifferentialGeometry.Geometry.Operator.metricTrace0S2InBasis coordRoughRic basis
            gInv
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => ?_
          have hinput :
              DifferentialGeometry.Geometry.Operator.metricTraceInput (I := I)
                  ((DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x) a)
                  ((DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x) b)
                  (DifferentialGeometry.Geometry.Curvature.vec2 (I := I)
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x)
                    (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x j x)) =
                DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
                  (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x a x)
                  (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x b x)
                  (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x)
                  (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x j x) := by
            rw [DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_toBasis_apply,
              DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_toBasis_apply]
            funext q
            fin_cases q <;> rfl
          rw [hinput, hnab2 a b i j]

omit [SigmaCompactSpace M] in
theorem ricciLapOfSolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    ∀ t x,
      ricciNormLap (I := I) S t x =
        2 *
            roughLapRicciInnerInFrame
              (I := I) S (coordRoughRic (I := I) S x (coordNab2Ric (I := I) S x))
              (coordInv (I := I) S x)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x) t x +
          2 * ricciGradSq (I := I) S t x := by
  classical
  intro t x
  let Idx := DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E
  let G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real :=
    flowG (I := I) S
  let basis : (x : M) -> Module.Basis Idx Real (TangentSpace I x) :=
    fun x => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x
  let frame : Idx -> (x : M) -> TangentSpace I x :=
    fun i x => DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x i x
  let gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx :=
    fun t x i j => coordInv (I := I) S x t x i j
  have hcov : ∀ t : Real,
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (S.base.connection t) (∞ : WithTop ℕ∞) := by
    intro t
    simpa [SolutionFamily.connection, metricCov] using
      metricCov_smooth (I := I) (M := M) (S.base.metric t)
  let derivs : (t : Real) ->
      CanonicalSpatialDerivs0S (𝕜 := Real) (E := E) (H := H) (I := I)
        (M := M) (S.base.connection t) (S.ricci t) :=
    fun t =>
      CanonicalSpatialDerivs0S.ofSmoothConnection
        (E := E) (H := H) (I := I) (M := M)
        (S.base.connection t) (hcov t) (S.ricci t)
  let A : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
    fun t => S.ricci t
  let nablaA : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 3 :=
    fun t => (derivs t).nablaA
  let nabla2A : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 4 :=
    fun t => (derivs t).nabla2A
  let roughA : Real -> (x : M) -> DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) x :=
    fun t x => DifferentialGeometry.Geometry.Operator.roughLap0STensor (I := I) (S.base.metric t)
                 (nabla2A t x)
  let f : Real -> M -> Real :=
    fun t y => DifferentialGeometry.Geometry.Curvature.normSq02 (I := I) (S.base.metric t) y
                 (A t y)
  have hf : ∀ t : Real,
      ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) (f t) := by
    intro t
    simpa [f, A] using
      DifferentialGeometry.Geometry.Curvature.norm02_smooth (I := I) (M := M) (S.base.metric t)
        (S.ricci t)
  let du : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 1 :=
    fun t => DifferentialGeometry.Geometry.Operator.duSec (I := I) (f t) (hf t)
  let normSecond : Real -> (y : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y :=
    fun t y => DifferentialGeometry.Geometry.Operator.hessianSec (I := I) (S.base.connection t)
                 (hcov t)
      (f t) (hf t) y
  let X : (x : M) -> Idx ->
      ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    fun x i =>
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (basis x i)).choose
  have hframe : ∀ x i, basis x i = frame i x := by
    intro x i
    exact DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_toBasis_apply (I := I) x i
  have hinv : ∀ t x,
      Tensor0SBundle.MetricInverseInBasis (I := I) (M := M) (G.metric t) x
        (basis x) (gInv t x) := by
    intro t x
    simpa [G, basis, gInv, flowG] using coordInvReal (I := I) S x t
  have hfields : ∀ x, DifferentialGeometry.Geometry.Operator.SmoothBasisFieldsAt (I := I)
    (basis x) (X x) := by
    intro x i
    dsimp [X]
    exact
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (basis x i)).choose_spec
  have hlapTrace : ∀ t x,
      ricciNormLap (I := I) S t x =
        DifferentialGeometry.Geometry.Operator.metricTrace0S2InBasis (I := I) (basis x) (gInv t x)
          (normSecond t x) Fin.elim0 := by
    intro t x
    have hlap :=
      DifferentialGeometry.Geometry.Operator.scalarLap_smooth (I := I) (x := x)
        (S.base.connection t) (hcov t)
        (S.base.metric t) (G.metricCompatible t) (f t) (hf t)
    have hbasis :=
      DifferentialGeometry.Geometry.Operator.ScalarLaplacianRealizesTraceAt.toInBasis
        (I := I) (S.base.connection t) (S.base.metric t) (basis x)
        (gInv t x) (hinv t x) (f t) (normSecond t x) hlap
    have hfricci : f t = ricciNorm (I := I) S t := by
      funext y
      rfl
    unfold DifferentialGeometry.Geometry.Operator.ScalarLaplacianRealizesTraceAtInBasis at hbasis
    rw [ricciNormLap, DifferentialGeometry.Geometry.Curvature.laplacianAt, ← hfricci]
    simpa only [flowG, G, normSecond] using hbasis
  have hA : ∀ t,
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I)
        (M := M) 2 (G.connection t) (A t) (nablaA t) := by
    intro t
    simpa [G, flowG, A, nablaA, derivs] using (derivs t).first
  have h2 : ∀ t,
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I)
        (M := M) 3 (G.connection t) (nablaA t) (nabla2A t) := by
    intro t
    simpa [G, flowG, nablaA, nabla2A, derivs] using (derivs t).second
  have hdu : ∀ t,
      DifferentialGeometry.Geometry.Operator.DuFieldRealizes (I := I) (f t) (du t) := by
    intro t
    simpa [du] using DifferentialGeometry.Geometry.Operator.duSec_realizes (I := I) (f t) (hf t)
  have hHess : ∀ t x,
      DifferentialGeometry.Geometry.Operator.HessianRealizesNablaDuAt (I := I) (G.connection t)
        (du t)
        (normSecond t) x := by
    intro t x
    simpa [G, flowG, du, normSecond] using
      DifferentialGeometry.Geometry.Operator.hessianSec_realizesAt (I := I) (S.base.connection t)
        (hcov t)
        (f t) (hf t) x
  have hrough : ∀ t x,
      DifferentialGeometry.Geometry.Operator.RoughLap0SRealizesMetricTraceInBasis (I := I)
        (basis x) (gInv t x) (s := 2) (roughA t x) (nabla2A t x) := by
    intro t x tail
    exact
      DifferentialGeometry.Geometry.Operator.rough_lap_0s_apply_basis (I := I) (S.base.metric t)
        (basis x) (gInv t x) (nabla2A t x) (roughA t x)
        (DifferentialGeometry.Geometry.Operator.roughLap0STensor_realizes (I := I)
          (S.base.metric t)
          (nabla2A t x))
        (by simpa [G, flowG] using hinv t x) tail
  have hAComp : ∀ t x i j,
      A t x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame i x) (frame j x)) =
        ricciTwoTensorField (I := I) S t x (frame i x) (frame j x) := by
    intro t x i j
    simp [A, ricciTwoTensorField]
  have hnablaComp : ∀ t x a i j,
      nablaA t x (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame a x) (frame i x)
        (frame j x)) =
        nablaRicComp (I := I) S frame t x a i j := by
    intro t x a i j
    simp [nablaA, derivs, nablaRicComp, frame,
      CanonicalSpatialDerivs0S.ofSmoothConnection]
  let roughLapRic : Real -> M -> Idx -> Idx -> Real :=
    fun t x => coordRoughRic (I := I) S x (coordNab2Ric (I := I) S x) t x
  have hroughComp : ∀ t x i j,
      roughA t x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame i x) (frame j x)) =
        roughLapRic t x i j := by
    intro t x i j
    have hnablaFixed : ∀ y a b c,
        nablaA t y
            (DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x a y)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x b y)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x c y)) =
          nablaRicComp (I := I) S
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x) t y a b c := by
      intro y a b c
      simp [nablaA, derivs, nablaRicComp,
        CanonicalSpatialDerivs0S.ofSmoothConnection]
    have hnab2 :=
      coordinate_second_ricci_covariant_derivative_of_realization
        (I := I) S t x (nablaA t) (nabla2A t)
        (by simpa [G, flowG] using h2 t)
        hnablaFixed
    simpa [roughA, roughLapRic, frame] using
      rough_laplacian_ricci_component_of_coordinate_realization
        (I := I) S t x (nabla2A t) hnab2 i j
  have h_lap :
      DifferentialGeometry.Geometry.Curvature.RicciNormScalarLaplacianExpansionInFrame
        (I := I) (M := M) (Time := Real) (ricciNormLap (I := I) S)
        roughLapRic (ricciTwoTensorField (I := I) S) gInv frame
        (nablaRicComp (I := I) S frame) := by
    exact
      DifferentialGeometry.Geometry.Curvature.ricci_lap_mc (I := I) (M := M) (Time := Real) G
        (ricciNormLap (I := I) S) roughLapRic (ricciTwoTensorField (I := I) S)
        gInv frame (nablaRicComp (I := I) S frame) basis X A roughA
        nablaA nabla2A du normSecond hframe hinv hfields hlapTrace hA h2 hdu
        hHess hrough hAComp hroughComp hnablaComp
  have hcomp :=
    ricciNormLaplacianComponentsOn_of_normSq_laplacian_expansion
      (I := I) S gInv frame roughLapRic (ricciNormLap (I := I) S)
      (nablaRicComp (I := I) S frame) h_lap
  have hnabla :=
    nabla_ricci_norm_sq_in_frame_eq_gradient_norm_sq
      (I := I) S gInv frame (basis x) (hinv t x)
      (hframe x)
  have hval := hcomp t x
  rw [hnabla] at hval
  simpa [roughLapRic, gInv, frame] using hval

omit [SigmaCompactSpace M] in
theorem smoothOfSolution
    [I.Boundaryless]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) :
    IsSmoothSolutionOn (I := I) (M := M) S := by
  exact
    { isSolution := hS
      scalarSTCont := scalarSTContOfSolution (I := I) S hS
      scalarRegular := scalarRegularityOfSolution (I := I) S hS
      ricciRegular := ricciRegularityOfSolution (I := I) S hS
      scalarEvolution := scalarEvolution_of_isSolution (I := I) S hS
      invEvolution := invEvolutionOfSolution (I := I) S hS
      ricciEvolution := ricciEvolutionOfSolution (I := I) S hS
      invSymm := invSymmOfSolution (I := I) S
      ricciSymm := ricciSymmOfSolution (I := I) S
      ricciLap := ricciLapOfSolution (I := I) S }

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/Regularity.lean ======
