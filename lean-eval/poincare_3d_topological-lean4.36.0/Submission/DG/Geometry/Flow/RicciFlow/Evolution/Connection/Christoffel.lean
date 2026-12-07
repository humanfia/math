-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Metric/Covariant.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Metric/Evolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/Components.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/Pairing.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/Christoffel.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Metric.InverseSmooth
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Metric.Basic
import Submission.DG.Geometry.Coordinates.Connection.Christoffel
import Submission.DG.Geometry.Curvature.Components.RicciIdentity
import Submission.DG.Geometry.Connection.MetricCompatibility.Defs
import Submission.DG.Geometry.Connection.LeviCivita.Characterization.Torsion
import Submission.DG.Bundle.PartialMfderiv.Basic
import Submission.DG.Geometry.Coordinates.Calculus.FixedBaseDerivative

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Metric/Covariant.lean ======
section


open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx]
variable {u : Set M}

def inverseMetricCovDerivCompInFrame
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (t : Real) (x : M) (d k l : Idx) : Real :=
  mvfderiv (I := I) (fun y : M => gInv t y k l) x (frame d x) +
    (∑ a : Idx,
      christoffelSymbolInFrame cov frame hframe x d a k * gInv t x a l) +
    (∑ a : Idx,
      christoffelSymbolInFrame cov frame hframe x d a l * gInv t x k a)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [Fintype Idx] in
private theorem metric_localFrame_mdiffAt
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u) (i : Idx) :
    MDiffAt (T% (frame i)) x :=
  (hframe.contMDiffAt hu hx i).mdifferentiableAt one_ne_zero

omit [SigmaCompactSpace M] [T2Space M] in
theorem metricCompInFrame_mvfderiv_eq_christoffel
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (t : Real)
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (hg : g = S.family.metric t)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u)
    (d a b : Idx) :
    mvfderiv (I := I)
        (fun y : M => metricCompInFrame (I := I) S frame t y a b)
        x (frame d x) =
      (∑ p : Idx,
        christoffelSymbolInFrame cov frame hframe x d a p *
          metricCompInFrame (I := I) S frame t x p b) +
      (∑ p : Idx,
        christoffelSymbolInFrame cov frame hframe x d b p *
          metricCompInFrame (I := I) S frame t x a p) := by
  classical
  subst hg
  have ha := metric_localFrame_mdiffAt (I := I) frame hframe hu hx a
  have hb := metric_localFrame_mdiffAt (I := I) frame hframe hu hx b
  have hmetric :=
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner
      (I := I) hmc (frame d x) ha hb
  have hmetric' :
      mvfderiv (I := I)
          (fun y : M => metricCompInFrame (I := I) S frame t y a b)
          x (frame d x) =
        (S.family.metric t).inner x
          ((cov (frame a) x) (frame d x)) (frame b x) +
        (S.family.metric t).inner x (frame a x)
          ((cov (frame b) x) (frame d x)) := by
    simpa only [metricCompInFrame] using hmetric
  rw [hmetric']
  rw [covariantDerivative_eq_sum_christoffel (I := I) cov frame hframe hx d a]
  rw [covariantDerivative_eq_sum_christoffel (I := I) cov frame hframe hx d b]
  simp [metricCompInFrame, map_sum]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem metric_mdiffAt_finset_sum
    {ι : Type*} (t : Finset ι) (f : ι -> M -> Real) {x : M}
    (hf : ∀ i ∈ t, MDifferentiableAt I 𝓘(Real, Real) (f i) x) :
    MDifferentiableAt I 𝓘(Real, Real) (t.sum f) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      change MDifferentiableAt I 𝓘(Real, Real) (fun _ : M => (0 : Real)) x
      exact (mdifferentiableAt_const
        (I := I) (I' := 𝓘(Real, Real)) (c := (0 : Real)) (x := x))
  | insert i t hit ih =>
      have hfi : MDifferentiableAt I 𝓘(Real, Real) (f i) x := hf i (by simp [hit])
      have hft : ∀ j ∈ t, MDifferentiableAt I 𝓘(Real, Real) (f j) x := by
        intro j hj
        exact hf j (by simp [hj])
      have hsum : MDifferentiableAt I 𝓘(Real, Real) (t.sum f) x := ih hft
      have hadd : MDifferentiableAt I 𝓘(Real, Real) (f i + t.sum f) x := hfi.add hsum
      simpa [Finset.sum_insert, hit] using hadd

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem metric_mvfderiv_finset_sum
    {ι : Type*} (t : Finset ι) (f : ι -> M -> Real)
    {x : M} (v : TangentSpace I x)
    (hf : ∀ i ∈ t, MDifferentiableAt I 𝓘(Real, Real) (f i) x) :
    mvfderiv (I := I) (t.sum f) x v =
      t.sum (fun i => mvfderiv (I := I) (f i) x v) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp
  | insert i t hit ih =>
      have hfi : MDifferentiableAt I 𝓘(Real, Real) (f i) x := hf i (by simp [hit])
      have hft : ∀ j ∈ t, MDifferentiableAt I 𝓘(Real, Real) (f j) x := by
        intro j hj
        exact hf j (by simp [hj])
      have hsum : MDifferentiableAt I 𝓘(Real, Real) (t.sum f) x := by
        exact metric_mdiffAt_finset_sum (I := I) t f hft
      calc
        mvfderiv (I := I) ((insert i t).sum f) x v
            = mvfderiv (I := I) (f i + t.sum f) x v := by
              simp [Finset.sum_insert, hit]
        _ = mvfderiv (I := I) (f i) x v +
              mvfderiv (I := I) (t.sum f) x v := by
              have hadd := congr($(mvfderiv_add
                (I := I) (g := f i) (g' := t.sum f)
                (x := x) hfi hsum) v)
              simpa [Pi.add_apply] using hadd
        _ = (insert i t).sum (fun j => mvfderiv (I := I) (f j) x v) := by
              rw [ih hft]
              simp [Finset.sum_insert, hit]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem metric_mvfderiv_mul
    {f g : M -> Real} {x : M} (v : TangentSpace I x)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hg : MDifferentiableAt I 𝓘(Real, Real) g x) :
    mvfderiv (I := I) (fun y : M => f y * g y) x v =
      f x * mvfderiv (I := I) g x v +
        mvfderiv (I := I) f x v * g x := by
  change mvfderiv (I := I) (f * g) x v =
      f x * mvfderiv (I := I) g x v +
        mvfderiv (I := I) f x v * g x
  have hprod := congr($(mvfderiv_mul (I := I) hf hg) v)
  simpa only [Pi.mul_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    mul_comm] using hprod

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
private theorem metric_mvfderiv_congr_eventually
    {f g : M -> Real} {x : M} (v : TangentSpace I x)
    (h : f =ᶠ[nhds x] g) :
    mvfderiv (I := I) f x v = mvfderiv (I := I) g x v := by
  have hmf := Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(Real, Real)) h
  have hx : f x = g x := h.eq_of_nhds
  unfold mvfderiv
  rw [hmf, hx]
  rfl

omit [SigmaCompactSpace M] in
theorem inverseMetric_derivative_row_eq
    [DecidableEq Idx]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    {u : Set M}
    (hdt : InvMetricDerivLocal (D := D) gInv gInvDt u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hunique : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real))
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (hx : x ∈ u) (i j : Idx) :
    (∑ a : Idx,
        (gInvDt (t : Real) x i a *
          metricCompInFrame (I := I) S frame (t : Real) x a j +
        gInv (t : Real) x i a *
          ((-2 : Real) * ricciCompInFrame (I := I) S frame (t : Real) x a j))) =
      0 := by
  let lhs : Real -> Real :=
    fun s => ∑ a : Idx,
      gInv s x i a * metricCompInFrame (I := I) S frame s x a j
  have hlhs :
      HasDerivWithinAt lhs
        (∑ a : Idx,
          (gInvDt (t : Real) x i a *
            metricCompInFrame (I := I) S frame (t : Real) x a j +
          gInv (t : Real) x i a *
            ((-2 : Real) * ricciCompInFrame (I := I) S frame (t : Real) x a j)))
        D.carrier
        (t : Real) := by
    dsimp [lhs]
    simpa [Finset.sum_apply] using
      (HasDerivWithinAt.fun_sum
        (u := (Finset.univ : Finset Idx))
        (A := fun a s =>
          gInv s x i a * metricCompInFrame (I := I) S frame s x a j)
        (A' := fun a =>
          (gInvDt (t : Real) x i a *
            metricCompInFrame (I := I) S frame (t : Real) x a j +
          gInv (t : Real) x i a *
            ((-2 : Real) * ricciCompInFrame (I := I) S frame (t : Real) x a j)))
        (s := D.carrier) (x := (t : Real))
        (fun a _ha =>
          by
            exact (hdt t x hx i a).mul
              (metricCompInFrame_hasDerivWithinAt (I := I) S hS frame t x a j)))
  have hconst :
      HasDerivWithinAt lhs 0 D.carrier (t : Real) := by
    dsimp [lhs]
    exact
      (hasDerivWithinAt_const
        (x := (t : Real)) (s := D.carrier)
        (c := (if i = j then 1 else 0 : Real))).congr
        (fun s _hs => by
          exact (hinv s x hx i j).1)
        (by
          exact (hinv (t : Real) x hx i j).1)
  have h1 := hlhs.derivWithin (hunique t)
  have h0 := hconst.derivWithin (hunique t)
  exact h1.symm.trans h0

theorem inverseMetric_derivative_solve
    [DecidableEq Idx]
    (metric ric gInv gInvDt : Idx -> Idx -> Real)
    (i : Idx)
    (hrow : forall j : Idx,
      (∑ a : Idx,
        (gInvDt i a * metric a j + gInv i a * ((-2 : Real) * ric a j))) = 0)
    (hleft : forall a b : Idx,
      (∑ k : Idx, gInv a k * metric k b) = (if a = b then 1 else 0))
    (hright : forall a b : Idx,
      (∑ k : Idx, metric a k * gInv k b) = (if a = b then 1 else 0))
    (hmetric_symm : forall a b : Idx, metric a b = metric b a)
    (j : Idx) :
    gInvDt i j =
      2 * (∑ a : Idx, ∑ b : Idx, gInv i a * gInv j b * ric a b) := by
  classical
  have hsymm : forall a b : Idx, gInv a b = gInv b a := by
    intro a b
    let A : Matrix Idx Idx Real := fun i j => gInv i j
    let G : Matrix Idx Idx Real := fun i j => metric i j
    have hAG : A * G = 1 := by
      ext p q
      change (∑ j : Idx, gInv p j * metric j q) = (1 : Matrix Idx Idx Real) p q
      rw [Matrix.one_apply]
      exact hleft p q
    have hGA : G * A = 1 := by
      ext p q
      change (∑ j : Idx, metric p j * gInv j q) = (1 : Matrix Idx Idx Real) p q
      rw [Matrix.one_apply]
      exact hright p q
    have hGt : Matrix.transpose G = G := by
      ext p q
      change metric q p = metric p q
      exact hmetric_symm q p
    have hAtG : Matrix.transpose A * G = 1 := by
      calc
        Matrix.transpose A * G = Matrix.transpose A * Matrix.transpose G := by rw [hGt]
        _ = Matrix.transpose (G * A) := by rw [Matrix.transpose_mul]
        _ = 1 := by rw [hGA]; simp
    have hAt : Matrix.transpose A = A := by
      calc
        Matrix.transpose A = Matrix.transpose A * 1 := by simp
        _ = Matrix.transpose A * (G * A) := by rw [hGA]
        _ = (Matrix.transpose A * G) * A := by rw [← Matrix.mul_assoc]
        _ = 1 * A := by rw [hAtG]
        _ = A := by simp
    have hentry := congrArg (fun B : Matrix Idx Idx Real => B b a) hAt
    change gInv a b = gInv b a at hentry
    exact hentry
  have hrow' : forall m : Idx,
      (∑ a : Idx, gInvDt i a * metric a m) =
        2 * (∑ a : Idx, gInv i a * ric a m) := by
    intro m
    have hm := hrow m
    rw [Finset.sum_add_distrib] at hm
    have hm' :
        (∑ a : Idx, gInvDt i a * metric a m) +
            (-2 : Real) * (∑ a : Idx, gInv i a * ric a m) = 0 := by
      simpa [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hm
    linarith
  calc
    gInvDt i j
        = ∑ a : Idx, gInvDt i a * (if a = j then 1 else 0) := by
            simp
    _ = ∑ a : Idx, gInvDt i a *
          (∑ k : Idx, metric a k * gInv k j) := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            rw [hright a j]
    _ = ∑ k : Idx, (∑ a : Idx, gInvDt i a * metric a k) * gInv k j := by
            calc
              (∑ a : Idx, gInvDt i a *
                  (∑ k : Idx, metric a k * gInv k j))
                  =
                ∑ a : Idx, ∑ k : Idx,
                  gInvDt i a * (metric a k * gInv k j) := by
                    refine Finset.sum_congr rfl fun a _ha => ?_
                    rw [Finset.mul_sum]
              _ = ∑ k : Idx, ∑ a : Idx,
                  gInvDt i a * (metric a k * gInv k j) := by
                    rw [Finset.sum_comm]
              _ = ∑ k : Idx, (∑ a : Idx, gInvDt i a * metric a k) * gInv k j := by
                    refine Finset.sum_congr rfl fun k _hk => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun a _ha => ?_
                    ring
    _ = ∑ k : Idx, (2 * (∑ a : Idx, gInv i a * ric a k)) * gInv k j := by
            refine Finset.sum_congr rfl fun k _hk => ?_
            rw [hrow' k]
    _ = 2 * (∑ a : Idx, ∑ b : Idx, gInv i a * gInv j b * ric a b) := by
            calc
              (∑ k : Idx, (2 * (∑ a : Idx, gInv i a * ric a k)) * gInv k j)
                  =
                2 * (∑ k : Idx, (∑ a : Idx, gInv i a * ric a k) * gInv k j) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _hk => ?_
                  ring
              _ = 2 * (∑ a : Idx, ∑ b : Idx, gInv i a * gInv j b * ric a b) := by
                  congr 1
                  calc
                    (∑ k : Idx, (∑ a : Idx, gInv i a * ric a k) * gInv k j)
                        =
                      ∑ k : Idx, ∑ a : Idx,
                        (gInv i a * ric a k) * gInv k j := by
                          refine Finset.sum_congr rfl fun k _hk => ?_
                          rw [Finset.sum_mul]
                    _ = ∑ a : Idx, ∑ b : Idx,
                        (gInv i a * ric a b) * gInv b j := by
                          rw [Finset.sum_comm]
                    _ = ∑ a : Idx, ∑ b : Idx,
                        gInv i a * gInv j b * ric a b := by
                          refine Finset.sum_congr rfl fun a _ha => ?_
                          refine Finset.sum_congr rfl fun b _hb => ?_
                          rw [hsymm b j]
                          ring

omit [SigmaCompactSpace M] [T2Space M] in
theorem inverseMetricCovDerivCompInFrame_eq_zero
    [DecidableEq Idx]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (t : Real)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      cov (S.family.metric t))
    (hu : IsOpen u) {x : M} (hx : x ∈ u)
    (hginv_mdiff : ∀ a b : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => gInv t y a b) x)
    (hmetric_mdiff : ∀ a b : Idx,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => metricCompInFrame (I := I) S frame t y a b) x)
    (d k l : Idx) :
    inverseMetricCovDerivCompInFrame (I := I) gInv cov frame hframe t x d k l = 0 := by
  classical
  let G : Idx -> Idx -> Real := fun a b =>
    metricCompInFrame (I := I) S frame t x a b
  let U : Idx -> Idx -> Real := fun a b => gInv t x a b
  let DG : Idx -> Idx -> Real := fun a b =>
    mvfderiv (I := I)
      (fun y : M => metricCompInFrame (I := I) S frame t y a b)
      x (frame d x)
  let DU : Idx -> Idx -> Real := fun a b =>
    mvfderiv (I := I) (fun y : M => gInv t y a b) x (frame d x)
  let Γ : Idx -> Idx -> Real := fun a b =>
    christoffelSymbolInFrame cov frame hframe x d a b
  have hinvAt :
      Tensor0SBundle.MetricInverseInBasis
        (I := I) (M := M) (S.family.metric t) x
        (hframe.toBasisAt hx) (fun a b : Idx => gInv t x a b) := by
    intro a b
    constructor
    · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using
        (hinv t x hx a b).1
    · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using
        (hinv t x hx a b).2
  have hsymm : ∀ a b : Idx, U a b = U b a := by
    intro a b
    simpa [U] using
      Tensor0SBundle.MetricInverseInBasis.symmetric (I := I) (M := M) (S.family.metric t)
        x (hframe.toBasisAt hx) (fun a b : Idx => gInv t x a b) hinvAt a b
  have hDG : ∀ a b : Idx,
      DG a b =
        (∑ p : Idx, Γ a p * G p b) +
          (∑ p : Idx, Γ b p * G a p) := by
    intro a b
    simpa [DG, G, Γ] using
      metricCompInFrame_mvfderiv_eq_christoffel
        (I := I) S cov t (S.family.metric t) hmc rfl frame hframe hu hx d a b
  have hrow : ∀ m : Idx,
      (∑ a : Idx, (DU k a * G a m + U k a * DG a m)) = 0 := by
    intro m
    let F : Idx -> M -> Real := fun a y =>
      gInv t y k a * metricCompInFrame (I := I) S frame t y a m
    have hF_mdiff : ∀ a ∈ (Finset.univ : Finset Idx),
        MDifferentiableAt I 𝓘(Real, Real) (F a) x := by
      intro a _ha
      exact (hginv_mdiff k a).mul (hmetric_mdiff a m)
    have hsum :
        mvfderiv (I := I) ((Finset.univ : Finset Idx).sum F) x (frame d x) =
          ∑ a : Idx, mvfderiv (I := I) (F a) x (frame d x) := by
      simpa using metric_mvfderiv_finset_sum
        (I := I) (t := (Finset.univ : Finset Idx)) F (frame d x) hF_mdiff
    have hprod : ∀ a : Idx,
        mvfderiv (I := I) (F a) x (frame d x) =
          gInv t x k a * DG a m + DU k a * G a m := by
      intro a
      simpa [F, DG, DU, G, mul_comm, mul_left_comm, mul_assoc] using
        metric_mvfderiv_mul (I := I) (x := x) (frame d x)
          (hginv_mdiff k a) (hmetric_mdiff a m)
    have hconst :
        (fun y : M => ∑ a : Idx,
          gInv t y k a * metricCompInFrame (I := I) S frame t y a m) =ᶠ[nhds x]
        (fun _ : M => if k = m then 1 else 0) := by
      filter_upwards [hu.mem_nhds hx] with y hy
      exact (hinv t y hy k m).1
    have hzero_raw :
        mvfderiv (I := I)
          (fun y : M => ∑ a : Idx,
            gInv t y k a * metricCompInFrame (I := I) S frame t y a m)
          x (frame d x) = 0 := by
      have hderiv :=
        metric_mvfderiv_congr_eventually (I := I) (x := x)
          (v := frame d x) hconst
      calc
        _ = mvfderiv (I := I) (fun _ : M => if k = m then 1 else 0)
            x (frame d x) := hderiv
        _ = 0 := by rw [mvfderiv_const]; rfl
    have hF_eq :
        ((Finset.univ : Finset Idx).sum F) =
          (fun y : M => ∑ a : Idx,
            gInv t y k a * metricCompInFrame (I := I) S frame t y a m) := by
      funext y
      simp [F]
    have hzero :
        mvfderiv (I := I) ((Finset.univ : Finset Idx).sum F) x (frame d x) = 0 := by
      rw [hF_eq]
      exact hzero_raw
    calc
      (∑ a : Idx, (DU k a * G a m + U k a * DG a m))
          = ∑ a : Idx, (gInv t x k a * DG a m + DU k a * G a m) := by
              simp [U, add_comm]
      _ = ∑ a : Idx, mvfderiv (I := I) (F a) x (frame d x) := by
              refine Finset.sum_congr rfl fun a _ha => ?_
              rw [hprod a]
      _ = mvfderiv (I := I) ((Finset.univ : Finset Idx).sum F) x (frame d x) := hsum.symm
      _ = 0 := hzero
  have hsolve := inverseMetric_derivative_solve
    (metric := G)
    (ric := fun a b : Idx => (-1 / 2 : Real) * DG a b)
    (gInv := U)
    (gInvDt := DU)
    k
    (by
      intro m
      calc
        (∑ a : Idx,
            (DU k a * G a m +
              U k a * ((-2 : Real) * ((-1 / 2 : Real) * DG a m)))) =
            ∑ a : Idx, (DU k a * G a m + U k a * DG a m) := by
              refine Finset.sum_congr rfl fun a _ha => ?_
              ring
        _ = 0 := hrow m)
    (by
      intro a b
      simpa [G, U] using (hinv t x hx a b).1)
    (by
      intro a b
      simpa [G, U] using (hinv t x hx a b).2)
    (by
      intro a b
      simpa [G, metricCompInFrame] using
        (S.family.metric t).symm x (frame a x) (frame b x))
    l
  have hUG_left : ∀ p : Idx,
      (∑ a : Idx, U k a * G a p) = (if k = p then 1 else 0) := by
    intro p
    simpa [U, G] using (hinv t x hx k p).1
  have hUG_right_sym : ∀ p : Idx,
      (∑ b : Idx, U l b * G p b) = (if p = l then 1 else 0) := by
    intro p
    calc
      (∑ b : Idx, U l b * G p b)
          = ∑ b : Idx, G p b * U b l := by
              refine Finset.sum_congr rfl fun b _hb => ?_
              rw [hsymm l b]
              ring
      _ = (if p = l then 1 else 0) := by
              simpa [U, G] using (hinv t x hx p l).2
  have hterm1 :
      (∑ a : Idx, ∑ b : Idx,
        U k a * U l b * (∑ p : Idx, Γ a p * G p b)) =
        ∑ a : Idx, Γ a l * U k a := by
    calc
      (∑ a : Idx, ∑ b : Idx,
        U k a * U l b * (∑ p : Idx, Γ a p * G p b))
          =
        ∑ a : Idx, ∑ p : Idx, U k a * Γ a p *
          (∑ b : Idx, U l b * G p b) := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            calc
              (∑ b : Idx, U k a * U l b *
                (∑ p : Idx, Γ a p * G p b))
                  =
                ∑ b : Idx, ∑ p : Idx,
                  U k a * U l b * (Γ a p * G p b) := by
                    refine Finset.sum_congr rfl fun b _hb => ?_
                    rw [Finset.mul_sum]
              _ = ∑ p : Idx, ∑ b : Idx,
                  U k a * U l b * (Γ a p * G p b) := by
                    rw [Finset.sum_comm]
              _ = ∑ p : Idx, U k a * Γ a p *
                  (∑ b : Idx, U l b * G p b) := by
                    refine Finset.sum_congr rfl fun p _hp => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun b _hb => ?_
                    ring
      _ = ∑ a : Idx, ∑ p : Idx,
          U k a * Γ a p * (if p = l then 1 else 0) := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            refine Finset.sum_congr rfl fun p _hp => ?_
            rw [hUG_right_sym p]
      _ = ∑ a : Idx, U k a * Γ a l := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            simp
      _ = ∑ a : Idx, Γ a l * U k a := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            ring
  have hterm2 :
      (∑ a : Idx, ∑ b : Idx,
        U k a * U l b * (∑ p : Idx, Γ b p * G a p)) =
        ∑ a : Idx, Γ a k * U a l := by
    calc
      (∑ a : Idx, ∑ b : Idx,
        U k a * U l b * (∑ p : Idx, Γ b p * G a p))
          =
        ∑ b : Idx, ∑ p : Idx, U l b * Γ b p *
          (∑ a : Idx, U k a * G a p) := by
            calc
              (∑ a : Idx, ∑ b : Idx,
                U k a * U l b * (∑ p : Idx, Γ b p * G a p))
                  =
                ∑ b : Idx, ∑ a : Idx,
                  U k a * U l b * (∑ p : Idx, Γ b p * G a p) := by
                    rw [Finset.sum_comm]
              _ = ∑ b : Idx, ∑ p : Idx, U l b * Γ b p *
                  (∑ a : Idx, U k a * G a p) := by
                    refine Finset.sum_congr rfl fun b _hb => ?_
                    calc
                      (∑ a : Idx, U k a * U l b *
                        (∑ p : Idx, Γ b p * G a p))
                          =
                        ∑ a : Idx, ∑ p : Idx,
                          U k a * U l b * (Γ b p * G a p) := by
                            refine Finset.sum_congr rfl fun a _ha => ?_
                            rw [Finset.mul_sum]
                      _ = ∑ p : Idx, ∑ a : Idx,
                          U k a * U l b * (Γ b p * G a p) := by
                            rw [Finset.sum_comm]
                      _ = ∑ p : Idx, U l b * Γ b p *
                          (∑ a : Idx, U k a * G a p) := by
                            refine Finset.sum_congr rfl fun p _hp => ?_
                            rw [Finset.mul_sum]
                            refine Finset.sum_congr rfl fun a _ha => ?_
                            ring
      _ = ∑ b : Idx, ∑ p : Idx,
          U l b * Γ b p * (if k = p then 1 else 0) := by
            refine Finset.sum_congr rfl fun b _hb => ?_
            refine Finset.sum_congr rfl fun p _hp => ?_
            rw [hUG_left p]
      _ = ∑ b : Idx, U l b * Γ b k := by
            refine Finset.sum_congr rfl fun b _hb => ?_
            simp
      _ = ∑ a : Idx, Γ a k * U a l := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            rw [hsymm l a]
            ring
  have htrace :
      (∑ a : Idx, ∑ b : Idx, U k a * U l b * DG a b) =
        (∑ a : Idx, Γ a l * U k a) + (∑ a : Idx, Γ a k * U a l) := by
    calc
      (∑ a : Idx, ∑ b : Idx, U k a * U l b * DG a b)
          =
        ∑ a : Idx, ∑ b : Idx,
          U k a * U l b *
            ((∑ p : Idx, Γ a p * G p b) +
              (∑ p : Idx, Γ b p * G a p)) := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            refine Finset.sum_congr rfl fun b _hb => ?_
            rw [hDG a b]
      _ =
        (∑ a : Idx, ∑ b : Idx,
          U k a * U l b * (∑ p : Idx, Γ a p * G p b)) +
        (∑ a : Idx, ∑ b : Idx,
          U k a * U l b * (∑ p : Idx, Γ b p * G a p)) := by
            simp [mul_add, Finset.sum_add_distrib]
      _ = (∑ a : Idx, Γ a l * U k a) +
          (∑ a : Idx, Γ a k * U a l) := by
            rw [hterm1, hterm2]
  have hDU :
      DU k l =
        - ((∑ a : Idx, Γ a l * U k a) + (∑ a : Idx, Γ a k * U a l)) := by
    calc
      DU k l =
          2 * (∑ a : Idx, ∑ b : Idx,
            U k a * U l b * ((-1 / 2 : Real) * DG a b)) := hsolve
      _ = - (∑ a : Idx, ∑ b : Idx, U k a * U l b * DG a b) := by
            calc
              2 * (∑ a : Idx, ∑ b : Idx,
                U k a * U l b * ((-1 / 2 : Real) * DG a b))
                  =
                ∑ a : Idx, ∑ b : Idx,
                  2 * (U k a * U l b * ((-1 / 2 : Real) * DG a b)) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun a _ha => ?_
                    rw [Finset.mul_sum]
              _ = ∑ a : Idx, ∑ b : Idx,
                  -(U k a * U l b * DG a b) := by
                    refine Finset.sum_congr rfl fun a _ha => ?_
                    refine Finset.sum_congr rfl fun b _hb => ?_
                    ring
              _ = - (∑ a : Idx, ∑ b : Idx, U k a * U l b * DG a b) := by
                    rw [← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun a _ha => ?_
                    rw [← Finset.sum_neg_distrib]
      _ = - ((∑ a : Idx, Γ a l * U k a) +
          (∑ a : Idx, Γ a k * U a l)) := by
            rw [htrace]
  unfold inverseMetricCovDerivCompInFrame
  change DU k l + (∑ a : Idx, Γ a k * U a l) +
      (∑ a : Idx, Γ a l * U k a) = 0
  rw [hDU]
  ring

omit [SigmaCompactSpace M] [T2Space M] in
theorem invCovZeroLocal
    [DecidableEq Idx]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (t : Real)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      cov (S.family.metric t))
    (hu : IsOpen u) {x : M} (hx : x ∈ u)
    (hginv_mdiff : ∀ a b : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => gInv t y a b) x)
    (hmetric_mdiff : ∀ a b : Idx,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => metricCompInFrame (I := I) S frame t y a b) x)
    (d k l : Idx) :
    inverseMetricCovDerivCompInFrame (I := I) gInv cov frame hframe t x d k l = 0 := by
  classical
  let G : Idx -> Idx -> Real := fun a b =>
    metricCompInFrame (I := I) S frame t x a b
  let U : Idx -> Idx -> Real := fun a b => gInv t x a b
  let DG : Idx -> Idx -> Real := fun a b =>
    mvfderiv (I := I)
      (fun y : M => metricCompInFrame (I := I) S frame t y a b)
      x (frame d x)
  let DU : Idx -> Idx -> Real := fun a b =>
    mvfderiv (I := I) (fun y : M => gInv t y a b) x (frame d x)
  let Γ : Idx -> Idx -> Real := fun a b =>
    christoffelSymbolInFrame cov frame hframe x d a b
  have hinvAt :
      Tensor0SBundle.MetricInverseInBasis
        (I := I) (M := M) (S.family.metric t) x
        (hframe.toBasisAt hx) (fun a b : Idx => gInv t x a b) := by
    intro a b
    constructor
    · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using
        (hinv t x hx a b).1
    · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using
        (hinv t x hx a b).2
  have hsymm : ∀ a b : Idx, U a b = U b a := by
    intro a b
    simpa [U] using
      Tensor0SBundle.MetricInverseInBasis.symmetric (I := I) (M := M) (S.family.metric t)
        x (hframe.toBasisAt hx) (fun a b : Idx => gInv t x a b) hinvAt a b
  have hDG : ∀ a b : Idx,
      DG a b =
        (∑ p : Idx, Γ a p * G p b) +
          (∑ p : Idx, Γ b p * G a p) := by
    intro a b
    simpa [DG, G, Γ] using
      metricCompInFrame_mvfderiv_eq_christoffel
        (I := I) S cov t (S.family.metric t) hmc rfl frame hframe hu hx d a b
  have hrow : ∀ m : Idx,
      (∑ a : Idx, (DU k a * G a m + U k a * DG a m)) = 0 := by
    intro m
    let F : Idx -> M -> Real := fun a y =>
      gInv t y k a * metricCompInFrame (I := I) S frame t y a m
    have hF_mdiff : ∀ a ∈ (Finset.univ : Finset Idx),
        MDifferentiableAt I 𝓘(Real, Real) (F a) x := by
      intro a _ha
      exact (hginv_mdiff k a).mul (hmetric_mdiff a m)
    have hsum :
        mvfderiv (I := I) ((Finset.univ : Finset Idx).sum F) x (frame d x) =
          ∑ a : Idx, mvfderiv (I := I) (F a) x (frame d x) := by
      simpa using metric_mvfderiv_finset_sum
        (I := I) (t := (Finset.univ : Finset Idx)) F (frame d x) hF_mdiff
    have hprod : ∀ a : Idx,
        mvfderiv (I := I) (F a) x (frame d x) =
          gInv t x k a * DG a m + DU k a * G a m := by
      intro a
      simpa [F, DG, DU, G, mul_comm, mul_left_comm, mul_assoc] using
        metric_mvfderiv_mul (I := I) (x := x) (frame d x)
          (hginv_mdiff k a) (hmetric_mdiff a m)
    have hconst :
        (fun y : M => ∑ a : Idx,
          gInv t y k a * metricCompInFrame (I := I) S frame t y a m) =ᶠ[nhds x]
        (fun _ : M => if k = m then 1 else 0) := by
      filter_upwards [hu.mem_nhds hx] with y hy
      exact (hinv t y hy k m).1
    have hzero_raw :
        mvfderiv (I := I)
          (fun y : M => ∑ a : Idx,
            gInv t y k a * metricCompInFrame (I := I) S frame t y a m)
          x (frame d x) = 0 := by
      have hderiv :=
        metric_mvfderiv_congr_eventually (I := I) (x := x)
          (v := frame d x) hconst
      calc
        _ = mvfderiv (I := I) (fun _ : M => if k = m then 1 else 0)
            x (frame d x) := hderiv
        _ = 0 := by rw [mvfderiv_const]; rfl
    have hF_eq :
        ((Finset.univ : Finset Idx).sum F) =
          (fun y : M => ∑ a : Idx,
            gInv t y k a * metricCompInFrame (I := I) S frame t y a m) := by
      funext y
      simp [F]
    have hzero :
        mvfderiv (I := I) ((Finset.univ : Finset Idx).sum F) x (frame d x) = 0 := by
      rw [hF_eq]
      exact hzero_raw
    calc
      (∑ a : Idx, (DU k a * G a m + U k a * DG a m))
          = ∑ a : Idx, (gInv t x k a * DG a m + DU k a * G a m) := by
              simp [U, add_comm]
      _ = ∑ a : Idx, mvfderiv (I := I) (F a) x (frame d x) := by
              refine Finset.sum_congr rfl fun a _ha => ?_
              rw [hprod a]
      _ = mvfderiv (I := I) ((Finset.univ : Finset Idx).sum F) x (frame d x) := hsum.symm
      _ = 0 := hzero
  have hsolve := inverseMetric_derivative_solve
    (metric := G)
    (ric := fun a b : Idx => (-1 / 2 : Real) * DG a b)
    (gInv := U)
    (gInvDt := DU)
    k
    (by
      intro m
      calc
        (∑ a : Idx,
            (DU k a * G a m +
              U k a * ((-2 : Real) * ((-1 / 2 : Real) * DG a m)))) =
            ∑ a : Idx, (DU k a * G a m + U k a * DG a m) := by
              refine Finset.sum_congr rfl fun a _ha => ?_
              ring
        _ = 0 := hrow m)
    (by
      intro a b
      simpa [G, U] using (hinv t x hx a b).1)
    (by
      intro a b
      simpa [G, U] using (hinv t x hx a b).2)
    (by
      intro a b
      simpa [G, metricCompInFrame] using
        (S.family.metric t).symm x (frame a x) (frame b x))
    l
  have hUG_left : ∀ p : Idx,
      (∑ a : Idx, U k a * G a p) = (if k = p then 1 else 0) := by
    intro p
    simpa [U, G] using (hinv t x hx k p).1
  have hUG_right_sym : ∀ p : Idx,
      (∑ b : Idx, U l b * G p b) = (if p = l then 1 else 0) := by
    intro p
    calc
      (∑ b : Idx, U l b * G p b)
          = ∑ b : Idx, G p b * U b l := by
              refine Finset.sum_congr rfl fun b _hb => ?_
              rw [hsymm l b]
              ring
      _ = (if p = l then 1 else 0) := by
              simpa [U, G] using (hinv t x hx p l).2
  have hterm1 :
      (∑ a : Idx, ∑ b : Idx,
        U k a * U l b * (∑ p : Idx, Γ a p * G p b)) =
        ∑ a : Idx, Γ a l * U k a := by
    calc
      (∑ a : Idx, ∑ b : Idx,
        U k a * U l b * (∑ p : Idx, Γ a p * G p b))
          =
        ∑ a : Idx, ∑ p : Idx, U k a * Γ a p *
          (∑ b : Idx, U l b * G p b) := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            calc
              (∑ b : Idx, U k a * U l b *
                (∑ p : Idx, Γ a p * G p b))
                  =
                ∑ b : Idx, ∑ p : Idx,
                  U k a * U l b * (Γ a p * G p b) := by
                    refine Finset.sum_congr rfl fun b _hb => ?_
                    rw [Finset.mul_sum]
              _ = ∑ p : Idx, ∑ b : Idx,
                  U k a * U l b * (Γ a p * G p b) := by
                    rw [Finset.sum_comm]
              _ = ∑ p : Idx, U k a * Γ a p *
                  (∑ b : Idx, U l b * G p b) := by
                    refine Finset.sum_congr rfl fun p _hp => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun b _hb => ?_
                    ring
      _ = ∑ a : Idx, ∑ p : Idx,
          U k a * Γ a p * (if p = l then 1 else 0) := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            refine Finset.sum_congr rfl fun p _hp => ?_
            rw [hUG_right_sym p]
      _ = ∑ a : Idx, U k a * Γ a l := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            simp
      _ = ∑ a : Idx, Γ a l * U k a := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            ring
  have hterm2 :
      (∑ a : Idx, ∑ b : Idx,
        U k a * U l b * (∑ p : Idx, Γ b p * G a p)) =
        ∑ a : Idx, Γ a k * U a l := by
    calc
      (∑ a : Idx, ∑ b : Idx,
        U k a * U l b * (∑ p : Idx, Γ b p * G a p))
          =
        ∑ b : Idx, ∑ p : Idx, U l b * Γ b p *
          (∑ a : Idx, U k a * G a p) := by
            calc
              (∑ a : Idx, ∑ b : Idx,
                U k a * U l b * (∑ p : Idx, Γ b p * G a p))
                  =
                ∑ b : Idx, ∑ a : Idx,
                  U k a * U l b * (∑ p : Idx, Γ b p * G a p) := by
                    rw [Finset.sum_comm]
              _ = ∑ b : Idx, ∑ p : Idx, U l b * Γ b p *
                  (∑ a : Idx, U k a * G a p) := by
                    refine Finset.sum_congr rfl fun b _hb => ?_
                    calc
                      (∑ a : Idx, U k a * U l b *
                        (∑ p : Idx, Γ b p * G a p))
                          =
                        ∑ a : Idx, ∑ p : Idx,
                          U k a * U l b * (Γ b p * G a p) := by
                            refine Finset.sum_congr rfl fun a _ha => ?_
                            rw [Finset.mul_sum]
                      _ = ∑ p : Idx, ∑ a : Idx,
                          U k a * U l b * (Γ b p * G a p) := by
                            rw [Finset.sum_comm]
                      _ = ∑ p : Idx, U l b * Γ b p *
                          (∑ a : Idx, U k a * G a p) := by
                            refine Finset.sum_congr rfl fun p _hp => ?_
                            rw [Finset.mul_sum]
                            refine Finset.sum_congr rfl fun a _ha => ?_
                            ring
      _ = ∑ b : Idx, ∑ p : Idx,
          U l b * Γ b p * (if k = p then 1 else 0) := by
            refine Finset.sum_congr rfl fun b _hb => ?_
            refine Finset.sum_congr rfl fun p _hp => ?_
            rw [hUG_left p]
      _ = ∑ b : Idx, U l b * Γ b k := by
            refine Finset.sum_congr rfl fun b _hb => ?_
            simp
      _ = ∑ a : Idx, Γ a k * U a l := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            rw [hsymm l a]
            ring
  have htrace :
      (∑ a : Idx, ∑ b : Idx, U k a * U l b * DG a b) =
        (∑ a : Idx, Γ a l * U k a) + (∑ a : Idx, Γ a k * U a l) := by
    calc
      (∑ a : Idx, ∑ b : Idx, U k a * U l b * DG a b)
          =
        ∑ a : Idx, ∑ b : Idx,
          U k a * U l b *
            ((∑ p : Idx, Γ a p * G p b) +
              (∑ p : Idx, Γ b p * G a p)) := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            refine Finset.sum_congr rfl fun b _hb => ?_
            rw [hDG a b]
      _ =
        (∑ a : Idx, ∑ b : Idx,
          U k a * U l b * (∑ p : Idx, Γ a p * G p b)) +
        (∑ a : Idx, ∑ b : Idx,
          U k a * U l b * (∑ p : Idx, Γ b p * G a p)) := by
            simp [mul_add, Finset.sum_add_distrib]
      _ = (∑ a : Idx, Γ a l * U k a) +
          (∑ a : Idx, Γ a k * U a l) := by
            rw [hterm1, hterm2]
  have hDU :
      DU k l =
        - ((∑ a : Idx, Γ a l * U k a) + (∑ a : Idx, Γ a k * U a l)) := by
    calc
      DU k l =
          2 * (∑ a : Idx, ∑ b : Idx,
            U k a * U l b * ((-1 / 2 : Real) * DG a b)) := hsolve
      _ = - (∑ a : Idx, ∑ b : Idx, U k a * U l b * DG a b) := by
            calc
              2 * (∑ a : Idx, ∑ b : Idx,
                U k a * U l b * ((-1 / 2 : Real) * DG a b))
                  =
                ∑ a : Idx, ∑ b : Idx,
                  2 * (U k a * U l b * ((-1 / 2 : Real) * DG a b)) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun a _ha => ?_
                    rw [Finset.mul_sum]
              _ = ∑ a : Idx, ∑ b : Idx,
                  -(U k a * U l b * DG a b) := by
                    refine Finset.sum_congr rfl fun a _ha => ?_
                    refine Finset.sum_congr rfl fun b _hb => ?_
                    ring
              _ = - (∑ a : Idx, ∑ b : Idx, U k a * U l b * DG a b) := by
                    rw [← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun a _ha => ?_
                    rw [← Finset.sum_neg_distrib]
      _ = - ((∑ a : Idx, Γ a l * U k a) +
          (∑ a : Idx, Γ a k * U a l)) := by
            rw [htrace]
  unfold inverseMetricCovDerivCompInFrame
  change DU k l + (∑ a : Idx, Γ a k * U a l) +
      (∑ a : Idx, Γ a l * U k a) = 0
  rw [hDU]
  ring

end Components

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Metric/Covariant.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Metric/Evolution.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx]
variable {u : Set M}

omit [SigmaCompactSpace M] in
theorem inverseMetricEvolutionEquationInFrame_of_inverse_components
    [DecidableEq Idx]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    {u : Set M}
    (hdt : InvMetricDerivLocal (D := D) gInv gInvDt u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hunique : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real)) :
    InverseMetricEvolutionEquationInFrame (I := I) S gInv frame u := by
  intro t x hx i j
  have hrow : forall m : Idx,
      (∑ a : Idx,
          (gInvDt (t : Real) x i a *
            metricCompInFrame (I := I) S frame (t : Real) x a m +
          gInv (t : Real) x i a *
            ((-2 : Real) * ricciCompInFrame (I := I) S frame (t : Real) x a m))) =
        0 := by
    intro m
    exact inverseMetric_derivative_row_eq
      (I := I) S hS gInv gInvDt frame hdt hinv hunique t x hx i m
  have hsolve :
      gInvDt (t : Real) x i j =
        inverseMetricEvolutionRHSInFrame (I := I) S gInv frame (t : Real) x i j := by
    unfold inverseMetricEvolutionRHSInFrame raisedRicciCompInFrame
    exact inverseMetric_derivative_solve
      (metric := fun a b => metricCompInFrame (I := I) S frame (t : Real) x a b)
      (ric := fun a b => ricciCompInFrame (I := I) S frame (t : Real) x a b)
      (gInv := fun a b => gInv (t : Real) x a b)
      (gInvDt := fun a b => gInvDt (t : Real) x a b)
      i
      hrow
      (fun a b => (hinv (t : Real) x hx a b).1)
      (fun a b => (hinv (t : Real) x hx a b).2)
      (fun a b => by
        simpa [metricCompInFrame] using
          (S.family.metric (t : Real)).symm x (frame a x) (frame b x))
      j
  exact (hdt t x hx i j).congr_deriv hsolve

omit [SigmaCompactSpace M] in
theorem inverseMetricEvolution_of_metricFrameTimeRegularity
    [DecidableEq Idx]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    {u : Set M}
    (hreg :
      MetricFrameTimeRegularityInFrameOnLocal
        (I := I) S gInv gInvDt frame u) :
    InverseMetricEvolutionEquationInFrame (I := I) S gInv frame u :=
  inverseMetricEvolutionEquationInFrame_of_inverse_components
    (I := I) S hS gInv gInvDt frame
    hreg.inverseMetricDerivative
    hreg.nondegenerateGram
    hreg.uniqueTimeDerivatives

omit [SigmaCompactSpace M] [T2Space M] in
theorem coordInvLocal
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (x0 : M) :
    InvMetricLocal (I := I) S (coordInv (I := I) S x0)
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0)
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x0) := by
  intro t x hx i j
  have hbasis :=
    DifferentialGeometry.Tensor.Coordinates.gInvBasisAt (I := I) (S.family.metric t) x0 hx
  constructor
  · simpa [coordInv, metricCompInFrame,
      DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_basis_apply] using (hbasis i j).1
  · simpa [coordInv, metricCompInFrame,
      DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_basis_apply] using (hbasis i j).2

omit [SigmaCompactSpace M] in
theorem coordInvEvolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (x0 : M) :
    InverseMetricEvolutionEquationInFrame
      (I := I) S (coordInv (I := I) S x0)
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0)
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x0) := by
  classical
  intro t x hx i j
  let frame := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0
  let gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M
    (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E) :=
    coordInv (I := I) S x0
  let G : Real -> ((DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real) →L[Real]
      (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real)) :=
    fun s => frameGramCLM (I := I) S frame (s, x)
  let Gdot : (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real) →L[Real]
      (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real) :=
    matrixCLM (Idx := DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E)
      (fun a b => (-2 : Real) * ricciCompInFrame (I := I) S frame (t : Real) x a b)
  let InvG : (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real) →L[Real]
      (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real) :=
    ContinuousLinearMap.inverse (G (t : Real))
  let dInv : (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real) →L[Real]
      (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real) :=
    -(InvG * Gdot * InvG)
  have hG :
      HasDerivWithinAt G Gdot D.carrier (t : Real) := by
    simpa [G, Gdot, frame] using
      frameGramCLM_hasDerivWithinAt (I := I) S hS frame t x
  have hbasis :=
    DifferentialGeometry.Tensor.Coordinates.gInvBasisAt (I := I) (S.family.metric (t : Real)) x0 hx
  have hGinv : (G (t : Real)).IsInvertible := by
    dsimp [G]
    exact
      frameGramCLM_isInvertible_at
        (I := I) S gInv frame ((t : Real), x)
        (by
          intro a b
          simpa [gInv, coordInv, frame, metricCompInFrame,
            DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_basis_apply] using
              (hbasis a b).1)
        (by
          intro a b
          simpa [gInv, coordInv, frame, metricCompInFrame,
            DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_basis_apply] using
              (hbasis a b).2)
  have hInv :
      HasDerivWithinAt
        (fun s : Real => ContinuousLinearMap.inverse (G s))
        dInv
        D.carrier
        (t : Real) := by
    have hF :=
      (hasFDerivAt_clmInv
        (G (t : Real)) hGinv).comp_hasFDerivWithinAt
        (t : Real) hG.hasFDerivWithinAt
    have hderiv := hF.hasDerivWithinAt
    rw [show (ContinuousLinearMap.inverse ∘ G) =
      (fun s : Real => ContinuousLinearMap.inverse (G s)) by rfl] at hderiv
    simpa [dInv, InvG, ContinuousLinearMap.mulLeftRight_apply] using hderiv
  have hApp :
      HasDerivWithinAt
        (fun s : Real =>
          ContinuousLinearMap.inverse (G s)
            (Pi.single (M := fun _ : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E =>
              Real) j (1 : Real)))
        (dInv
          (Pi.single (M := fun _ : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E => Real)
            j (1 : Real)))
        D.carrier
        (t : Real) := by
    simpa using
      hInv.clm_apply
        (hasDerivWithinAt_const
          (x := (t : Real)) (s := D.carrier)
          (c := Pi.single (M := fun _ : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E =>
            Real) j (1 : Real)))
  have hProj :
      HasDerivWithinAt
        (fun s : Real =>
          (ContinuousLinearMap.proj i :
            (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real) →L[Real] Real)
            (ContinuousLinearMap.inverse (G s)
              (Pi.single (M := fun _ : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E =>
                Real) j (1 : Real))))
        ((ContinuousLinearMap.proj i :
            (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real) →L[Real] Real)
          (dInv
            (Pi.single (M := fun _ : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E =>
              Real) j (1 : Real))))
        D.carrier
        (t : Real) := by
    simpa using
      (hasDerivWithinAt_const
        (x := (t : Real)) (s := D.carrier)
        (c := (ContinuousLinearMap.proj i :
          (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real) →L[Real]
            Real))).clm_apply hApp
  have hsymm :
      forall a b : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E,
        gInv (t : Real) x a b = gInv (t : Real) x b a := by
    intro a b
    simpa [gInv, coordInv] using
      DifferentialGeometry.Tensor.Coordinates.gInvChart_symm (I := I) (S.family.metric (t : Real))
        x0 hx a b
  have hDerivEq :
      (ContinuousLinearMap.proj i :
          (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real) →L[Real] Real)
          (dInv
            (Pi.single (M := fun _ : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E =>
              Real) j (1 : Real))) =
        inverseMetricEvolutionRHSInFrame
          (I := I) S gInv frame (t : Real) x i j := by
    have hEq := coordInvCLM_eq (I := I) S x0 hx (t : Real)
    have hentry :=
      matrixInvDerivEntry
        (Idx := DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E)
        (gInv := fun a b => gInv (t : Real) x a b)
        (ric := fun a b => ricciCompInFrame (I := I) S frame (t : Real) x a b)
        hsymm i j
    simpa [G, Gdot, InvG, dInv, gInv, frame, hEq, frameGInvCLM, matrixCLM,
      ContinuousLinearMap.mulLeftRight_apply, inverseMetricEvolutionRHSInFrame,
      raisedRicciCompInFrame] using hentry
  refine (hProj.congr_deriv hDerivEq).congr ?_ ?_
  · intro s _hs
    have hEq := coordInvCLM_eq (I := I) S x0 hx s
    simpa [G, gInv, frame, sum_mul_pi_single] using congrArg
      (fun A : (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real) →L[Real]
          (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real) =>
        (ContinuousLinearMap.proj i :
          (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real) →L[Real] Real)
          (A (Pi.single (M := fun _ : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E =>
            Real) j (1 : Real))))
      hEq |>.symm
  · have hEq := coordInvCLM_eq (I := I) S x0 hx (t : Real)
    simpa [G, gInv, frame, sum_mul_pi_single] using congrArg
      (fun A : (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real) →L[Real]
          (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real) =>
        (ContinuousLinearMap.proj i :
          (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E -> Real) →L[Real] Real)
          (A (Pi.single (M := fun _ : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx E =>
            Real) j (1 : Real))))
      hEq |>.symm

omit [SigmaCompactSpace M] in
theorem evolution_inverse_metric_inFrame
    [DecidableEq Idx]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    {u : Set M}
    (hreg :
      MetricFrameTimeRegularityInFrameOnLocal
        (I := I) S gInv gInvDt frame u)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (hx : x ∈ u) (i j : Idx) :
    HasDerivWithinAt
      (fun s : Real => gInv s x i j)
      (2 * raisedRicciCompInFrame (I := I) S gInv frame (t : Real) x i j)
      D.carrier
      (t : Real) := by
  have hEq : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame u :=
    inverseMetricEvolution_of_metricFrameTimeRegularity
      (I := I) S hS gInv gInvDt frame hreg
  have h :=
    inverseMetricEvolutionEquationInFrame_apply
      (I := I) (S := S) (gInv := gInv) (frame := frame) hEq t x hx i j
  simpa [inverseMetricEvolutionRHSInFrame] using h

end Components

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Metric/Evolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/Components.lean ======
section



open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {u : Set M}

def christoffelVariationLoweredRHSInFrame
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (t : Real) (x : M) (i j l : Idx) : Real :=
  -nablaRic t x i j l - nablaRic t x j i l + nablaRic t x l i j

def nablaRicLastRaisedInFrame
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (t : Real) (x : M) (i j k : Idx) : Real :=
  ∑ l : Idx, gInv t x k l * nablaRic t x i j l

def nablaRicDirectionRaisedInFrame
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (t : Real) (x : M) (i j k : Idx) : Real :=
  ∑ l : Idx, gInv t x k l * nablaRic t x l i j

def christoffelEvolutionRHSInFrame
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (t : Real) (x : M) (i j k : Idx) : Real :=
  ∑ l : Idx,
    gInv t x k l * christoffelVariationLoweredRHSInFrame nablaRic t x i j l

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] in
theorem christoffelRHS_id
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    {t : Real} {x : M}
    (hinv_id : ∀ e l : Idx, gInv t x e l = if e = l then 1 else 0)
    (i j k : Idx) :
    christoffelEvolutionRHSInFrame (M := M) gInv nablaRic t x i j k =
      -nablaRic t x i j k - nablaRic t x j i k + nablaRic t x k i j := by
  calc
    christoffelEvolutionRHSInFrame (M := M) gInv nablaRic t x i j k =
        ∑ l : Idx,
          (if k = l then (1 : Real) else 0) *
            christoffelVariationLoweredRHSInFrame nablaRic t x i j l := by
          refine Finset.sum_congr rfl fun l _hl => ?_
          rw [hinv_id k l]
    _ = christoffelVariationLoweredRHSInFrame nablaRic t x i j k := by
          simp
    _ = -nablaRic t x i j k - nablaRic t x j i k +
          nablaRic t x k i j := by
          rfl

def christoffelVariationRHSFromLoweredInFrame
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (loweredRHS : Real -> M -> Idx -> Idx -> Idx -> Real)
    (t : Real) (x : M) (i j k : Idx) : Real :=
  ∑ l : Idx, gInv t x k l * loweredRHS t x i j l

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] [DecidableEq Idx] in
theorem christoffelEvolutionRHSInFrame_eq_coordinates_rhs
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (t : Real) (x : M) (i j k : Idx) :
    christoffelEvolutionRHSInFrame (M := M) gInv nablaRic t x i j k =
      DifferentialGeometry.Tensor.Coordinates.ricciFlowChristoffelEvolutionRHSInFrame
        (nablaRicLastRaisedInFrame (M := M) gInv nablaRic)
        (nablaRicDirectionRaisedInFrame (M := M) gInv nablaRic)
        t x i j k := by
  let A : Idx -> Real := fun l => gInv t x k l * nablaRic t x i j l
  let B : Idx -> Real := fun l => gInv t x k l * nablaRic t x j i l
  let C : Idx -> Real := fun l => gInv t x k l * nablaRic t x l i j
  change (∑ l : Idx,
      gInv t x k l * christoffelVariationLoweredRHSInFrame nablaRic t x i j l) =
    - (∑ l : Idx, A l) - (∑ l : Idx, B l) + ∑ l : Idx, C l
  calc
    (∑ l : Idx,
        gInv t x k l * christoffelVariationLoweredRHSInFrame nablaRic t x i j l)
        = ∑ l : Idx, (-A l - B l + C l) := by
            refine Finset.sum_congr rfl fun l _hl => ?_
            simp [A, B, C, christoffelVariationLoweredRHSInFrame]
            ring
    _ = - (∑ l : Idx, A l) - (∑ l : Idx, B l) + ∑ l : Idx, C l := by
            simp [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]

def NablaRicciTensorComponentsInFrameOn
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (nablaRicTensor : Real ->
      Tensor0SBundle.Tensor0SField
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) ⊤ 3)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall t x i j l,
    nablaRic t x i j l =
      nablaRicTensor t x
        (DifferentialGeometry.Geometry.Curvature.vec3 (frame i x) (frame j x) (frame l x))

def connectionDiffVectorInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (base var : Real) (x : M) (i j : Idx) : TangentSpace I x :=
  (S.family.connection var (frame j) x) (frame i x) -
    (S.family.connection base (frame j) x) (frame i x)

def connectionDiffLoweredInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (metricTime base var : Real) (x : M) (i j l : Idx) : Real :=
  (S.family.metric metricTime).inner x
    (connectionDiffVectorInFrame (I := I) S frame base var x i j)
    (frame l x)

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem connectionDiffVectorInFrame_self
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (base : Real) (x : M) (i j : Idx) :
    connectionDiffVectorInFrame (I := I) S frame base base x i j = 0 := by
  simp [connectionDiffVectorInFrame]

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem connectionDiffLoweredInFrame_self
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (metricTime base : Real) (x : M) (i j l : Idx) :
    connectionDiffLoweredInFrame (I := I) S frame metricTime base base x i j l = 0 := by
  simp [connectionDiffLoweredInFrame]

def metricCovDerivCompInFrameAtBase
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (base var : Real) (x : M) (d a b : Idx) : Real :=
  mvfderiv (I := I)
      (fun y : M => (S.family.metric var).inner y (frame a y) (frame b y))
      x (frame d x) -
    (S.family.metric var).inner x
      ((S.family.connection base (frame a) x) (frame d x)) (frame b x) -
    (S.family.metric var).inner x (frame a x)
      ((S.family.connection base (frame b) x) (frame d x))

def finiteDifferenceKoszulRHSInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (base var : Real) (x : M) (i j l : Idx) : Real :=
  metricCovDerivCompInFrameAtBase (I := I) S frame base var x i j l +
    metricCovDerivCompInFrameAtBase (I := I) S frame base var x j i l -
      metricCovDerivCompInFrameAtBase (I := I) S frame base var x l i j

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [Fintype Idx] [DecidableEq Idx] in
private theorem localFrame_mdiffAt
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u) (i : Idx) :
    MDiffAt (T% (frame i)) x :=
  (hframe.contMDiffAt hu hx i).mdifferentiableAt one_ne_zero

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
private theorem connectionDiffVectorInFrame_symm
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u)
    {base var : Real} (hbase : base ∈ D.carrier) (hvar : var ∈ D.carrier)
    (i j : Idx) :
    connectionDiffVectorInFrame (I := I) S frame base var x i j =
      connectionDiffVectorInFrame (I := I) S frame base var x j i := by
  have hfi : MDiffAt (T% (frame i)) x :=
    localFrame_mdiffAt (I := I) frame hframe hu hx i
  have hfj : MDiffAt (T% (frame j)) x :=
    localFrame_mdiffAt (I := I) frame hframe hu hx j
  have hvar_torsion :=
    DifferentialGeometry.Geometry.Connection.torsion_free_apply
      (I := I) (SolutionOn.leviCivita (I := I) S ⟨var, hvar⟩).2 (hX := hfi) (hY := hfj)
  have hbase_torsion :=
    DifferentialGeometry.Geometry.Connection.torsion_free_apply
      (I := I) (SolutionOn.leviCivita (I := I) S ⟨base, hbase⟩).2 (hX := hfi) (hY := hfj)
  have hdiff :
      (S.family.connection var (frame j) x) (frame i x) -
          (S.family.connection var (frame i) x) (frame j x) =
        (S.family.connection base (frame j) x) (frame i x) -
          (S.family.connection base (frame i) x) (frame j x) := by
    exact hvar_torsion.trans hbase_torsion.symm
  unfold connectionDiffVectorInFrame
  apply sub_eq_zero.mp
  calc
    ((S.family.connection var (frame j) x) (frame i x) -
          (S.family.connection base (frame j) x) (frame i x)) -
        ((S.family.connection var (frame i) x) (frame j x) -
          (S.family.connection base (frame i) x) (frame j x))
        =
      ((S.family.connection var (frame j) x) (frame i x) -
          (S.family.connection var (frame i) x) (frame j x)) -
        ((S.family.connection base (frame j) x) (frame i x) -
          (S.family.connection base (frame i) x) (frame j x)) := by
        abel
    _ = 0 := by
        rw [hdiff, sub_self]

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
private theorem connectionDiffLoweredInFrame_symm
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u)
    {metricTime base var : Real} (hbase : base ∈ D.carrier) (hvar : var ∈ D.carrier)
    (i j l : Idx) :
    connectionDiffLoweredInFrame (I := I) S frame metricTime base var x i j l =
      connectionDiffLoweredInFrame (I := I) S frame metricTime base var x j i l := by
  unfold connectionDiffLoweredInFrame
  rw [connectionDiffVectorInFrame_symm
    (I := I) S frame hframe hu hx hbase hvar i j]

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem metricCovDerivCompInFrameAtBase_eq_connectionDiff
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u)
    {base var : Real} (hvar : var ∈ D.carrier)
    (d a b : Idx) :
    metricCovDerivCompInFrameAtBase (I := I) S frame base var x d a b =
      connectionDiffLoweredInFrame (I := I) S frame var base var x d a b +
        (S.family.metric var).inner x (frame a x)
          (connectionDiffVectorInFrame (I := I) S frame base var x d b) := by
  have hfa : MDiffAt (T% (frame a)) x :=
    localFrame_mdiffAt (I := I) frame hframe hu hx a
  have hfb : MDiffAt (T% (frame b)) x :=
    localFrame_mdiffAt (I := I) frame hframe hu hx b
  have hmc :=
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner
      (I := I) (SolutionOn.leviCivita (I := I) S ⟨var, hvar⟩).1
      (frame d x) hfa hfb
  unfold metricCovDerivCompInFrameAtBase connectionDiffLoweredInFrame
    connectionDiffVectorInFrame
  have hmc' :
      mvfderiv (I := I)
          (fun y : M => (S.family.metric var).inner y (frame a y) (frame b y))
          x (frame d x) =
        (S.family.metric var).inner x
            ((S.family.connection var (frame a) x) (frame d x)) (frame b x) +
          (S.family.metric var).inner x (frame a x)
            ((S.family.connection var (frame b) x) (frame d x)) := by
    simpa [DifferentialGeometry.Geometry.Curvature.MetricConnectionFamilyOn.metricAt] using hmc
  rw [hmc']
  simp
  ring

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem finiteDifferenceKoszulInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u)
    {base var : Real} (hbase : base ∈ D.carrier) (hvar : var ∈ D.carrier)
    (i j l : Idx) :
    2 * connectionDiffLoweredInFrame (I := I) S frame var base var x i j l =
      finiteDifferenceKoszulRHSInFrame (I := I) S frame base var x i j l := by
  rw [finiteDifferenceKoszulRHSInFrame]
  rw [metricCovDerivCompInFrameAtBase_eq_connectionDiff
    (I := I) S frame hframe hu hx hvar i j l]
  rw [metricCovDerivCompInFrameAtBase_eq_connectionDiff
    (I := I) S frame hframe hu hx hvar j i l]
  rw [metricCovDerivCompInFrameAtBase_eq_connectionDiff
    (I := I) S frame hframe hu hx hvar l i j]
  have hji := connectionDiffLoweredInFrame_symm
    (I := I) S frame hframe hu hx (metricTime := var) hbase hvar j i l
  have hli := connectionDiffLoweredInFrame_symm
    (I := I) S frame hframe hu hx (metricTime := var) hbase hvar l i j
  have hlj := connectionDiffVectorInFrame_symm
    (I := I) S frame hframe hu hx hbase hvar l j
  have hsym1 :
      (S.family.metric var).inner x (frame j x)
          (connectionDiffVectorInFrame (I := I) S frame base var x i l) =
        connectionDiffLoweredInFrame (I := I) S frame var base var x i l j := by
    unfold connectionDiffLoweredInFrame
    exact (S.family.metric var).symm x (frame j x)
      (connectionDiffVectorInFrame (I := I) S frame base var x i l)
  rw [hji, hli, hlj, hsym1]
  ring

def ConnectionPairingDerivativeInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (pairDt : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
    (i j l : Idx),
    HasDerivWithinAt
      (fun s : Real =>
        (S.family.metric (t : Real)).inner x (frame l x)
          ((S.family.connection s (frame j) x) (frame i x)))
      (pairDt (t : Real) x i j l)
      D.carrier
      (t : Real)

def ConnectionPairingDerivativeInFrameOnLocal
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (u : Set M)
    (pairDt : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M), x ∈
    u ->
    forall i j l : Idx,
      HasDerivWithinAt
        (fun s : Real =>
          (S.family.metric (t : Real)).inner x (frame l x)
            ((S.family.connection s (frame j) x) (frame i x)))
        (pairDt (t : Real) x i j l)
        D.carrier
        (t : Real)

def VariableMetricConnectionDiffDerivativeInFrameOnLocal
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (u : Set M)
    (pairDt : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M), x ∈
    u ->
    forall i j l : Idx,
      HasDerivWithinAt
        (fun s : Real =>
          connectionDiffLoweredInFrame (I := I) S frame s (t : Real) s x i j l)
        (pairDt (t : Real) x i j l)
        D.carrier
        (t : Real)

def MetricCovDerivDerivativeComponentsInFrameOnLocal
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (u : Set M)
    (metricCovDerivDt : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M), x ∈
    u ->
    forall d a b : Idx,
      HasDerivWithinAt
        (fun s : Real =>
          metricCovDerivCompInFrameAtBase (I := I) S frame (t : Real) s x d a b)
        (metricCovDerivDt (t : Real) x d a b)
        D.carrier
        (t : Real)

def connectionVariationLoweredRHSFromMetricVariationInFrame
    (metricCovDerivDt : Real -> M -> Idx -> Idx -> Idx -> Real)
    (t : Real) (x : M) (i j l : Idx) : Real :=
  (1 / 2 : Real) *
    (metricCovDerivDt t x i j l + metricCovDerivDt t x j i l -
      metricCovDerivDt t x l i j)

def christoffelVariationRHSFromMetricVariationInFrame
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (metricCovDerivDt : Real -> M -> Idx -> Idx -> Idx -> Real)
    (t : Real) (x : M) (i j k : Idx) : Real :=
  christoffelVariationRHSFromLoweredInFrame (M := M) gInv
    (connectionVariationLoweredRHSFromMetricVariationInFrame metricCovDerivDt)
    t x i j k

def MetricCovDerivDerivativeIsRicciFlowInFrame
    (metricCovDerivDt nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real) :
    Prop :=
  forall t x i j l,
    metricCovDerivDt t x i j l = (-2 : Real) * nablaRic t x i j l

def ricciCovDerivCompInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) (d a b : Idx) : Real :=
  mvfderiv (I := I)
      (fun y : M => ricciCompInFrame (I := I) S frame t y a b)
      x (frame d x) -
    S.ricciAt t x
      (DifferentialGeometry.Geometry.Curvature.vec2
        ((S.family.connection t (frame a) x) (frame d x))
        (frame b x)) -
    S.ricciAt t x
      (DifferentialGeometry.Geometry.Curvature.vec2
        (frame a x)
        ((S.family.connection t (frame b) x) (frame d x)))

def NablaRicciComponentsByConnectionInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (u : Set M)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall (t : Real) (x : M), x ∈ u ->
    forall d a b : Idx,
      nablaRic t x d a b =
        ricciCovDerivCompInFrame (I := I) S frame t x d a b

structure NablaRicciComponentsRegularInFrameOnLocal
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (u : Set M)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop where
  realizes :
    NablaRicciComponentsByConnectionInFrameOn
      (I := I) S frame u nablaRic
  mdiffAt :
    forall (t : Real) (x : M), x ∈ u ->
      forall d i j : Idx,
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M => nablaRic t y d i j) x

def ricciSecondCovDerivCompInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (t : Real) (x : M) (d a i j : Idx) : Real :=
  mvfderiv (I := I) (fun y : M => nablaRic t y a i j) x
      (frame d x) -
    (∑ p : Idx,
      DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
          (S.family.connection t) frame hframe x d a p *
        nablaRic t x p i j) -
    (∑ p : Idx,
      DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
          (S.family.connection t) frame hframe x d i p *
        nablaRic t x a p j) -
    (∑ p : Idx,
      DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
          (S.family.connection t) frame hframe x d j p *
        nablaRic t x a i p)

def Nabla2RicciComponentsByConnectionInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (u : Set M)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (nabla2Ric : Real -> M -> Idx -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall (t : Real) (x : M), x ∈ u ->
    forall d a i j : Idx,
      nabla2Ric t x d a i j =
        ricciSecondCovDerivCompInFrame
          (I := I) S frame hframe nablaRic t x d a i j

structure Nabla2RicciComponentsRegularInFrameOnLocal
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (u : Set M)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (nabla2Ric : Real -> M -> Idx -> Idx -> Idx -> Idx -> Real) : Prop where
  first :
    NablaRicciComponentsRegularInFrameOnLocal
      (I := I) S frame u nablaRic
  second :
    Nabla2RicciComponentsByConnectionInFrameOn
      (I := I) S frame u hframe nablaRic nabla2Ric

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] [Fintype Idx] [DecidableEq Idx] in
theorem metricCovDerivDerivativeIsRicciFlowInFrame_neg_two
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real) :
    MetricCovDerivDerivativeIsRicciFlowInFrame
      (fun t x d a b => (-2 : Real) * nablaRic t x d a b)
      nablaRic := by
  intro t x i j l
  rfl

omit [DecidableEq Idx] in
omit [Fintype Idx] in
omit [SigmaCompactSpace M] in
theorem metricCovDerivOfMix
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    {u : Set M}
    (hricci :
      forall t x, x ∈ u -> forall a b : Idx,
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M => ricciCompInFrame (I := I) S frame t y a b) x)
    (hmix :
      forall a b : Idx,
        FixedBaseExtDerivTimeDerivativeOnRegular (I := I)
          D.carrier D.regular u
          (fun s x => metricCompInFrame (I := I) S frame s x a b)
          (fun t x => (-2 : Real) *
            ricciCompInFrame (I := I) S frame t x a b))
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hnabla :
      NablaRicciComponentsByConnectionInFrameOn
        (I := I) S frame u nablaRic) :
    MetricCovDerivDerivativeComponentsInFrameOnLocal
      (I := I) S frame u
      (fun t x d a b => (-2 : Real) * nablaRic t x d a b) := by
  intro t x hx d a b
  let Ca : TangentSpace I x :=
    (S.family.connection (t : Real) (frame a) x) (frame d x)
  let Cb : TangentSpace I x :=
    (S.family.connection (t : Real) (frame b) x) (frame d x)
  have hExtRaw :
      HasDerivWithinAt
        (fun s : Real =>
          mvfderiv (I := I)
            (fun y : M => metricCompInFrame (I := I) S frame s y a b)
            x (frame d x))
        (mvfderiv (I := I)
          (fun y : M => (-2 : Real) *
            ricciCompInFrame (I := I) S frame (t : Real) y a b)
          x (frame d x))
        D.carrier
        (t : Real) :=
    fixedBaseExtDerivTimeDerivativeOnRegular_apply (I := I)
      (h := hmix a b) (t := (t : Real)) t.2 (x := x) hx (frame d x)
  have hscale :
      mvfderiv (I := I)
          (fun y : M => (-2 : Real) *
            ricciCompInFrame (I := I) S frame (t : Real) y a b)
          x (frame d x) =
        (-2 : Real) *
          mvfderiv (I := I)
            (fun y : M => ricciCompInFrame (I := I) S frame (t : Real) y a b)
            x (frame d x) := by
    have h :=
      mvfderiv_const_mul (I := I) (-2 : Real)
        (hricci (t : Real) x hx a b)
    simpa [smul_eq_mul] using congrArg (fun L => L (frame d x)) h
  have hExt :
      HasDerivWithinAt
        (fun s : Real =>
          mvfderiv (I := I)
            (fun y : M => metricCompInFrame (I := I) S frame s y a b)
            x (frame d x))
        ((-2 : Real) *
          mvfderiv (I := I)
            (fun y : M => ricciCompInFrame (I := I) S frame (t : Real) y a b)
            x (frame d x))
        D.carrier
        (t : Real) :=
    hExtRaw.congr_deriv hscale
  have hCa :
      HasDerivWithinAt
        (fun s : Real => (S.family.metric s).inner x Ca (frame b x))
        ((-2 : Real) *
          S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 Ca (frame b x)))
        D.carrier
        (t : Real) := by
    simpa [Ca, ricciCompInFrame] using
      metric_derivWithin_eq_neg_two_ricci
        (I := I) S hS t x Ca (frame b x)
  have hCb :
      HasDerivWithinAt
        (fun s : Real => (S.family.metric s).inner x (frame a x) Cb)
        ((-2 : Real) *
          S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 (frame a x) Cb))
        D.carrier
        (t : Real) := by
    simpa [Cb, ricciCompInFrame] using
      metric_derivWithin_eq_neg_two_ricci
        (I := I) S hS t x (frame a x) Cb
  have hDeriv :
      HasDerivWithinAt
        (fun s : Real =>
          mvfderiv (I := I)
              (fun y : M => metricCompInFrame (I := I) S frame s y a b)
              x (frame d x) -
            (S.family.metric s).inner x Ca (frame b x) -
            (S.family.metric s).inner x (frame a x) Cb)
        (((-2 : Real) *
            mvfderiv (I := I)
              (fun y : M => ricciCompInFrame (I := I) S frame (t : Real) y a b)
              x (frame d x)) -
          ((-2 : Real) *
            S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 Ca (frame b x))) -
          ((-2 : Real) *
            S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 (frame a x) Cb)))
        D.carrier
        (t : Real) :=
    (hExt.sub hCa).sub hCb
  refine hDeriv.congr ?_ ?_ |>.congr_deriv ?_
  · intro s _hs
    simp [metricCovDerivCompInFrameAtBase, metricCompInFrame, Ca, Cb]
  · simp [metricCovDerivCompInFrameAtBase, metricCompInFrame, Ca, Cb]
  · have hn := hnabla (t : Real) x hx d a b
    unfold ricciCovDerivCompInFrame at hn
    change
      (-2 : Real) *
            mvfderiv (I := I)
              (fun y : M => ricciCompInFrame (I := I) S frame (t : Real) y a b)
              x (frame d x) -
          (-2 : Real) *
            S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 Ca (frame b x)) -
          (-2 : Real) *
            S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 (frame a x) Cb) =
        (-2 : Real) * nablaRic (t : Real) x d a b
    rw [hn]
    simp [Ca, Cb]
    ring

omit [SigmaCompactSpace M] in
theorem metricCovDerivDerivativeComponents_of_ricciFlow
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hreg :
      MetricFrameSpacetimeRegularityInFrameOnLocal
        (I := I) S gInv gInvDt frame u)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hnabla :
      NablaRicciComponentsByConnectionInFrameOn
        (I := I) S frame u nablaRic) :
    MetricCovDerivDerivativeComponentsInFrameOnLocal
      (I := I) S frame u
      (fun t x d a b => (-2 : Real) * nablaRic t x d a b) := by
  intro t x hx d a b
  let Ca : TangentSpace I x :=
    (S.family.connection (t : Real) (frame a) x) (frame d x)
  let Cb : TangentSpace I x :=
    (S.family.connection (t : Real) (frame b) x) (frame d x)
  have hExt :
      HasDerivWithinAt
        (fun s : Real =>
          mvfderiv (I := I)
            (fun y : M => metricCompInFrame (I := I) S frame s y a b)
            x (frame d x))
        ((-2 : Real) *
          mvfderiv (I := I)
            (fun y : M => ricciCompInFrame (I := I) S frame (t : Real) y a b)
            x (frame d x))
        D.carrier
        (t : Real) :=
    hreg.frameMetricExtDerivTimeDerivative t x hx d a b
  have hCa :
      HasDerivWithinAt
        (fun s : Real => (S.family.metric s).inner x Ca (frame b x))
        ((-2 : Real) *
          S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 Ca (frame b x)))
        D.carrier
        (t : Real) := by
    simpa [Ca, ricciCompInFrame] using
      metric_derivWithin_eq_neg_two_ricci
        (I := I) S hS t x Ca (frame b x)
  have hCb :
      HasDerivWithinAt
        (fun s : Real => (S.family.metric s).inner x (frame a x) Cb)
        ((-2 : Real) *
          S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 (frame a x) Cb))
        D.carrier
        (t : Real) := by
    simpa [Cb, ricciCompInFrame] using
      metric_derivWithin_eq_neg_two_ricci
        (I := I) S hS t x (frame a x) Cb
  have hDeriv :
      HasDerivWithinAt
        (fun s : Real =>
          mvfderiv (I := I)
              (fun y : M => metricCompInFrame (I := I) S frame s y a b)
              x (frame d x) -
            (S.family.metric s).inner x Ca (frame b x) -
            (S.family.metric s).inner x (frame a x) Cb)
        (((-2 : Real) *
            mvfderiv (I := I)
              (fun y : M => ricciCompInFrame (I := I) S frame (t : Real) y a b)
              x (frame d x)) -
          ((-2 : Real) *
            S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 Ca (frame b x))) -
          ((-2 : Real) *
            S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 (frame a x) Cb)))
        D.carrier
        (t : Real) :=
    (hExt.sub hCa).sub hCb
  refine hDeriv.congr ?_ ?_ |>.congr_deriv ?_
  · intro s _hs
    simp [metricCovDerivCompInFrameAtBase, metricCompInFrame, Ca, Cb]
  · simp [metricCovDerivCompInFrameAtBase, metricCompInFrame, Ca, Cb]
  · have hn := hnabla (t : Real) x hx d a b
    unfold ricciCovDerivCompInFrame at hn
    change
      (-2 : Real) *
            mvfderiv (I := I)
              (fun y : M => ricciCompInFrame (I := I) S frame (t : Real) y a b)
              x (frame d x) -
          (-2 : Real) *
            S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 Ca (frame b x)) -
          (-2 : Real) *
            S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 (frame a x) Cb) =
        (-2 : Real) * nablaRic (t : Real) x d a b
    rw [hn]
    simp [Ca, Cb]
    ring

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem variableMetricConnectionDiffDerivative_of_metricCovDeriv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (metricCovDerivDt nablaRic :
      Real -> M -> Idx -> Idx -> Idx -> Real)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S frame u metricCovDerivDt)
    (hmetricRicci :
      MetricCovDerivDerivativeIsRicciFlowInFrame metricCovDerivDt nablaRic) :
    VariableMetricConnectionDiffDerivativeInFrameOnLocal
      (I := I) S frame u (christoffelVariationLoweredRHSInFrame nablaRic) := by
  intro t x hx i j l
  have htcarrier : (t : Real) ∈ D.carrier := D.regular_subset t.2
  have hR :
      HasDerivWithinAt
        (fun s : Real =>
          finiteDifferenceKoszulRHSInFrame (I := I) S frame (t : Real) s x i j l)
        (metricCovDerivDt (t : Real) x i j l +
          metricCovDerivDt (t : Real) x j i l -
            metricCovDerivDt (t : Real) x l i j)
        D.carrier
        (t : Real) := by
    unfold finiteDifferenceKoszulRHSInFrame
    exact ((hmetric t x hx i j l).add (hmetric t x hx j i l)).sub
      (hmetric t x hx l i j)
  have hTwoDiff :
      HasDerivWithinAt
        (fun s : Real =>
          2 * connectionDiffLoweredInFrame (I := I) S frame s (t : Real) s x i j l)
        (metricCovDerivDt (t : Real) x i j l +
          metricCovDerivDt (t : Real) x j i l -
            metricCovDerivDt (t : Real) x l i j)
        D.carrier
        (t : Real) := by
    refine hR.congr ?_ ?_
    · intro s hs
      exact finiteDifferenceKoszulInFrame
        (I := I) S frame hframe hu hx htcarrier hs i j l
    · exact finiteDifferenceKoszulInFrame
        (I := I) S frame hframe hu hx htcarrier htcarrier i j l
  have hHalf :
      HasDerivWithinAt
        (fun s : Real =>
          (1 / 2 : Real) *
            (2 * connectionDiffLoweredInFrame (I := I) S frame s (t : Real) s x i j l))
        ((1 / 2 : Real) *
          (metricCovDerivDt (t : Real) x i j l +
            metricCovDerivDt (t : Real) x j i l -
              metricCovDerivDt (t : Real) x l i j))
        D.carrier
        (t : Real) :=
    HasDerivWithinAt.const_mul (1 / 2 : Real) hTwoDiff
  have hDiff :
      HasDerivWithinAt
        (fun s : Real =>
          connectionDiffLoweredInFrame (I := I) S frame s (t : Real) s x i j l)
        ((1 / 2 : Real) *
          (metricCovDerivDt (t : Real) x i j l +
            metricCovDerivDt (t : Real) x j i l -
              metricCovDerivDt (t : Real) x l i j))
        D.carrier
        (t : Real) := by
    refine hHalf.congr ?_ ?_
    · intro s _hs
      ring
    · ring
  refine hDiff.congr_deriv ?_
  unfold christoffelVariationLoweredRHSInFrame
  rw [hmetricRicci (t : Real) x i j l,
    hmetricRicci (t : Real) x j i l,
    hmetricRicci (t : Real) x l i j]
  ring

end Components

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/Components.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/Pairing.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {u : Set M}

def KoszulConnectionVariationInFrame
    (pairDt nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall t x i j l,
    pairDt t x i j l =
      christoffelVariationLoweredRHSInFrame nablaRic t x i j l

def ConnectionVariationPairingEquationInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
    (i j l : Idx),
    HasDerivWithinAt
      (fun s : Real =>
        (S.family.metric (t : Real)).inner x (frame l x)
          ((S.family.connection s (frame j) x) (frame i x)))
      (christoffelVariationLoweredRHSInFrame nablaRic (t : Real) x i j l)
      D.carrier
      (t : Real)

def ConnectionVariationPairingEquationInFrameOnLocal
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (u : Set M)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M), x ∈
    u ->
    forall i j l : Idx,
      HasDerivWithinAt
        (fun s : Real =>
          (S.family.metric (t : Real)).inner x (frame l x)
            ((S.family.connection s (frame j) x) (frame i x)))
        (christoffelVariationLoweredRHSInFrame nablaRic (t : Real) x i j l)
        D.carrier
        (t : Real)

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem connectionPairDt_eq_metricVariationRHS
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (pairDt metricCovDerivDt : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hvarDiff :
      VariableMetricConnectionDiffDerivativeInFrameOnLocal
        (I := I) S frame u pairDt)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S frame u metricCovDerivDt)
    (hunique : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real))
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
      (hx : x ∈ u)
    (i j l : Idx) :
    pairDt (t : Real) x i j l =
      connectionVariationLoweredRHSFromMetricVariationInFrame
        metricCovDerivDt (t : Real) x i j l := by
  have htcarrier : (t : Real) ∈ D.carrier := D.regular_subset t.2
  have hL :
      HasDerivWithinAt
        (fun s : Real =>
          2 * connectionDiffLoweredInFrame (I := I) S frame s (t : Real) s x i j l)
        (2 * pairDt (t : Real) x i j l)
        D.carrier
        (t : Real) := by
    simpa using
      HasDerivWithinAt.const_mul (2 : Real) (hvarDiff t x hx i j l)
  have hL_as_R :
      HasDerivWithinAt
        (fun s : Real =>
          finiteDifferenceKoszulRHSInFrame (I := I) S frame (t : Real) s x i j l)
        (2 * pairDt (t : Real) x i j l)
        D.carrier
        (t : Real) := by
    refine hL.congr ?_ ?_
    · intro s hs
      exact (finiteDifferenceKoszulInFrame
        (I := I) S frame hframe hu hx htcarrier hs i j l
        ).symm
    · exact (finiteDifferenceKoszulInFrame
        (I := I) S frame hframe hu hx htcarrier htcarrier i j l).symm
  have hR :
      HasDerivWithinAt
        (fun s : Real =>
          finiteDifferenceKoszulRHSInFrame (I := I) S frame (t : Real) s x i j l)
        (metricCovDerivDt (t : Real) x i j l +
          metricCovDerivDt (t : Real) x j i l -
            metricCovDerivDt (t : Real) x l i j)
        D.carrier
        (t : Real) := by
    unfold finiteDifferenceKoszulRHSInFrame
    exact ((hmetric t x hx i j l).add (hmetric t x hx j i l)).sub
      (hmetric t x hx l i j)
  have hderiv :
      2 * pairDt (t : Real) x i j l =
        metricCovDerivDt (t : Real) x i j l +
          metricCovDerivDt (t : Real) x j i l -
            metricCovDerivDt (t : Real) x l i j := by
    exact (hL_as_R.derivWithin (hunique t)).symm.trans
      (hR.derivWithin (hunique t))
  unfold connectionVariationLoweredRHSFromMetricVariationInFrame
  linarith

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem connectionVariationPairing_of_metricVariation
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (pairDt metricCovDerivDt : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hpair :
      ConnectionPairingDerivativeInFrameOnLocal
        (I := I) S frame u pairDt)
    (hvarDiff :
      VariableMetricConnectionDiffDerivativeInFrameOnLocal
        (I := I) S frame u pairDt)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S frame u metricCovDerivDt)
    (hunique : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real)) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M), x
      ∈ u ->
      forall i j l : Idx,
        HasDerivWithinAt
          (fun s : Real =>
            (S.family.metric (t : Real)).inner x (frame l x)
              ((S.family.connection s (frame j) x) (frame i x)))
          (connectionVariationLoweredRHSFromMetricVariationInFrame
            metricCovDerivDt (t : Real) x i j l)
          D.carrier
          (t : Real) := by
  intro t x hx i j l
  exact (hpair t x hx i j l).congr_deriv
    (connectionPairDt_eq_metricVariationRHS
      (I := I) S frame hframe hu pairDt metricCovDerivDt
      hvarDiff hmetric hunique t x hx i j l)

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem connectionVariationPairing_of_ricciFlow
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u)
    (pairDt metricCovDerivDt nablaRic :
      Real -> M -> Idx -> Idx -> Idx -> Real)
    (hpair :
      ConnectionPairingDerivativeInFrameOnLocal
        (I := I) S frame u pairDt)
    (hvarDiff :
      VariableMetricConnectionDiffDerivativeInFrameOnLocal
        (I := I) S frame u pairDt)
    (hmetric :
      MetricCovDerivDerivativeComponentsInFrameOnLocal
        (I := I) S frame u metricCovDerivDt)
    (hmetricRicci :
      MetricCovDerivDerivativeIsRicciFlowInFrame metricCovDerivDt nablaRic)
    (hunique : forall t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real)) :
    ConnectionVariationPairingEquationInFrameOnLocal
      (I := I) S frame u nablaRic := by
  intro t x hx i j l
  have hmetricVar :=
    connectionVariationPairing_of_metricVariation
      (I := I) S frame hframe hu pairDt metricCovDerivDt
      hpair hvarDiff hmetric hunique t x hx i j l
  refine hmetricVar.congr_deriv ?_
  unfold connectionVariationLoweredRHSFromMetricVariationInFrame
    christoffelVariationLoweredRHSInFrame
  rw [hmetricRicci (t : Real) x i j l,
    hmetricRicci (t : Real) x j i l,
    hmetricRicci (t : Real) x l i j]
  ring

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem connectionVariationPairing_of_koszul
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (pairDt nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hdt : ConnectionPairingDerivativeInFrameOn (I := I) S frame pairDt)
    (hkoszul : KoszulConnectionVariationInFrame (M := M) pairDt nablaRic) :
    ConnectionVariationPairingEquationInFrameOn
      (I := I) S frame nablaRic := by
  intro t x i j l
  exact (hdt t x i j l).congr_deriv (hkoszul (t : Real) x i j l)

end Components

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/Pairing.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/Christoffel.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {u : Set M}

def ChristoffelVariationEquationInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (rhs : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M), x ∈
    u ->
    forall i j k : Idx,
      HasDerivWithinAt
        (fun s : Real =>
          DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
            (S.family.connection s) frame hframe x i j k)
        (rhs (t : Real) x i j k)
        D.carrier
        (t : Real)

def ChristoffelVariationMixedDerivativeInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (rhs : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall i j k : Idx,
    FixedBaseExtDerivTimeDerivativeOn (I := I) D.carrier u
      (fun s x =>
        DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
          (S.family.connection s) frame hframe x i j k)
      (fun s x => rhs s x i j k)

def ChristoffelVariationMixedDerivativeInFrameOnRegular
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (rhs : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall i j k : Idx,
    FixedBaseExtDerivTimeDerivativeOnRegular (I := I)
      D.carrier D.regular u
      (fun s x =>
        DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
          (S.family.connection s) frame hframe x i j k)
      (fun s x => rhs s x i j k)

omit [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem ChristoffelVariationMixedDerivativeInFrameOn.toRegular
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (rhs : Real -> M -> Idx -> Idx -> Idx -> Real)
    (h :
      ChristoffelVariationMixedDerivativeInFrameOn
        (I := I) S frame hframe rhs) :
    ChristoffelVariationMixedDerivativeInFrameOnRegular
      (I := I) S frame hframe rhs := by
  intro i j k
  exact (h i j k).toRegular (I := I) (regularSet := D.regular)

def ChristoffelMetricVariationEquationInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (metricCovDerivDt : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop :=
  ChristoffelVariationEquationInFrameOn (I := I) S frame hframe
    (christoffelVariationRHSFromMetricVariationInFrame (M := M) gInv metricCovDerivDt)

omit [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffelMetricVariation_hasDerivWithinAt
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (metricCovDerivDt : Real -> M -> Idx -> Idx -> Idx -> Real)
    (h :
      ChristoffelMetricVariationEquationInFrameOn
        (I := I) S gInv frame hframe metricCovDerivDt)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
      (hx : x ∈ u)
    (i j k : Idx) :
    HasDerivWithinAt
      (fun s : Real =>
        DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
          (S.family.connection s) frame hframe x i j k)
      (christoffelVariationRHSFromMetricVariationInFrame
        (M := M) gInv metricCovDerivDt (t : Real) x i j k)
      D.carrier
      (t : Real) :=
  h t x hx i j k

def ChristoffelEvolutionEquationInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M), x ∈
    u ->
    forall i j k : Idx,
      HasDerivWithinAt
        (fun s : Real =>
          DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
            (S.family.connection s) frame hframe x i j k)
        (christoffelEvolutionRHSInFrame (M := M) gInv nablaRic
          (t : Real) x i j k)
        D.carrier
        (t : Real)

omit [SigmaCompactSpace M] [T2Space M] in
theorem frameCoeff_eq_sum_inv_metricPairing
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (t : Real) {x : M} (hx : x ∈ u)
    (k : Idx) (V : TangentSpace I x) :
    hframe.coeff k x V =
      ∑ l : Idx, gInv t x k l * (S.family.metric t).inner x (frame l x) V := by
  have hinvAt :
      Tensor0SBundle.MetricInverseInBasis
        (I := I) (M := M) (S.family.metric t) x
        (hframe.toBasisAt hx) (fun i j : Idx => gInv t x i j) := by
    intro i j
    constructor
    · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using (hinv t x hx i j).1
    · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using (hinv t x hx i j).2
  calc
    hframe.coeff k x V = (hframe.toBasisAt hx).repr V k := by
        simp [IsLocalFrameOn.coeff, hx]
    _ = ∑ l : Idx, gInv t x k l * (S.family.metric t).inner x (frame l x) V := by
        simpa [IsLocalFrameOn.toBasisAt_coe] using
          DifferentialGeometry.Geometry.Curvature.basis_coord_eq_sum_inv_inner
            (I := I) (M := M) (S.family.metric t) (hframe.toBasisAt hx)
            (fun i j : Idx => gInv t x i j) hinvAt k V

omit [SigmaCompactSpace M] [T2Space M] in
theorem frameCoeffLocal
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (t : Real) {x : M} (hx : x ∈ u)
    (k : Idx) (V : TangentSpace I x) :
    hframe.coeff k x V =
      ∑ l : Idx, gInv t x k l * (S.family.metric t).inner x (frame l x) V := by
  have hinvAt :
      Tensor0SBundle.MetricInverseInBasis
        (I := I) (M := M) (S.family.metric t) x
        (hframe.toBasisAt hx) (fun i j : Idx => gInv t x i j) := by
    intro i j
    constructor
    · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using
        (hinv t x hx i j).1
    · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using
        (hinv t x hx i j).2
  calc
    hframe.coeff k x V = (hframe.toBasisAt hx).repr V k := by
        simp [IsLocalFrameOn.coeff, hx]
    _ = ∑ l : Idx, gInv t x k l * (S.family.metric t).inner x (frame l x) V := by
        simpa [IsLocalFrameOn.toBasisAt_coe] using
          DifferentialGeometry.Geometry.Curvature.basis_coord_eq_sum_inv_inner
            (I := I) (M := M) (S.family.metric t) (hframe.toBasisAt hx)
            (fun i j : Idx => gInv t x i j) hinvAt k V

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffelVariationEquationInFrameOn_of_pairing_local
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (loweredRHS : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hpair :
      forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
        x ∈ u ->
        forall i j l : Idx,
          HasDerivWithinAt
            (fun s : Real =>
              (S.family.metric (t : Real)).inner x (frame l x)
                ((S.family.connection s (frame j) x) (frame i x)))
            (loweredRHS (t : Real) x i j l)
            D.carrier
            (t : Real)) :
    ChristoffelVariationEquationInFrameOn
      (I := I) S frame hframe
      (christoffelVariationRHSFromLoweredInFrame (M := M) gInv loweredRHS) := by
  intro t x hx i j k
  let pair : Idx -> Real -> Real :=
    fun l s =>
      (S.family.metric (t : Real)).inner x (frame l x)
        ((S.family.connection s (frame j) x) (frame i x))
  have hsum :
      HasDerivWithinAt
        (fun s : Real => ∑ l : Idx, gInv (t : Real) x k l * pair l s)
        (∑ l : Idx, gInv (t : Real) x k l *
          loweredRHS (t : Real) x i j l)
        D.carrier
        (t : Real) := by
    simpa [pair, Finset.sum_apply] using
      (HasDerivWithinAt.fun_sum
        (u := (Finset.univ : Finset Idx))
        (A := fun l s => gInv (t : Real) x k l * pair l s)
        (A' := fun l =>
          gInv (t : Real) x k l * loweredRHS (t : Real) x i j l)
        (s := D.carrier) (x := (t : Real))
        (fun l _hl =>
          by
            exact HasDerivWithinAt.const_mul
              (gInv (t : Real) x k l) (hpair t x hx i j l)))
  refine hsum.congr ?_ ?_
  · intro s _hs
    symm
    exact (frameCoeffLocal
      (I := I) S gInv frame hframe hinv (t : Real) hx k
      ((S.family.connection s (frame j) x) (frame i x))).symm
  · symm
    exact (frameCoeffLocal
      (I := I) S gInv frame hframe hinv (t : Real) hx k
      ((S.family.connection (t : Real) (frame j) x) (frame i x))).symm

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffelSymbol_sub_eq_sum_inv_connectionDiff
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (base var : Real) {x : M} (hx : x ∈ u)
    (i j k : Idx) :
    DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
        (S.family.connection var) frame hframe x i j k -
      DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
        (S.family.connection base) frame hframe x i j k =
      ∑ l : Idx, gInv var x k l *
        connectionDiffLoweredInFrame (I := I) S frame var base var x i j l := by
  let Vvar : TangentSpace I x :=
    (S.family.connection var (frame j) x) (frame i x)
  let Vbase : TangentSpace I x :=
    (S.family.connection base (frame j) x) (frame i x)
  have hvar :=
    frameCoeff_eq_sum_inv_metricPairing
      (I := I) S gInv frame hframe hinv var hx k Vvar
  have hbase :=
    frameCoeff_eq_sum_inv_metricPairing
      (I := I) S gInv frame hframe hinv var hx k Vbase
  calc
    DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
        (S.family.connection var) frame hframe x i j k -
      DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
        (S.family.connection base) frame hframe x i j k
        = (∑ l : Idx, gInv var x k l *
            (S.family.metric var).inner x (frame l x) Vvar) -
          (∑ l : Idx, gInv var x k l *
            (S.family.metric var).inner x (frame l x) Vbase) := by
            change hframe.coeff k x Vvar - hframe.coeff k x Vbase =
              (∑ l : Idx, gInv var x k l *
                (S.family.metric var).inner x (frame l x) Vvar) -
              (∑ l : Idx, gInv var x k l *
                (S.family.metric var).inner x (frame l x) Vbase)
            rw [hvar, hbase]
    _ = ∑ l : Idx, gInv var x k l *
          ((S.family.metric var).inner x (frame l x) Vvar -
            (S.family.metric var).inner x (frame l x) Vbase) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _hl => ?_
            ring
    _ = ∑ l : Idx, gInv var x k l *
          (S.family.metric var).inner x (frame l x) (Vvar - Vbase) := by
            refine Finset.sum_congr rfl fun l _hl => ?_
            rw [map_sub]
    _ = ∑ l : Idx, gInv var x k l *
          connectionDiffLoweredInFrame (I := I) S frame var base var x i j l := by
            refine Finset.sum_congr rfl fun l _hl => ?_
            unfold connectionDiffLoweredInFrame connectionDiffVectorInFrame Vvar Vbase
            rw [(S.family.metric var).symm x (frame l x)
              ((S.family.connection var (frame j) x) (frame i x) -
                (S.family.connection base (frame j) x) (frame i x))]

omit [SigmaCompactSpace M] [T2Space M] in
theorem gammaSubLocal
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (base var : Real) {x : M} (hx : x ∈ u)
    (i j k : Idx) :
    DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
        (S.family.connection var) frame hframe x i j k -
      DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
        (S.family.connection base) frame hframe x i j k =
      ∑ l : Idx, gInv var x k l *
        connectionDiffLoweredInFrame (I := I) S frame var base var x i j l := by
  let Vvar : TangentSpace I x :=
    (S.family.connection var (frame j) x) (frame i x)
  let Vbase : TangentSpace I x :=
    (S.family.connection base (frame j) x) (frame i x)
  have hvar :=
    frameCoeffLocal
      (I := I) S gInv frame hframe hinv var hx k Vvar
  have hbase :=
    frameCoeffLocal
      (I := I) S gInv frame hframe hinv var hx k Vbase
  calc
    DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
        (S.family.connection var) frame hframe x i j k -
      DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
        (S.family.connection base) frame hframe x i j k
        = (∑ l : Idx, gInv var x k l *
            (S.family.metric var).inner x (frame l x) Vvar) -
          (∑ l : Idx, gInv var x k l *
            (S.family.metric var).inner x (frame l x) Vbase) := by
            change hframe.coeff k x Vvar - hframe.coeff k x Vbase =
              (∑ l : Idx, gInv var x k l *
                (S.family.metric var).inner x (frame l x) Vvar) -
              (∑ l : Idx, gInv var x k l *
                (S.family.metric var).inner x (frame l x) Vbase)
            rw [hvar, hbase]
    _ = ∑ l : Idx, gInv var x k l *
          ((S.family.metric var).inner x (frame l x) Vvar -
            (S.family.metric var).inner x (frame l x) Vbase) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _hl => ?_
            ring
    _ = ∑ l : Idx, gInv var x k l *
          (S.family.metric var).inner x (frame l x) (Vvar - Vbase) := by
            refine Finset.sum_congr rfl fun l _hl => ?_
            rw [map_sub]
    _ = ∑ l : Idx, gInv var x k l *
          connectionDiffLoweredInFrame (I := I) S frame var base var x i j l := by
            refine Finset.sum_congr rfl fun l _hl => ?_
            unfold connectionDiffLoweredInFrame connectionDiffVectorInFrame Vvar Vbase
            rw [(S.family.metric var).symm x (frame l x)
              ((S.family.connection var (frame j) x) (frame i x) -
                (S.family.connection base (frame j) x) (frame i x))]

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffelEvolutionEquationInFrameOn_of_pairing
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hpair : ConnectionVariationPairingEquationInFrameOn
      (I := I) S frame nablaRic) :
    ChristoffelEvolutionEquationInFrameOn
      (I := I) S gInv frame hframe nablaRic := by
  intro t x hx i j k
  let pair : Idx -> Real -> Real :=
    fun l s =>
      (S.family.metric (t : Real)).inner x (frame l x)
        ((S.family.connection s (frame j) x) (frame i x))
  have hsum :
      HasDerivWithinAt
        (fun s : Real => ∑ l : Idx, gInv (t : Real) x k l * pair l s)
        (∑ l : Idx,
          gInv (t : Real) x k l *
            christoffelVariationLoweredRHSInFrame nablaRic (t : Real) x i j l)
        D.carrier
        (t : Real) := by
    simpa [pair, Finset.sum_apply] using
      (HasDerivWithinAt.fun_sum
        (u := (Finset.univ : Finset Idx))
        (A := fun l s => gInv (t : Real) x k l * pair l s)
        (A' := fun l =>
          gInv (t : Real) x k l *
            christoffelVariationLoweredRHSInFrame nablaRic (t : Real) x i j l)
        (s := D.carrier) (x := (t : Real))
        (fun l _hl =>
          by
            exact HasDerivWithinAt.const_mul
              (gInv (t : Real) x k l) (hpair t x i j l)))
  refine hsum.congr ?_ ?_
  · intro s _hs
    symm
    exact (frameCoeffLocal
      (I := I) S gInv frame hframe hinv (t : Real) hx k
      ((S.family.connection s (frame j) x) (frame i x))).symm
  · symm
    exact (frameCoeffLocal
      (I := I) S gInv frame hframe hinv (t : Real) hx k
      ((S.family.connection (t : Real) (frame j) x) (frame i x))).symm

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffelEvolutionEquationInFrameOn_of_pairing_local
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hpair : ConnectionVariationPairingEquationInFrameOnLocal
      (I := I) S frame u nablaRic) :
    ChristoffelEvolutionEquationInFrameOn
      (I := I) S gInv frame hframe nablaRic := by
  intro t x hx i j k
  let pair : Idx -> Real -> Real :=
    fun l s =>
      (S.family.metric (t : Real)).inner x (frame l x)
        ((S.family.connection s (frame j) x) (frame i x))
  have hsum :
      HasDerivWithinAt
        (fun s : Real => ∑ l : Idx, gInv (t : Real) x k l * pair l s)
        (∑ l : Idx,
          gInv (t : Real) x k l *
            christoffelVariationLoweredRHSInFrame nablaRic (t : Real) x i j l)
        D.carrier
        (t : Real) := by
    simpa [pair, Finset.sum_apply] using
      (HasDerivWithinAt.fun_sum
        (u := (Finset.univ : Finset Idx))
        (A := fun l s => gInv (t : Real) x k l * pair l s)
        (A' := fun l =>
          gInv (t : Real) x k l *
            christoffelVariationLoweredRHSInFrame nablaRic (t : Real) x i j l)
        (s := D.carrier) (x := (t : Real))
        (fun l _hl =>
          by
            exact HasDerivWithinAt.const_mul
              (gInv (t : Real) x k l) (hpair t x hx i j l)))
  refine hsum.congr ?_ ?_
  · intro s _hs
    symm
    exact (frameCoeffLocal
      (I := I) S gInv frame hframe hinv (t : Real) hx k
      ((S.family.connection s (frame j) x) (frame i x))).symm
  · symm
    exact (frameCoeffLocal
      (I := I) S gInv frame hframe hinv (t : Real) hx k
      ((S.family.connection (t : Real) (frame j) x) (frame i x))).symm

end Components

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/Christoffel.lean ======
