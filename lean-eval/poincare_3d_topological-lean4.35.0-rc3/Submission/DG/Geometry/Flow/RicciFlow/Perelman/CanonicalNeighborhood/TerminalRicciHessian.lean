-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ConcurrentKernelHessian.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ConcurrentRicciEvolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalRicciHessian.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.Metric.ConcurrentField
import Submission.DG.Geometry.Connection.TensorNabla.Iterated.Basic
import Submission.DG.Geometry.Connection.Coordinates.CovariantDerivativeRealization
import Submission.DG.Geometry.Curvature.Metric.LeviCivita
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Regularity
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Equation.Lichnerowicz
import Submission.DG.Geometry.Connection.ChartBridge.TensorDerivative
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalRicciJetOperators
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Regularity.Joint
import Submission.DG.Tensor.RSTensor.Coordinates.CoordinateBasis

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ConcurrentKernelHessian.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.TensorLieDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] in
private theorem eval_pair_sections
    (X Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (x : M) :
    (fun a : Fin 2 => (![X, Y] a) x) = vec2 (X x) (Y x) := by
  funext a
  fin_cases a <;> rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] in
private theorem eval_triple_sections
    (X Y Z : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (x : M) :
    (fun a : Fin 3 => (![X, Y, Z] a) x) = vec3 (X x) (Y x) (Z x) := by
  funext a
  fin_cases a <;> rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] in
private theorem cons_vec2 {x : M} (u v w : TangentSpace I x) :
    Fin.cons u (vec2 v w) = vec3 u v w := by
  funext a
  fin_cases a <;> rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] in
private theorem cons_vec3 {x : M} (u v w z : TangentSpace I x) :
    Fin.cons u (vec3 v w z) = vec4 u v w z := by
  funext a
  fin_cases a <;> rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] in
private theorem update_vec2_zero {x : M} (u v w : TangentSpace I x) :
    Function.update (vec2 u v) (0 : Fin 2) w = vec2 w v := by
  funext a
  fin_cases a <;> rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] in
private theorem update_vec2_one {x : M} (u v w : TangentSpace I x) :
    Function.update (vec2 u v) (1 : Fin 2) w = vec2 u w := by
  funext a
  fin_cases a <;> rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] in
private theorem update_vec3_zero {x : M} (u v w z : TangentSpace I x) :
    Function.update (vec3 u v w) (0 : Fin 3) z = vec3 z v w := by
  funext a
  fin_cases a <;> rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] in
private theorem update_vec3_one {x : M} (u v w z : TangentSpace I x) :
    Function.update (vec3 u v w) (1 : Fin 3) z = vec3 u z w := by
  funext a
  fin_cases a <;> rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] in
private theorem update_vec3_two {x : M} (u v w z : TangentSpace I x) :
    Function.update (vec3 u v w) (2 : Fin 3) z = vec3 u v z := by
  funext a
  fin_cases a <;> rfl

private theorem firstCovDeriv_concurrent_kernel_left
    (g : SmoothRiemannianMetric I M)
    (Z : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (A : Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (DA : Tensor0SField (I := I) (M := M) (n := ∞) 3)
    (hDA : TotalNabla0SRealizes 2 (metricCov g) A DA) {x : M}
    (hZ : ∀ v : TangentSpace I x, metricCov g Z x v = v)
    (hker : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y,
      A y (vec2 (Z y) v) = 0 ∧ A y (vec2 v (Z y)) = 0)
    (u v : TangentSpace I x) :
    DA x (vec3 u (Z x) v) = -A x (vec2 u v) := by
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  have hzero : (fun y => A y (vec2 (Z y) (Y y))) =ᶠ[𝓝 x] (fun _ => 0) :=
    hker.mono fun y hy => (hy (Y y)).1
  have hdiff : mvfderiv (I := I) (fun y => A y (vec2 (Z y) (Y y))) x u = 0 := by
    rw [mvfderiv_eventuallyEq_congr u hzero, mvfderiv_const, zero_apply]
  have h := hDA.eval_smooth_slots X ![Z, Y] x
  have heval : DA x (vec3 u (Z x) v) =
      mvfderiv (I := I) (fun y => A y (vec2 (Z y) (Y y))) x u -
        (A x (vec2 (metricCov g Z x u) v) +
          A x (vec2 (Z x) (metricCov g Y x u))) := by
    simpa only [eval_pair_sections, cons_vec2, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, update_vec2_zero, update_vec2_one,
      hX, hY] using h
  rw [hdiff, hZ, (hker.self_of_nhds _).1] at heval
  simpa using heval

private theorem firstCovDeriv_concurrent_kernel_right
    (g : SmoothRiemannianMetric I M)
    (Z : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (A : Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (DA : Tensor0SField (I := I) (M := M) (n := ∞) 3)
    (hDA : TotalNabla0SRealizes 2 (metricCov g) A DA) {x : M}
    (hZ : ∀ v : TangentSpace I x, metricCov g Z x v = v)
    (hker : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y,
      A y (vec2 (Z y) v) = 0 ∧ A y (vec2 v (Z y)) = 0)
    (u v : TangentSpace I x) :
    DA x (vec3 u v (Z x)) = -A x (vec2 v u) := by
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  have hzero : (fun y => A y (vec2 (Y y) (Z y))) =ᶠ[𝓝 x] (fun _ => 0) :=
    hker.mono fun y hy => (hy (Y y)).2
  have hdiff : mvfderiv (I := I) (fun y => A y (vec2 (Y y) (Z y))) x u = 0 := by
    rw [mvfderiv_eventuallyEq_congr u hzero, mvfderiv_const, zero_apply]
  have h := hDA.eval_smooth_slots X ![Y, Z] x
  have heval : DA x (vec3 u v (Z x)) =
      mvfderiv (I := I) (fun y => A y (vec2 (Y y) (Z y))) x u -
        (A x (vec2 (metricCov g Y x u) (Z x)) +
          A x (vec2 v (metricCov g Z x u))) := by
    simpa only [eval_pair_sections, cons_vec2, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, update_vec2_zero, update_vec2_one,
      hX, hY] using h
  rw [hdiff, hZ, (hker.self_of_nhds _).2] at heval
  simpa using heval

theorem secondCovDeriv_concurrent_kernel
    (g : SmoothRiemannianMetric I M)
    (Z : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (A : Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (DA : Tensor0SField (I := I) (M := M) (n := ∞) 3)
    (DDA : Tensor0SField (I := I) (M := M) (n := ∞) 4)
    (hDA : TotalNabla0SRealizes 2 (metricCov g) A DA)
    (hDDA : TotalNabla0SRealizes 3 (metricCov g) DA DDA) {x : M}
    (hZ : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y, metricCov g Z y v = v)
    (hker : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y,
      A y (vec2 (Z y) v) = 0 ∧ A y (vec2 v (Z y)) = 0)
    (u v : TangentSpace I x) :
    DDA x (vec4 u v (Z x) (Z x)) = A x (vec2 u v) + A x (vec2 v u) := by
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  have hfirst_zero (w : TangentSpace I x) : DA x (vec3 w (Z x) (Z x)) = 0 := by
    rw [firstCovDeriv_concurrent_kernel_left g Z A DA hDA hZ.self_of_nhds hker,
      (hker.self_of_nhds _).2, neg_zero]
  have hzero : (fun y => DA y (vec3 (Y y) (Z y) (Z y))) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hZ, eventually_eventually_nhds.mpr hker] with y hy hky
    rw [firstCovDeriv_concurrent_kernel_left g Z A DA hDA hy hky,
      (hky.self_of_nhds _).2, neg_zero]
  have hdiff : mvfderiv (I := I) (fun y => DA y (vec3 (Y y) (Z y) (Z y))) x u = 0 := by
    rw [mvfderiv_eventuallyEq_congr u hzero, mvfderiv_const, zero_apply]
  have h := hDDA.eval_smooth_slots X ![Y, Z, Z] x
  have heval : DDA x (vec4 u v (Z x) (Z x)) =
      mvfderiv (I := I) (fun y => DA y (vec3 (Y y) (Z y) (Z y))) x u -
        (DA x (vec3 (metricCov g Y x u) (Z x) (Z x)) +
          DA x (vec3 v (metricCov g Z x u) (Z x)) +
          DA x (vec3 v (Z x) (metricCov g Z x u))) := by
    simpa [eval_triple_sections, cons_vec3, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      update_vec3_zero, update_vec3_one, update_vec3_two, hX, hY, add_assoc] using h
  rw [hdiff, hZ.self_of_nhds, hfirst_zero,
    firstCovDeriv_concurrent_kernel_right g Z A DA hDA hZ.self_of_nhds hker,
    firstCovDeriv_concurrent_kernel_left g Z A DA hDA hZ.self_of_nhds hker] at heval
  linarith

theorem sum_secondCovDeriv_concurrent_kernel
    (g : SmoothRiemannianMetric I M)
    (Z : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (A : Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (DA : Tensor0SField (I := I) (M := M) (n := ∞) 3)
    (DDA : Tensor0SField (I := I) (M := M) (n := ∞) 4)
    (hDA : TotalNabla0SRealizes 2 (metricCov g) A DA)
    (hDDA : TotalNabla0SRealizes 3 (metricCov g) DA DDA) {x : M}
    (hZ : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y, metricCov g Z y v = v)
    (hker : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y,
      A y (vec2 (Z y) v) = 0 ∧ A y (vec2 v (Z y)) = 0)
    {J : Type*} [Fintype J] (basis : J → TangentSpace I x) :
    (∑ j, DDA x (vec4 (basis j) (basis j) (Z x) (Z x))) =
      2 * ∑ j, A x (vec2 (basis j) (basis j)) := by
  classical
  simp_rw [secondCovDeriv_concurrent_kernel g Z A DA DDA hDA hDDA hZ hker,
    ← two_mul]
  exact (Finset.mul_sum ..).symm

theorem metricNabla2Ric_concurrent
    (g : SmoothRiemannianMetric I M)
    (Z : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) {x : M}
    (hZ : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y, metricCov g Z y v = v)
    (u v : TangentSpace I x) :
    metricNabla2Ric g x (vec4 u v (Z x) (Z x)) =
      2 * metricRicciAt g x (vec2 u v) := by
  have hfirst : TotalNabla0SRealizes 2 (metricCov g) (metricRicci g) (metricNablaRic g) :=
    totalNabla0S_realizes 2 (metricCov g) (metricRicci g) _
  have hsecond : TotalNabla0SRealizes 3 (metricCov g) (metricNablaRic g)
      (metricNabla2Ric g) :=
    totalNabla0S_realizes 3 (metricCov g) (metricNablaRic g) _
  have hker : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y,
      metricRicci g y (vec2 (Z y) v) = 0 ∧ metricRicci g y (vec2 v (Z y)) = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr hZ] with y hy
    intro v
    simp only [metricRicci_apply]
    have hk := metricRicci_concurrent_eq_zero g Z hy v
    exact ⟨(metricRicciAt_symm g y (Z y) v).trans hk, hk⟩
  have h := secondCovDeriv_concurrent_kernel g Z (metricRicci g) (metricNablaRic g)
    (metricNabla2Ric g) hfirst hsecond hZ hker u v
  rw [metricRicci_apply, metricRicciAt_symm g x v u] at h
  simpa only [two_mul] using h

theorem trace_metricNabla2Ric_concurrent
    (g : SmoothRiemannianMetric I M)
    (Z : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) {x : M}
    (hZ : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y, metricCov g Z y v = v)
    {J : Type*} [Fintype J] [DecidableEq J]
    (basis : Module.Basis J ℝ (TangentSpace I x)) (gInv : J → J → ℝ)
    (hinv : MetricInverseInBasis g x basis gInv) :
    (∑ i, ∑ j, gInv i j * metricNabla2Ric g x
      (vec4 (basis i) (basis j) (Z x) (Z x))) = 2 * metricScalarAt g x := by
  classical
  rw [metricScalarAt_def,
    DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_eq_sum_basis g basis gInv hinv]
  simp_rw [metricNabla2Ric_concurrent g Z hZ]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ConcurrentKernelHessian.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ConcurrentRicciEvolution.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] in
private theorem tensor_eval_update_basis {J : Type*} [Fintype J] {n : ℕ} {x : M}
    (b : Module.Basis J ℝ (TangentSpace I x))
    (T : Tensor0SSpace n I x) (m : Fin n → TangentSpace I x) (a : Fin n)
    (v : TangentSpace I x) :
    T (Function.update m a v) =
      ∑ j, b.coord j v * T (Function.update m a (b j)) := by
  classical
  calc
    T (Function.update m a v) =
        (T.toMultilinearMap.toLinearMap m a) (∑ j, b.repr v j • b j) := by
      rw [b.sum_repr]
      rfl
    _ = _ := by
      simp only [map_sum, map_smul, MultilinearMap.toLinearMap_apply,
        smul_eq_mul, Module.Basis.coord_apply]
      rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] in
private theorem tensor02_second_basis {J : Type*} [Fintype J] {x : M}
    (b : Module.Basis J ℝ (TangentSpace I x)) (T : Tensor0SSpace 2 I x)
    (u v : TangentSpace I x) :
    T (vec2 u v) = ∑ j, b.coord j v * T (vec2 u (b j)) := by
  have hu (w : TangentSpace I x) : Function.update (vec2 u 0) (1 : Fin 2) w = vec2 u w := by
    funext i
    fin_cases i <;> rfl
  simpa only [hu] using tensor_eval_update_basis b T (vec2 u 0) 1 v

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] in
private theorem tensor04_third_basis {J : Type*} [Fintype J] {x : M}
    (b : Module.Basis J ℝ (TangentSpace I x)) (T : Tensor0SSpace 4 I x)
    (u v w z : TangentSpace I x) :
    T (vec4 u v w z) = ∑ j, b.coord j w * T (vec4 u v (b j) z) := by
  have hu (a : TangentSpace I x) :
      Function.update (vec4 u v 0 z) (2 : Fin 4) a = vec4 u v a z := by
    funext i
    fin_cases i <;> rfl
  simpa only [hu] using tensor_eval_update_basis b T (vec4 u v 0 z) 2 w

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] in
private theorem tensor04_last_basis {J : Type*} [Fintype J] {x : M}
    (b : Module.Basis J ℝ (TangentSpace I x)) (T : Tensor0SSpace 4 I x)
    (u v w z : TangentSpace I x) :
    T (vec4 u v w z) = ∑ j, b.coord j z * T (vec4 u v w (b j)) := by
  have hu (a : TangentSpace I x) :
      Function.update (vec4 u v w 0) (3 : Fin 4) a = vec4 u v w a := by
    funext i
    fin_cases i <;> rfl
  simpa only [hu] using tensor_eval_update_basis b T (vec4 u v w 0) 3 z

private theorem sum_pair_exchange {J : Type*} [Fintype J] (f : J → J → J → J → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  calc
    _ = ∑ i, ∑ a, ∑ j, ∑ b, f i j a b := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ i, ∑ j, ∑ b, f i j a b := by rw [Finset.sum_comm]
    _ = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        _ = ∑ i, ∑ b, ∑ j, f i j a b := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]

theorem coordNab2Ric_eq_metricNabla2Ric
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (x : M) (t : ℝ) (a b i j : CoordinateIdx (𝕜 := ℝ) E) :
    coordNab2Ric S x t x a b i j = metricNabla2Ric (S.base.metric t) x
      (vec4 (coordinateFrameAt (I := I) x a x) (coordinateFrameAt (I := I) x b x)
        (coordinateFrameAt (I := I) x i x) (coordinateFrameAt (I := I) x j x)) := by
  rw [coordNab2Ric_eq_nabla2RicField S x t a b i j]
  rfl

theorem ricciPairRHS_concurrent
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : ℝ)
    (Z : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) {x : M}
    (hZ : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y,
      metricCov (S.base.metric t) Z y v = v) :
    ricciPairRHS S t x (Z x) (Z x) = 2 * metricScalarAt (S.base.metric t) x := by
  classical
  let b := coordinateFrameAtToBasis (I := I) x
  let c : CoordinateIdx (𝕜 := ℝ) E → ℝ := fun i => b.coord i (Z x)
  let frame := coordinateFrameAt (I := I) x
  let G := coordInv S x
  let R := rmRicciContractionCompInFrame S S.base.rm04 G frame t x
  let Q := ricciQuadraticCompInFrame S G frame t x
  let L := coordRoughRic S x (coordNab2Ric S x) t x
  have hframe (i) : frame i x = b i :=
    (coordinateFrameAt_toBasis_apply (I := I) x i).symm
  have hRic (i j) : ricciCompInFrame S frame t x i j =
      metricRicciAt (S.base.metric t) x (vec2 (b i) (b j)) := by
    change metricRicciAt (S.base.metric t) x (vec2 (frame i x) (frame j x)) = _
    rw [hframe, hframe]
  have hRm (i k j l) : rm04Comp (S.base.rm04 t) frame x i k j l =
      metricRm04At (S.base.metric t) x (vec4 (b i) (b k) (b j) (b l)) := by
    change metricRm04At (S.base.metric t) x
      (vec4 (frame i x) (frame k x) (frame j x) (frame l x)) = _
    rw [hframe, hframe, hframe, hframe]
  have hRicRow (k) : (∑ j, c j * ricciCompInFrame S frame t x k j) = 0 := by
    simp_rw [hRic]
    rw [← tensor02_second_basis b (metricRicciAt (S.base.metric t) x) (b k) (Z x)]
    exact metricRicci_concurrent_eq_zero (S.base.metric t) Z hZ (b k)
  have hRmRow (i k l) : (∑ j, c j * rm04Comp (S.base.rm04 t) frame x i k j l) = 0 := by
    simp_rw [hRm]
    rw [← tensor04_third_basis b (metricRm04At (S.base.metric t) x) (b i) (b k) (Z x) (b l)]
    exact metricRm04_concurrent_eq_zero (S.base.metric t) Z hZ (b i) (b k) (b l)
  have hR (i) : (∑ j, c j * R i j) = 0 := by
    change (∑ j, c j * ∑ k, ∑ l, rm04Comp (S.base.rm04 t) frame x i k j l *
      raisedRicciCompInFrame S G frame t x k l) = 0
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l _
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, hRmRow, zero_mul]
  have hQ (i) : (∑ j, c j * Q i j) = 0 := by
    change (∑ j, c j * ∑ k, ricciOneUpCompInFrame S G frame t x i k *
      ricciCompInFrame S frame t x k j) = 0
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    have hmove (j) : c j * (ricciOneUpCompInFrame S G frame t x i k *
        ricciCompInFrame S frame t x k j) =
        ricciOneUpCompInFrame S G frame t x i k *
          (c j * ricciCompInFrame S frame t x k j) := by ring
    simp_rw [hmove]
    rw [← Finset.mul_sum, hRicRow, mul_zero]
  have hHess (a d) :
      (∑ i, ∑ j, c i * c j * coordNab2Ric S x t x a d i j) =
        metricNabla2Ric (S.base.metric t) x (vec4 (b a) (b d) (Z x) (Z x)) := by
    symm
    calc
      _ = ∑ i, c i * metricNabla2Ric (S.base.metric t) x
          (vec4 (b a) (b d) (b i) (Z x)) :=
        tensor04_third_basis b _ (b a) (b d) (Z x) (Z x)
      _ = ∑ i, ∑ j, c i * c j * metricNabla2Ric (S.base.metric t) x
          (vec4 (b a) (b d) (b i) (b j)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [tensor04_last_basis b _ (b a) (b d) (b i) (Z x)]
        simp only [Finset.mul_sum, mul_assoc, c]
      _ = _ := by
        simp only [coordNab2Ric_eq_metricNabla2Ric, b, coordinateFrameAt_toBasis_apply]
  have hL : (∑ i, ∑ j, c i * c j * L i j) =
      2 * metricScalarAt (S.base.metric t) x := by
    change (∑ i, ∑ j, c i * c j * ∑ a, ∑ d,
      G t x a d * coordNab2Ric S x t x a d i j) = _
    simp_rw [Finset.mul_sum]
    rw [sum_pair_exchange]
    have heq : (∑ a, ∑ d, ∑ i, ∑ j,
        c i * c j * (G t x a d * coordNab2Ric S x t x a d i j)) =
        ∑ a, ∑ d, G t x a d *
          (∑ i, ∑ j, c i * c j * coordNab2Ric S x t x a d i j) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq]
    simp_rw [hHess]
    exact trace_metricNabla2Ric_concurrent (S.base.metric t) Z hZ b (G t x)
      (coordInvReal S x t)
  have hRpair : (∑ i, ∑ j, c i * c j * R i j) = 0 := by
    calc
      _ = ∑ i, c i * (∑ j, c j * R i j) := by simp only [Finset.mul_sum, mul_assoc]
      _ = 0 := by simp only [hR, mul_zero, Finset.sum_const_zero]
  have hQpair : (∑ i, ∑ j, c i * c j * Q i j) = 0 := by
    calc
      _ = ∑ i, c i * (∑ j, c j * Q i j) := by simp only [Finset.mul_sum, mul_assoc]
      _ = 0 := by simp only [hQ, mul_zero, Finset.sum_const_zero]
  change (∑ i, ∑ j, c i * c j * (L i j - 2 * R i j - 2 * Q i j)) = _
  have heval (i j) : c i * c j * (L i j - 2 * R i j - 2 * Q i j) =
      c i * c j * L i j - 2 * (c i * c j * R i j) - 2 * (c i * c j * Q i j) := by ring
  simp_rw [heval, Finset.sum_sub_distrib]
  have htwo (A : CoordinateIdx (𝕜 := ℝ) E → CoordinateIdx (𝕜 := ℝ) E → ℝ) :
      (∑ i, ∑ j, 2 * (c i * c j * A i j)) =
        2 * (∑ i, ∑ j, c i * c j * A i j) := by
    simp only [Finset.mul_sum]
  rw [htwo, htwo, hL, hRpair, hQpair]
  ring

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ConcurrentRicciEvolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalRicciHessian.lean ======
section


set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

export DifferentialGeometry.Geometry.Connection (totalNabla0S_chartComponent)

private def chartNablaRicComponent (g : SmoothRiemannianMetric I M) (p : M)
    (a i j : CoordinateIdx (𝕜 := ℝ) E) (y : E) : ℝ :=
  let x := (extChartAt I p).symm y
  metricNablaRic (I := I) g x
    (vec3 (chartBasisVecFiber (I := I) p a x) (chartBasisVecFiber (I := I) p i x)
      (chartBasisVecFiber (I := I) p j x))

private def chartNabla2RicComponent (g : SmoothRiemannianMetric I M) (p : M)
    (d a i j : CoordinateIdx (𝕜 := ℝ) E) (y : E) : ℝ :=
  let x := (extChartAt I p).symm y
  metricNabla2Ric (I := I) g x
    (vec4 (chartBasisVecFiber (I := I) p d x) (chartBasisVecFiber (I := I) p a x)
      (chartBasisVecFiber (I := I) p i x) (chartBasisVecFiber (I := I) p j x))

omit [SigmaCompactSpace M] in
private theorem chartNablaRicComponent_eq [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M) (a i j : CoordinateIdx (𝕜 := ℝ) E)
    {y : E} (hy : y ∈ (extChartAt I p).target) :
    chartNablaRicComponent g p a i j y =
      partialDeriv (E := E) a (chartRicciTensor (I := I) g p i j) y -
        ∑ k, chartChristoffel (I := I) g p a i k y * chartRicciTensor (I := I) g p k j y -
        ∑ k, chartChristoffel (I := I) g p a j k y * chartRicciTensor (I := I) g p i k y := by
  let x := (extChartAt I p).symm y
  let K : Fin 3 → CoordinateIdx (𝕜 := ℝ) E := Fin.cons a (Fin.cons i (fun _ => j))
  have hxgood : x ∈ chartLeviCivitaGoodSet (I := I) p :=
    (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source (I := I) p x).2
      ((extChartAt I p).map_target hy)
  have hright : extChartAt I p x = y := (extChartAt I p).right_inv hy
  have hraw := nablaRicChartComp (I := I) g (metricRicci (I := I) g) (fun _ => rfl) p K hxgood
  have hslots : (fun r : Fin 3 => chartBasisVecFiber (I := I) p (K r) x) =
      vec3 (chartBasisVecFiber (I := I) p a x) (chartBasisVecFiber (I := I) p i x)
        (chartBasisVecFiber (I := I) p j x) := by
    funext r
    fin_cases r <;> rfl
  rw [hslots, show K 0 = a from rfl, show K 1 = i from rfl,
    show K 2 = j from rfl, hright] at hraw
  exact hraw

omit [SigmaCompactSpace M] in
private theorem chartNabla2RicComponent_eq [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M) (d a i j : CoordinateIdx (𝕜 := ℝ) E)
    {y : E} (hy : y ∈ (extChartAt I p).target) :
    chartNabla2RicComponent g p d a i j y =
      partialDeriv (E := E) d (chartNablaRicComponent g p a i j) y -
        ∑ k, chartChristoffel (I := I) g p d a k y * chartNablaRicComponent g p k i j y -
        ∑ k, chartChristoffel (I := I) g p d i k y * chartNablaRicComponent g p a k j y -
        ∑ k, chartChristoffel (I := I) g p d j k y * chartNablaRicComponent g p a i k y := by
  classical
  let x := (extChartAt I p).symm y
  let slots : Fin 3 → CoordinateIdx (𝕜 := ℝ) E := Fin.cons a (Fin.cons i (fun _ => j))
  have hxgood : x ∈ chartLeviCivitaGoodSet (I := I) p :=
    (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source (I := I) p x).2
      ((extChartAt I p).map_target hy)
  have hright : extChartAt I p x = y := (extChartAt I p).right_inv hy
  have hreal : TotalNabla0SRealizes (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      3 (metricCov (I := I) g) (metricNablaRic (I := I) g) (metricNabla2Ric (I := I) g) := by
    exact totalNabla0S_realizes (𝕜 := ℝ) (I := I) 3 (metricCov (I := I) g)
      (metricNablaRic (I := I) g)
      (totalNabla0S_regularity (I := I) 3 (metricCov (I := I) g) (metricCov_smooth (I := I) g)
        (metricNablaRic (I := I) g))
  have hstep := totalNabla0S_chartComponent g (metricNablaRic (I := I) g)
    (metricNabla2Ric (I := I) g) hreal p hxgood d slots
  have hvec (z : M) : (fun r : Fin 3 => chartBasisVecFiber (I := I) p (slots r) z) =
      vec3 (chartBasisVecFiber (I := I) p a z) (chartBasisVecFiber (I := I) p i z)
        (chartBasisVecFiber (I := I) p j z) := by
    funext r
    fin_cases r <;> rfl
  have hcons : Fin.cons (chartBasisVecFiber (I := I) p d x)
      (fun r : Fin 3 => chartBasisVecFiber (I := I) p (slots r) x) =
      vec4 (chartBasisVecFiber (I := I) p d x) (chartBasisVecFiber (I := I) p a x)
        (chartBasisVecFiber (I := I) p i x) (chartBasisVecFiber (I := I) p j x) := by
    funext r
    fin_cases r <;> rfl
  have hupdate₀ (k : CoordinateIdx (𝕜 := ℝ) E) :
      (fun r => chartBasisVecFiber (I := I) p (Function.update slots 0 k r) x) =
      vec3 (chartBasisVecFiber (I := I) p k x) (chartBasisVecFiber (I := I) p i x)
        (chartBasisVecFiber (I := I) p j x) := by
    funext r
    fin_cases r <;> simp [slots, vec3, Function.update]
    rfl
  have hupdate₁ (k : CoordinateIdx (𝕜 := ℝ) E) :
      (fun r => chartBasisVecFiber (I := I) p (Function.update slots 1 k r) x) =
      vec3 (chartBasisVecFiber (I := I) p a x) (chartBasisVecFiber (I := I) p k x)
        (chartBasisVecFiber (I := I) p j x) := by
    funext r
    fin_cases r <;> simp [slots, vec3, Function.update]
    rfl
  have hupdate₂ (k : CoordinateIdx (𝕜 := ℝ) E) :
      (fun r => chartBasisVecFiber (I := I) p (Function.update slots 2 k r) x) =
      vec3 (chartBasisVecFiber (I := I) p a x) (chartBasisVecFiber (I := I) p i x)
        (chartBasisVecFiber (I := I) p k x) := by
    funext r
    fin_cases r <;> simp [slots, vec3, Function.update]
  rw [hcons, hright, Fin.sum_univ_three] at hstep
  simp only [hvec, hupdate₀, hupdate₁, hupdate₂,
    show slots 0 = a from rfl, show slots 1 = i from rfl, show slots 2 = j from rfl] at hstep
  unfold partialDeriv chartNabla2RicComponent chartNablaRicComponent
  simpa only [x, sub_add_eq_sub_sub] using hstep

open DifferentialGeometry.CheegerGromovCompactness

omit [FiniteDimensional ℝ E] in
theorem mapCInfConvergence_scalar_binopOn {W : Set E} (hW : IsOpen W)
    (B : ℝ × ℝ → ℝ) (hB : ContDiff ℝ ∞ B)
    {f h : ℕ → E → ℝ} {f₀ h₀ : E → ℝ}
    (hf : MapCInfConvergenceOnCompacts W f f₀) (hh : MapCInfConvergenceOnCompacts W h h₀)
    (hfc : ∀ n, ContDiffOn ℝ ∞ (f n) W) (hf₀c : ContDiffOn ℝ ∞ f₀ W)
    (hhc : ∀ n, ContDiffOn ℝ ∞ (h n) W) (hh₀c : ContDiffOn ℝ ∞ h₀ W) :
    MapCInfConvergenceOnCompacts W (fun n y => B (f n y, h n y)) (fun y => B (f₀ y, h₀ y)) := by
  exact MapCInfConvergenceOnCompacts.comp hW isOpen_univ
    (mapCInfConvergence_prodMk hW hf hh hfc hf₀c hhc hh₀c) (mapCInfConvergence_const B)
    (fun n => (hfc n).prodMk (hhc n)) (hf₀c.prodMk hh₀c)
    (fun _ => hB.contDiffOn) hB.contDiffOn (fun _ _ => Set.mem_univ _)
    (fun _ _ _ => Set.mem_univ _)

omit [FiniteDimensional ℝ E] in
theorem mapCInfConvergence_sumOn {J : Type*} {W : Set E} (hW : IsOpen W) (s : Finset J)
    {f : J → ℕ → E → ℝ} {f₀ : J → E → ℝ}
    (hf : ∀ i, MapCInfConvergenceOnCompacts W (f i) (f₀ i))
    (hfc : ∀ i n, ContDiffOn ℝ ∞ (f i n) W) (hf₀c : ∀ i, ContDiffOn ℝ ∞ (f₀ i) W) :
    MapCInfConvergenceOnCompacts W (fun n y => ∑ i ∈ s, f i n y) (fun y => ∑ i ∈ s, f₀ i y) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simpa only [Finset.sum_empty] using (mapCInfConvergence_const (fun _ : E => (0 : ℝ)) (U := W))
  | @insert i s his ih =>
      have hsum := mapCInfConvergence_scalar_binopOn hW (fun z => z.1 + z.2)
        (contDiff_fst.add contDiff_snd) (hf i) ih (hfc i) (hf₀c i)
        (fun n => ContDiffOn.sum fun j _ => hfc j n) (ContDiffOn.sum fun j _ => hf₀c j)
      simpa only [Finset.sum_insert his] using hsum

omit [FiniteDimensional ℝ E] in
private theorem mapCInfConvergence_fderivApplyOn {W : Set E} (hW : IsOpen W)
    {f : ℕ → E → ℝ} {f₀ : E → ℝ} (hf : MapCInfConvergenceOnCompacts W f f₀)
    (hfc : ∀ n, ContDiffOn ℝ ∞ (f n) W) (hf₀c : ContDiffOn ℝ ∞ f₀ W) (v : E) :
    MapCInfConvergenceOnCompacts W (fun n y => fderiv ℝ (f n) y v) (fun y => fderiv ℝ f₀ y v) := by
  exact mapCInfConvergence_clm hW (ContinuousLinearMap.apply ℝ ℝ v)
    (hf.fderivOn hW hfc hf₀c)
    (fun n => (hfc n).fderiv_of_isOpen hW (m := ∞) (by simp))
    (hf₀c.fderiv_of_isOpen hW (m := ∞) (by simp))

omit [SigmaCompactSpace M] in
private theorem chartNablaRicComponent_smooth [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M) (a i j : CoordinateIdx (𝕜 := ℝ) E)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target) :
    ContDiffOn ℝ ∞ (chartNablaRicComponent g p a i j) W := by
  have hRi (u v : CoordinateIdx (𝕜 := ℝ) E) :=
    (chartRicciTensor_contDiffOn_interior (I := I) g p u v).mono (interior_maximal hWt hW)
  have hGa (u v w : CoordinateIdx (𝕜 := ℝ) E) :=
    (chartChristoffel_contDiffOn_interior (I := I) g p u v w).mono (interior_maximal hWt hW)
  have hpart : ContDiffOn ℝ ∞ (fun y => partialDeriv (E := E) a
      (chartRicciTensor (I := I) g p i j) y) W :=
    ((hRi i j).fderiv_of_isOpen hW (m := ∞) (by simp)).clm_apply contDiffOn_const
  exact ((hpart.sub (ContDiffOn.sum fun k _ => (hGa a i k).mul (hRi k j))).sub
    (ContDiffOn.sum fun k _ => (hGa a j k).mul (hRi i k))).congr
      (fun y hy => chartNablaRicComponent_eq g p a i j (hWt hy))

omit [SigmaCompactSpace M] in
private theorem mapCInfConvergence_chartNablaRic_of_gram [I.Boundaryless]
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (I := I) (g n) p i j) (chartGramOnE (I := I) g₀ p i j))
    (a i j : CoordinateIdx (𝕜 := ℝ) E) :
    MapCInfConvergenceOnCompacts W (fun n => chartNablaRicComponent (g n) p a i j)
      (chartNablaRicComponent g₀ p a i j) := by
  have hRi (u v) := mapCInfConvergence_chartRicci_of_gram g g₀ p hW hWt hgram u v
  have hGa (u v w) := mapCInfConvergence_chartChristoffel_of_gram g g₀ p hW hWt hgram u v w
  have hRc (h : SmoothRiemannianMetric I M) (u v) :=
    (chartRicciTensor_contDiffOn_interior (I := I) h p u v).mono (interior_maximal hWt hW)
  have hGc (h : SmoothRiemannianMetric I M) (u v w) :=
    (chartChristoffel_contDiffOn_interior (I := I) h p u v w).mono (interior_maximal hWt hW)
  have hprod (u v w l m) := mapCInfConvergence_scalar_binopOn hW (fun z => z.1 * z.2)
    (contDiff_fst.mul contDiff_snd) (hGa u v w) (hRi l m)
    (fun n => hGc (g n) u v w) (hGc g₀ u v w)
    (fun n => hRc (g n) l m) (hRc g₀ l m)
  have hs₁ := mapCInfConvergence_sumOn hW Finset.univ (fun k => hprod a i k k j)
    (fun k n => (hGc (g n) a i k).mul (hRc (g n) k j))
    (fun k => (hGc g₀ a i k).mul (hRc g₀ k j))
  have hs₂ := mapCInfConvergence_sumOn hW Finset.univ (fun k => hprod a j k i k)
    (fun k n => (hGc (g n) a j k).mul (hRc (g n) i k))
    (fun k => (hGc g₀ a j k).mul (hRc g₀ i k))
  have hpart := mapCInfConvergence_fderivApplyOn hW (hRi i j)
    (fun n => hRc (g n) i j) (hRc g₀ i j) (chartModelBasis E a)
  have hpc (h : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞
      (fun y => partialDeriv (E := E) a (chartRicciTensor (I := I) h p i j) y) W :=
    ((hRc h i j).fderiv_of_isOpen hW (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hs₁c (h : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞
      (fun y => ∑ k, chartChristoffel (I := I) h p a i k y * chartRicciTensor (I := I) h p k j y) W :=
    ContDiffOn.sum fun k _ => (hGc h a i k).mul (hRc h k j)
  have hs₂c (h : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞
      (fun y => ∑ k, chartChristoffel (I := I) h p a j k y * chartRicciTensor (I := I) h p i k y) W :=
    ContDiffOn.sum fun k _ => (hGc h a j k).mul (hRc h i k)
  have hfirst := mapCInfConvergence_scalar_binopOn hW (fun z => z.1 - z.2)
    (contDiff_fst.sub contDiff_snd) hpart hs₁
    (fun n => hpc (g n)) (hpc g₀) (fun n => hs₁c (g n)) (hs₁c g₀)
  have hresult := mapCInfConvergence_scalar_binopOn hW (fun z => z.1 - z.2)
    (contDiff_fst.sub contDiff_snd) hfirst hs₂
    (fun n => (hpc (g n)).sub (hs₁c (g n))) ((hpc g₀).sub (hs₁c g₀))
    (fun n => hs₂c (g n)) (hs₂c g₀)
  exact hresult.congr hW
    (fun n y hy => chartNablaRicComponent_eq (g n) p a i j (hWt hy))
    (fun y hy => chartNablaRicComponent_eq g₀ p a i j (hWt hy))

omit [SigmaCompactSpace M] in
private theorem mapCInfConvergence_chartNabla2Ric_of_gram [I.Boundaryless]
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (I := I) (g n) p i j) (chartGramOnE (I := I) g₀ p i j))
    (d a i j : CoordinateIdx (𝕜 := ℝ) E) :
    MapCInfConvergenceOnCompacts W (fun n => chartNabla2RicComponent (g n) p d a i j)
      (chartNabla2RicComponent g₀ p d a i j) := by
  have hN (u v w) := mapCInfConvergence_chartNablaRic_of_gram g g₀ p hW hWt hgram u v w
  have hGa (u v w) := mapCInfConvergence_chartChristoffel_of_gram g g₀ p hW hWt hgram u v w
  have hNc (h : SmoothRiemannianMetric I M) (u v w) :=
    chartNablaRicComponent_smooth h p u v w hW hWt
  have hGc (h : SmoothRiemannianMetric I M) (u v w) :=
    (chartChristoffel_contDiffOn_interior (I := I) h p u v w).mono (interior_maximal hWt hW)
  have hprod (u v w l m r) := mapCInfConvergence_scalar_binopOn hW (fun z => z.1 * z.2)
    (contDiff_fst.mul contDiff_snd) (hGa u v w) (hN l m r)
    (fun n => hGc (g n) u v w) (hGc g₀ u v w)
    (fun n => hNc (g n) l m r) (hNc g₀ l m r)
  have hs₁ := mapCInfConvergence_sumOn hW Finset.univ (fun k => hprod d a k k i j)
    (fun k n => (hGc (g n) d a k).mul (hNc (g n) k i j))
    (fun k => (hGc g₀ d a k).mul (hNc g₀ k i j))
  have hs₂ := mapCInfConvergence_sumOn hW Finset.univ (fun k => hprod d i k a k j)
    (fun k n => (hGc (g n) d i k).mul (hNc (g n) a k j))
    (fun k => (hGc g₀ d i k).mul (hNc g₀ a k j))
  have hs₃ := mapCInfConvergence_sumOn hW Finset.univ (fun k => hprod d j k a i k)
    (fun k n => (hGc (g n) d j k).mul (hNc (g n) a i k))
    (fun k => (hGc g₀ d j k).mul (hNc g₀ a i k))
  have hpart := mapCInfConvergence_fderivApplyOn hW (hN a i j)
    (fun n => hNc (g n) a i j) (hNc g₀ a i j) (chartModelBasis E d)
  have hpc (h : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞
      (fun y => partialDeriv (E := E) d (chartNablaRicComponent h p a i j) y) W :=
    ((hNc h a i j).fderiv_of_isOpen hW (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hs₁c (h : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞
      (fun y => ∑ k, chartChristoffel (I := I) h p d a k y * chartNablaRicComponent h p k i j y) W :=
    ContDiffOn.sum fun k _ => (hGc h d a k).mul (hNc h k i j)
  have hs₂c (h : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞
      (fun y => ∑ k, chartChristoffel (I := I) h p d i k y * chartNablaRicComponent h p a k j y) W :=
    ContDiffOn.sum fun k _ => (hGc h d i k).mul (hNc h a k j)
  have hs₃c (h : SmoothRiemannianMetric I M) : ContDiffOn ℝ ∞
      (fun y => ∑ k, chartChristoffel (I := I) h p d j k y * chartNablaRicComponent h p a i k y) W :=
    ContDiffOn.sum fun k _ => (hGc h d j k).mul (hNc h a i k)
  have hfirst := mapCInfConvergence_scalar_binopOn hW (fun z => z.1 - z.2)
    (contDiff_fst.sub contDiff_snd) hpart hs₁
    (fun n => hpc (g n)) (hpc g₀) (fun n => hs₁c (g n)) (hs₁c g₀)
  have hsecond := mapCInfConvergence_scalar_binopOn hW (fun z => z.1 - z.2)
    (contDiff_fst.sub contDiff_snd) hfirst hs₂
    (fun n => (hpc (g n)).sub (hs₁c (g n))) ((hpc g₀).sub (hs₁c g₀))
    (fun n => hs₂c (g n)) (hs₂c g₀)
  have hresult := mapCInfConvergence_scalar_binopOn hW (fun z => z.1 - z.2)
    (contDiff_fst.sub contDiff_snd) hsecond hs₃
    (fun n => ((hpc (g n)).sub (hs₁c (g n))).sub (hs₂c (g n)))
    (((hpc g₀).sub (hs₁c g₀)).sub (hs₂c g₀))
    (fun n => hs₃c (g n)) (hs₃c g₀)
  exact hresult.congr hW
    (fun n y hy => chartNabla2RicComponent_eq (g n) p d a i j (hWt hy))
    (fun y hy => chartNabla2RicComponent_eq g₀ p d a i j (hWt hy))

end Geometry

section Flow

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Multilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private theorem solution_chartNabla2Ric_tendsto_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (p : M) (d c i j : CoordinateIdx (𝕜 := ℝ) E) :
    Tendsto (fun t => chartNabla2RicComponent (S.base.metric t) p d c i j (extChartAt I p p))
      (𝓝[<] b) (𝓝 (chartNabla2RicComponent (S.base.metric b) p d c i j (extChartAt I p p))) := by
  obtain ⟨W, hW, hpW, hWt, hgram⟩ := solution_chartGram_jets_tendsto_terminal
    S hS hab hslab hreg p
  apply Filter.tendsto_of_seq_tendsto
  intro τ hτ
  have hseq (u v : CoordinateIdx (𝕜 := ℝ) E) : MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (I := I) (S.base.metric (τ n)) p u v)
      (chartGramOnE (I := I) (S.base.metric b) p u v) := by
    intro Q _hQ hQW m
    apply mapCPConvergenceOn_of_tendstoUniformlyOn hW hQW
      (fun n => ((chartGramOnE_contDiffOn (I := I) (S.base.metric (τ n)) p u v).mono hWt).of_le
        (by exact_mod_cast le_top))
      (((chartGramOnE_contDiffOn (I := I) (S.base.metric b) p u v).mono hWt).of_le
        (by exact_mod_cast le_top))
    intro q _hq
    exact ((hgram q u v).seq_tendstoUniformlyOn τ hτ).mono hQW
  exact tendsto_of_cInf (mapCInfConvergence_chartNabla2Ric_of_gram
    (fun n => S.base.metric (τ n)) (S.base.metric b) p hW hWt hseq d c i j) hpW

theorem solution_metricNabla2Ric_continuousWithinAt_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (x : M) :
    ContinuousWithinAt (fun t => metricNabla2Ric (S.base.metric t) x) (Set.Iio b) b := by
  classical
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x
  let hframe := e.isLocalFrameOn_localFrame_baseSet I (∞ : WithTop ℕ∞) (chartModelBasis E)
  let β := hframe.toBasisAt hx
  let B : Module.Basis (Fin 4 → CoordinateIdx (𝕜 := ℝ) E) ℝ (Tensor0SSpace 4 I x) :=
    tensor0SBasis (I := I) β 4
  have hβ (k : CoordinateIdx (𝕜 := ℝ) E) : β k = chartBasisVecFiber (I := I) x k x := by
    rw [IsLocalFrameOn.toBasisAt_coe]
    exact localFrame_eq_chartBasisVec x hx k
  have hleft : (extChartAt I x).symm (extChartAt I x x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hcoeff (σ : Fin 4 → CoordinateIdx (𝕜 := ℝ) E) :
      Tendsto (fun t => B.equivFun (metricNabla2Ric (S.base.metric t) x) σ)
        (𝓝[<] b) (𝓝 (B.equivFun (metricNabla2Ric (S.base.metric b) x) σ)) := by
    simp only [Module.Basis.equivFun_apply, B, tensor0SBasis_repr, component0S_apply]
    have hslots : (fun r => β (σ r)) =
        vec4 (chartBasisVecFiber (I := I) x (σ 0) x)
          (chartBasisVecFiber (I := I) x (σ 1) x)
          (chartBasisVecFiber (I := I) x (σ 2) x)
          (chartBasisVecFiber (I := I) x (σ 3) x) := by
      funext r
      fin_cases r <;> exact hβ _
    rw [hslots]
    have hlimit := solution_chartNabla2Ric_tendsto_terminal
      S hS hab hslab hreg x (σ 0) (σ 1) (σ 2) (σ 3)
    dsimp only [chartNabla2RicComponent] at hlimit
    rw [hleft] at hlimit
    exact hlimit
  have hsum : ContinuousWithinAt
      (fun t => (∑ σ, B.repr (metricNabla2Ric (S.base.metric t) x) σ • B σ : Tensor0SSpace 4 I x))
      (Set.Iio b) b :=
    tendsto_finsetSum Finset.univ fun σ _ => (hcoeff σ).smul tendsto_const_nhds
  simpa only [B.sum_repr] using hsum

theorem solution_metricNabla2Ric_eval_continuousWithinAt_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (x : M) (v : Fin 4 → TangentSpace I x) :
    ContinuousWithinAt (fun t => metricNabla2Ric (S.base.metric t) x v) (Set.Iio b) b := by
  let e := tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) 4 x
  let w := fun r => tangentSpaceModelContinuousLinearEquiv (I := I) x (v r)
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 => E) ℝ w
  have h := ev.continuous.continuousAt.comp_continuousWithinAt
    (e.continuous.continuousAt.comp_continuousWithinAt
      (solution_metricNabla2Ric_continuousWithinAt_terminal S hS hab hslab hreg x))
  change ContinuousWithinAt (fun t => e (metricNabla2Ric (S.base.metric t) x) w)
    (Set.Iio b) b at h
  simpa only [e, w, tensor0SSpace_continuousLinearEquiv_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply] using h

end Flow

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalRicciHessian.lean ======
