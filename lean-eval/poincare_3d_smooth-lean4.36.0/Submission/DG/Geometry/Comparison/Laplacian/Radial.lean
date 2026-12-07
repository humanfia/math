-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/MetricTrace/LineSplit.lean, DifferentialGeometry/Geometry/Comparison/Laplacian/Radial.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Operator.Laplacian.Rough
import Submission.DG.Geometry.Exponential.Variation.EndpointShape
import Submission.DG.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
import Submission.DG.Geometry.Exponential.Intrinsic.Agreement
import Submission.DG.Geometry.Comparison.Hessian.AlongGeodesic
import Submission.DG.Geometry.Comparison.Variation.Jacobi.Shape
import Submission.DG.Geometry.Comparison.Volume.Radial.Gronwall
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Laplacian

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/MetricTrace/LineSplit.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Tensor.RSTensor

noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {Hm : Type*} [TopologicalSpace Hm]
variable {I : ModelWithCorners Real E Hm}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]

theorem trace_eq_line_add
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (Z : TangentSpace I x)
    (V : ι → TangentSpace I x)
    (H :
      Tensor0SSpace
        (𝕜 := Real) (E := E) (H := Hm)
        (I := I) (M := M) 2 x)
    (hZ : 0 < g.inner x Z Z)
    (hperp : ∀ i, g.inner x Z (V i) = 0)
    (hLI : LinearIndependent Real V)
    (hcard :
      Fintype.card ι = Module.finrank Real E - 1) :
    let G : Matrix ι ι Real :=
      Matrix.of fun i j => g.inner x (V i) (V j)
    let A : Matrix ι ι Real :=
      Matrix.of fun i j =>
        H (vec2 (I := I) (V i) (V j))
    metricTracePair0SAt (I := I) g H
      =
        (g.inner x Z Z)⁻¹ *
          H (vec2 (I := I) Z Z)
        + Matrix.trace (G⁻¹ * A) := by
  classical
  dsimp only
  let G : Matrix ι ι Real :=
    Matrix.of fun i j => g.inner x (V i) (V j)
  let A : Matrix ι ι Real :=
    Matrix.of fun i j => H (vec2 (I := I) (V i) (V j))
  let W : Option ι → TangentSpace I x :=
    fun o => Option.casesOn' o Z V
  let φ : TangentSpace I x →ₗ[Real] Real := (g.inner x Z).toLinearMap
  have hVker : Set.range V ⊆ LinearMap.ker φ := by
    rintro y ⟨i, rfl⟩
    change g.inner x Z (V i) = 0
    exact hperp i
  have hZspan : Z ∉ Submodule.span Real (Set.range V) := by
    intro hmem
    have hker : Z ∈ LinearMap.ker φ :=
      (Submodule.span_le.2 hVker) hmem
    have hzero : g.inner x Z Z = 0 := hker
    exact hZ.ne' hzero
  have hWLI : LinearIndependent Real W := by
    simpa only [W] using hLI.option hZspan
  have hZne : Z ≠ 0 := by
    intro h
    subst Z
    simp at hZ
  have hdim : 0 < Module.finrank Real E := by
    exact Module.finrank_pos_iff.mpr ⟨Z, 0, hZne⟩
  have hcardW :
      Fintype.card (Option ι) =
        Module.finrank Real (TangentSpace I x) := by
    rw [Fintype.card_option, hcard]
    exact Nat.succ_pred_eq_of_pos hdim
  let b : Module.Basis (Option ι) Real (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank hWLI hcardW
  have hb (o : Option ι) : b o = W o := by
    exact congrFun
      (coe_basisOfLinearIndependentOfCardEqFinrank hWLI hcardW) o
  have hb0 : b none = Z := by
    exact (hb none).trans (by rfl)
  have hbs (i : ι) : b (some i) = V i := by
    exact (hb (some i)).trans (by rfl)
  let q : Option ι → Option ι → Real :=
    basisInvMetric (I := I) g x b
  have hq :
      MetricInverseInBasis (I := I) g x b q := by
    simpa only [q] using basisInvMetric_isInverse (I := I) g x b
  have hqsymm (i j : Option ι) : q i j = q j i := by
    simpa only [q] using basisInvMetric_symm (I := I) g x b i j
  have hperp' (i : ι) : g.inner x (V i) Z = 0 := by
    rw [g.symm x (V i) Z]
    exact hperp i
  have hq00mul :
      q none none * g.inner x Z Z = 1 := by
    have h := (hq none none).1
    simpa only [Fintype.sum_option, hb0, hbs, hperp', mul_zero,
      Finset.sum_const_zero, add_zero, ite_eq_left] using h
  have hq00 :
      q none none = (g.inner x Z Z)⁻¹ :=
    eq_inv_of_mul_eq_one_left hq00mul
  have hq0s (j : ι) : q none (some j) = 0 := by
    have h := (hq none (some j)).2
    have hne : (none : Option ι) ≠ some j := by simp
    have hmul : g.inner x Z Z * q none (some j) = 0 := by
      simpa only [Fintype.sum_option, hb0, hbs, hperp, zero_mul,
        Finset.sum_const_zero, add_zero, ite_eq_right hne] using h
    exact (mul_eq_zero.mp hmul).resolve_left hZ.ne'
  have hqs0 (i : ι) : q (some i) none = 0 := by
    rw [hqsymm (some i) none, hq0s]
  let Q : Matrix ι ι Real := fun i j => q (some i) (some j)
  have hQG : Q * G = 1 := by
    ext i j
    change (∑ k, Q i k * G k j) = if i = j then 1 else 0
    have h := (hq (some i) (some j)).1
    simpa only [Q, G, Matrix.of_apply,
      Fintype.sum_option, hb0, hbs, hperp, mul_zero, zero_add,
      Option.some.injEq] using h
  have hGinv : G⁻¹ = Q :=
    Matrix.inv_eq_left_inv hQG
  have hqss (i j : ι) : q (some i) (some j) = G⁻¹ i j := by
    rw [hGinv]
  have hGsymm (i j : ι) : G⁻¹ i j = G⁻¹ j i := by
    rw [hGinv]
    exact hqsymm (some i) (some j)
  have hsum :
      (∑ i : ι, ∑ j : ι,
          G⁻¹ i j * H (vec2 (I := I) (V i) (V j))) =
        Matrix.trace (G⁻¹ * A) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, A, Matrix.of_apply]
    calc
      (∑ i : ι, ∑ j : ι,
          G⁻¹ i j * H (vec2 (I := I) (V i) (V j))) =
          ∑ i : ι, ∑ j : ι,
            G⁻¹ j i * H (vec2 (I := I) (V i) (V j)) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              rw [hGsymm i j]
      _ = ∑ j : ι, ∑ i : ι,
            G⁻¹ j i * H (vec2 (I := I) (V i) (V j)) := by
              rw [Finset.sum_comm]
  rw [metricTracePair0SAt_eq_sum_basis (I := I) g b q hq H]
  rw [Fintype.sum_option]
  simp only [Fintype.sum_option, hb0, hbs, hq00, hq0s, hqs0, hqss,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  simpa only [G, A] using congrArg
    (fun r => (g.inner x Z Z)⁻¹ * H (vec2 (I := I) Z Z) + r) hsum

end

end DifferentialGeometry.Tensor.RSTensor
end
-- ====== end DifferentialGeometry/Geometry/Connection/MetricTrace/LineSplit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Laplacian/Radial.lean ======
section


open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold DifferentialGeometry.Tensor0SBundle
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian

open Exponential
open Variation
open VolumeComparison
open CovariantDerivativeAlong

open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem branchDeriv2_zero
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w))}
    {p : M}
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    {x : TangentSpace I p} {t : Real}
    (ht : 0 < t)
    (hsrc : t • (x : E) ∈ B.hom.source) :
    (deriv^[2]
      (fun s : Real =>
        branchRadius (I := I) g B
          (intrinsicGeodesic (I := I) g hEnorm p x s))) t = 0 := by
  let f : Real → Real := fun s =>
    branchRadius (I := I) g B
      (intrinsicGeodesic (I := I) g hEnorm p x s)
  let a : Real := Real.sqrt (g.inner p x x)
  let ℓ : Real → Real := fun s => s * a
  have hray : f =ᶠ[𝓝 t] ℓ := by
    simpa only [f, ℓ, a] using
      branchRadius_ray (I := I) B ht hsrc
  calc
    (deriv^[2] f) t = (deriv^[2] ℓ) t :=
      Filter.EventuallyEq.deriv_eq hray.deriv
    _ = 0 := by
      change deriv (deriv ℓ) t = 0
      have hfirst : deriv ℓ = fun _ : Real => a := by
        funext s
        simpa only [ℓ, id_eq, one_mul] using
          ((hasDerivAt_id s).mul_const a).deriv
      rw [hfirst, deriv_const]

theorem branchHess_radial
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w))}
    {p : M}
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    {u : TangentSpace I p}
    (hu : (u : E) ∈ B.hom.source)
    (hu_pos : 0 < g.inner p u u) :
    let γ : Real → M :=
      intrinsicGeodesic (I := I) g hEnorm p u
    hessFun (I := I) g
        (branchRadius (I := I) g B)
        (γ 1) (curveVelocity (I := I) γ 1)
        (curveVelocity (I := I) γ 1) = 0 := by
  dsimp only
  let γ : Real → M :=
    intrinsicGeodesic (I := I) g hEnorm p u
  obtain ⟨U, hUopen, hqU, hrU⟩ :=
    branchRadius_open (I := I) B hu hu_pos
  have hγ : ContMDiff 𝓘(Real, Real) I ∞ γ := by
    apply contMDiffOn_univ.mp
    refine Geodesic.isGeodesicOn_contMDiffOn_infty
      (I := I) g isOpen_univ ?_ ?_
    · exact
        (intrinsicGeodesic_isGeodesic (I := I) g hEnorm p u).isGeodesicOn
          Set.univ
    · exact
        (intrinsicGeodesic_continuous (I := I) g hEnorm p u).continuousOn
  have hgeo : Geodesic.IsGeodesic (I := I) g γ := by
    simpa only [γ] using
      intrinsicGeodesic_isGeodesic (I := I) g hEnorm p u
  have hqU' : γ 1 ∈ U := by
    convert hqU using 1
    rfl
  have htrace :=
    deriv2_comp_geo_on (I := I) g hUopen hrU hγ hgeo hqU'
  have hu1 :
      (1 : Real) • (u : E) ∈ B.hom.source := by
    simpa only [one_smul] using hu
  have hzero :
      (deriv^[2]
        (branchRadius (I := I) g B ∘ γ)) 1 = 0 := by
    have hfun :
        branchRadius (I := I) g B ∘ γ =
          fun s ↦ branchRadius (I := I) g B
            (intrinsicGeodesic (I := I) g hEnorm p u s) := by
      funext s
      rfl
    rw [hfun]
    exact branchDeriv2_zero (I := I) B (t := (1 : Real)) zero_lt_one hu1
  rw [htrace] at hzero
  convert hzero using 1
  all_goals rfl

theorem branchLap_eq_mean
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {p : M}
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    (u : TangentSpace I p)
    (v : ι → TangentSpace I p)
    (hu : (u : E) ∈ B.hom.source)
    (hu_pos : 0 < g.inner p u u)
    (hv : LinearIndependent Real v)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hcard :
      Fintype.card ι = Module.finrank Real E - 1) :
    let γ : Real → M :=
      intrinsicGeodesic (I := I) g hEnorm p u
    let V := fun i =>
      intrinsicJacobi (I := I) g hEnorm p u (v i)
    laplacian (I := I) (LeviCivita (I := I) g) g
        (branchRadius (I := I) g B) (γ 1)
      =
        curveMean (I := I) g γ V 1 /
          Real.sqrt (g.inner p u u) := by
  classical
  dsimp only
  let γ : Real → M :=
    intrinsicGeodesic (I := I) g hEnorm p u
  let V := fun i =>
    intrinsicJacobi (I := I) g hEnorm p u (v i)
  let q : M := γ 1
  let Z : TangentSpace I q := curveVelocity (I := I) γ 1
  let Hess :
      Tensor0SSpace
        (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 2 q :=
    hessTensorAt (I := I) g (branchRadius (I := I) g B) q
  obtain ⟨U, hUopen, hqU, hrU⟩ :=
    branchRadius_open (I := I) B hu hu_pos
  have hqU' : q ∈ U := by
    convert hqU using 1
    rfl
  have hZ : 0 < g.inner q Z Z := by
    rw [show g.inner q Z Z = g.inner p u u by
      convert intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u 1 using 1
      all_goals rfl]
    exact hu_pos
  have hperp_end : ∀ i, g.inner q Z (V i 1) = 0 := by
    intro i
    have hp :
        g.inner q Z (V i 1) = g.inner p u (v i) := by
      convert intrinsicJacobi_perp (I := I) g hEnorm p u (v i) using 1
      all_goals rfl
    exact hp.trans (hperp i)
  have hLI : LinearIndependent Real fun i => V i 1 := by
    simpa only [V] using intrinsicJacobi_li (I := I) B hu v hv
  have hsplit :=
    trace_eq_line_add (I := I) g Z (fun i => V i 1) Hess
      hZ hperp_end hLI hcard
  have hradial : Hess (vec2 (I := I) Z Z) = 0 := by
    rw [hessTensorAt_apply]
    simpa only [q, Z, γ] using
      branchHess_radial (I := I) B hu hu_pos
  let G : Matrix ι ι Real :=
    Matrix.of fun i j => g.inner q (V i 1) (V j 1)
  let A : Matrix ι ι Real :=
    Matrix.of fun i j => Hess (vec2 (I := I) (V i 1) (V j 1))
  have hA :
      A =
        (Real.sqrt (g.inner p u u))⁻¹ •
          curveMixedGram (I := I) g γ V 1 := by
    ext i j
    simp only [A, Hess, Matrix.smul_apply, curveMixedGram, Matrix.of_apply,
      hessTensorAt_apply]
    rw [branchHess_shape (I := I) B hu hu_pos (hperp i) (hperp j)]
    simp only [γ, V, smul_eq_mul]
    rw [div_eq_mul_inv, mul_comm]
  have hmean :
      Matrix.trace (G⁻¹ * A) =
        curveMean (I := I) g γ V 1 /
          Real.sqrt (g.inner p u u) := by
    rw [hA, Matrix.mul_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, curveMean, curveShape, div_eq_mul_inv]
    change
      (Real.sqrt (g.inner p u u))⁻¹ *
          Matrix.trace
            ((curveGram (I := I) g γ V 1)⁻¹ *
              curveMixedGram (I := I) g γ V 1) =
        Matrix.trace
            ((curveGram (I := I) g γ V 1)⁻¹ *
              curveMixedGram (I := I) g γ V 1) *
          (Real.sqrt (g.inner p u u))⁻¹
    ring
  have hlap :=
    lap_eq_hess_on (I := I) g hUopen hrU hqU'
  rw [hlap]
  change metricTracePair0SAt (I := I) g Hess = _
  simpa only [G, A, hradial, mul_zero, zero_add, hmean] using hsplit

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma metric_smul_left
    (g : SmoothRiemannianMetric I M) (p : M)
    (c : Real) (v y : E) :
    g.inner p
        (show TangentSpace I p from c • v)
        (show TangentSpace I p from y) =
      c * g.inner p
        (show TangentSpace I p from v)
        (show TangentSpace I p from y) := by
  change
    g.inner p
        (c • (show TangentSpace I p from v))
        (show TangentSpace I p from y) =
      _
  rw [map_smul (g.inner p), smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma metric_smul_right
    (g : SmoothRiemannianMetric I M) (p : M)
    (c : Real) (v y : E) :
    g.inner p
        (show TangentSpace I p from v)
        (show TangentSpace I p from c • y) =
      c * g.inner p
        (show TangentSpace I p from v)
        (show TangentSpace I p from y) := by
  change
    g.inner p
        (show TangentSpace I p from v)
        (c • (show TangentSpace I p from y)) =
      _
  rw [map_smul (g.inner p (show TangentSpace I p from v)), smul_eq_mul]

theorem intrinsicJacobi_smul
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (x w : E) (t s : Real) :
    (intrinsicJacobi (I := I) g hEnorm p
        (show TangentSpace I p from t • x)
        (show TangentSpace I p from t • w) s : E) =
      intrinsicJacobi (I := I) g hEnorm p
        (show TangentSpace I p from x)
        (show TangentSpace I p from w) (t * s) := by
  have hfun :
      (fun r : Real =>
        intrinsicGeodesic (I := I) g hEnorm p
          ((show TangentSpace I p from t • x) +
            r • (show TangentSpace I p from t • w)) s) =
        fun r : Real =>
          intrinsicGeodesic (I := I) g hEnorm p
            ((show TangentSpace I p from x) +
              r • (show TangentSpace I p from w)) (t * s) := by
    funext r
    have hvec :
        (show TangentSpace I p from t • x) +
            r • (show TangentSpace I p from t • w) =
          (show TangentSpace I p from t • (x + r • w)) := by
      change (t • x) + r • (t • w) = t • (x + r • w)
      module
    rw [hvec]
    calc
      intrinsicGeodesic (I := I) g hEnorm p
          (show TangentSpace I p from t • (x + r • w)) s =
          intrinsicGeodesic (I := I) g hEnorm p
            (show TangentSpace I p from s • (t • (x + r • w))) 1 := by
              symm
              exact intrinsicGeodesic_smul (I := I) g hEnorm p
                (show TangentSpace I p from t • (x + r • w)) s
      _ = intrinsicGeodesic (I := I) g hEnorm p
            (show TangentSpace I p from (t * s) • (x + r • w)) 1 := by
              rw [show s • (t • (x + r • w)) =
                (t * s) • (x + r • w) by module]
      _ = intrinsicGeodesic (I := I) g hEnorm p
            (show TangentSpace I p from x + r • w) (t * s) := by
              exact intrinsicGeodesic_smul (I := I) g hEnorm p
                (show TangentSpace I p from x + r • w) (t * s)
  unfold intrinsicJacobi
  rw [hfun]
  rfl

theorem radialLap_eq_mean
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {p : M}
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    (x : E) (v : ι → E) (t : Real)
    (ht : 0 < t)
    (hx_pos : 0 < g.inner p x x)
    (hsrc : t • x ∈ B.hom.source)
    (hv : LinearIndependent Real v)
    (hperp : ∀ i, g.inner p x (v i) = 0)
    (hcard :
      Fintype.card ι = Module.finrank Real E - 1) :
    let γ := radialCurve (I := I) g p x
    let V := fun i =>
      radialJacobiField (I := I) g p x (v i)
    laplacian (I := I) (LeviCivita (I := I) g) g
        (branchRadius (I := I) g B) (γ t)
      =
        curveMean (I := I) g γ V t /
          Real.sqrt (g.inner p x x) := by
  classical
  dsimp only
  let γR : Real → M := radialCurve (I := I) g p x
  let VR := fun i => radialJacobiField (I := I) g p x (v i)
  let γI : Real → M :=
    intrinsicGeodesic (I := I) g hEnorm p
      (show TangentSpace I p from x)
  let VI := fun i =>
    intrinsicJacobi (I := I) g hEnorm p
      (show TangentSpace I p from x)
      (show TangentSpace I p from v i)
  let γT : Real → M :=
    intrinsicGeodesic (I := I) g hEnorm p
      (show TangentSpace I p from t • x)
  let VT := fun i =>
    intrinsicJacobi (I := I) g hEnorm p
      (show TangentSpace I p from t • x)
      (show TangentSpace I p from t • v i)
  have hγRI : γR =ᶠ[𝓝 t] γI := by
    simpa only [γR, γI] using!
      Filter.Eventually.of_forall (fun s =>
        congrFun (radialCurve_eq_intrinsicGeodesic (I := I) g hEnorm p x) s)
  have hVRI (i : ι) :
      ∀ᶠ s in 𝓝 t, (VR i s : E) = (VI i s : E) := by
    simpa only [VR, VI] using!
      Filter.Eventually.of_forall (fun s =>
        (congrArg (fun z : TangentBundle I M => (z.snd : E))
          (congrFun (intrinsicJacobi_eq_radialJacobiField (I := I)
            g hEnorm p x (v i)) s)).symm)
  have hGramRI :
      curveGram (I := I) g γR VR t =
        curveGram (I := I) g γI VI t := by
    ext i j
    simp only [curveGram, Matrix.of_apply]
    have hγt := hγRI.eq_of_nhds
    have hVi := Filter.EventuallyEq.eq_of_nhds (hVRI i)
    have hVj := Filter.EventuallyEq.eq_of_nhds (hVRI j)
    rw [hγt]
    exact congrArg₂ (fun a b : E => g.inner (γI t) a b) hVi hVj
  have hMixedRI :
      curveMixedGram (I := I) g γR VR t =
        curveMixedGram (I := I) g γI VI t := by
    ext i j
    simp only [curveMixedGram, Matrix.of_apply]
    have hγt := hγRI.eq_of_nhds
    have hVj := Filter.EventuallyEq.eq_of_nhds (hVRI j)
    have hDi :=
      covDerivAlong_congr_curve (I := I) g (VR i) (VI i)
        hγRI (hVRI i)
    rw [hγt]
    exact congrArg₂ (fun a b : E => g.inner (γI t) a b) hDi hVj
  have hMeanRI :
      curveMean (I := I) g γR VR t =
        curveMean (I := I) g γI VI t := by
    change Matrix.trace
        ((curveGram (I := I) g γR VR t)⁻¹ *
          curveMixedGram (I := I) g γR VR t) =
      Matrix.trace
        ((curveGram (I := I) g γI VI t)⁻¹ *
          curveMixedGram (I := I) g γI VI t)
    rw [hGramRI, hMixedRI]
  have hγT (s : Real) : γT s = γI (t * s) := by
    dsimp only [γT, γI]
    calc
      intrinsicGeodesic (I := I) g hEnorm p
          (show TangentSpace I p from t • x) s =
          intrinsicGeodesic (I := I) g hEnorm p
            (show TangentSpace I p from s • (t • x)) 1 := by
              symm
              exact intrinsicGeodesic_smul (I := I) g hEnorm p
                (show TangentSpace I p from t • x) s
      _ = intrinsicGeodesic (I := I) g hEnorm p
            (show TangentSpace I p from (t * s) • x) 1 := by
              rw [show s • (t • x) = (t * s) • x by module]
      _ = intrinsicGeodesic (I := I) g hEnorm p
            (show TangentSpace I p from x) (t * s) := by
              exact intrinsicGeodesic_smul (I := I) g hEnorm p
                (show TangentSpace I p from x) (t * s)
  have hVT (i : ι) (s : Real) :
      (VT i s : E) = (VI i (t * s) : E) := by
    simpa only [VT, VI] using
      intrinsicJacobi_smul (I := I) g hEnorm p x (v i) t s
  have hGramT :
      curveGram (I := I) g γT VT 1 =
        curveGram (I := I) g γI VI t := by
    ext i j
    simp only [curveGram, Matrix.of_apply]
    rw [hγT, hVT, hVT, mul_one]
  have hDerivT (i : ι) :
      (covDerivAlong (I := I) g γT (VT i) 1 : E) =
        t • covDerivAlong (I := I) g γI (VI i) t := by
    have hγfun : γT = fun s => γI (t * s) := funext hγT
    have hVfun : VT i = fun s => VI i (t * s) := by
      funext s
      exact hVT i s
    rw [hγfun, hVfun]
    have hscale :=
      covDeriv_comp_mul (I := I) g γI (VI i) t 1
    rw [mul_one] at hscale
    exact hscale
  have hMixedT :
      curveMixedGram (I := I) g γT VT 1 =
        t • curveMixedGram (I := I) g γI VI t := by
    ext i j
    simp only [curveMixedGram, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hγT, hVT, mul_one]
    have hDi := hDerivT i
    change
      g.inner (γI t)
          (covDerivAlong (I := I) g γT (VT i) 1)
          (VI j t) =
        t * g.inner (γI t)
          (covDerivAlong (I := I) g γI (VI i) t)
          (VI j t)
    rw [hDi, (g.inner (γI t)).map_smul,
      smul_apply, smul_eq_mul]
  have hMeanT :
      curveMean (I := I) g γT VT 1 =
        t * curveMean (I := I) g γI VI t := by
    rw [curveMean, curveMean, curveShape, curveShape, hGramT, hMixedT,
      Matrix.mul_smul, Matrix.trace_smul]
    simp only [smul_eq_mul]
  have hu_pos :
      0 < g.inner p (t • x) (t • x) := by
    have hinner :
        g.inner p (t • x) (t • x) =
          t * (t * g.inner p x x) := by
      rw [metric_smul_left (I := I) g p t x (t • x),
        metric_smul_right (I := I) g p t x x]
    rw [hinner]
    exact mul_pos ht (mul_pos ht hx_pos)
  have hvT : LinearIndependent Real fun i => t • v i := by
    let ut : Realˣ := Units.mk0 t ht.ne'
    have hunit := hv.units_smul (fun _ => ut)
    change LinearIndependent Real (fun i => (ut : Real) • v i) at hunit
    simpa only [ut, Units.val_mk0] using hunit
  have hperpT : ∀ i, g.inner p (t • x) (t • v i) = 0 := by
    intro i
    rw [metric_smul_left (I := I) g p t x (t • v i),
      metric_smul_right (I := I) g p t x (v i),
      hperp i, mul_zero, mul_zero]
  have hbranch :
      laplacian (I := I) (LeviCivita (I := I) g) g
          (branchRadius (I := I) g B) (γT 1)
        =
          curveMean (I := I) g γT VT 1 /
            Real.sqrt (g.inner p (t • x) (t • x)) := by
    simpa only [γT, VT] using
      branchLap_eq_mean (I := I) g hEnorm B
        (show TangentSpace I p from t • x)
        (fun i => show TangentSpace I p from t • v i)
        hsrc hu_pos hvT hperpT hcard
  have hend : γR t = γT 1 := by
    dsimp only [γR, γT]
    change expMap (I := I) g p
        (show TangentSpace I p from t • x) =
      intrinsicGeodesic (I := I) g hEnorm p
        (show TangentSpace I p from t • x) 1
    exact (congrFun (expMap_eq_expMapIntrinsic (I := I) g hEnorm p) (t • x)).trans
      (expMapIntrinsic_def (I := I) g hEnorm p
        (show TangentSpace I p from t • x))
  have hinnerT :
      g.inner p (t • x) (t • x) =
        t ^ 2 * g.inner p x x := by
    rw [metric_smul_left (I := I) g p t x (t • x),
      metric_smul_right (I := I) g p t x x]
    ring
  have hsqrt :
      Real.sqrt (g.inner p (t • x) (t • x)) =
        t * Real.sqrt (g.inner p x x) := by
    rw [hinnerT, Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq_eq_abs, abs_of_pos ht]
  change
    laplacian (I := I) (LeviCivita (I := I) g) g
        (branchRadius (I := I) g B) (γR t) =
      curveMean (I := I) g γR VR t /
        Real.sqrt (g.inner p x x)
  rw [hend, hbranch, hMeanT, ← hMeanRI, hsqrt]
  field_simp [ht.ne', (Real.sqrt_pos.2 hx_pos).ne']

end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Laplacian/Radial.lean ======
