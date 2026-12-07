-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/MatrixRiccati.lean, DifferentialGeometry/Geometry/Comparison/Variation/Jacobi/Shape.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Submission.DG.Geometry.Comparison.Variation.Jacobi.Gram

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/MatrixRiccati.lean ======
section


noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace DifferentialGeometry
namespace Analysis

variable {n : Type*} [DecidableEq n]

omit [DecidableEq n] in
theorem hasDerivAt_matrix
    [Finite n]
    (A : ℝ → Matrix n n ℝ) (A' : Matrix n n ℝ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t) :
    HasDerivAt A A' t := by
  let : Fintype n := Fintype.ofFinite n
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hA i j

variable [Fintype n]

omit [DecidableEq n] in
theorem hasDerivAt_trace
    (A : ℝ → Matrix n n ℝ) (A' : Matrix n n ℝ) (t : ℝ)
    (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s => trace (A s)) (trace A') t := by
  simpa only [trace, Matrix.diag_apply] using
    (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) i)

theorem hasDerivAt_inv_mul
    (G B : ℝ → Matrix n n ℝ) (G' B' : Matrix n n ℝ) (t : ℝ)
    (hG : HasDerivAt G G' t) (hB : HasDerivAt B B' t)
    (hunit : IsUnit (G t)) :
    HasDerivAt (fun s => (G s)⁻¹ * B s)
      (-((G t)⁻¹ * G' * (G t)⁻¹) * B t + (G t)⁻¹ * B') t := by
  obtain ⟨u, hu⟩ := hunit
  have hinvF :
      HasFDerivAt (Ring.inverse : Matrix n n ℝ → Matrix n n ℝ)
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ)
          (↑u⁻¹ : Matrix n n ℝ) (↑u⁻¹ : Matrix n n ℝ)) (G t) := by
    rw [← hu]
    exact hasFDerivAt_ringInverse u
  have hinv :
      HasDerivAt (fun s => Ring.inverse (G s))
        (-((G t)⁻¹ * G' * (G t)⁻¹)) t := by
    simpa [Function.comp_def, hu, ContinuousLinearMap.mulLeftRight_apply,
      Matrix.nonsing_inv_eq_ringInverse] using! hinvF.comp_hasDerivAt t hG
  simpa [Matrix.nonsing_inv_eq_ringInverse, Matrix.mul_assoc] using! hinv.mul hB

theorem trace_inv_mul_conj
    (G A : Matrix n n ℝ) (hdet : IsUnit G.det) :
    trace (G⁻¹ * (A * G)) = trace A := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    Matrix.mul_nonsing_inv G hdet, Matrix.one_mul]

theorem trace_sq_le_mul
    (A : Matrix n n ℝ) (hA : A.IsSymm) :
    (trace A) ^ 2 ≤ (Fintype.card n : ℝ) * trace (A ^ 2) := by
  have hdiag :
      (∑ i : n, A i i) ^ 2 ≤
        (Fintype.card n : ℝ) * ∑ i : n, (A i i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (α := ℝ)
      (s := (Finset.univ : Finset n)) (f := fun i => A i i)
    simpa [Finset.card_univ] using h
  have hrow (i : n) : (A i i) ^ 2 ≤ ∑ j : n, (A i j) ^ 2 := by
    exact Finset.single_le_sum (fun j _ => sq_nonneg (A i j)) (Finset.mem_univ i)
  have hsum : ∑ i : n, (A i i) ^ 2 ≤ ∑ i : n, ∑ j : n, (A i j) ^ 2 :=
    Finset.sum_le_sum fun i _ => hrow i
  have hcard : (0 : ℝ) ≤ Fintype.card n := by positivity
  have htraceSq : trace (A ^ 2) = ∑ i : n, ∑ j : n, (A i j) ^ 2 := by
    simp only [trace, Matrix.diag_apply, pow_two, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hA.apply i j]
  rw [trace, htraceSq]
  exact hdiag.trans (mul_le_mul_of_nonneg_left hsum hcard)

theorem trace_sq_eq_iff
    [Nonempty n] (A : Matrix n n ℝ) (hA : A.IsSymm) :
    (trace A) ^ 2 = (Fintype.card n : ℝ) * trace (A ^ 2) ↔
      A = (trace A / (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ) := by
  let N : ℝ := Fintype.card n
  have hNpos : 0 < N := by positivity
  have hdiag :
      (∑ i : n, A i i) ^ 2 ≤ N * ∑ i : n, (A i i) ^ 2 := by
    simpa [N, Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (α := ℝ)
        (s := (Finset.univ : Finset n)) (f := fun i => A i i))
  have hrow (i : n) : (A i i) ^ 2 ≤ ∑ j : n, (A i j) ^ 2 := by
    exact Finset.single_le_sum (fun j _ => sq_nonneg (A i j)) (Finset.mem_univ i)
  have hsum : ∑ i : n, (A i i) ^ 2 ≤ ∑ i : n, ∑ j : n, (A i j) ^ 2 :=
    Finset.sum_le_sum fun i _ => hrow i
  have htraceSq : trace (A ^ 2) = ∑ i : n, ∑ j : n, (A i j) ^ 2 := by
    simp only [trace, Matrix.diag_apply, pow_two, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hA.apply i j]
  constructor
  · intro heq
    have heq' :
        (∑ i : n, A i i) ^ 2 = N * ∑ i : n, ∑ j : n, (A i j) ^ 2 := by
      rw [htraceSq] at heq
      simpa only [trace, Matrix.diag_apply, N] using heq
    have hdiag_eq :
        (∑ i : n, A i i) ^ 2 = N * ∑ i : n, (A i i) ^ 2 := by
      apply le_antisymm hdiag
      calc
        N * ∑ i : n, (A i i) ^ 2 ≤ N * ∑ i : n, ∑ j : n, (A i j) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum hNpos.le
        _ = (∑ i : n, A i i) ^ 2 := heq'.symm
    have hsum_eq :
        ∑ i : n, (A i i) ^ 2 = ∑ i : n, ∑ j : n, (A i j) ^ 2 := by
      apply (mul_left_cancel₀ hNpos.ne')
      rw [← hdiag_eq, heq']
    have hrow_eq (i : n) : (A i i) ^ 2 = ∑ j : n, (A i j) ^ 2 :=
      (Finset.sum_eq_sum_iff_of_le fun i _ => hrow i).mp hsum_eq i (Finset.mem_univ i)
    let μ : ℝ := trace A / N
    have hvar : ∑ i : n, (A i i - μ) ^ 2 = 0 := by
      have hdiag_eq' : (trace A) ^ 2 = N * ∑ i : n, (A i i) ^ 2 := by
        simpa only [trace, Matrix.diag_apply] using hdiag_eq
      simp_rw [show ∀ i : n, (A i i - μ) ^ 2 =
          (A i i) ^ 2 - (2 * μ) * A i i + μ ^ 2 by intro i; ring]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [μ]
      rw [show ∑ i : n, A i i = trace A by rfl]
      field_simp
      nlinarith
    have hdiag_val (i : n) : A i i = μ := by
      have hi : (A i i - μ) ^ 2 = 0 := by
        simpa using congr_fun ((Fintype.sum_eq_zero_iff_of_nonneg
          (fun j => sq_nonneg (A j j - μ))).mp hvar) i
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
    have hoff (i j : n) (hij : i ≠ j) : A i j = 0 := by
      have hle : ∀ k ∈ (Finset.univ : Finset n),
          (if k = i then (A i i) ^ 2 else 0) ≤ (A i k) ^ 2 := by
        intro k _
        by_cases hki : k = i
        · subst k
          simp
        · simp [hki, sq_nonneg]
      have hpoint := (Finset.sum_eq_sum_iff_of_le hle).mp (by
        simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hrow_eq i) j
        (Finset.mem_univ j)
      have hsquare : (A i j) ^ 2 = 0 := by simpa [hij.symm] using hpoint.symm
      exact sq_eq_zero_iff.mp hsquare
    ext i j
    by_cases hij : i = j
    · subst j
      simp [hdiag_val i, μ, N]
    · simp [hij, hoff i j hij]
  · intro hscalar
    rw [hscalar]
    simp only [Matrix.trace_smul, Matrix.trace_one, pow_two, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_eq_mul]
    field_simp [show (Fintype.card n : ℝ) ≠ 0 by positivity]

theorem hasDerivAt_riccati
    (G M : ℝ → Matrix n n ℝ) (Q : Matrix n n ℝ) (t : ℝ)
    (hG : HasDerivAt G ((2 : ℝ) • M t) t)
    (hM : HasDerivAt M (Q + M t * (G t)⁻¹ * M t) t)
    (hunit : IsUnit (G t)) :
    HasDerivAt (fun s => trace ((G s)⁻¹ * M s))
      (trace ((G t)⁻¹ * Q) - trace (((G t)⁻¹ * M t) ^ 2)) t := by
  have hprod := hasDerivAt_inv_mul G M ((2 : ℝ) • M t)
    (Q + M t * (G t)⁻¹ * M t) t hG hM hunit
  refine (hasDerivAt_trace _ _ t hprod).congr_deriv ?_
  simp only [Matrix.mul_smul, Matrix.trace_add, Matrix.mul_add, pow_two,
    smul_mul_assoc, neg_mul, Matrix.trace_neg, Matrix.trace_smul]
  simp only [Matrix.mul_assoc]
  simp only [smul_eq_mul]
  ring

end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/MatrixRiccati.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/Jacobi/Shape.lean ======
section



open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Matrix
open scoped Matrix Manifold ContDiff Topology Matrix.Norms.Operator

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def curveDerivGram (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    g.inner (γ t) (covDerivAlong (I := I) g γ (V i) t)
      (covDerivAlong (I := I) g γ (V j) t)

def curveCurvGram (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    g.inner (γ t)
      ((DifferentialGeometry.Geometry.Curvature.riemannOp
        (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g) (γ t))
        (V i t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t))
      (V j t)

def curveShape (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ) : Matrix ι ι ℝ :=
  (curveGram (I := I) g γ V t)⁻¹ * curveMixedGram (I := I) g γ V t

def curveMean (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ) : ℝ :=
  trace (curveShape (I := I) g γ V t)

omit [Fintype ι] [DecidableEq ι] in
omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem mixedDeriv_eq
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hJ : ∀ i, IsJacobiAt (I := I) g γ (V i) t) :
    curveMixedDeriv (I := I) g γ V t =
      -curveCurvGram (I := I) g γ V t + curveDerivGram (I := I) g γ V t := by
  ext i j
  rw [curveMixedDeriv, curveCurvGram, curveDerivGram]
  simp only [Matrix.of_apply, Matrix.neg_apply, Matrix.add_apply]
  rw [jacobi_d2_eq (I := I) g γ (V i) (hJ i)]
  simp only [map_neg]
  rfl

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [DecidableEq ι] in
theorem mixed_eq_gram_mul
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (a : Matrix ι ι ℝ)
    (hDV : ∀ i, covDerivAlong (I := I) g γ (V i) t =
      ∑ k, a i k • V k t)
    (hW : ∀ i j, jacobiWronskian g γ (V i) (V j) t = 0) :
    curveMixedGram (I := I) g γ V t =
      curveGram (I := I) g γ V t * aᵀ := by
  classical
  ext i j
  have hw := sub_eq_zero.mp (hW i j)
  simp only [curveMixedGram, curveGram, Matrix.of_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  rw [hw, hDV j, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem shape_eq_coeff
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (a : Matrix ι ι ℝ)
    (hDV : ∀ i, covDerivAlong (I := I) g γ (V i) t =
      ∑ k, a i k • V k t)
    (hLI : LinearIndependent ℝ fun i => V i t)
    (hW : ∀ i j, jacobiWronskian g γ (V i) (V j) t = 0) :
    curveShape (I := I) g γ V t = aᵀ := by
  have hdet : IsUnit (curveGram (I := I) g γ V t).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt (curveGram_det_pos (I := I) g γ V t hLI))
  rw [curveShape, mixed_eq_gram_mul (I := I) g γ V t a hDV hW]
  exact Matrix.nonsing_inv_mul_cancel_left _ _ hdet

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem derivGram_eq_proj
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (a : Matrix ι ι ℝ)
    (hDV : ∀ i, covDerivAlong (I := I) g γ (V i) t =
      ∑ k, a i k • V k t)
    (hLI : LinearIndependent ℝ fun i => V i t)
    (hW : ∀ i j, jacobiWronskian g γ (V i) (V j) t = 0) :
    curveDerivGram (I := I) g γ V t =
      curveMixedGram (I := I) g γ V t *
        (curveGram (I := I) g γ V t)⁻¹ *
          curveMixedGram (I := I) g γ V t := by
  classical
  let G := curveGram (I := I) g γ V t
  let Mx := curveMixedGram (I := I) g γ V t
  have hD : curveDerivGram (I := I) g γ V t = Mx * aᵀ := by
    ext i j
    simp only [curveDerivGram, Mx, curveMixedGram, Matrix.of_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    rw [hDV j, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    ring
  have hM : Mx = G * aᵀ :=
    mixed_eq_gram_mul (I := I) g γ V t a hDV hW
  have hdet : IsUnit G.det := by
    exact isUnit_iff_ne_zero.mpr
      (ne_of_gt (curveGram_det_pos (I := I) g γ V t hLI))
  calc
    curveDerivGram (I := I) g γ V t = Mx * aᵀ := hD
    _ = Mx * G⁻¹ * (G * aᵀ) := by
      symm
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left G aᵀ hdet]
    _ = Mx * G⁻¹ * Mx := by rw [hM]

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [DecidableEq ι] in
theorem exists_perp_coeff
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (Z : ι → TangentSpace I (γ t))
    (u : TangentSpace I (γ t))
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hu : 0 < g.inner (γ t) u u)
    (hVperp : ∀ i, g.inner (γ t) u (V i t) = 0)
    (hZperp : ∀ i, g.inner (γ t) u (Z i) = 0)
    (hLI : LinearIndependent ℝ fun i => V i t) :
    ∃ a : Matrix ι ι ℝ, ∀ i,
      Z i = ∑ k, a i k • V k t := by
  classical
  let φ : E →ₗ[ℝ] ℝ := (g.inner (γ t) u).toLinearMap
  let W : Submodule ℝ E := LinearMap.ker φ
  have hφu : 0 < φ u := hu
  have hφsurj : Function.Surjective φ := by
    intro c
    refine ⟨(c / φ u) • u, ?_⟩
    calc
      φ ((c / φ u) • u) = (c / φ u) • φ u := φ.map_smul (c / φ u) u
      _ = c := by
        rw [smul_eq_mul]
        exact div_mul_cancel₀ c hφu.ne'
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφsurj
  have hfrange : Module.finrank ℝ ↥(LinearMap.range φ) = 1 := by
    rw [hrange]
    simp
  have hfinrankW : Module.finrank ℝ ↥W = Module.finrank ℝ E - 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    rw [hfrange] at hsum
    have : Module.finrank ℝ ↥W = Module.finrank ℝ ↥(LinearMap.ker φ) := rfl
    rw [this]
    omega
  let vW : ι → W := fun i => ⟨V i t, hVperp i⟩
  let zW : ι → W := fun i => ⟨Z i, hZperp i⟩
  have hLIW : LinearIndependent ℝ vW := by
    apply LinearIndependent.of_comp W.subtype
    change LinearIndependent ℝ (fun i => V i t)
    exact hLI
  have hcardW : Fintype.card ι = Module.finrank ℝ W :=
    hcard.trans hfinrankW.symm
  have hspan : Submodule.span ℝ (Set.range vW) = ⊤ :=
    hLIW.span_eq_top_of_card_eq_finrank' hcardW
  let bW : Module.Basis ι ℝ W := Module.Basis.mk hLIW hspan.ge
  have hbW (i : ι) : bW i = vW i := by
    simp only [bW, Module.Basis.coe_mk]
  let a : Matrix ι ι ℝ := fun i k => bW.repr (zW i) k
  refine ⟨a, ?_⟩
  intro i
  have hsum := bW.sum_repr (zW i)
  have hco := congrArg (fun z : W => (z : E)) hsum
  symm at hco
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) (γ t)).injective
  simpa only [map_sum, map_smul, tangentSpaceModelContinuousLinearEquiv_apply,
    a, zW, vW, hbW, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hco

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [DecidableEq ι] in
theorem exists_deriv_coeff
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (u : TangentSpace I (γ t))
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hu : 0 < g.inner (γ t) u u)
    (hVperp : ∀ i, g.inner (γ t) u (V i t) = 0)
    (hDVperp : ∀ i,
      g.inner (γ t) u (covDerivAlong (I := I) g γ (V i) t) = 0)
    (hLI : LinearIndependent ℝ fun i => V i t) :
    ∃ a : Matrix ι ι ℝ, ∀ i,
      covDerivAlong (I := I) g γ (V i) t = ∑ k, a i k • V k t :=
  exists_perp_coeff (I := I) g γ V t
    (fun i => covDerivAlong (I := I) g γ (V i) t) u
    hcard hu hVperp hDVperp hLI

omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem hasDerivAt_mean
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hVdiff : ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hDVdiff : ∀ i,
      DifferentiableAt ℝ
        (chartRepAt (I := I) γ
          (fun s => covDerivAlong (I := I) g γ (V i) s) t) t)
    (hLI : LinearIndependent ℝ fun i => V i t)
    (hW : ∀ i j, jacobiWronskian g γ (V i) (V j) t = 0)
    (hJ : ∀ i, IsJacobiAt (I := I) g γ (V i) t)
    (hproj : curveDerivGram (I := I) g γ V t =
      curveMixedGram (I := I) g γ V t *
        (curveGram (I := I) g γ V t)⁻¹ *
          curveMixedGram (I := I) g γ V t) :
    HasDerivAt (curveMean (I := I) g γ V)
      (-trace ((curveGram (I := I) g γ V t)⁻¹ *
          curveCurvGram (I := I) g γ V t) -
        trace ((curveShape (I := I) g γ V t) ^ 2)) t := by
  have hGram :
      HasDerivAt (fun s => curveGram (I := I) g γ V s)
        ((2 : ℝ) • curveMixedGram (I := I) g γ V t) t := by
    refine (DifferentialGeometry.Analysis.hasDerivAt_matrix _ _ t fun i j =>
      hasDerivAt_gram (I := I) hn g γ V t hγ hVdiff i j).congr_deriv ?_
    exact gramDeriv_eq_two (I := I) g γ V t hW
  have hMixed :
      HasDerivAt (fun s => curveMixedGram (I := I) g γ V s)
        (-curveCurvGram (I := I) g γ V t +
          curveMixedGram (I := I) g γ V t *
            (curveGram (I := I) g γ V t)⁻¹ *
              curveMixedGram (I := I) g γ V t) t := by
    refine (DifferentialGeometry.Analysis.hasDerivAt_matrix _ _ t fun i j =>
      hasDerivAt_mixed (I := I) hn g γ V t hγ hVdiff hDVdiff i j).congr_deriv ?_
    rw [mixedDeriv_eq (I := I) g γ V t hJ, hproj]
  have hunit : IsUnit (curveGram (I := I) g γ V t) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr
      (ne_of_gt (curveGram_det_pos (I := I) g γ V t hLI))
  have hric := DifferentialGeometry.Analysis.hasDerivAt_riccati
    (fun s => curveGram (I := I) g γ V s)
    (fun s => curveMixedGram (I := I) g γ V s)
    (-curveCurvGram (I := I) g γ V t) t hGram hMixed hunit
  change HasDerivAt
    (fun s => ((curveGram (I := I) g γ V s)⁻¹ *
      curveMixedGram (I := I) g γ V s).trace)
    (-((curveGram (I := I) g γ V t)⁻¹ *
        curveCurvGram (I := I) g γ V t).trace -
      (((curveGram (I := I) g γ V t)⁻¹ *
        curveMixedGram (I := I) g γ V t) ^ 2).trace) t
  exact hric.congr_deriv (by rw [Matrix.mul_neg, Matrix.trace_neg])

omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem hasDerivAt_mean_perp
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (u : TangentSpace I (γ t))
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hu : 0 < g.inner (γ t) u u)
    (hVperp : ∀ i, g.inner (γ t) u (V i t) = 0)
    (hDVperp : ∀ i,
      g.inner (γ t) u (covDerivAlong (I := I) g γ (V i) t) = 0)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hVdiff : ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hDVdiff : ∀ i,
      DifferentiableAt ℝ
        (chartRepAt (I := I) γ
          (fun s => covDerivAlong (I := I) g γ (V i) s) t) t)
    (hLI : LinearIndependent ℝ fun i => V i t)
    (hW : ∀ i j, jacobiWronskian g γ (V i) (V j) t = 0)
    (hJ : ∀ i, IsJacobiAt (I := I) g γ (V i) t) :
    HasDerivAt (curveMean (I := I) g γ V)
      (-trace ((curveGram (I := I) g γ V t)⁻¹ *
          curveCurvGram (I := I) g γ V t) -
        trace ((curveShape (I := I) g γ V t) ^ 2)) t := by
  obtain ⟨a, hDV⟩ := exists_deriv_coeff (I := I) g γ V t u hcard hu
    hVperp hDVperp hLI
  have hproj := derivGram_eq_proj (I := I) g γ V t a hDV hLI hW
  exact hasDerivAt_mean (I := I) hn g γ V t hγ hVdiff hDVdiff hLI hW hJ hproj

end Variation
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/Jacobi/Shape.lean ======
