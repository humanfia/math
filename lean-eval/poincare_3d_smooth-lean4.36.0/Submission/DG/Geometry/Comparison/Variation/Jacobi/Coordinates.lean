-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/Existence/SecondOrderLinear.lean, DifferentialGeometry/Geometry/Metric/Coordinates/FiberExpansion.lean, DifferentialGeometry/Geometry/Comparison/Variation/Jacobi/Coordinates.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev
import Submission.DG.Analysis.ODE.Existence.GlobalLipschitzAffine
import Submission.DG.Analysis.ODE.Gronwall.SecondOrder
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Submission.DG.Geometry.Metric.Basic
import Submission.DG.Geometry.Comparison.Variation.Jacobi.Basic
import Submission.DG.Geometry.Comparison.Variation.FirstVariation.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/Existence/SecondOrderLinear.lean ======
section


open Set WithLp
open scoped NNReal

namespace DifferentialGeometry.Analysis.ODE

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem forward_ode2_of_bound
    {A : ℝ → F →L[ℝ] F} {T : ℝ} (hT : 0 < T)
    (hAcont : ∀ x : F, ContinuousOn (fun t => A t x) (Icc (0 : ℝ) T))
    {M : ℝ} (hAbd : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖ ≤ M)
    (y₀ v₀ : F) :
    ∃ y v : ℝ → F, y 0 = y₀ ∧ v 0 = v₀ ∧
      ContinuousOn y (Icc (0 : ℝ) T) ∧ ContinuousOn v (Icc (0 : ℝ) T) ∧
      (∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt y (v t) (Ici (0 : ℝ)) t) ∧
      (∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt v (A t (y t)) (Ici (0 : ℝ)) t) := by
  classical
  have hM0 : 0 ≤ max 1 M := le_trans zero_le_one (le_max_left 1 M)
  set K : ℝ≥0 := ⟨max 1 M, hM0⟩ with hK_def
  have hAbd' : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖ ≤ (K : ℝ) :=
    fun t ht => le_trans (hAbd t ht) (le_max_right 1 M)
  set f : ℝ → WithLp 2 (F × F) → WithLp 2 (F × F) :=
    fun t z => toLp 2 (z.snd, A t z.fst) with hf_def
  have hf_fst : ∀ t z, (f t z).fst = z.snd := fun _ _ => rfl
  have hf_snd : ∀ t z, (f t z).snd = A t z.fst := fun _ _ => rfl
  have hlip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith K (f t) := by
    intro t ht
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub_fst : (f t z - f t w).fst = z.snd - w.snd := by
      simp [hf_def]
    have hsub_snd : (f t z - f t w).snd = A t (z.fst - w.fst) := by
      simp [hf_def]
    have hzw_fst : (z - w).fst = z.fst - w.fst := rfl
    have hzw_snd : (z - w).snd = z.snd - w.snd := rfl
    have hsq : ‖f t z - f t w‖ ^ 2 ≤ ((K : ℝ) * ‖z - w‖) ^ 2 := by
      rw [prod_norm_sq_eq_of_L2, hsub_fst, hsub_snd, mul_pow,
        prod_norm_sq_eq_of_L2, hzw_fst, hzw_snd, mul_add]
      have h1 : ‖z.snd - w.snd‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖z.snd - w.snd‖ ^ 2 := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := le_max_left 1 M
        have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
        exact le_mul_of_one_le_left (sq_nonneg _) hK2
      have h2 : ‖A t (z.fst - w.fst)‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖z.fst - w.fst‖ ^ 2 := by
        have := (A t).le_opNorm (z.fst - w.fst)
        have hAt : ‖A t (z.fst - w.fst)‖ ≤ (K : ℝ) * ‖z.fst - w.fst‖ :=
          le_trans this (mul_le_mul_of_nonneg_right (hAbd' t ht) (norm_nonneg _))
        nlinarith [norm_nonneg (A t (z.fst - w.fst)),
          mul_nonneg (K.coe_nonneg) (norm_nonneg (z.fst - w.fst))]
      linarith
    have hnn : 0 ≤ (K : ℝ) * ‖z - w‖ := mul_nonneg K.coe_nonneg (norm_nonneg _)
    calc ‖f t z - f t w‖
        = Real.sqrt (‖f t z - f t w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (((K : ℝ) * ‖z - w‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (K : ℝ) * ‖z - w‖ := Real.sqrt_sq hnn
  have hcont : ∀ z : WithLp 2 (F × F),
      ContinuousOn (fun t => f t z) (Icc (0 : ℝ) T) := by
    intro z
    have hpair : ContinuousOn (fun t => ((z.snd, A t z.fst) : F × F))
        (Icc (0 : ℝ) T) := continuousOn_const.prodMk (hAcont z.fst)
    exact ((prodContinuousLinearEquiv 2 ℝ F F).symm.continuous.comp_continuousOn
      hpair)
  have haff : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : WithLp 2 (F × F),
      ‖f t z‖ ≤ 0 + (K : ℝ) * ‖z‖ := by
    intro t ht z
    have h0 : f t 0 = 0 := by
      simp [hf_def]
    have := (hlip t ht).dist_le_mul z 0
    rw [dist_eq_norm, dist_eq_norm, h0, sub_zero, sub_zero] at this
    linarith
  obtain ⟨γ, hγ0, hγcont, hγderiv⟩ :=
    forward_solution_of_lipschitzWith_affineBound (f := f) hT (le_refl 0)
      hlip hcont haff (toLp 2 (y₀, v₀))
  refine ⟨fun t => (γ t).fst, fun t => (γ t).snd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (γ 0).fst = y₀
    rw [hγ0]; rfl
  · change (γ 0).snd = v₀
    rw [hγ0]; rfl
  · exact ((ContinuousLinearMap.fst ℝ F F).comp
      (prodContinuousLinearEquiv 2 ℝ F F).toContinuousLinearMap)
      |>.continuous.comp_continuousOn hγcont
  · exact ((ContinuousLinearMap.snd ℝ F F).comp
      (prodContinuousLinearEquiv 2 ℝ F F).toContinuousLinearMap)
      |>.continuous.comp_continuousOn hγcont
  · intro t ht
    have h := ((ContinuousLinearMap.fst ℝ F F).comp
        (prodContinuousLinearEquiv 2 ℝ F F).toContinuousLinearMap)
      |>.hasFDerivAt.comp_hasDerivWithinAt t (hγderiv t ht)
    exact (h.congr_deriv (hf_fst t (γ t))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl) rfl
  · intro t ht
    have h := ((ContinuousLinearMap.snd ℝ F F).comp
        (prodContinuousLinearEquiv 2 ℝ F F).toContinuousLinearMap)
      |>.hasFDerivAt.comp_hasDerivWithinAt t (hγderiv t ht)
    exact (h.congr_deriv (hf_snd t (γ t))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl) rfl

theorem ode2_pi_zero
    {ι : Type*} [Fintype ι]
    {y v w : ℝ → ι → ℝ} {b C : ℝ} (hC : 0 ≤ C)
    (hcy : ∀ i, ContinuousOn (fun t => y t i) (Icc (0 : ℝ) b))
    (hcv : ∀ i, ContinuousOn (fun t => v t i) (Icc (0 : ℝ) b))
    (hdy : ∀ t ∈ Ico (0 : ℝ) b, ∀ i,
      HasDerivWithinAt (fun s => y s i) (v t i) (Ici t) t)
    (hdv : ∀ t ∈ Ico (0 : ℝ) b, ∀ i,
      HasDerivWithinAt (fun s => v s i) (w t i) (Ici t) t)
    (hbound : ∀ t ∈ Ico (0 : ℝ) b, ∀ i, |w t i| ≤ C * ∑ j, |y t j|)
    (h0 : ∀ i, y 0 i = 0) (h0' : ∀ i, v 0 i = 0) :
    ∀ t ∈ Icc (0 : ℝ) b, ∀ i, y t i = 0 := by
  classical
  set n : ℕ := Fintype.card ι with hn
  set K : ℝ := C * n with hKdef
  have hKnn : 0 ≤ K := mul_nonneg hC (Nat.cast_nonneg n)
  set L : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm with hL
  set Y : ℝ → EuclideanSpace ℝ ι := fun t => L (y t) with hYdef
  set V : ℝ → EuclideanSpace ℝ ι := fun t => L (v t) with hVdef
  set W : ℝ → EuclideanSpace ℝ ι := fun t => L (w t) with hWdef
  have happly : ∀ (u : ι → ℝ) (i : ι), (L u : EuclideanSpace ℝ ι) i = u i :=
    fun _ _ => rfl
  have hcY : ContinuousOn Y (Icc (0 : ℝ) b) :=
    L.continuous.comp_continuousOn (continuousOn_pi.mpr hcy)
  have hcV : ContinuousOn V (Icc (0 : ℝ) b) :=
    L.continuous.comp_continuousOn (continuousOn_pi.mpr hcv)
  have hdY : ∀ t ∈ Ico (0 : ℝ) b, HasDerivWithinAt Y (V t) (Ici t) t := by
    intro t ht
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_pi.mpr (hdy t ht))
  have hdV : ∀ t ∈ Ico (0 : ℝ) b, HasDerivWithinAt V (W t) (Ici t) t := by
    intro t ht
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_pi.mpr (hdv t ht))
  have hWnorm : ∀ t, ‖W t‖ ^ 2 = ∑ i, (w t i) ^ 2 := by
    intro t
    rw [hWdef, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [happly, Real.norm_eq_abs, sq_abs]
  have hYnorm : ∀ t, ‖Y t‖ ^ 2 = ∑ i, (y t i) ^ 2 := by
    intro t
    rw [hYdef, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [happly, Real.norm_eq_abs, sq_abs]
  have hWle : ∀ t ∈ Ico (0 : ℝ) b, ‖W t‖ ≤ K * ‖Y t‖ + 0 := by
    intro t ht
    rw [add_zero]
    have habs : ∀ j, |y t j| ^ 2 = (y t j) ^ 2 := fun j => sq_abs _
    have hsum_sq : (∑ j, |y t j|) ^ 2 ≤ (n : ℝ) * ∑ j, (y t j) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset ι)) (f := fun j => |y t j|)
      simpa [hn, habs] using this
    have hterm : ∀ i, (w t i) ^ 2 ≤ C ^ 2 * (∑ j, |y t j|) ^ 2 := by
      intro i
      have h1 := hbound t ht i
      have h2 : (0 : ℝ) ≤ C * ∑ j, |y t j| :=
        mul_nonneg hC (Finset.sum_nonneg fun j _ => abs_nonneg _)
      calc (w t i) ^ 2 = |w t i| ^ 2 := (sq_abs _).symm
        _ ≤ (C * ∑ j, |y t j|) ^ 2 := by
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = C ^ 2 * (∑ j, |y t j|) ^ 2 := by ring
    have hsq : ‖W t‖ ^ 2 ≤ (K * ‖Y t‖) ^ 2 := by
      rw [hWnorm]
      have hsumw : ∑ i, (w t i) ^ 2 ≤ (n : ℝ) * (C ^ 2 * (∑ j, |y t j|) ^ 2) := by
        calc ∑ i, (w t i) ^ 2
            ≤ ∑ _i : ι, C ^ 2 * (∑ j, |y t j|) ^ 2 :=
              Finset.sum_le_sum fun i _ => hterm i
          _ = (n : ℝ) * (C ^ 2 * (∑ j, |y t j|) ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]
      calc ∑ i, (w t i) ^ 2
          ≤ (n : ℝ) * (C ^ 2 * (∑ j, |y t j|) ^ 2) := hsumw
        _ ≤ (n : ℝ) * (C ^ 2 * ((n : ℝ) * ∑ j, (y t j) ^ 2)) := by
            have hC2 : (0 : ℝ) ≤ C ^ 2 := sq_nonneg _
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsum_sq hC2) hn0
        _ = (K * ‖Y t‖) ^ 2 := by
            rw [mul_pow, hYnorm t, hKdef]; ring
    have hnn : 0 ≤ K * ‖Y t‖ := mul_nonneg hKnn (norm_nonneg _)
    calc ‖W t‖ = Real.sqrt (‖W t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((K * ‖Y t‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = K * ‖Y t‖ := Real.sqrt_sq hnn
  have hY0 : ‖Y 0‖ ≤ 0 := by
    have hy0 : y 0 = 0 := funext h0
    have hz : Y 0 = 0 := by
      change L (y 0) = 0
      rw [hy0, map_zero]
    rw [hz, norm_zero]
  have hV0 : ‖V 0‖ ≤ 0 := by
    have hv0 : v 0 = 0 := funext h0'
    have hz : V 0 = 0 := by
      change L (v 0) = 0
      rw [hv0, map_zero]
    rw [hz, norm_zero]
  have hg := norm_le_gronwall_secondOrder (Y := Y) (Y' := V) (Y'' := W)
    hKnn le_rfl hcY hcV hdY hdV hWle hY0 hV0
  have hzero : ∀ x : ℝ, gronwallBound 0 (max K 1) 0 x = 0 := by
    intro x
    have h := gronwallBound_zero_mul_eps (K := max K 1) (eps := (1 : ℝ))
      (a := (0 : ℝ)) (x := x)
    simpa using h
  intro t ht i
  have hYt : Y t = 0 := by
    have h1 := hg t ht
    rw [hzero t] at h1
    exact norm_le_zero_iff.mp h1
  have : y t i = (Y t) i := (happly (y t) i).symm
  rw [this, hYt]
  rfl

end DifferentialGeometry.Analysis.ODE
end
-- ====== end DifferentialGeometry/Analysis/ODE/Existence/SecondOrderLinear.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Coordinates/FiberExpansion.lean ======
section


open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem gON_expand (g : SmoothRiemannianMetric I M) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (e : ι → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (TangentSpace I x))
    (v : TangentSpace I x) :
    v = ∑ i, g.inner x (e i) v • e i := by
  classical
  let cd : InnerProductSpace.Core ℝ (TangentSpace I x) :=
    g.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun w : TangentSpace I x => cd.inner w w) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hbnd : Bornology.IsVonNBounded ℝ {w : TangentSpace I x |
      RCLike.re (cd.inner w w) < 1} :=
    g.toRiemannianMetric.isVonNBounded x
  let nag : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  have hinner_eq : ∀ u w : TangentSpace I x,
      (inner ℝ u w : ℝ) = g.inner x u w := fun _ _ => rfl
  have hon : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner_eq (e i) (e j)]
    exact hON i j
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range e) := by
    have hb := (basisOfOrthonormalOfCardEqFinrank hon hcard).span_eq
    rw [coe_basisOfOrthonormalOfCardEqFinrank] at hb
    exact hb.ge
  set ob : OrthonormalBasis ι ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk hon hsp with hob
  have hcoe : ∀ i, ob i = e i := fun i => by
    rw [hob, OrthonormalBasis.coe_mk]
  have hrepr : ∑ i, (inner ℝ (ob i) v : ℝ) • ob i = v :=
    OrthonormalBasis.sum_repr' ob v
  calc v = ∑ i, (inner ℝ (ob i) v : ℝ) • ob i := hrepr.symm
    _ = ∑ i, g.inner x (e i) v • e i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcoe i, hinner_eq (e i) v]

end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Metric/Coordinates/FiberExpansion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/Jacobi/Coordinates.lean ======
section


open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

open Set Function Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem parInner_deriv
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (Fi Y : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hFdiff : DifferentiableAt ℝ (chartRepAt (I := I) γ Fi t) t)
    (hYdiff : DifferentiableAt ℝ (chartRepAt (I := I) γ Y t) t)
    (hFpar : covDerivAlong (I := I) g γ Fi t = 0) :
    HasDerivAt (fun s : ℝ => g.inner (γ s) (Fi s) (Y s))
      (g.inner (γ t) (Fi t) (covDerivAlong (I := I) g γ Y t)) t := by
  have h := inner_deriv_at (I := I) hn g γ Fi Y t hγ hFdiff hYdiff
  rw [hFpar] at h
  simpa using h

omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem parInner_d2
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (Fi Y : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hFdiff : DifferentiableAt ℝ (chartRepAt (I := I) γ Fi t) t)
    (hDYdiff : DifferentiableAt ℝ
      (chartRepAt (I := I) γ
        (fun s : ℝ => covDerivAlong (I := I) g γ Y s) t) t)
    (hFpar : covDerivAlong (I := I) g γ Fi t = 0)
    (hY : IsJacobiAt (I := I) g γ Y t) :
    HasDerivAt
      (fun s : ℝ => g.inner (γ s) (Fi s) (covDerivAlong (I := I) g γ Y s))
      (- g.inner (γ t) (Fi t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
            (γ t))
          (Y t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)))
      t := by
  have h := parInner_deriv (I := I) hn g γ Fi
    (fun s : ℝ => covDerivAlong (I := I) g γ Y s) t hγ hFdiff hDYdiff hFpar
  rw [jacobi_d2_eq (I := I) g γ Y hY] at h
  simpa using h

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem parInner_curv_expand
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (t : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : ι → ∀ s : ℝ, TangentSpace I (γ s)) (Y : ∀ s : ℝ, TangentSpace I (γ s))
    (hON : ∀ i j, g.inner (γ t) (F i t) (F j t) = if i = j then (1 : ℝ) else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (TangentSpace I (γ t)))
    (i : ι) :
    g.inner (γ t) (F i t)
      ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
          (γ t))
        (Y t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t))
    = ∑ j, g.inner (γ t) (F j t) (Y t) *
        g.inner (γ t) (F i t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
              (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
              (γ t))
            (F j t) (curveVelocity (I := I) γ t)
            (curveVelocity (I := I) γ t)) := by
  classical
  have hexp := gON_expand (I := I) g (γ t) (fun j => F j t) hON hcard (Y t)
  conv_lhs => rw [hexp]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem jacobi_unique
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) {b : ℝ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : ι → ∀ s : ℝ, TangentSpace I (γ s))
    (Y₁ Y₂ : ∀ s : ℝ, TangentSpace I (γ s))
    {C : ℝ} (hC : 0 ≤ C)
    (hγ : ∀ t ∈ Icc (0 : ℝ) b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hFdiff : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (F i) t) t)
    (hFpar : ∀ i, ∀ t ∈ Icc (0 : ℝ) b,
      covDerivAlong (I := I) g γ (F i) t = 0)
    (hON : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      g.inner (γ t) (F i t) (F j t) = if i = j then (1 : ℝ) else 0)
    (hcard : ∀ t ∈ Icc (0 : ℝ) b,
      Fintype.card ι = Module.finrank ℝ (TangentSpace I (γ t)))
    (hY₁diff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ (chartRepAt (I := I) γ Y₁ t) t)
    (hY₂diff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ (chartRepAt (I := I) γ Y₂ t) t)
    (hDY₁diff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ (chartRepAt (I := I) γ
        (fun s : ℝ => covDerivAlong (I := I) g γ Y₁ s) t) t)
    (hDY₂diff : ∀ t ∈ Icc (0 : ℝ) b,
      DifferentiableAt ℝ (chartRepAt (I := I) γ
        (fun s : ℝ => covDerivAlong (I := I) g γ Y₂ s) t) t)
    (hJ₁ : ∀ t ∈ Icc (0 : ℝ) b, IsJacobiAt (I := I) g γ Y₁ t)
    (hJ₂ : ∀ t ∈ Icc (0 : ℝ) b, IsJacobiAt (I := I) g γ Y₂ t)
    (hCbound : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      |g.inner (γ t) (F i t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
            (γ t))
          (F j t) (curveVelocity (I := I) γ t)
          (curveVelocity (I := I) γ t))| ≤ C)
    (hb : (0 : ℝ) ≤ b)
    (h0 : Y₁ 0 = Y₂ 0)
    (h0' : covDerivAlong (I := I) g γ Y₁ 0 = covDerivAlong (I := I) g γ Y₂ 0) :
    ∀ t ∈ Icc (0 : ℝ) b, Y₁ t = Y₂ t := by
  classical
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb⟩
  have hzero := DifferentialGeometry.Analysis.ODE.ode2_pi_zero
    (y := fun t i => g.inner (γ t) (F i t) (Y₁ t) - g.inner (γ t) (F i t) (Y₂ t))
    (v := fun t i =>
      g.inner (γ t) (F i t) (covDerivAlong (I := I) g γ Y₁ t)
        - g.inner (γ t) (F i t) (covDerivAlong (I := I) g γ Y₂ t))
    (w := fun t i =>
      (- g.inner (γ t) (F i t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
              (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
              (γ t))
            (Y₁ t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)))
        - (- g.inner (γ t) (F i t)
            ((DifferentialGeometry.Geometry.Curvature.riemannOp
                (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
                (γ t))
              (Y₂ t) (curveVelocity (I := I) γ t)
              (curveVelocity (I := I) γ t))))
    (b := b) (C := C) hC
    (fun i => fun t ht =>
      (((parInner_deriv (I := I) hn g γ (F i) Y₁ t (hγ t ht) (hFdiff i t ht)
          (hY₁diff t ht) (hFpar i t ht)).sub
        (parInner_deriv (I := I) hn g γ (F i) Y₂ t (hγ t ht) (hFdiff i t ht)
          (hY₂diff t ht) (hFpar i t ht))).continuousAt).continuousWithinAt)
    (fun i => fun t ht =>
      (((parInner_d2 (I := I) hn g γ (F i) Y₁ t (hγ t ht) (hFdiff i t ht)
          (hDY₁diff t ht) (hFpar i t ht) (hJ₁ t ht)).sub
        (parInner_d2 (I := I) hn g γ (F i) Y₂ t (hγ t ht) (hFdiff i t ht)
          (hDY₂diff t ht) (hFpar i t ht) (hJ₂ t ht))).continuousAt).continuousWithinAt)
    (fun t ht i => by
      have hIcc : t ∈ Icc (0 : ℝ) b := ⟨ht.1, le_of_lt ht.2⟩
      exact ((parInner_deriv (I := I) hn g γ (F i) Y₁ t (hγ t hIcc)
          (hFdiff i t hIcc) (hY₁diff t hIcc) (hFpar i t hIcc)).sub
        (parInner_deriv (I := I) hn g γ (F i) Y₂ t (hγ t hIcc)
          (hFdiff i t hIcc) (hY₂diff t hIcc)
          (hFpar i t hIcc))).hasDerivWithinAt)
    (fun t ht i => by
      have hIcc : t ∈ Icc (0 : ℝ) b := ⟨ht.1, le_of_lt ht.2⟩
      exact ((parInner_d2 (I := I) hn g γ (F i) Y₁ t (hγ t hIcc)
          (hFdiff i t hIcc) (hDY₁diff t hIcc) (hFpar i t hIcc)
          (hJ₁ t hIcc)).sub
        (parInner_d2 (I := I) hn g γ (F i) Y₂ t (hγ t hIcc)
          (hFdiff i t hIcc) (hDY₂diff t hIcc) (hFpar i t hIcc)
          (hJ₂ t hIcc))).hasDerivWithinAt)
    (fun t ht i => by
      have hIcc : t ∈ Icc (0 : ℝ) b := ⟨ht.1, le_of_lt ht.2⟩
      have hexp₁ := parInner_curv_expand (I := I) g γ t F Y₁
        (hON t hIcc) (hcard t hIcc) i
      have hexp₂ := parInner_curv_expand (I := I) g γ t F Y₂
        (hON t hIcc) (hcard t hIcc) i
      have hw :
          (- g.inner (γ t) (F i t)
              ((DifferentialGeometry.Geometry.Curvature.riemannOp
                  (DifferentialGeometry.Geometry.Connection.LeviCivita
                    (I := I) g) (γ t))
                (Y₁ t) (curveVelocity (I := I) γ t)
                (curveVelocity (I := I) γ t)))
            - (- g.inner (γ t) (F i t)
                ((DifferentialGeometry.Geometry.Curvature.riemannOp
                    (DifferentialGeometry.Geometry.Connection.LeviCivita
                      (I := I) g) (γ t))
                  (Y₂ t) (curveVelocity (I := I) γ t)
                  (curveVelocity (I := I) γ t)))
          = ∑ j, (g.inner (γ t) (F j t) (Y₂ t)
                - g.inner (γ t) (F j t) (Y₁ t))
              * g.inner (γ t) (F i t)
                ((DifferentialGeometry.Geometry.Curvature.riemannOp
                    (DifferentialGeometry.Geometry.Connection.LeviCivita
                      (I := I) g) (γ t))
                  (F j t) (curveVelocity (I := I) γ t)
                  (curveVelocity (I := I) γ t)) := by
        rw [neg_sub_neg, hexp₁, hexp₂, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hw]
      calc |∑ j, (g.inner (γ t) (F j t) (Y₂ t)
                - g.inner (γ t) (F j t) (Y₁ t))
              * g.inner (γ t) (F i t)
                ((DifferentialGeometry.Geometry.Curvature.riemannOp
                    (DifferentialGeometry.Geometry.Connection.LeviCivita
                      (I := I) g) (γ t))
                  (F j t) (curveVelocity (I := I) γ t)
                  (curveVelocity (I := I) γ t))|
          ≤ ∑ j, |(g.inner (γ t) (F j t) (Y₂ t)
                - g.inner (γ t) (F j t) (Y₁ t))
              * g.inner (γ t) (F i t)
                ((DifferentialGeometry.Geometry.Curvature.riemannOp
                    (DifferentialGeometry.Geometry.Connection.LeviCivita
                      (I := I) g) (γ t))
                  (F j t) (curveVelocity (I := I) γ t)
                  (curveVelocity (I := I) γ t))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |g.inner (γ t) (F j t) (Y₂ t)
                - g.inner (γ t) (F j t) (Y₁ t)| * C := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hCbound t hIcc i j) (abs_nonneg _)
        _ = C * ∑ j, |g.inner (γ t) (F j t) (Y₁ t)
                - g.inner (γ t) (F j t) (Y₂ t)| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_sub_comm]; ring)
    (fun i => by rw [h0, sub_self])
    (fun i => by rw [h0', sub_self])
  intro t ht
  have hexp₁ := gON_expand (I := I) g (γ t) (fun j => F j t)
    (hON t ht) (hcard t ht) (Y₁ t)
  have hexp₂ := gON_expand (I := I) g (γ t) (fun j => F j t)
    (hON t ht) (hcard t ht) (Y₂ t)
  calc Y₁ t = ∑ j, g.inner (γ t) (F j t) (Y₁ t) • F j t := hexp₁
    _ = ∑ j, g.inner (γ t) (F j t) (Y₂ t) • F j t := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hz := hzero t ht j
        have : g.inner (γ t) (F j t) (Y₁ t) = g.inner (γ t) (F j t) (Y₂ t) :=
          sub_eq_zero.mp hz
        rw [this]
    _ = Y₂ t := hexp₂.symm

end Variation
end Riemannian
end Geometry
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/Jacobi/Coordinates.lean ======
