-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/IndexForm/Basic.lean, DifferentialGeometry/Geometry/Comparison/Variation/Jacobi/Orthogonality.lean, DifferentialGeometry/Geometry/Comparison/Variation/PerpendicularFrame/IndexForm.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Submission.DG.Analysis.Calculus.SmoothExtension.BoundaryDerivLimit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Directed
import Submission.DG.Geometry.Comparison.Variation.Jacobi.Basic
import Submission.DG.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import Submission.DG.Geometry.Comparison.Variation.Jacobi.Coordinates
import Submission.DG.Geometry.Comparison.Variation.PerpendicularFrame.Basic
import Submission.DG.Geometry.Comparison.Variation.SecondVariation.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/IndexForm/Basic.lean ======
section


set_option autoImplicit false

open Set intervalIntegral MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure IsJacobiFieldOn (R : ℝ → F →L[ℝ] F) (a b : ℝ) (y v : ℝ → F) : Prop where
  deriv_fst : ∀ t ∈ Icc a b, HasDerivWithinAt y (v t) (Icc a b) t
  deriv_snd : ∀ t ∈ Icc a b, HasDerivWithinAt v (-(R t) (y t)) (Icc a b) t

namespace IsJacobiFieldOn

variable {R : ℝ → F →L[ℝ] F} {a b : ℝ} {y v z w : ℝ → F}

theorem contOn_fst (h : IsJacobiFieldOn R a b y v) : ContinuousOn y (Icc a b) :=
  fun t ht => (h.deriv_fst t ht).continuousWithinAt

theorem contOn_snd (h : IsJacobiFieldOn R a b y v) : ContinuousOn v (Icc a b) :=
  fun t ht => (h.deriv_snd t ht).continuousWithinAt

theorem of_hasDerivAt_Ioo {R : ℝ → F →L[ℝ] F} {a b : ℝ} {y v : ℝ → F}
    (hy : ContinuousOn y (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hacc : ContinuousOn (fun t => -(R t) (y t)) (Icc a b))
    (hode : ∀ t ∈ Ioo a b,
      HasDerivAt y (v t) t ∧ HasDerivAt v (-(R t) (y t)) t) :
    IsJacobiFieldOn R a b y v := by
  exact ⟨fun t ht => Calculus.SmoothExtension.hasDerivWithinAt_Icc_of_hasDerivAt_Ioo
    hy hv (fun r hr => (hode r hr).1) ht,
    fun t ht => Calculus.SmoothExtension.hasDerivWithinAt_Icc_of_hasDerivAt_Ioo
      hv hacc (fun r hr => (hode r hr).2) ht⟩

end IsJacobiFieldOn

end Normed

section InnerProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def indexIntegrand (R : ℝ → F →L[ℝ] F) (y v z w : ℝ → F) (t : ℝ) : ℝ :=
  ⟪v t, w t⟫ - ⟪R t (y t), z t⟫

def indexForm (R : ℝ → F →L[ℝ] F) (a b : ℝ) (y v z w : ℝ → F) : ℝ :=
  ∫ t in a..b, indexIntegrand R y v z w t

theorem indexForm_def (R : ℝ → F →L[ℝ] F) (a b : ℝ) (y v z w : ℝ → F) :
    indexForm R a b y v z w = ∫ t in a..b, indexIntegrand R y v z w t := rfl

theorem indexIntegrand_symm {R : ℝ → F →L[ℝ] F}
    (hR : ∀ t, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (y v z w : ℝ → F) (t : ℝ) :
    indexIntegrand R y v z w t = indexIntegrand R z w y v t := by
  unfold indexIntegrand
  rw [real_inner_comm (v t) (w t), hR t (y t) (z t),
    real_inner_comm (y t) (R t (z t))]

theorem indexForm_symm {R : ℝ → F →L[ℝ] F}
    (hR : ∀ t, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (a b : ℝ) (y v z w : ℝ → F) :
    indexForm R a b y v z w = indexForm R a b z w y v :=
  intervalIntegral.integral_congr fun t _ => indexIntegrand_symm hR y v z w t

theorem contOn_indexIntegrand {R : ℝ → F →L[ℝ] F} {y v z w : ℝ → F} {s : Set ℝ}
    (hR : ContinuousOn R s) (hy : ContinuousOn y s) (hv : ContinuousOn v s)
    (hz : ContinuousOn z s) (hw : ContinuousOn w s) :
    ContinuousOn (indexIntegrand R y v z w) s :=
  (hv.inner hw).sub ((hR.clm_apply hy).inner hz)

theorem intInt_indexIntegrand {R : ℝ → F →L[ℝ] F} {y v z w : ℝ → F} {a b : ℝ}
    (hR : ContinuousOn R (uIcc a b)) (hy : ContinuousOn y (uIcc a b))
    (hv : ContinuousOn v (uIcc a b)) (hz : ContinuousOn z (uIcc a b))
    (hw : ContinuousOn w (uIcc a b)) :
    IntervalIntegrable (indexIntegrand R y v z w) volume a b :=
  (contOn_indexIntegrand hR hy hv hz hw).intervalIntegrable

theorem IsJacobiFieldOn.hasDerivAt_inner {R : ℝ → F →L[ℝ] F} {a b : ℝ}
    {y v z w : ℝ → F}
    (hy : IsJacobiFieldOn R a b y v)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (w t) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => (⟪v s, z s⟫ : ℝ)) (indexIntegrand R y v z w t) t := by
  have hmem : Icc a b ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hv : HasDerivAt v (-(R t) (y t)) t :=
    (hy.deriv_snd t (Ioo_subset_Icc_self ht)).hasDerivAt hmem
  have hzt : HasDerivAt z (w t) t :=
    (hz t (Ioo_subset_Icc_self ht)).hasDerivAt hmem
  have h := hv.inner ℝ hzt
  have hcalc : (⟪v t, w t⟫ : ℝ) + ⟪-(R t) (y t), z t⟫
      = indexIntegrand R y v z w t := by
    unfold indexIntegrand
    rw [inner_neg_left]
    ring
  rw [← hcalc]
  exact h

theorem IsJacobiFieldOn.indexForm_eq_sub {R : ℝ → F →L[ℝ] F} {a b : ℝ}
    {y v z w : ℝ → F}
    (hab : a ≤ b) (hR : ContinuousOn R (Icc a b))
    (hy : IsJacobiFieldOn R a b y v)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (w t) (Icc a b) t)
    (hw : ContinuousOn w (Icc a b)) :
    indexForm R a b y v z w = ⟪v b, z b⟫ - ⟪v a, z a⟫ := by
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hint : IntervalIntegrable (indexIntegrand R y v z w) volume a b := by
    refine intInt_indexIntegrand ?_ ?_ ?_ ?_ ?_ <;> rw [huIcc]
    exacts [hR, hy.contOn_fst, hy.contOn_snd, hzc, hw]
  have hcont : ContinuousOn (fun s => (⟪v s, z s⟫ : ℝ)) (Icc a b) :=
    hy.contOn_snd.inner hzc
  have hderiv : ∀ t ∈ Ioo a b,
      HasDerivWithinAt (fun s => (⟪v s, z s⟫ : ℝ))
        (indexIntegrand R y v z w t) (Ioi t) t :=
    fun t ht => (hy.hasDerivAt_inner hz ht).hasDerivWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont
    hderiv hint

theorem IsJacobiFieldOn.indexForm_self_zero {R : ℝ → F →L[ℝ] F} {a b : ℝ}
    {y v : ℝ → F}
    (hab : a ≤ b) (hR : ContinuousOn R (Icc a b))
    (hy : IsJacobiFieldOn R a b y v) (hya : y a = 0) (hyb : y b = 0) :
    indexForm R a b y v y v = 0 := by
  rw [hy.indexForm_eq_sub hab hR hy.deriv_fst hy.contOn_snd, hya, hyb]
  simp

theorem indexForm_add_adjacent {R : ℝ → F →L[ℝ] F} {a c b : ℝ}
    {y v z w : ℝ → F}
    (h₁ : IntervalIntegrable (indexIntegrand R y v z w) volume a c)
    (h₂ : IntervalIntegrable (indexIntegrand R y v z w) volume c b) :
    indexForm R a c y v z w + indexForm R c b y v z w
      = indexForm R a b y v z w :=
  intervalIntegral.integral_add_adjacent_intervals h₁ h₂

@[simp] theorem indexForm_same (R : ℝ → F →L[ℝ] F) (a : ℝ) (y v z w : ℝ → F) :
    indexForm R a a y v z w = 0 := intervalIntegral.integral_same

theorem indexIntegrand_add_smul {R : ℝ → F →L[ℝ] F}
    (hR : ∀ t, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (y v z w : ℝ → F) (c : ℝ) (t : ℝ) :
    indexIntegrand R (y + c • z) (v + c • w) (y + c • z) (v + c • w) t
      = indexIntegrand R y v y v t + 2 * c * indexIntegrand R y v z w t
        + c ^ 2 * indexIntegrand R z w z w t := by
  have hcross : (⟪R t (z t), y t⟫ : ℝ) = ⟪R t (y t), z t⟫ := by
    rw [hR t (z t) (y t), real_inner_comm (z t) (R t (y t))]
  simp only [indexIntegrand, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm (w t) (v t), hcross]
  ring

theorem indexForm_add_smul {R : ℝ → F →L[ℝ] F} {a b : ℝ} {y v z w : ℝ → F}
    (hR : ∀ t, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (hyy : IntervalIntegrable (indexIntegrand R y v y v) volume a b)
    (hyz : IntervalIntegrable (indexIntegrand R y v z w) volume a b)
    (hzz : IntervalIntegrable (indexIntegrand R z w z w) volume a b)
    (c : ℝ) :
    indexForm R a b (y + c • z) (v + c • w) (y + c • z) (v + c • w)
      = indexForm R a b y v y v + 2 * c * indexForm R a b y v z w
        + c ^ 2 * indexForm R a b z w z w := by
  unfold indexForm
  rw [intervalIntegral.integral_congr
    (g := fun t => indexIntegrand R y v y v t
      + 2 * c * indexIntegrand R y v z w t
      + c ^ 2 * indexIntegrand R z w z w t)
    (fun t _ => indexIntegrand_add_smul hR y v z w c t)]
  rw [intervalIntegral.integral_add
      (hyy.add (hyz.const_mul (2 * c))) (hzz.const_mul (c ^ 2)),
    intervalIntegral.integral_add hyy (hyz.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem IsJacobiFieldOn.indexForm_le
    {R : ℝ → F →L[ℝ] F} {a b : ℝ} {y v z w : ℝ → F}
    (hab : a ≤ b)
    (hR : ContinuousOn R (Icc a b))
    (hR_symm : ∀ t, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (hy : IsJacobiFieldOn R a b y v)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (w t) (Icc a b) t)
    (hw : ContinuousOn w (Icc a b))
    (hza : z a = y a) (hzb : z b = y b)
    (hsub : 0 ≤ indexForm R a b (z - y) (w - v) (z - y) (w - v)) :
    indexForm R a b y v y v ≤ indexForm R a b z w z w := by
  let d : ℝ → F := z - y
  let e : ℝ → F := w - v
  have hz_cont : ContinuousOn z (Icc a b) :=
    fun t ht => (hz t ht).continuousWithinAt
  have hd_cont : ContinuousOn d (Icc a b) := hz_cont.sub hy.contOn_fst
  have he_cont : ContinuousOn e (Icc a b) := hw.sub hy.contOn_snd
  have hd_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt d (e t) (Icc a b) t := by
    intro t ht
    exact (hz t ht).sub (hy.deriv_fst t ht)
  have hyy : IntervalIntegrable
      (indexIntegrand R y v y v) volume a b :=
    intInt_indexIntegrand
      (by simpa [uIcc_of_le hab] using hR)
      (by simpa [uIcc_of_le hab] using hy.contOn_fst)
      (by simpa [uIcc_of_le hab] using hy.contOn_snd)
      (by simpa [uIcc_of_le hab] using hy.contOn_fst)
      (by simpa [uIcc_of_le hab] using hy.contOn_snd)
  have hyd : IntervalIntegrable
      (indexIntegrand R y v d e) volume a b :=
    intInt_indexIntegrand
      (by simpa [uIcc_of_le hab] using hR)
      (by simpa [uIcc_of_le hab] using hy.contOn_fst)
      (by simpa [uIcc_of_le hab] using hy.contOn_snd)
      (by simpa [uIcc_of_le hab] using hd_cont)
      (by simpa [uIcc_of_le hab] using he_cont)
  have hdd : IntervalIntegrable
      (indexIntegrand R d e d e) volume a b :=
    intInt_indexIntegrand
      (by simpa [uIcc_of_le hab] using hR)
      (by simpa [uIcc_of_le hab] using hd_cont)
      (by simpa [uIcc_of_le hab] using he_cont)
      (by simpa [uIcc_of_le hab] using hd_cont)
      (by simpa [uIcc_of_le hab] using he_cont)
  have hda : d a = 0 := by
    dsimp only [d]
    simp only [Pi.sub_apply]
    exact sub_eq_zero.mpr hza
  have hdb : d b = 0 := by
    dsimp only [d]
    simp only [Pi.sub_apply]
    exact sub_eq_zero.mpr hzb
  have hcross : indexForm R a b y v d e = 0 := by
    rw [hy.indexForm_eq_sub hab hR hd_deriv he_cont, hda, hdb]
    simp
  have hsum := indexForm_add_smul hR_symm hyy hyd hdd (1 : ℝ)
  have hz_eq : y + (1 : ℝ) • d = z := by
    funext t
    simp [d]
  have hw_eq : v + (1 : ℝ) • e = w := by
    funext t
    simp [e]
  rw [hz_eq, hw_eq, hcross, mul_zero, add_zero, one_pow, one_mul] at hsum
  rw [hsum]
  exact le_add_of_nonneg_right hsub

theorem exists_indexForm_neg {R : ℝ → F →L[ℝ] F} {a b : ℝ} {y v z w : ℝ → F}
    (hR : ∀ t, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (hyy : IntervalIntegrable (indexIntegrand R y v y v) volume a b)
    (hyz : IntervalIntegrable (indexIntegrand R y v z w) volume a b)
    (hzz : IntervalIntegrable (indexIntegrand R z w z w) volume a b)
    (hself : indexForm R a b y v y v = 0)
    (hcross : indexForm R a b y v z w ≠ 0) :
    ∃ c : ℝ,
      indexForm R a b (y + c • z) (v + c • w) (y + c • z) (v + c • w) < 0 := by
  set κ := indexForm R a b y v z w with hκ
  set Q := indexForm R a b z w z w with hQ
  have hpos : (0 : ℝ) < |Q| + 1 := by positivity
  refine ⟨-κ / (|Q| + 1), ?_⟩
  rw [indexForm_add_smul hR hyy hyz hzz, hself, ← hκ, ← hQ]
  set c : ℝ := -κ / (|Q| + 1) with hc
  have hq : 0 + 2 * c * κ + c ^ 2 * Q = c * (2 * κ + c * Q) := by ring
  rw [hq]
  have hκpos : 0 < |κ| := abs_pos.mpr hcross
  have hcQ : |c * Q| < |κ| := by
    rw [hc, abs_mul, abs_div, abs_neg, abs_of_pos hpos,
      div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith [abs_nonneg Q]
  rcases lt_or_gt_of_ne hcross with hneg | hpos'
  · have hcpos : 0 < c := by
      rw [hc]
      exact div_pos (neg_pos.mpr hneg) hpos
    have hsum : 2 * κ + c * Q < 0 := by
      have h2 := (abs_lt.mp hcQ).2
      rw [abs_of_neg hneg] at h2
      linarith
    exact mul_neg_of_pos_of_neg hcpos hsum
  · have hcneg : c < 0 := by
      rw [hc]
      refine div_neg_of_neg_of_pos ?_ hpos
      linarith
    have hsum : 0 < 2 * κ + c * Q := by
      have h1 := (abs_lt.mp hcQ).1
      rw [abs_of_pos hpos'] at h1
      linarith
    exact mul_neg_of_neg_of_pos hcneg hsum

end InnerProduct

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/IndexForm/Basic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/Jacobi/Orthogonality.lean ======
section


open Set Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature (riemannOp riemannOp_metric_skew)
open DifferentialGeometry.Geometry.Connection (LeviCivita)
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem inner_curveVelocity_eq_add_mul_of_isJacobiAt
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t, TangentSpace I (γ t)) {s : Set ℝ} (hs : Convex ℝ s)
    (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hgeo : IsGeodesicOn (I := I) g γ (interior s))
    (hJ : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun r => (TotalSpace.mk' E (γ r) (J r) : TangentBundle I M)) t)
    (hDJ : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun r => (TotalSpace.mk' E (γ r) (covDerivAlong (I := I) g γ J r) :
        TangentBundle I M)) t)
    (hJac : ∀ t ∈ interior s, IsJacobiAt (I := I) g γ J t)
    {a t : ℝ} (ha : a ∈ s) (ht : t ∈ s) :
    g.inner (γ t) (J t) (curveVelocity (I := I) γ t) =
      g.inner (γ a) (J a) (curveVelocity (I := I) γ a) +
        (t - a) * g.inner (γ a) (covDerivAlong (I := I) g γ J a)
          (curveVelocity (I := I) γ a) := by
  let f : ℝ → ℝ := fun r => g.inner (γ r) (J r) (curveVelocity (I := I) γ r)
  let q : ℝ → ℝ := fun r => g.inner (γ r) (covDerivAlong (I := I) g γ J r)
    (curveVelocity (I := I) γ r)
  have hveldiff r (hr : r ∈ s) : DifferentiableAt ℝ
      (chartRepAt (I := I) γ (curveVelocity (I := I) γ) r) r :=
    differentiableAt_chartRepAt_curveVelocity (hγ r hr)
  have hJdiff r (hr : r ∈ s) :=
    (mdifferentiableAt_tangentField_iff.mp (hJ r hr)).2
  have hDJdiff r (hr : r ∈ s) :=
    (mdifferentiableAt_tangentField_iff.mp (hDJ r hr)).2
  have hvelpar r (hr : r ∈ interior s) :
      covDerivAlong (I := I) g γ (curveVelocity (I := I) γ) r = 0 :=
    covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2 g γ r
      (hγ r (interior_subset hr)) (hgeo.hasGeodesicEquationAt hr)
  have hcurvzero r :
      g.inner (γ r)
        (riemannOp (LeviCivita (I := I) g) (γ r) (J r)
          (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r))
        (curveVelocity (I := I) γ r) = 0 := by
    have h := riemannOp_metric_skew (I := I) g (γ r) (J r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r)
      (curveVelocity (I := I) γ r)
    rw [g.symm (γ r) (curveVelocity (I := I) γ r)] at h
    linarith
  have hfcont : ContinuousOn f s := by
    intro r hr
    exact (inner_deriv_at (I := I) (n := 2) (by norm_num) g γ J
      (curveVelocity (I := I) γ) r (hγ r hr) (hJdiff r hr)
      (hveldiff r hr)).continuousAt.continuousWithinAt
  have hqcont : ContinuousOn q s := by
    intro r hr
    exact (inner_deriv_at (I := I) (n := 2) (by norm_num) g γ
      (fun r => covDerivAlong (I := I) g γ J r) (curveVelocity (I := I) γ)
      r (hγ r hr) (hDJdiff r hr) (hveldiff r hr)).continuousAt.continuousWithinAt
  have hfderiv r (hr : r ∈ interior s) : HasDerivAt f (q r) r := by
    have h := inner_deriv_at (I := I) (n := 2) (by norm_num) g γ J
      (curveVelocity (I := I) γ) r (hγ r (interior_subset hr))
      (hJdiff r (interior_subset hr)) (hveldiff r (interior_subset hr))
    rw [hvelpar r hr] at h
    simpa only [f, q, map_zero, add_zero] using h
  have hqderiv r (hr : r ∈ interior s) : HasDerivAt q 0 r := by
    have h := inner_deriv_at (I := I) (n := 2) (by norm_num) g γ
      (fun r => covDerivAlong (I := I) g γ J r) (curveVelocity (I := I) γ)
      r (hγ r (interior_subset hr)) (hDJdiff r (interior_subset hr))
      (hveldiff r (interior_subset hr))
    rw [hvelpar r hr, jacobi_d2_eq g γ J (hJac r hr)] at h
    simpa only [q, map_zero, add_zero, map_neg, neg_apply,
      hcurvzero r, neg_zero] using h
  have hconst {u : ℝ → ℝ} (hcont : ContinuousOn u s)
      (hderiv : ∀ r ∈ interior s, HasDerivAt u 0 r) :
      ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → u a = u b :=
    constant_of_monotoneOn_antitoneOn
      (monotoneOn_of_deriv_nonneg hs hcont
        (fun r hr => (hderiv r hr).differentiableAt.differentiableWithinAt)
        (fun r hr => (hderiv r hr).deriv.ge))
      (antitoneOn_of_deriv_nonpos hs hcont
        (fun r hr => (hderiv r hr).differentiableAt.differentiableWithinAt)
        (fun r hr => (hderiv r hr).deriv.le))
      (DirectedOn.of_linearOrder s)
  have hqconst : ∀ r ∈ s, q r = q a := fun _ hr => hconst hqcont hqderiv hr ha
  let u : ℝ → ℝ := fun r => f r - r * q a
  have hucont : ContinuousOn u s :=
    hfcont.sub (continuousOn_id.mul continuousOn_const)
  have huderiv r (hr : r ∈ interior s) : HasDerivAt u 0 r := by
    have h := hfderiv r hr
    rw [hqconst r (interior_subset hr)] at h
    exact (h.sub (hasDerivAt_mul_const (q a))).congr_deriv (sub_self (q a))
  have h := hconst hucont huderiv ht ha
  change f t = f a + (t - a) * q a
  dsimp only [u] at h
  linarith

theorem inner_covDerivAlong_curveVelocity_eq_of_isJacobiAt
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t, TangentSpace I (γ t)) {s : Set ℝ} (hs : Convex ℝ s)
    (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hgeo : IsGeodesicOn (I := I) g γ (interior s))
    (hJ : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun r => (TotalSpace.mk' E (γ r) (J r) : TangentBundle I M)) t)
    (hDJ : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun r => (TotalSpace.mk' E (γ r) (covDerivAlong (I := I) g γ J r) :
        TangentBundle I M)) t)
    (hJac : ∀ t ∈ interior s, IsJacobiAt (I := I) g γ J t)
    {a t : ℝ} (ha : a ∈ s) (ht : t ∈ s) :
    g.inner (γ t) (covDerivAlong (I := I) g γ J t) (curveVelocity (I := I) γ t) =
      g.inner (γ a) (covDerivAlong (I := I) g γ J a) (curveVelocity (I := I) γ a) := by
  by_cases hta : t = a
  · subst t
    rfl
  have h₁ := inner_curveVelocity_eq_add_mul_of_isJacobiAt g γ J hs hγ hgeo hJ hDJ hJac ha ht
  have h₂ := inner_curveVelocity_eq_add_mul_of_isJacobiAt g γ J hs hγ hgeo hJ hDJ hJac ht ha
  have hmul : (t - a) *
      (g.inner (γ t) (covDerivAlong (I := I) g γ J t) (curveVelocity (I := I) γ t) -
        g.inner (γ a) (covDerivAlong (I := I) g γ J a) (curveVelocity (I := I) γ a)) = 0 := by
    nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hta))

theorem inner_covDerivAlong_curveVelocity_eq_zero_of_isJacobiAt
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t, TangentSpace I (γ t)) {s : Set ℝ} (hs : Convex ℝ s)
    (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hgeo : IsGeodesicOn (I := I) g γ (interior s))
    (hJ : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun r => (TotalSpace.mk' E (γ r) (J r) : TangentBundle I M)) t)
    (hDJ : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun r => (TotalSpace.mk' E (γ r) (covDerivAlong (I := I) g γ J r) :
        TangentBundle I M)) t)
    (hJac : ∀ t ∈ interior s, IsJacobiAt (I := I) g γ J t)
    {a b t : ℝ} (ha : a ∈ s) (hb : b ∈ s) (ht : t ∈ s) (hab : a ≠ b)
    (hinner : g.inner (γ a) (J a) (curveVelocity (I := I) γ a) =
      g.inner (γ b) (J b) (curveVelocity (I := I) γ b)) :
    g.inner (γ t) (covDerivAlong (I := I) g γ J t) (curveVelocity (I := I) γ t) = 0 := by
  have h₁ := inner_curveVelocity_eq_add_mul_of_isJacobiAt g γ J hs hγ hgeo hJ hDJ hJac ht ha
  have h₂ := inner_curveVelocity_eq_add_mul_of_isJacobiAt g γ J hs hγ hgeo hJ hDJ hJac ht hb
  have hmul : (a - b) * g.inner (γ t) (covDerivAlong (I := I) g γ J t)
      (curveVelocity (I := I) γ t) = 0 := by
    nlinarith
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hab)

theorem inner_curveVelocity_eq_zero_of_isJacobiAt
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t, TangentSpace I (γ t)) {s : Set ℝ} (hs : Convex ℝ s)
    (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hgeo : IsGeodesicOn (I := I) g γ (interior s))
    (hJ : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun r => (TotalSpace.mk' E (γ r) (J r) : TangentBundle I M)) t)
    (hDJ : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun r => (TotalSpace.mk' E (γ r) (covDerivAlong (I := I) g γ J r) :
        TangentBundle I M)) t)
    (hJac : ∀ t ∈ interior s, IsJacobiAt (I := I) g γ J t)
    {a b t : ℝ} (ha : a ∈ s) (hb : b ∈ s) (ht : t ∈ s) (hab : a ≠ b)
    (ha0 : g.inner (γ a) (J a) (curveVelocity (I := I) γ a) = 0)
    (hb0 : g.inner (γ b) (J b) (curveVelocity (I := I) γ b) = 0) :
    g.inner (γ t) (J t) (curveVelocity (I := I) γ t) = 0 := by
  have hq := inner_covDerivAlong_curveVelocity_eq_zero_of_isJacobiAt g γ J hs
    hγ hgeo hJ hDJ hJac ha hb ha hab (ha0.trans hb0.symm)
  have hf := inner_curveVelocity_eq_add_mul_of_isJacobiAt g γ J hs hγ hgeo hJ hDJ hJac ha ht
  rw [ha0, hq, mul_zero, add_zero] at hf
  exact hf

theorem jacobi_perp_of_ends
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t : ℝ, TangentSpace I (γ t)) {c : ℝ}
    (hc : c ≠ 0)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hgeo : IsGeodesic (I := I) g γ)
    (hJdiff : ∀ t, DifferentiableAt ℝ
      (chartRepAt (I := I) γ J t) t)
    (hDJdiff : ∀ t, DifferentiableAt ℝ
      (chartRepAt (I := I) γ
        (fun s => covDerivAlong (I := I) g γ J s) t) t)
    (hJacobian : IsJacobiAlong (I := I) g γ J)
    (hJ0 : J 0 = 0) (hJc : J c = 0) :
    ∀ t, g.inner (γ t) (J t) (curveVelocity (I := I) γ t) = 0 := by
  intro t
  exact inner_curveVelocity_eq_zero_of_isJacobiAt g γ J convex_univ
    (fun r _ => (hγ.contMDiffAt (x := r)).of_le (WithTop.coe_le_coe.2 le_top))
    (hgeo.isGeodesicOn _)
    (fun r _ => mdifferentiableAt_tangentField_iff.mpr
      ⟨(hγ.mdifferentiable (by simp)) r, hJdiff r⟩)
    (fun r _ => mdifferentiableAt_tangentField_iff.mpr
      ⟨(hγ.mdifferentiable (by simp)) r, hDJdiff r⟩)
    (fun r _ => hJacobian r) (mem_univ 0) (mem_univ c) (mem_univ t) hc.symm
    (by simp only [hJ0, map_zero, zero_apply])
    (by simp only [hJc, map_zero, zero_apply])

end DifferentialGeometry.Geometry.Riemannian.Variation
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/Jacobi/Orthogonality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/PerpendicularFrame/IndexForm.lean ======
section



open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

open Set Function Manifold Bundle
open scoped Topology Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma real_inner_mul (a b : ℝ) : inner ℝ a b = b * a := by
  simp [RCLike.inner_apply]

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [Fintype ι] [DecidableEq ι]
  [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private lemma g_inner_contDiff
    (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} {v w : ∀ t : ℝ, TangentSpace I (γ t)}
    (hv : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
      (fun t : ℝ => TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (γ t) (v t)))
    (hw : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
      (fun t : ℝ => TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (γ t) (w t))) :
    ContDiff ℝ ∞ (fun t : ℝ => g.inner (γ t) (v t) (w t)) := by
  let rb : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hinner := ContMDiff.inner_bundle (F := E) (B := M)
    (E := (TangentSpace I : M → Type _)) (b := γ) (v := v) (w := w) hv hw
  have hcm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun t : ℝ => g.inner (γ t) (v t) (w t)) := by
    refine hinner.congr (fun t => ?_)
    rfl
  rw [← contMDiff_iff_contDiff]
  exact hcm

def perpFrameLift {γ : ℝ → M}
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (y : ℝ → EuclideanSpace ℝ ι) (t : ℝ) :
    TangentSpace I (γ t) :=
  ∑ i, y t i • F i t

def perpCoeff (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (Y : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm
    (fun i => g.inner (γ t) (F i t) (Y t))

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [Fintype ι] [DecidableEq ι] in
omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
@[simp]
theorem perpCoeff_apply
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (Y : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) (i : ι) :
    perpCoeff (I := I) g F Y t i = g.inner (γ t) (F i t) (Y t) := by
  rfl

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [Fintype ι] [DecidableEq ι]
  [T2Space M] [SigmaCompactSpace M] in
@[simp]
theorem perpCoeff_zero
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (Y : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) (hY : Y t = 0) :
    perpCoeff (I := I) g F Y t = 0 := by
  apply (EuclideanSpace.equiv ι ℝ).injective
  ext i
  simp only [perpCoeff, ContinuousLinearEquiv.apply_symm_apply, map_zero,
    Pi.zero_apply, hY]

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [DecidableEq ι] in
theorem perpCoeff_smooth
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (Y : ∀ t : ℝ, TangentSpace I (γ t))
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (γ t) (F i t)))
    (hY : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (γ t) (Y t))) :
    ContDiff ℝ ∞ (perpCoeff (I := I) g F Y) := by
  have hcomponents : ContDiff ℝ ∞
      (fun t : ℝ => fun i => g.inner (γ t) (F i t) (Y t)) :=
    contDiff_pi.2 fun i => g_inner_contDiff (I := I) g (hF i) hY
  exact (ContinuousLinearEquiv.contDiff
    (EuclideanSpace.equiv ι ℝ).symm).comp hcomponents

def perpCurvOp (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (Matrix.toLpLin 2 2
    (fun i j =>
      g.inner (γ t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
            (γ t))
          (F j t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))
        (F i t))).toContinuousLinearMap

omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
@[simp]
theorem perpCurvOp_apply
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (t : ℝ) (y : EuclideanSpace ℝ ι) (i : ι) :
    perpCurvOp (I := I) g γ F t y i =
      ∑ j, g.inner (γ t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
            (γ t))
          (F j t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))
        (F i t) * y j := by
  rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem perpCurv_smooth
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (γ t) (F i t))) :
    ContDiff ℝ ∞ (perpCurvOp (I := I) g γ F) := by
  classical
  have hunit : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun t : ℝ => TotalSpace.mk' ℝ
        (E := (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) t (1 : ℝ)) := by
    intro t
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (c := (1 : ℝ)))
  have hvel : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ => TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (γ t)
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) := by
    change ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (tangentMap 𝓘(ℝ, ℝ) I γ ∘ fun t : ℝ =>
        TotalSpace.mk' ℝ
          (E := (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) t (1 : ℝ))
    exact (hγ.contMDiff_tangentMap (le_refl _)).comp hunit
  let : NormedAddCommGroup (E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E × (E →L[ℝ] E)) :=
    Prod.normedAddCommGroup
  let : NormedSpace ℝ (E × (E →L[ℝ] E)) :=
    Prod.normedSpace
  let : NormedAddCommGroup (E × (E →L[ℝ] E →L[ℝ] E)) :=
    Prod.normedAddCommGroup
  let : NormedSpace ℝ (E × (E →L[ℝ] E →L[ℝ] E)) :=
    Prod.normedSpace
  let : NormedAddCommGroup
      (E × (E →L[ℝ] E →L[ℝ] E →L[ℝ] E)) :=
    Prod.normedAddCommGroup
  let : NormedSpace ℝ
      (E × (E →L[ℝ] E →L[ℝ] E →L[ℝ] E)) :=
    Prod.normedSpace
  have hR0 :=
    (DifferentialGeometry.Geometry.Curvature.riemannOp_section_contMDiff
      (I := I) (M := M) g).comp hγ
  have hR1 (j : ι) :=
    ContMDiff.clm_bundle_apply
      (F₁ := E) (F₂ := E →L[ℝ] E →L[ℝ] E)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M =>
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
      (b := γ)
      (ϕ := fun t =>
        DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
          (γ t))
      (v := fun t => F j t) hR0 (hF j)
  have hR2 (j : ι) :=
    ContMDiff.clm_bundle_apply
      (F₁ := E) (F₂ := E →L[ℝ] E)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
      (b := γ)
      (ϕ := fun t =>
        (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
          (γ t)) (F j t))
      (v := fun t => mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
      (hR1 j) hvel
  have hR3 (j : ι) :=
    ContMDiff.clm_bundle_apply
      (F₁ := E) (F₂ := E)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x)
      (b := γ)
      (ϕ := fun t =>
        (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
          (γ t)) (F j t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))
      (v := fun t => mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
      (hR2 j) hvel
  have hcoeff (i j : ι) : ContDiff ℝ ∞
      (fun t : ℝ => g.inner (γ t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
          (γ t)) (F j t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))
        (F i t)) :=
    g_inner_contDiff (I := I) g (hR3 j) (hF i)
  rw [contDiff_clm_apply_iff]
  intro y
  rw [contDiff_euclidean]
  intro i
  simp only [perpCurvOp_apply]
  exact ContDiff.sum fun j _ => (hcoeff i j).mul contDiff_const

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [DecidableEq ι] in
@[simp]
theorem perpLift_zero {γ : ℝ → M}
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (y : ℝ → EuclideanSpace ℝ ι) (t : ℝ) (hy : y t = 0) :
    perpFrameLift (I := I) F y t = 0 := by
  simp [perpFrameLift, hy]

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [DecidableEq ι] in
theorem perpLift_perp
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (y : ℝ → EuclideanSpace ℝ ι) (t : ℝ)
    (u : TangentSpace I (γ t))
    (hperp : ∀ i, g.inner (γ t) (F i t) u = 0) :
    g.inner (γ t) (perpFrameLift (I := I) F y t) u = 0 := by
  simp [perpFrameLift, map_sum, map_smul, hperp]

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
theorem perpLift_inner
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (y z : EuclideanSpace ℝ ι) (t : ℝ)
    (hON : ∀ i j, g.inner (γ t) (F i t) (F j t) =
      if i = j then 1 else 0) :
    g.inner (γ t)
        (∑ i, y i • F i t) (∑ j, z j • F j t) =
      inner ℝ y z := by
  classical
  rw [PiLp.inner_apply]
  simp [map_sum, map_smul, hON, mul_ite]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem perpFrame_expand
    (g : SmoothRiemannianMetric I M) {x : M}
    (F : ι → TangentSpace I x) (u Z : TangentSpace I x)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hu : 0 < g.inner x u u)
    (hFperp : ∀ i, g.inner x (F i) u = 0)
    (hZperp : g.inner x Z u = 0)
    (hON : ∀ i j, g.inner x (F i) (F j) =
      if i = j then 1 else 0) :
    Z = ∑ i, g.inner x (F i) Z • F i := by
  classical
  let φ : TangentSpace I x →ₗ[ℝ] ℝ := (g.inner x u).toLinearMap
  let W : Submodule ℝ (TangentSpace I x) := LinearMap.ker φ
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
  have hfinrankW :
      Module.finrank ℝ ↥W = Module.finrank ℝ (TangentSpace I x) - 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    rw [hfrange] at hsum
    have : Module.finrank ℝ ↥W =
        Module.finrank ℝ ↥(LinearMap.ker φ) := rfl
    rw [this]
    omega
  have hFmem : ∀ i, F i ∈ W := by
    intro i
    change φ (F i) = 0
    change g.inner x u (F i) = 0
    rw [g.symm x u (F i)]
    exact hFperp i
  have hZmem : Z ∈ W := by
    change φ Z = 0
    change g.inner x u Z = 0
    rw [g.symm x u Z]
    exact hZperp
  have hLI : LinearIndependent ℝ F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hpair : g.inner x (∑ j, c j • F j) (F i) = 0 := by
      rw [hc]
      simp
    rw [map_sum, sum_apply] at hpair
    rw [Finset.sum_eq_single i] at hpair
    · rw [ContinuousLinearMap.map_smul, smul_apply,
        hON i i, ite_eq_left rfl, smul_eq_mul, mul_one] at hpair
      exact hpair
    · intro j _ hji
      rw [ContinuousLinearMap.map_smul, smul_apply,
        hON j i, ite_eq_right hji, smul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  let vW : ι → W := fun i => ⟨F i, hFmem i⟩
  have hLIW : LinearIndependent ℝ vW := by
    apply LinearIndependent.of_comp W.subtype
    change LinearIndependent ℝ F
    exact hLI
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  have hcardW : Fintype.card ι = Module.finrank ℝ W := by
    rw [hcard, ← hdim, hfinrankW]
  have hspan : Submodule.span ℝ (Set.range vW) = ⊤ :=
    hLIW.span_eq_top_of_card_eq_finrank' hcardW
  let bW : Module.Basis ι ℝ W := Module.Basis.mk hLIW hspan.ge
  have hbW (i : ι) : bW i = vW i := by
    simp only [bW, Module.Basis.coe_mk]
  let zW : W := ⟨Z, hZmem⟩
  let a : ι → ℝ := fun i => bW.repr zW i
  have hsum := bW.sum_repr zW
  have hco := congrArg (fun z : W => (z : TangentSpace I x)) hsum
  have hZsum : Z = ∑ i, a i • F i := by
    symm at hco
    simpa only [a, zW, vW, hbW, Submodule.coe_sum,
      Submodule.coe_smul_of_tower] using hco
  have ha (i : ι) : a i = g.inner x (F i) Z := by
    have hsum_inner :
        g.inner x (F i) (∑ j, a j • F j) = a i := by
      rw [map_sum, Finset.sum_eq_single i]
      · rw [map_smul, hON i i, ite_eq_left rfl, smul_eq_mul, mul_one]
      · intro j _ hji
        rw [map_smul, hON i j, ite_eq_right (Ne.symm hji), smul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    calc
      a i = g.inner x (F i) (∑ j, a j • F j) := hsum_inner.symm
      _ = g.inner x (F i) Z := by rw [← hZsum]
  calc
    Z = ∑ i, a i • F i := hZsum
    _ = ∑ i, g.inner x (F i) Z • F i :=
      Finset.sum_congr rfl fun i _ => by rw [ha i]

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem perpLift_coeff
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (Y : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hvel : 0 < g.inner (γ t) (curveVelocity (I := I) γ t)
      (curveVelocity (I := I) γ t))
    (hFperp : ∀ i, g.inner (γ t) (F i t)
      (curveVelocity (I := I) γ t) = 0)
    (hYperp : g.inner (γ t) (Y t)
      (curveVelocity (I := I) γ t) = 0)
    (hON : ∀ i j, g.inner (γ t) (F i t) (F j t) =
      if i = j then 1 else 0) :
    perpFrameLift (I := I) F (perpCoeff (I := I) g F Y) t = Y t := by
  symm
  simpa only [perpFrameLift, perpCoeff_apply] using
    perpFrame_expand (I := I) g (fun i => F i t)
      (curveVelocity (I := I) γ t) (Y t) hcard hvel hFperp hYperp hON

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem perpCoeff_ne_zero
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (Y : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hvel : 0 < g.inner (γ t) (curveVelocity (I := I) γ t)
      (curveVelocity (I := I) γ t))
    (hFperp : ∀ i, g.inner (γ t) (F i t)
      (curveVelocity (I := I) γ t) = 0)
    (hYperp : g.inner (γ t) (Y t)
      (curveVelocity (I := I) γ t) = 0)
    (hON : ∀ i j, g.inner (γ t) (F i t) (F j t) =
      if i = j then 1 else 0)
    (hYne : Y t ≠ 0) :
    perpCoeff (I := I) g F Y t ≠ 0 := by
  intro hcoeff
  apply hYne
  rw [← perpLift_coeff (I := I) g F Y t hcard hvel
    hFperp hYperp hON]
  exact perpLift_zero (I := I) F (perpCoeff (I := I) g F Y) t hcoeff

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem perpCurv_coeff
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (Y : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hvel : 0 < g.inner (γ t) (curveVelocity (I := I) γ t)
      (curveVelocity (I := I) γ t))
    (hFperp : ∀ i, g.inner (γ t) (F i t)
      (curveVelocity (I := I) γ t) = 0)
    (hYperp : g.inner (γ t) (Y t)
      (curveVelocity (I := I) γ t) = 0)
    (hON : ∀ i j, g.inner (γ t) (F i t) (F j t) =
      if i = j then 1 else 0)
    (i : ι) :
    g.inner (γ t) (F i t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
            (γ t))
          (Y t) (curveVelocity (I := I) γ t)
          (curveVelocity (I := I) γ t)) =
      perpCurvOp (I := I) g γ F t (perpCoeff (I := I) g F Y t) i := by
  classical
  let : NormedAddCommGroup (E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedSpace
  have hYexp := perpFrame_expand (I := I) g (fun j => F j t)
    (curveVelocity (I := I) γ t) (Y t) hcard hvel hFperp hYperp hON
  have hcurv := congrArg
    (fun Z : TangentSpace I (γ t) =>
      (DifferentialGeometry.Geometry.Curvature.riemannOp
        (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
        (γ t))
        Z (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t))
    hYexp
  have hpair := congrArg (fun Z : TangentSpace I (γ t) =>
    g.inner (γ t) (F i t) Z) hcurv
  refine hpair.trans ?_
  simp only [map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul]
  rw [perpCurvOp_apply]
  simp only [perpCoeff_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [g.symm (γ t) (F i t)
    ((DifferentialGeometry.Geometry.Curvature.riemannOp
      (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
      (γ t))
      (F j t) (curveVelocity (I := I) γ t)
      (curveVelocity (I := I) γ t))]
  simp only [curveVelocity]
  ring

omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem perpCoeff_ode
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (Y : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hFdiff : ∀ i, DifferentiableAt ℝ
      (chartRepAt (I := I) γ (F i) t) t)
    (hYdiff : DifferentiableAt ℝ
      (chartRepAt (I := I) γ Y t) t)
    (hDYdiff : DifferentiableAt ℝ
      (chartRepAt (I := I) γ
        (fun s => covDerivAlong (I := I) g γ Y s) t) t)
    (hFpar : ∀ i, covDerivAlong (I := I) g γ (F i) t = 0)
    (hY : IsJacobiAt (I := I) g γ Y t)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hvel : 0 < g.inner (γ t) (curveVelocity (I := I) γ t)
      (curveVelocity (I := I) γ t))
    (hFperp : ∀ i, g.inner (γ t) (F i t)
      (curveVelocity (I := I) γ t) = 0)
    (hYperp : g.inner (γ t) (Y t)
      (curveVelocity (I := I) γ t) = 0)
    (hON : ∀ i j, g.inner (γ t) (F i t) (F j t) =
      if i = j then 1 else 0) :
    HasDerivAt (perpCoeff (I := I) g F Y)
        (perpCoeff (I := I) g F
          (fun s => covDerivAlong (I := I) g γ Y s) t) t ∧
      HasDerivAt
        (perpCoeff (I := I) g F
          (fun s => covDerivAlong (I := I) g γ Y s))
        (-(perpCurvOp (I := I) g γ F t)
          (perpCoeff (I := I) g F Y t)) t := by
  classical
  let L : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm
  constructor
  · have hpi : HasDerivAt
        (fun s => (fun i => g.inner (γ s) (F i s) (Y s) : ι → ℝ))
        (fun i => g.inner (γ t) (F i t)
          (covDerivAlong (I := I) g γ Y t)) t :=
      hasDerivAt_pi.mpr fun i =>
        parInner_deriv (I := I) hn g γ (F i) Y t hγ
          (hFdiff i) hYdiff (hFpar i)
    have hL := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
    change HasDerivAt
      ((fun z : ι → ℝ => (EuclideanSpace.equiv ι ℝ).symm z) ∘
        fun s => fun i => g.inner (γ s) (F i s) (Y s))
      ((EuclideanSpace.equiv ι ℝ).symm
        (fun i => g.inner (γ t) (F i t)
          (covDerivAlong (I := I) g γ Y t))) t
    exact hL
  · have hpi : HasDerivAt
        (fun s => (fun i => g.inner (γ s) (F i s)
          (covDerivAlong (I := I) g γ Y s) : ι → ℝ))
        ((EuclideanSpace.equiv ι ℝ)
          (-(perpCurvOp (I := I) g γ F t)
            (perpCoeff (I := I) g F Y t))) t := by
      rw [hasDerivAt_pi]
      intro i
      have hi := parInner_d2 (I := I) hn g γ (F i) Y t hγ
        (hFdiff i) hDYdiff (hFpar i) hY
      rw [perpCurv_coeff (I := I) g γ F Y t hcard hvel
        hFperp hYperp hON i] at hi
      simpa using hi
    have hL := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
    change HasDerivAt
      ((fun z : ι → ℝ => (EuclideanSpace.equiv ι ℝ).symm z) ∘
        fun s => fun i => g.inner (γ s) (F i s)
          (covDerivAlong (I := I) g γ Y s))
      (-(perpCurvOp (I := I) g γ F t)
        (perpCoeff (I := I) g F Y t)) t
    simpa only [L, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hL

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [DecidableEq ι] in
omit [NeZero (Module.finrank ℝ E)] in
theorem perpLift_covDeriv
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (y : ℝ → EuclideanSpace ℝ ι) (t : ℝ)
    (hy : DifferentiableAt ℝ y t)
    (hFdiff : ∀ i, DifferentiableAt ℝ
      (chartRepAt (I := I) γ (F i) t) t)
    (hpar : ∀ i, covDerivAlong (I := I) g γ (F i) t = 0) :
    covDerivAlong (I := I) g γ
        (fun s => perpFrameLift (I := I) F y s) t =
      perpFrameLift (I := I) F (deriv y) t := by
  classical
  have hyi : ∀ i, DifferentiableAt ℝ (fun s => y s i) t := by
    intro i
    exact (EuclideanSpace.proj i).differentiableAt.comp t hy
  have hderiv : ∀ i, deriv (fun s => y s i) t = deriv y t i := by
    intro i
    have hcomp :=
      (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hy.hasDerivAt
    change deriv ((fun x : EuclideanSpace ℝ ι => x.ofLp i) ∘ y) t =
      (deriv y t).ofLp i
    exact hcomp.deriv
  change covDerivAlong (I := I) g γ
      (fun s => ∑ i, y s i • F i s) t =
    ∑ i, deriv y t i • F i t
  rw [covDerivAlong_expand (I := I) g γ Finset.univ
    (fun i s => y s i) F t (fun i _ => hyi i)
    (fun i _ => hFdiff i) (fun i _ => hpar i)]
  exact Finset.sum_congr rfl fun i _ => by rw [hderiv i]

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [DecidableEq ι] in
theorem perpLift_smooth
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (y : ℝ → EuclideanSpace ℝ ι) (hy : ContDiff ℝ ∞ y)
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (γ t) (F i t))) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (γ t)
          (perpFrameLift (I := I) F y t)) := by
  classical
  intro t₀
  rw [contMDiffAt_totalSpace]
  refine ⟨hγ t₀, ?_⟩
  have hyi : ∀ i, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun t => y t i) t₀ := by
    intro i
    rw [contMDiffAt_iff_contDiffAt]
    exact ((EuclideanSpace.proj i).contDiff.comp hy).contDiffAt
  have hFfib : ∀ i, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
      (fun t =>
        ((trivializationAt E (TangentSpace I) (γ t₀))
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (γ t) (F i t))).2) t₀ := by
    intro i
    exact ((contMDiffAt_totalSpace (f := fun t : ℝ =>
      TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (γ t) (F i t))).1 (hF i t₀)).2
  have hsum : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
      (fun t => ∑ i,
        y t i •
          ((trivializationAt E (TangentSpace I) (γ t₀))
            (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
              (γ t) (F i t))).2) t₀ :=
    ContMDiffAt.sum fun i _ => (hyi i).smul (hFfib i)
  refine hsum.congr_of_eventuallyEq ?_
  have hbase : ∀ᶠ t in 𝓝 t₀,
      γ t ∈ (trivializationAt E (TangentSpace I) (γ t₀)).baseSet := by
    have hmem : γ t₀ ∈
        (trivializationAt E (TangentSpace I) (γ t₀)).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt' (γ t₀)
    exact (hγ t₀).continuousAt.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) (γ t₀)).open_baseSet.mem_nhds hmem)
  filter_upwards [hbase] with t ht
  simp only [perpFrameLift, TotalSpace.mk']
  rw [(trivializationAt E (TangentSpace I) (γ t₀)).apply_eq_prod_continuousLinearEquivAt
    ℝ (γ t) ht]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(trivializationAt E (TangentSpace I) (γ t₀)).apply_eq_prod_continuousLinearEquivAt
    ℝ (γ t) ht]

omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem perpCurv_inner
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (y z : EuclideanSpace ℝ ι) (t : ℝ) :
    inner ℝ (perpCurvOp (I := I) g γ F t y) z =
      g.inner (γ t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
            (γ t))
          (∑ j, y j • F j t)
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))
        (∑ i, z i • F i t) := by
  classical
  rw [PiLp.inner_apply]
  simp only [perpCurvOp_apply]
  simp only [map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem perpCurv_symm
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (t : ℝ) (y z : EuclideanSpace ℝ ι) :
    inner ℝ (perpCurvOp (I := I) g γ F t y) z =
      inner ℝ y (perpCurvOp (I := I) g γ F t z) := by
  rw [perpCurv_inner (I := I) g γ F y z t]
  rw [DifferentialGeometry.Geometry.Curvature.riemannOp_diag_symm
    (I := I) g (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
    (∑ j, y j • F j t) (∑ i, z i • F i t)]
  rw [g.symm (γ t)
    (∑ j, y j • F j t)
    ((DifferentialGeometry.Geometry.Curvature.riemannOp
        (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
        (γ t))
      (∑ i, z i • F i t)
      (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))]
  rw [← perpCurv_inner (I := I) g γ F z y t]
  exact real_inner_comm _ _

omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem perpLift_integrand
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (y z : ℝ → EuclideanSpace ℝ ι) (t : ℝ)
    (hy : DifferentiableAt ℝ y t) (hz : DifferentiableAt ℝ z t)
    (hFdiff : ∀ i, DifferentiableAt ℝ
      (chartRepAt (I := I) γ (F i) t) t)
    (hpar : ∀ i, covDerivAlong (I := I) g γ (F i) t = 0)
    (hON : ∀ i j, g.inner (γ t) (F i t) (F j t) =
      if i = j then 1 else 0) :
    indexFormIntegrand (I := I) g γ
        (fun s => perpFrameLift (I := I) F y s)
        (fun s => perpFrameLift (I := I) F z s) t =
      DifferentialGeometry.Analysis.ODE.indexIntegrand
        (perpCurvOp (I := I) g γ F) y (deriv y) z (deriv z) t := by
  simp only [indexFormIntegrand,
    DifferentialGeometry.Analysis.ODE.indexIntegrand]
  rw [perpLift_covDeriv (I := I) g γ F y t hy hFdiff hpar,
    perpLift_covDeriv (I := I) g γ F z t hz hFdiff hpar]
  simp only [perpFrameLift]
  rw [perpLift_inner (I := I) g F (deriv y t) (deriv z t) t hON]
  rw [perpCurv_inner (I := I) g γ F (y t) (z t) t]

omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem perpLift_indexForm
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (y z : ℝ → EuclideanSpace ℝ ι) (a b : ℝ)
    (hy : ∀ t ∈ uIcc a b, DifferentiableAt ℝ y t)
    (hz : ∀ t ∈ uIcc a b, DifferentiableAt ℝ z t)
    (hFdiff : ∀ i, ∀ t ∈ uIcc a b, DifferentiableAt ℝ
      (chartRepAt (I := I) γ (F i) t) t)
    (hpar : ∀ i, ∀ t ∈ uIcc a b,
      covDerivAlong (I := I) g γ (F i) t = 0)
    (hON : ∀ t ∈ uIcc a b, ∀ i j,
      g.inner (γ t) (F i t) (F j t) = if i = j then 1 else 0) :
    indexForm (I := I) g γ a b
        (fun t => perpFrameLift (I := I) F y t)
        (fun t => perpFrameLift (I := I) F z t) =
      DifferentialGeometry.Analysis.ODE.indexForm
        (perpCurvOp (I := I) g γ F) a b y (deriv y) z (deriv z) := by
  rw [indexForm_eq_intervalIntegral,
    DifferentialGeometry.Analysis.ODE.indexForm_def]
  refine intervalIntegral.integral_congr fun t ht => ?_
  exact perpLift_integrand (I := I) g γ F y z t
    (hy t ht) (hz t ht) (fun i => hFdiff i t ht)
    (fun i => hpar i t ht) (hON t ht)

end Variation
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/PerpendicularFrame/IndexForm.lean ======
