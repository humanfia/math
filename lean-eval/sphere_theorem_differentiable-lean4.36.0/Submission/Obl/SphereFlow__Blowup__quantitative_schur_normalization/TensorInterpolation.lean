import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.UnitTuples
import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.NormalFields
import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.TensorDerivative

open Bundle Set Filter Finset Function
open scoped Manifold ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SystemGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {κ : Type} [Fintype κ]
  (F : SmoothSpanningFrame (I := I) (M := M) κ)

include F in
lemma smoothTensor_zero_of_slot {k : ℕ} (T : SmoothTensor (I := I) (M := M) k)
    (X : Fin k → Fields I M) (x : M) (i : Fin k) (hi : X i x = 0) : T X x = 0 := by
  rw [← pointTensor_fields F T]
  exact (pointTensor F T x).map_coord_zero i hi

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [cov.ContMDiffCovariantDerivative ∞]

include F in
lemma covariantTensorDerivative_of_normal {k : ℕ}
    (T : SmoothTensor (I := I) (M := M) k) (U : Fields I M)
    (X : Fin k → Fields I M) (x : M) (hX : ∀ i, cov (X i) x = 0) :
    covariantTensorDerivative cov T (Fin.cons U X) x = mvfderiv I (T X) x (U x) := by
  rw [covariantTensorDerivative_apply]
  have hz : (∑ i, T (update X i (fieldConnection cov U (X i))) x) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply smoothTensor_zero_of_slot F T _ x i
    rw [update_self]
    change cov (X i) x (U x) = 0
    rw [hX i]
    rfl
  rw [hz, sub_zero]

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [CompactSpace M]

include F in
/-- Uniform interpolation on a compact Riemannian manifold, proved at a tensor maximum. -/
lemma tensor_derivative_upper_bound
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {k : ℕ} (T : SmoothTensor (I := I) (M := M) k) (a b r : ℝ) (hr : 0 < r)
    (hT : ∀ (X : Fin k → Fields I M) (x : M),
      (∀ i, inner ℝ (X i x) (X i x) = 1) → |T X x| ≤ a)
    (hDD : ∀ (X : Fin (k + 1 + 1) → Fields I M) (x : M),
      (∀ i, inner ℝ (X i x) (X i x) = 1) →
      |covariantTensorDerivative cov (covariantTensorDerivative cov T) X x| ≤ b)
    (X : Fin (k + 1) → Fields I M) (x : M)
    (hX : ∀ i, inner ℝ (X i x) (X i x) = 1) :
    covariantTensorDerivative cov T X x ≤ b / r + 2 * r * a := by
  let S := covariantTensorDerivative cov T
  obtain ⟨z, Z, hZ, hmax⟩ := exists_tensor_max F S T r X x hX
  choose Y hY hdY hnY using fun i => exists_normal_unit_field cov hmet z (Z i z) (hZ i)
  have hS : S Y z = S Z z := smoothTensor_congr F S _ _ z hY
  have hTT : T (Fin.tail Y) z = T (Fin.tail Z) z :=
    smoothTensor_congr F T _ _ z (fun i => hY i.succ)
  have hunit : ∀ i, inner ℝ (Y i z) (Y i z) = 1 := fun i => (hnY i).self_of_nhds
  have hlocal : IsLocalMax (fun y => S Y y - r * T (Fin.tail Y) y) z := by
    filter_upwards [Filter.eventually_all.mpr hnY] with y hy
    change S Y y - r * T (Fin.tail Y) y ≤ S Y z - r * T (Fin.tail Y) z
    rw [hS, hTT]
    exact hmax y Y hy
  have hsmooth : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y => S Y y - r * T (Fin.tail Y) y) z :=
    ((S Y).contMDiff.sub (contMDiff_const.mul (T (Fin.tail Y)).contMDiff)) z
  have hder := congrArg (fun L : TangentSpace I z →L[ℝ] ℝ => L (Y 0 z))
    (mvfderiv_localMax hsmooth hlocal)
  change mvfderiv I (fun y => S Y y - r * T (Fin.tail Y) y) z (Y 0 z) = 0 at hder
  have hdiffS := (S Y).contMDiff.mdifferentiable (by simp) z
  have hdiffT := (T (Fin.tail Y)).contMDiff.mdifferentiable (by simp) z
  rw [show (fun y => S Y y - r * T (Fin.tail Y) y) =
    (fun y => S Y y) - (fun _ => r) * (fun y => T (Fin.tail Y) y) from rfl,
    mvfderiv_sub hdiffS (mdifferentiableAt_const.mul hdiffT),
    mvfderiv_mul mdifferentiableAt_const hdiffT, mvfderiv_const] at hder
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_eq_mul, mul_zero, add_zero] at hder
  rw [← covariantTensorDerivative_of_normal F cov S (Y 0) Y z hdY,
    ← covariantTensorDerivative_of_normal F cov T (Y 0) (Fin.tail Y) z (fun i => hdY i.succ),
    Fin.cons_self_tail] at hder
  have hDDz := hDD (Fin.cons (Y 0) Y) z (by
    intro i
    refine Fin.cases (hunit 0) (fun j => hunit j) i)
  have hfirst : S Y z ≤ b / r := (le_div_iff₀ hr).mpr (by
    have hb := (abs_le.mp hDDz).2
    change covariantTensorDerivative cov S (Fin.cons (Y 0) Y) z - r * S Y z = 0 at hder
    nlinarith)
  have hmx := hmax x X hX
  rw [← hS, ← hTT] at hmx
  have hfx := (abs_le.mp (hT (Fin.tail X) x (fun i => hX i.succ))).2
  have hfz := (abs_le.mp (hT (Fin.tail Y) z (fun i => hunit i.succ))).1
  change S X x ≤ _
  nlinarith


include F in
/-- The two-sided compact tensor interpolation bound. -/
lemma tensor_derivative_bound
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {k : ℕ} (T : SmoothTensor (I := I) (M := M) k) (a b r : ℝ) (hr : 0 < r)
    (hT : ∀ (X : Fin k → Fields I M) (x : M),
      (∀ i, inner ℝ (X i x) (X i x) = 1) → |T X x| ≤ a)
    (hDD : ∀ (X : Fin (k + 1 + 1) → Fields I M) (x : M),
      (∀ i, inner ℝ (X i x) (X i x) = 1) →
      |covariantTensorDerivative cov (covariantTensorDerivative cov T) X x| ≤ b)
    (X : Fin (k + 1) → Fields I M) (x : M)
    (hX : ∀ i, inner ℝ (X i x) (X i x) = 1) :
    |covariantTensorDerivative cov T X x| ≤ b / r + 2 * r * a := by
  have hu := tensor_derivative_upper_bound F cov hmet T a b r hr hT hDD X x hX
  have hl := tensor_derivative_upper_bound F cov hmet (-T) a b r hr
    (fun Y y hy => by simpa only [MultilinearMap.neg_apply, ContMDiffMap.coe_neg,
      Pi.neg_apply, abs_neg] using hT Y y hy)
    (fun Y y hy => by simpa only [covariantTensorDerivative_neg, MultilinearMap.neg_apply,
      ContMDiffMap.coe_neg, Pi.neg_apply, abs_neg] using hDD Y y hy) X x hX
  simp only [covariantTensorDerivative_neg, MultilinearMap.neg_apply,
    ContMDiffMap.coe_neg, Pi.neg_apply] at hl
  exact abs_le.mpr ⟨by linarith, hu⟩

/-- A numerical interpolation modulus, uniform over compact Riemannian manifolds. -/
lemma interpolation_parameters (b δ : ℝ) (hb : 0 ≤ b) (hδ : 0 < δ) :
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ b / r + 2 * r * a ≤ δ := by
  let r := 2 * (b + 1) / δ
  have hr : 0 < r := div_pos (by positivity) hδ
  refine ⟨δ / (4 * r), r, by positivity, hr, ?_⟩
  have he : 2 * r * (δ / (4 * r)) = δ / 2 := by field_simp; ring
  have hbr : b / r ≤ δ / 2 := by
    apply (div_le_iff₀ hr).mpr
    have hrδ : r * δ = 2 * (b + 1) := by dsimp [r]; field_simp
    nlinarith
  rw [he]
  linarith

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
