import Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi.Trace
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ThreeDRicciAlgebra

/-!
# The scalar gradient in terms of the tracefree Ricci tensor

In a smooth frame orthonormal near the point, the contracted Bianchi identity
gives `dS = 6 div (Ric - S g / 3)`. This is the geometric step that turns
decay of a covariant derivative of the tracefree tensor into scalar oscillation.
-/

open Bundle
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The scalar product rule for directional differentiation. -/
lemma dir_mul (X : Fields I M) (f g : Scalars I M) (x : M) :
    dir X (f * g) x = dir X f x * g x + f x * dir X g x := by
  change mvfderiv I (fun y => f y * g y) x (X x) = _
  rw [mvfderiv_fun_mul (f.contMDiff.mdifferentiable (by simp) x)
    (g.contMDiff.mdifferentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul, dir_apply]
  ring

/-- Constant scalar factors commute with directional differentiation. -/
lemma dir_const_smul (X : Fields I M) (a : ℝ) (f : Scalars I M) (x : M) :
    dir X (a • f) x = a * dir X f x := by
  change mvfderiv I (fun y => a • f y) x (X x) = _
  change mvfderiv I (fun y => a * f y) x (X x) = _
  rw [mvfderiv_fun_mul (mdifferentiable_const (c := a) x)
    (f.contMDiff.mdifferentiable (by simp) x), mvfderiv_const]
  simp only [add_apply, smul_apply, zero_apply,
    smul_eq_mul, mul_zero, add_zero, dir_apply]

variable [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- Scalar curvature computed in the supplied frame. -/
noncomputable def frameScalar (e : Fin (Module.finrank ℝ E) → Fields I M) : Scalars I M :=
  ∑ i, ric cov e (e i) (e i)

/-- The tracefree Ricci pairing in dimension three. -/
noncomputable def frameTracefreeRicci (e : Fin (Module.finrank ℝ E) → Fields I M)
    (A B : Fields I M) : Scalars I M :=
  ric cov e A B - (1 / 3 : ℝ) • (frameScalar cov e * pairing A B)

/-- Covariant differentiation of the tracefree Ricci pairing. -/
noncomputable def frameTracefreeRicciDeriv (e : Fin (Module.finrank ℝ E) → Fields I M)
    (X A B : Fields I M) : Scalars I M :=
  dir X (frameTracefreeRicci cov e A B) -
    frameTracefreeRicci cov e (nabla cov X A) B -
    frameTracefreeRicci cov e A (nabla cov X B)

omit [T2Space M] in
/-- Metric compatibility cancels the differentiated metric terms. -/
lemma frameTracefreeRicciDeriv_eq
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (X A B : Fields I M) (x : M) :
    frameTracefreeRicciDeriv cov e X A B x =
      (dir X (ric cov e A B) x - ric cov e (nabla cov X A) B x -
        ric cov e A (nabla cov X B) x) -
      (1 / 3 : ℝ) * dir X (frameScalar cov e) x * inner ℝ (A x) (B x) := by
  have hm := congrArg (fun f : Scalars I M => f x) (direction_pairing cov hmet X A B)
  change dir X (pairing A B) x =
    inner ℝ (nabla cov X A x) (B x) + inner ℝ (A x) (nabla cov X B x) at hm
  simp only [frameTracefreeRicciDeriv, frameTracefreeRicci, map_sub,
    ContMDiffMap.coe_sub, Pi.sub_apply, dir_const_smul, dir_mul,
    ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    ContMDiffMap.coe_mul, Pi.mul_apply, pairing_apply, hm]
  ring

omit [T2Space M] in
/-- The frame contraction of a scalar differential is that differential. -/
lemma frame_sum_direction
    (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (he : ∀ i j, inner ℝ (e i x) (e j x) = if i = j then 1 else 0)
    (X : Fields I M) (f : Scalars I M) :
    (∑ i, dir (e i) f x * inner ℝ (e i x) (X x)) = dir X f x := by
  have hs := congrArg (fun v : TangentSpace I x => mvfderiv I f x v) (frame_sum e x he X)
  change mvfderiv I f x (fieldEval x (∑ i, inner ℝ (e i x) (X x) • e i)) = _ at hs
  simp only [map_sum, map_smul, fieldEval, LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_mul] at hs
  simpa only [dir_apply, mul_comm] using hs

/-- The three-dimensional tracefree form of the contracted Bianchi identity. -/
theorem scalar_direction_eq_tracefree_divergence
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0)
    (X : Fields I M) :
    dir X (frameScalar cov e) x =
      6 * ∑ i, frameTracefreeRicciDeriv cov e (e i) (e i) X x := by
  have hB := bianchi_fields cov htor hmet e x he X
  have hS := frame_sum_direction e x he.self_of_nhds X (frameScalar cov e)
  have hsum : (∑ i, frameTracefreeRicciDeriv cov e (e i) (e i) X x) =
      (∑ i, (dir (e i) (ric cov e (e i) X) x -
        ric cov e (nabla cov (e i) (e i)) X x -
        ric cov e (e i) (nabla cov (e i) X) x)) -
        (1 / 3 : ℝ) * dir X (frameScalar cov e) x := by
    simp only [frameTracefreeRicciDeriv_eq cov hmet, Finset.sum_sub_distrib]
    congr 1
    calc
      _ = (1 / 3 : ℝ) * ∑ i, dir (e i) (frameScalar cov e) x * inner ℝ (e i x) (X x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hS]
  change _ = (1 / 2 : ℝ) * dir X (frameScalar cov e) x at hB
  linarith

/-- A bound on the contracted covariant tracefree derivative bounds the scalar
differential; in dimension three the componentwise constant is `18`. -/
theorem abs_scalar_direction_le_of_tracefree_derivative
    (hdim : Module.finrank ℝ E = 3) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0)
    (X : Fields I M) {B : ℝ}
    (hb : ∀ i, |frameTracefreeRicciDeriv cov e (e i) (e i) X x| ≤ B) :
    |dir X (frameScalar cov e) x| ≤ 18 * B := by
  rw [scalar_direction_eq_tracefree_divergence cov htor hmet e x he X,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  calc
    _ ≤ 6 * ∑ i, |frameTracefreeRicciDeriv cov e (e i) (e i) X x| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 6 * ∑ _i : Fin (Module.finrank ℝ E), B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hb i) (by norm_num)
    _ = 18 * B := by simp [hdim]; ring

/-- Contracted Bianchi bounds a Ricci derivative by derivatives of its tracefree
part. Both the specified derivative and its divergence components are needed. -/
theorem abs_ricci_deriv_le_of_tracefree_derivative
    (hdim : Module.finrank ℝ E = 3) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0)
    (X : Fields I M) {B : ℝ}
    (hder : ∀ i j, |frameTracefreeRicciDeriv cov e X (e i) (e j) x| ≤ B)
    (hdiv : ∀ i, |frameTracefreeRicciDeriv cov e (e i) (e i) X x| ≤ B)
    (i j : Fin (Module.finrank ℝ E)) :
    |dir X (ric cov e (e i) (e j)) x - ric cov e (nabla cov X (e i)) (e j) x -
      ric cov e (e i) (nabla cov X (e j)) x| ≤ 7 * B := by
  have hs := abs_scalar_direction_le_of_tracefree_derivative cov hdim htor hmet e x he X hdiv
  have hi : |inner ℝ (e i x) (e j x)| ≤ 1 := by
    rw [he.self_of_nhds i j]
    split_ifs <;> norm_num
  have hp : |(1 / 3 : ℝ) * dir X (frameScalar cov e) x * inner ℝ (e i x) (e j x)| ≤ 6 * B := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    calc
      _ ≤ (1 / 3 : ℝ) * |dir X (frameScalar cov e) x| * 1 := by gcongr
      _ ≤ (1 / 3 : ℝ) * (18 * B) * 1 := by gcongr
      _ = _ := by ring
  have h := frameTracefreeRicciDeriv_eq cov hmet e X (e i) (e j) x
  have heq : dir X (ric cov e (e i) (e j)) x - ric cov e (nabla cov X (e i)) (e j) x -
      ric cov e (e i) (nabla cov X (e j)) x =
    frameTracefreeRicciDeriv cov e X (e i) (e j) x +
      (1 / 3 : ℝ) * dir X (frameScalar cov e) x * inner ℝ (e i x) (e j x) := by linarith
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add (hder i j) hp).trans_eq (by ring))

/-- In three dimensions the full curvature derivative is controlled by the
tracefree Ricci derivative. This uses the algebraic curvature symmetries of
the differentiated tensor and contracted Bianchi. -/
theorem abs_drm_le_of_tracefree_derivative
    (hdim : Module.finrank ℝ E = 3) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0)
    (X : Fields I M) {B : ℝ} (hB : 0 ≤ B)
    (hder : ∀ i j, |frameTracefreeRicciDeriv cov e X (e i) (e j) x| ≤ B)
    (hdiv : ∀ i, |frameTracefreeRicciDeriv cov e (e i) (e i) X x| ≤ B)
    (i j k l : Fin (Module.finrank ℝ E)) :
    |drm cov X (e i) (e j) (e k) (e l) x| ≤ 42 * B := by
  have hRc : ∀ j k, |∑ i, drm cov X (e i) (e j) (e k) (e i) x| ≤ 7 * B := by
    intro j k
    rw [trace_drm cov htor hmet e x he]
    exact abs_ricci_deriv_le_of_tracefree_derivative cov hdim htor hmet e x he X hder hdiv j k
  have h := abs_riemann_le_of_ricci_bound hdim
    (fun i j k l => drm cov X (e i) (e j) (e k) (e l) x)
    (fun i j k l => drm_first cov hmet X (e i) (e j) (e k) (e l) x)
    (fun i j k l => drm_last cov htor hmet X (e i) (e j) (e k) (e l) x)
    (fun i j k l => drm_pair cov htor hmet X (e i) (e j) (e k) (e l) x)
    (by positivity : 0 ≤ 7 * B) hRc i j k l
  convert h using 1
  ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
