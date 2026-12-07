import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TracefreeBianchi

/-!
# Squared norms of tracefree Ricci derivatives in an orthonormal frame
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
  [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The squared norm of the tracefree Ricci derivative in the supplied frame. -/
noncomputable def frameTracefreeGradientSq
    (e : Fin (Module.finrank ℝ E) → Fields I M) : Scalars I M :=
  ∑ i, ∑ j, ∑ k, (frameTracefreeRicciDeriv cov e (e i) (e j) (e k)) ^ 2

lemma frameTracefreeGradientSq_apply (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M) :
    frameTracefreeGradientSq cov e x =
      ∑ i, ∑ j, ∑ k, (frameTracefreeRicciDeriv cov e (e i) (e j) (e k) x) ^ 2 := by
  simp only [frameTracefreeGradientSq, scalar_sum_apply,
    ContMDiffMap.coe_pow, Pi.pow_apply]

lemma frameTracefreeGradientSq_nonneg (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M) :
    0 ≤ frameTracefreeGradientSq cov e x := by
  rw [frameTracefreeGradientSq_apply]
  positivity

lemma tracefree_deriv_component_sq_le (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    (frameTracefreeRicciDeriv cov e (e i) (e j) (e k) x) ^ 2 ≤
      frameTracefreeGradientSq cov e x := by
  rw [frameTracefreeGradientSq_apply]
  calc
    _ ≤ ∑ k', (frameTracefreeRicciDeriv cov e (e i) (e j) (e k') x) ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    _ ≤ ∑ j', ∑ k', (frameTracefreeRicciDeriv cov e (e i) (e j') (e k') x) ^ 2 := by
      apply Finset.single_le_sum (a := j)
      · intro _ _; positivity
      · exact Finset.mem_univ j
    _ ≤ _ := by
      apply Finset.single_le_sum (a := i)
      · intro _ _; positivity
      · exact Finset.mem_univ i

lemma abs_tracefree_deriv_component_le_sqrt
    (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    |frameTracefreeRicciDeriv cov e (e i) (e j) (e k) x| ≤
      Real.sqrt (frameTracefreeGradientSq cov e x) := by
  apply Real.le_sqrt_of_sq_le
  simpa only [sq_abs] using tracefree_deriv_component_sq_le cov e x i j k

/-- Contracted Bianchi gives `|∇S|² ≤ 108 |∇Ric°|²` in dimension three. -/
theorem scalar_gradient_frame_sq_le
    (hdim : Module.finrank ℝ E = 3) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0) :
    (∑ k, (dir (e k) (frameScalar cov e) x) ^ 2) ≤
      108 * frameTracefreeGradientSq cov e x := by
  have hk (k : Fin (Module.finrank ℝ E)) :
      (dir (e k) (frameScalar cov e) x) ^ 2 ≤
        108 * ∑ i, (frameTracefreeRicciDeriv cov e (e i) (e i) (e k) x) ^ 2 := by
    rw [scalar_direction_eq_tracefree_divergence cov htor hmet e x he]
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i => frameTracefreeRicciDeriv cov e (e i) (e i) (e k) x)
    simp only [Finset.card_univ, Fintype.card_fin, hdim, Nat.cast_ofNat] at h
    nlinarith
  have hdiag : (∑ k, ∑ i, (frameTracefreeRicciDeriv cov e (e i) (e i) (e k) x) ^ 2) ≤
      frameTracefreeGradientSq cov e x := by
    rw [frameTracefreeGradientSq_apply, Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.single_le_sum (a := i)
      (f := fun j => ∑ k, (frameTracefreeRicciDeriv cov e (e i) (e j) (e k) x) ^ 2)
    · intro _ _; positivity
    · exact Finset.mem_univ i
  calc
    _ ≤ ∑ k, 108 * ∑ i, (frameTracefreeRicciDeriv cov e (e i) (e i) (e k) x) ^ 2 :=
      Finset.sum_le_sum fun k _ => hk k
    _ = 108 * ∑ k, ∑ i, (frameTracefreeRicciDeriv cov e (e i) (e i) (e k) x) ^ 2 := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiag (by norm_num)

omit [T2Space M] in
/-- Parseval for an orthonormal frame evaluated on a smooth field. -/
lemma frame_inner_sq_sum (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (he : ∀ i j, inner ℝ (e i x) (e j x) = if i = j then 1 else 0) (X : Fields I M) :
    (∑ i, (inner ℝ (e i x) (X x)) ^ 2) = inner ℝ (X x) (X x) := by
  have h := congrArg (fun v : TangentSpace I x => inner ℝ v (X x)) (frame_sum e x he X)
  change inner ℝ (fieldEval x (∑ i, inner ℝ (e i x) (X x) • e i)) (X x) = _ at h
  simp only [map_sum, map_smul, fieldEval, LinearMap.coe_mk, AddHom.coe_mk,
    sum_inner, real_inner_smul_left] at h
  simpa only [pow_two] using h

/-- The directional form of the scalar gradient bound, for an arbitrary field. -/
theorem scalar_direction_sq_le_tracefree_gradient
    (hdim : Module.finrank ℝ E = 3) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0)
    (X : Fields I M) :
    (dir X (frameScalar cov e) x) ^ 2 ≤
      108 * frameTracefreeGradientSq cov e x * inner ℝ (X x) (X x) := by
  rw [← frame_sum_direction e x he.self_of_nhds X (frameScalar cov e)]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => dir (e i) (frameScalar cov e) x) (fun i => inner ℝ (e i x) (X x))
  exact h.trans ((mul_le_mul_of_nonneg_right
    (scalar_gradient_frame_sq_le cov hdim htor hmet e x he) (by positivity)).trans_eq
      (by rw [frame_inner_sq_sum e x he.self_of_nhds X]))

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
