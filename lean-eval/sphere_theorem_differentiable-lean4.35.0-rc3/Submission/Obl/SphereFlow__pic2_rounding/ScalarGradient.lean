import Submission.Obl.SphereFlow__pic2_rounding.OrthonormalFields
import Submission.Obl.SphereFlow__pic2_rounding.AlternatingSchur

/-! Passing curvature derivative bounds to normalized scalar curvature. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

set_option linter.unusedSectionVars false

/-- An average over the off-diagonal entries preserves a uniform bound. -/
theorem abs_offDiagonal_sum_le {n : ℕ} (a : Fin n → Fin n → ℝ) {L : ℝ}
    (hz : ∀ i, a i i = 0) (ha : ∀ i j, |a i j| ≤ L) :
    |∑ i, ∑ j, a i j| ≤ (n : ℝ) * ((n : ℝ) - 1) * L := by
  classical
  have hterm (i j : Fin n) : |a i j| ≤ L - if i = j then L else 0 := by
    by_cases h : i = j
    · subst j; simp [hz]
    · simpa [h] using ha i j
  calc
    _ ≤ ∑ i, |∑ j, a i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |a i j| := Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (L - if i = j then L else 0) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = _ := by simp [Finset.sum_sub_distrib]; ring

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- A unit bound for `∇Rm` gives the same bound for the differential of
scalar curvature divided by `n(n-1)`. -/
theorem normalized_scalar_gradient_bound
    (hn : 2 ≤ Module.finrank ℝ E) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (κ : Scalars I M)
    (htrace : ∀ (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M),
      (∀ i j, inner ℝ (e i x) (e j x) = if i = j then 1 else 0) →
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ x =
        ∑ i, ∑ j, rm cov (e i) (e j) (e j) (e i) x)
    {ε : ℝ}
    (hD : ∀ (A : Fields I M) (X : Fin 4 → Fields I M) (x : M),
      ‖A x‖ = 1 → UnitFields X x → |drm cov A (X 0) (X 1) (X 3) (X 2) x| ≤ ε)
    (x : M) (v : TangentSpace I x) (hv : ‖v‖ = 1) :
    |mvfderiv I κ x v| ≤ ε := by
  classical
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    stdOrthonormalBasis ℝ (TangentSpace I x)
  obtain ⟨e, _, he⟩ := exists_local_orthonormal_fields x b
    (orthonormal_iff_ite.mp b.orthonormal)
  obtain ⟨V, hV, hVx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) v
  let A : Fields I M := ⟨V, hV⟩
  have hA : A x = v := hVx
  have hunit (i : Fin (Module.finrank ℝ E)) : ‖e i x‖ = 1 := by
    have h := he.self_of_nhds i i
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (e i x)]
  let d : ℝ := (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1)
  let μ : Scalars I M := ⟨fun _ => d, contMDiff_const⟩
  let S : Scalars I M := ∑ i, ric cov e (e i) (e i)
  have heq : (S : M → ℝ) =ᶠ[𝓝 x] (μ * κ : Scalars I M) := by
    filter_upwards [he] with y hy
    change S y = d * κ y
    rw [htrace e y hy]
    simp only [S, scalar_sum_apply, ric_apply]
    exact Finset.sum_comm
  have hdir : dir A S x = dir A (μ * κ) x := by
    change mvfderiv I S x (A x) = mvfderiv I (μ * κ) x (A x)
    unfold mvfderiv
    rw [heq.mfderiv_eq]
    rfl
  have hμ : dir A μ x = 0 := by
    change mvfderiv I (fun _ : M => d) x (A x) = 0
    rw [mvfderiv_const]
    rfl
  have hsum := double_trace_drm cov htor hmet e x he A
  change (∑ i, ∑ j, drm cov A (e j) (e i) (e i) (e j) x) = dir A S x at hsum
  rw [hdir, schur_dir_mul] at hsum
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
    hμ, zero_mul, zero_add, dir_apply, hA] at hsum
  change (∑ i, ∑ j, drm cov A (e j) (e i) (e i) (e j) x) = d * mvfderiv I κ x v at hsum
  have hz (i : Fin (Module.finrank ℝ E)) : drm cov A (e i) (e i) (e i) (e i) x = 0 := by
    have h := drm_first cov hmet A (e i) (e i) (e i) (e i) x
    linarith
  have hsmall (i j : Fin (Module.finrank ℝ E)) :
      |drm cov A (e j) (e i) (e i) (e j) x| ≤ ε := by
    apply hD A ![e j, e i, e j, e i] x (by rw [hA]; exact hv)
    intro k
    fin_cases k <;> simp [hunit]
  have hbound := abs_offDiagonal_sum_le
    (fun i j : Fin (Module.finrank ℝ E) => drm cov A (e j) (e i) (e i) (e j) x) hz hsmall
  rw [hsum, abs_mul] at hbound
  have hnR : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hd : 0 < d := mul_pos (by linarith) (by linarith)
  rw [abs_of_pos hd] at hbound
  exact (mul_le_mul_iff_right₀ hd).mp hbound

end Submission.Obl.SphereFlow__pic2_rounding
