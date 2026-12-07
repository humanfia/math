import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Intrinsic

/-! Evaluation bounds from the intrinsic squared norm of a covariant tensor. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

set_option linter.style.haveILetI false

open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets

theorem tensor_product_delta {k n : ℕ} (I J : Fin k → Fin n) :
    (∏ l, if I l = J l then (1 : ℝ) else 0) = if I = J then 1 else 0 := by
  classical
  by_cases h : I = J
  · subst J; simp
  · rw [ite_eq_right h]
    obtain ⟨l, hl⟩ : ∃ l, I l ≠ J l := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    exact Finset.prod_eq_zero (Finset.mem_univ l) (ite_eq_right hl)

theorem tensor_inner_identity {k n : ℕ} (S : (Fin k → Fin n) → ℝ) :
    Shi.inner (fun i j => if i = j then 1 else 0) S S = ∑ J, (S J) ^ 2 := by
  classical
  simp only [Shi.inner, tensor_product_delta]
  apply Finset.sum_congr rfl
  intro I _
  simp [sq]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n k : ℕ}

/-- Cauchy--Schwarz in an orthonormal tensor basis. -/
theorem multilinear_sq_le_components (e : OrthonormalBasis (Fin n) ℝ V)
    (S : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => V) ℝ) (v : Fin k → V) :
    (S v) ^ 2 ≤ (∑ J : Fin k → Fin n, (S (fun l => e (J l))) ^ 2) *
      ∏ l, ‖v l‖ ^ 2 := by
  classical
  rw [Shi.Intr.ml_expand e.toBasis S v]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun J : Fin k → Fin n => S (fun l => e (J l)))
    (fun J : Fin k → Fin n => ∏ l, e.toBasis.repr (v l) (J l))
  have hp : (∑ J : Fin k → Fin n, (∏ l, e.toBasis.repr (v l) (J l)) ^ 2) =
      ∏ l, ‖v l‖ ^ 2 := by
    simp only [← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun (l : Fin k) (i : Fin n) => e.toBasis.repr (v l) i ^ 2)]
    apply Finset.prod_congr rfl
    intro l _
    simpa only [e.coe_toBasis_repr_apply, e.repr_apply_apply] using e.sum_sq_inner_right (v l)
  simpa only [hp, OrthonormalBasis.coe_toBasis] using h

/-- In an orthonormal basis, the inverse Gram matrix is the identity. -/
theorem gramInv_orthonormal (e : OrthonormalBasis (Fin n) ℝ V) :
    Shi.gramInv (innerₗ V) e.toBasis = fun i j => if i = j then 1 else 0 := by
  classical
  have hg : (Matrix.of fun i j => (innerₗ V) (e.toBasis i) (e.toBasis j)) = 1 := by
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply, OrthonormalBasis.coe_toBasis,
      innerₗ_apply_apply]
    exact orthonormal_iff_ite.mp e.orthonormal i j
  funext i j
  simp only [Shi.gramInv, hg, inv_one, Matrix.one_apply]

/-- A unit evaluation is bounded by the square root of the sum of squared
orthonormal components. -/
theorem multilinear_abs_le_sqrt_components (e : OrthonormalBasis (Fin n) ℝ V)
    (S : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => V) ℝ) (v : Fin k → V)
    (hv : ∀ i, ‖v i‖ = 1) :
    |S v| ≤ Real.sqrt (∑ J : Fin k → Fin n, (S (fun l => e (J l))) ^ 2) := by
  apply (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr
  simpa only [sq_abs, hv, one_pow, Finset.prod_const_one, mul_one] using
    multilinear_sq_le_components e S v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  (b : Module.Basis (Fin n) ℝ E) (hF : Shi.Flow T g c R)

/-- The accepted intrinsic norm is the sum of squared orthonormal components. -/
theorem intrinsic_jet_norm_components {t : ℝ} (ht : t ∈ Ioo 0 T) (m : ℕ) (q : M) :
    letI := Bundle.RiemannianBundle.mk (g t)
    ∀ e : OrthonormalBasis (Fin n) ℝ (TangentSpace I q),
      Shi.uI b hF m t q =
        ∑ J : Fin (m + 4) → Fin n, (Shi.Intr.Sml b hF m t q (fun l => e (J l))) ^ 2 := by
  letI := Bundle.RiemannianBundle.mk (g t)
  intro e
  rw [Shi.uI, dite_eq_left ht, Shi.Intr.chart_inner_eq b hF q (mem_chart_source H q) ht m]
  rw [Shi.inner_basis_indep
    (Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.bil
      (E := E) ((g t).inner q))
    (fun v w => (g t).symm q v w) (fun v hv => (g t).pos q v hv)
    (Shi.Intr.Sml b hF m t q) _ e.toBasis]
  change Shi.inner (Shi.gramInv (innerₗ (TangentSpace I q)) e.toBasis)
    (fun J => Shi.Intr.Sml b hF m t q (fun l => e (J l)))
    (fun J => Shi.Intr.Sml b hF m t q (fun l => e (J l))) = _
  rw [gramInv_orthonormal, tensor_inner_identity]

/-- The intrinsic tensor norm controls evaluation on arbitrary unit vectors. -/
theorem intrinsic_jet_unit_bound {t : ℝ} (ht : t ∈ Ioo 0 T) (m : ℕ) (q : M) :
    letI := Bundle.RiemannianBundle.mk (g t)
    ∀ v : Fin (m + 4) → TangentSpace I q, (∀ i, ‖v i‖ = 1) →
      |Shi.Intr.Sml b hF m t q v| ≤ Real.sqrt (Shi.uI b hF m t q) := by
  letI := Bundle.RiemannianBundle.mk (g t)
  intro v hv
  have hn : Module.finrank ℝ (TangentSpace I q) = n := by
    change Module.finrank ℝ E = n
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
  let e := (stdOrthonormalBasis ℝ (TangentSpace I q)).reindex (finCongr hn)
  rw [intrinsic_jet_norm_components b hF ht m q e]
  exact multilinear_abs_le_sqrt_components e (Shi.Intr.Sml b hF m t q) v hv

end Submission.Obl.SphereFlow__pic2_rounding
