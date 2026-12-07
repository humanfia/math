import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Sectional

set_option backward.isDefEq.respectTransparency false

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Blowup__shi_controlled_slices

open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Shi Shi.Intr

/-- A component bound in an orthonormal basis controls every multilinear evaluation. -/
theorem multilinear_bound_of_components
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n k : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ V) (S : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => V) ℝ)
    (A : ℝ) (hA : 0 ≤ A) (hS : ∀ J : Fin k → Fin n, |S (fun l => e (J l))| ≤ A)
    (v : Fin k → V) : |S v| ≤ (n : ℝ) ^ k * A * ∏ l, ‖v l‖ := by
  classical
  have hre (w : V) (i : Fin n) : |e.toBasis.repr w i| ≤ ‖w‖ := by
    change |e.repr w i| ≤ ‖w‖
    rw [e.repr_apply_apply]
    simpa only [e.norm_eq_one, one_mul] using abs_real_inner_le_norm (e i) w
  rw [ml_expand e.toBasis S v]
  calc |∑ J : Fin k → Fin n, S (fun l => e.toBasis (J l)) * ∏ l, e.toBasis.repr (v l) (J l)|
      ≤ ∑ J : Fin k → Fin n, |S (fun l => e (J l)) * ∏ l, e.toBasis.repr (v l) (J l)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _J : Fin k → Fin n, A * ∏ l, ‖v l‖ := by
      apply Finset.sum_le_sum
      intro J _
      rw [abs_mul, Finset.abs_prod]
      exact mul_le_mul (hS J) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun l _ => hre (v l) (J l))) (by positivity) hA
    _ = (n : ℝ) ^ k * A * ∏ l, ‖v l‖ := by simp [mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (hF : Shi.Flow T g c R)

/-- Bound arbitrary tensor arguments by the intrinsic norm and their metric lengths. -/
theorem intrinsic_contraction_bound {t : ℝ} (ht : t ∈ Ioo 0 T) (m : ℕ) (q : M)
    (v : Fin (m + 4) → TangentSpace I q) :
    |Sml b hF m t q v| ≤ (Module.finrank ℝ E : ℝ) ^ (m + 4) *
      Real.sqrt (uI b hF m t q) * ∏ l, Real.sqrt ((g t).inner q (v l) (v l)) := by
  classical
  let S : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (m + 4) => E) ℝ := Sml b hF m t q
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
  let e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I q) :=
    stdOrthonormalBasis ℝ (TangentSpace I q)
  let gf := bil (E := E) ((g t).inner q)
  let δ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ := fun i j => if i = j then 1 else 0
  have hG (i j) : gf (e i) (e j) = δ i j := by
    change inner ℝ (e i) (e j) = _
    exact orthonormal_iff_ite.mp e.orthonormal i j
  have hM : Matrix.of (fun i j => gf (e i) (e j)) = 1 := by
    ext i j
    exact hG i j
  have hP : gramInv gf e.toBasis = δ := by
    unfold gramInv
    change (fun i j => (Matrix.of (fun a d => gf (e a) (e d)))⁻¹ i j) = δ
    rw [hM, inv_one]
    rfl
  have hn : inner δ (fun J => S (fun l => e (J l))) (fun J => S (fun l => e (J l))) =
      uI b hF m t q := by
    rw [uI, dite_eq_left ht, chart_inner_eq b hF q (mem_chart_source H q) ht m]
    rw [← hP]
    exact (inner_basis_indep gf (fun v w => (g t).symm q v w)
      (fun v hv => (g t).pos q v hv) S e.toBasis
      (frameBasis (I := I) b q q (mem_chart_source H q)))
  have hcoef (J : Fin (m + 4) → Fin (Module.finrank ℝ E)) :
      |S (fun l => e (J l))| ≤ Real.sqrt (uI b hF m t q) := by
    have hh := sq_le_inner δ δ (by change (1 : Matrix _ _ ℝ).PosDef; exact Matrix.PosDef.one)
      (by intro i j; simp [δ]) (fun J => S (fun l => e (J l))) J
    rw [hn] at hh
    simp only [δ, ite_true, Finset.prod_const_one, mul_one] at hh
    have hsq := Real.sq_sqrt (sb_uI_nonneg b hF q ht m)
    have hroot := Real.sqrt_nonneg (uI b hF m t q)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hh := multilinear_bound_of_components e S (Real.sqrt (uI b hF m t q))
    (Real.sqrt_nonneg _) hcoef v
  have hnorm (w : TangentSpace I q) : ‖w‖ = Real.sqrt ((g t).inner q w w) :=
    norm_eq_sqrt_real_inner w
  convert hh using 1 <;> simp only [hnorm] <;> rfl

/-- After scaling a metric by `Q`, the estimate `|∇²Rm|² ≤ L Q⁴` becomes uniform. -/
theorem scaled_second_contraction {t Q L : ℝ} (ht : t ∈ Ioo 0 T)
    (hQ : 0 < Q) (hL : 0 < L) (q : M)
    (hu : uI b hF 2 t q ≤ L * Q ^ 4)
    (v : Fin 6 → TangentSpace I q)
    (hv : ∀ i, Q * (g t).inner q (v i) (v i) = 1) :
    |Q * Sml b hF 2 t q v| ≤ (Module.finrank ℝ E : ℝ) ^ 6 * Real.sqrt L := by
  let a := Real.sqrt Q
  have ha : 0 < a := Real.sqrt_pos.mpr hQ
  have ha2 : a ^ 2 = Q := Real.sq_sqrt hQ.le
  have hlen (i : Fin 6) : Real.sqrt ((g t).inner q (v i) (v i)) = 1 / a := by
    have hval : (g t).inner q (v i) (v i) = (1 / a) ^ 2 := by
      apply (mul_left_cancel₀ hQ.ne')
      rw [hv i]
      field_simp [ha.ne']
      exact ha2
    rw [hval, Real.sqrt_sq (by positivity)]
  have hroot : Real.sqrt (uI b hF 2 t q) ≤ Real.sqrt L * Q ^ 2 := by
    have hh := Real.sqrt_le_sqrt hu
    rw [Real.sqrt_mul hL.le, show Q ^ 4 = (Q ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg Q)] at hh
    exact hh
  have hh := intrinsic_contraction_bound b hF ht 2 q v
  simp only [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
  calc |Q * Sml b hF 2 t q v| = Q * |Sml b hF 2 t q v| := by rw [abs_mul, abs_of_pos hQ]
    _ ≤ Q * ((Module.finrank ℝ E : ℝ) ^ 6 * Real.sqrt (uI b hF 2 t q) * (1 / a) ^ 6) :=
      mul_le_mul_of_nonneg_left hh hQ.le
    _ ≤ Q * ((Module.finrank ℝ E : ℝ) ^ 6 * (Real.sqrt L * Q ^ 2) * (1 / a) ^ 6) := by gcongr
    _ = (Module.finrank ℝ E : ℝ) ^ 6 * Real.sqrt L := by
      rw [← ha2]
      field_simp

end Submission.Obl.SphereFlow__Blowup__shi_controlled_slices
