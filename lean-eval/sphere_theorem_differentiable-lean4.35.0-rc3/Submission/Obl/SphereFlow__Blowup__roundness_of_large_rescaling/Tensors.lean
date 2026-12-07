import Submission.Obl.SphereFlow__Blowup__roundness_of_large_rescaling.Compactness
import Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.Algebra
import Submission.Obl.constant_curvature_sphere.AlgebraicCurvature

set_option maxSynthPendingDepth 5

namespace Submission.Obl.SphereFlow__Blowup__roundness_of_large_rescaling

open Submission.Obl.SphereFlow__PIC2__curvature_compact
open Submission.Obl.constant_curvature_sphere

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def tensorOf
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (e : Fin n → V) : T4 n :=
  fun i j k l => R (e i) (e j) (e l) (e k)

lemma tensorOf_algebraic
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hcyc : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (e : Fin n → V) : Algebraic (tensorOf R e) := by
  refine ⟨fun i j k l => hfirst .., ?_, ?_⟩
  · intro i j k l
    change R (e i) (e j) (e l) (e k) = R (e k) (e l) (e j) (e i)
    rw [curvature_pair_symmetry _ hfirst hlast hcyc,
      hfirst (e l) (e k), hlast (e k) (e l), neg_neg]
  · intro i j k l
    dsimp only [tensorOf]
    rw [hlast (e i) (e j), hlast (e j) (e k), hlast (e k) (e i)]
    linarith [hcyc (e i) (e j) (e k) (e l)]

lemma tensorOf_norm_le
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hcyc : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hsec : ∀ a b : V, inner ℝ a a = 1 → inner ℝ b b = 1 →
      inner ℝ a b = 0 → |R a b b a| ≤ 1)
    (e : OrthonormalBasis (Fin n) ℝ V) : ‖tensorOf R e‖ ≤ 8 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
  intro i
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
  intro j
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
  intro k
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
  intro l
  simpa only [tensorOf, Real.norm_eq_abs, mul_one] using
    Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.unit_curvature_bound
      R hfirst hlast hcyc 1 (by norm_num) hsec (e i) (e j) (e l) (e k)
      (e.norm_eq_one i) (e.norm_eq_one j) (e.norm_eq_one l) (e.norm_eq_one k)

lemma contract_bound (T : T4 n) (a b c d : Fin n → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (hc : ∀ i, |c i| ≤ 1) (hd : ∀ i, |d i| ≤ 1) :
    |contract T a b c d| ≤ (n : ℝ)^4 * ‖T‖ := by
  have hentry (i j k l : Fin n) : |T i j k l| ≤ ‖T‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ l).trans ((norm_le_pi_norm _ k).trans
      ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)))
  have hterm (i j k l : Fin n) :
      |T i j k l * a i * b j * c k * d l| ≤ ‖T‖ := by
    simp only [abs_mul]
    calc
      _ ≤ ‖T‖ * 1 * 1 * 1 * 1 :=
        mul_le_mul (mul_le_mul (mul_le_mul
          (mul_le_mul (hentry i j k l) (ha i) (abs_nonneg _) (norm_nonneg _))
          (hb j) (abs_nonneg _) (by positivity))
          (hc k) (abs_nonneg _) (by positivity)) (hd l) (abs_nonneg _) (by positivity)
      _ = ‖T‖ := by ring
  have hsum : |contract T a b c d| ≤
      ∑ _i : Fin n, ∑ _j : Fin n, ∑ _k : Fin n, ∑ _l : Fin n, ‖T‖ := by
    unfold contract
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => hterm i j k l)
  calc
    _ ≤ _ := hsum
    _ = _ := by simp; ring

/-- Coefficient convergence is uniform on orthonormal pairs. -/
lemma sectional_error_bound
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (e : OrthonormalBasis (Fin n) ℝ V) (κ : ℝ) (u v : V)
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0) :
    |R u v v u - κ| ≤ (n : ℝ)^4 * ‖tensorOf R e - κ • roundTensor n‖ := by
  classical
  let D : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    R - κ • (roundCurvatureForm (V := V))
  have hD : tensorOf D e = tensorOf R e - κ • roundTensor n := by
    funext i j k l
    simp only [tensorOf, D, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      Pi.sub_apply, Pi.smul_apply, roundCurvatureForm_apply, roundTensor,
      e.inner_eq_ite]
    ring
  have hcomb (w : V) : combination (fun i => e i) (fun i => e.repr w i) = w := e.sum_repr w
  have hcoeff (w : V) (hw : inner ℝ w w = 1) (i : Fin n) : |e.repr w i| ≤ 1 := by
    rw [e.repr_apply_apply]
    have hn : ‖w‖ = 1 := by
      rw [norm_eq_sqrt_real_inner, hw, Real.sqrt_one]
    simpa only [e.norm_eq_one i, hn, one_mul] using abs_real_inner_le_norm (e i) w
  have h := contract_bound (tensorOf D e)
    (fun i => e.repr u i) (fun i => e.repr v i)
    (fun i => e.repr u i) (fun i => e.repr v i)
    (hcoeff u hu) (hcoeff v hv) (hcoeff u hu) (hcoeff v hv)
  have hquad : contract (tensorOf D e)
      (fun i => e.repr u i) (fun i => e.repr v i)
      (fun i => e.repr u i) (fun i => e.repr v i) = D u v v u := by
    unfold tensorOf
    simpa only [hcomb] using
      (quadrilinear_combination D (fun i => e i)
        (fun i => e.repr u i) (fun i => e.repr v i)
        (fun i => e.repr u i) (fun i => e.repr v i)).symm
  rw [hquad, hD] at h
  simpa only [D, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    roundCurvatureForm_apply, hu, hv, huv, real_inner_comm v u, one_mul,
    mul_one, zero_mul, sub_zero] using h

end Submission.Obl.SphereFlow__Blowup__roundness_of_large_rescaling
