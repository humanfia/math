import Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.Algebra
import Submission.Obl.constant_curvature_sphere.AlgebraicCurvature

set_option maxSynthPendingDepth 4

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.constant_curvature_sphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Subtract the round curvature form before applying the sectional numerator estimate. -/
lemma sectional_defect_bound
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    {κ ε : ℝ} (hε : 0 ≤ ε)
    (hsec : ∀ a b : V, inner ℝ a a = 1 → inner ℝ b b = 1 →
      inner ℝ a b = 0 → |R a b b a - κ| ≤ ε) (a b : V) :
    |R a b b a - κ * (inner ℝ b b * inner ℝ a a - inner ℝ a b * inner ℝ b a)| ≤
      ε * ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  let Q := R - κ • roundCurvatureForm (V := V)
  have hQ (a b c d : V) :
      Q a b c d = R a b c d -
        κ * (inner ℝ b c * inner ℝ a d - inner ℝ a c * inner ℝ b d) := rfl
  have hQfirst (a b c d : V) : Q a b c d = -Q b a c d := by
    rw [hQ, hQ, hfirst a b c d]
    ring
  have hQlast (a b c d : V) : Q a b c d = -Q a b d c := by
    rw [hQ, hQ, hlast a b c d]
    ring
  have hQsec (a b : V) (ha : inner ℝ a a = 1) (hb : inner ℝ b b = 1)
      (hab : inner ℝ a b = 0) : |Q a b b a| ≤ ε := by
    simpa only [hQ, ha, hb, hab, one_mul, zero_mul, sub_zero, mul_one] using hsec a b ha hb hab
  exact Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.sectional_numerator_bound
    Q hQfirst hQlast ε hε hQsec a b

/-- Summing sectional defects over an orthonormal basis controls the Ricci defect. -/
lemma ricci_defect_bound {ι : Type*} [Fintype ι]
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    {κ ε : ℝ} (hε : 0 ≤ ε)
    (hsec : ∀ a b : V, inner ℝ a a = 1 → inner ℝ b b = 1 →
      inner ℝ a b = 0 → |R a b b a - κ| ≤ ε)
    (e : OrthonormalBasis ι ℝ V) (v : V) :
    |(∑ i, R (e i) v v (e i)) - ((Fintype.card ι : ℝ) - 1) * κ * inner ℝ v v| ≤
      (Fintype.card ι : ℝ) * ε * inner ℝ v v := by
  classical
  have hid : (∑ i, κ * (inner ℝ v v * inner ℝ (e i) (e i) -
      inner ℝ (e i) v * inner ℝ v (e i))) =
      ((Fintype.card ι : ℝ) - 1) * κ * inner ℝ v v := by
    simp only [e.inner_eq_ite, ite_true, mul_one, mul_sub, Finset.sum_sub_distrib,
      ← Finset.mul_sum, mul_comm (inner ℝ (e _) v) (inner ℝ v (e _)),
      e.sum_inner_mul_inner v v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [← hid, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |R (e i) v v (e i) -
        κ * (inner ℝ v v * inner ℝ (e i) (e i) - inner ℝ (e i) v * inner ℝ v (e i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ε * inner ℝ v v := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [e.norm_eq_one, one_pow, mul_one, real_inner_self_eq_norm_sq] using
        sectional_defect_bound R hfirst hlast hε hsec (e i) v
    _ = _ := by simp [mul_assoc]

/-- Sectional decay controls the full four-covariant curvature defect. -/
lemma curvature_defect_bound
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hcyc : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    {κ ε : ℝ} (hε : 0 ≤ ε)
    (hsec : ∀ a b : V, inner ℝ a a = 1 → inner ℝ b b = 1 →
      inner ℝ a b = 0 → |R a b b a - κ| ≤ ε) (a b c d : V) :
    |R a b c d - κ*(inner ℝ b c*inner ℝ a d - inner ℝ a c*inner ℝ b d)| ≤
      (8*ε)*‖a‖*‖b‖*‖c‖*‖d‖ := by
  let Q := R - κ • roundCurvatureForm (V := V)
  have hQ (a b c d : V) : Q a b c d = R a b c d -
      κ*(inner ℝ b c*inner ℝ a d - inner ℝ a c*inner ℝ b d) := rfl
  have hQfirst (a b c d : V) : Q a b c d = -Q b a c d := by
    rw [hQ, hQ, hfirst a b c d]
    ring
  have hQlast (a b c d : V) : Q a b c d = -Q a b d c := by
    rw [hQ, hQ, hlast a b c d]
    ring
  have hQcyc (a b c d : V) : Q a b c d + Q b c a d + Q c a b d = 0 := by
    rw [hQ, hQ, hQ, real_inner_comm c a, real_inner_comm c b, real_inner_comm b a]
    linear_combination hcyc a b c d
  have hQsec (a b : V) (ha : inner ℝ a a = 1) (hb : inner ℝ b b = 1)
      (hab : inner ℝ a b = 0) : |Q a b b a| ≤ ε := by
    simpa only [hQ, ha, hb, hab, one_mul, zero_mul, sub_zero, mul_one] using hsec a b ha hb hab
  exact Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.full_curvature_bound
    Q hQfirst hQlast hQcyc ε hε hQsec a b c d

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
