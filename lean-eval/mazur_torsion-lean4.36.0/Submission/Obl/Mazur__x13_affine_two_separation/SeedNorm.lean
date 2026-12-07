import Submission.Obl.Mazur__x13_affine_two_separation.SeedCharts
namespace Submission.Obl.Mazur__x13_affine_two_separation.Seed
open Polynomial QuadraticAlgebra Submission.Lib.LevelThirteenChartPairs
noncomputable section
variable {R : Type*} [CommRing R]
private lemma fits_star {a b : R[X]} (hb : b.natDegree ≤ 3) {z : QuadraticAlgebra R[X] a b}
    {n : ℕ} (hz : Fits n z) : Fits n (star z) := by
  constructor
  · rw [re_star]
    refine (natDegree_add_le _ _).trans (max_le hz.1 (natDegree_mul_le.trans ?_))
    have hi := hz.2
    omega
  · simpa only [im_star,natDegree_neg] using hz.2
private lemma norm_degree_bound {a b : R[X]} (ha : a.natDegree ≤ 6) (hb : b.natDegree ≤ 3)
    {z : QuadraticAlgebra R[X] a b} {n : ℕ} (hz : Fits n z) : z.norm.natDegree ≤ n+n+3+3 := by
  have e := (fits_mul ha hb hz (fits_star hb hz)).1
  rwa [← algebraMap_norm_eq_mul_star,algebraMap_re] at e
theorem norm_front_bound {z : Chart R} {n : ℕ} (hz : Fits n z) : z.norm.natDegree ≤ n+n+3+3 :=
  norm_degree_bound (by unfold gPoly; compute_degree; decide)
    (by rw [natDegree_neg]; unfold hPoly; compute_degree) hz
theorem norm_back_bound {z : Back R} {n : ℕ} (hz : Fits n z) : z.norm.natDegree ≤ n+n+3+3 :=
  norm_degree_bound (by unfold backG; compute_degree; decide)
    (by rw [natDegree_neg]; unfold backH; compute_degree) hz
theorem norm_front {z : Back R} {n : ℕ} (hz : Fits n z) :
    (toFront n z).norm = reflect (n+n+3+3) z.norm := by
  have hb : (-backH R).natDegree ≤ 3 := by rw [natDegree_neg]; unfold backH; compute_degree
  have hparam : reflect 3 (-backH R) = -hPoly R := by
    rw [← reflect_hPoly,reflect_reflect]
  have hs : toFront n (star z) = star (toFront n z) := by
    apply QuadraticAlgebra.ext
    · change reflect (n+3) (z.re + (-backH R)*z.im) =
        reflect (n+3) z.re + (-hPoly R)*reflect n z.im
      rw [reflect_add, add_comm n 3,reflect_mul _ _ hb hz.2,hparam]
    · exact reflect_neg _ _
  have e := front_mul hz (fits_star hb hz)
  rw [← algebraMap_norm_eq_mul_star,hs,← algebraMap_norm_eq_mul_star] at e
  exact (congrArg re e).symm
theorem natDegree_reflect_add_trailing [IsDomain R] {q : R[X]} (hq : q ≠ 0) {n : ℕ}
    (hd : q.natDegree ≤ n) : (reflect n q).natDegree + q.natTrailingDegree = n := by
  have h := reflect_mul (1:R[X]) q (F := n-q.natDegree) (G := q.natDegree)
    (by simp) le_rfl
  rw [Nat.sub_add_cancel hd,one_mul,reflect_one] at h
  change reflect n q = X^(n-q.natDegree)*q.reverse at h
  rw [h,natDegree_mul (pow_ne_zero _ X_ne_zero) (mt reverse_eq_zero.mp hq),natDegree_X_pow]
  have := q.natDegree_eq_reverse_natDegree_add_natTrailingDegree
  omega
end
end Submission.Obl.Mazur__x13_affine_two_separation.Seed
