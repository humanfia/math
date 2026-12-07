import Submission.Lib.LevelThirteenDescent
namespace Submission.Obl.Mazur__x13_affine_reduced_ideal
open Polynomial Submission.Lib.LevelThirteenDescent
local notation "ι" => algebraMap ℚ[X] AffineRing
/-- The second generator of the pair ideal, in the basis `1, Y`. -/
noncomputable def ySub (v : ℚ[X]) : AffineRing := ⟨-v, 1⟩
lemma curve_sub_sq_ne_zero (v : ℚ[X]) : curvePolynomial - v ^ 2 ≠ 0 := by
  intro h
  have e := congrArg (Polynomial.eval 1) (sub_eq_zero.mp h)
  have hn : ¬ IsSquare (17 : ℚ) := by norm_num
  apply hn
  refine ⟨v.eval 1, ?_⟩
  norm_num [curvePolynomial, eval_add, eval_mul, eval_pow, pow_two] at e
  exact e
lemma poly_regular {u : ℚ[X]} (hu : u ≠ 0) : ι u ∈ nonZeroDivisors AffineRing :=
  QuadraticAlgebra.algebraMap_mem_nonZeroDivisors_iff.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mpr hu)
/-- Multiplying the two conjugate generators gives their polynomial factor. -/
lemma ySub_product (v : ℚ[X]) : ySub (-v) * ySub v = ι (curvePolynomial - v ^ 2) := by
  change ySub (-v) * ySub v = ⟨curvePolynomial - v ^ 2, 0⟩
  apply QuadraticAlgebra.ext <;> simp [ySub]
  ring
lemma class_trans {R : Type*} [CommRing R] {I J K : Ideal R}
    (hIJ : SameIdealClass I J) (hJK : SameIdealClass J K) : SameIdealClass I K := by
  obtain ⟨a, b, hab⟩ := hIJ
  obtain ⟨c, d, hcd⟩ := hJK
  refine ⟨c * a, b * d, ?_⟩
  change Ideal.span {(c : R) * (a : R)} * I = Ideal.span {(b : R) * (d : R)} * K
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    mul_assoc, hab, mul_left_comm, hcd, mul_assoc]
lemma pairIdeal_normalize (u v : ℚ[X]) : pairIdeal (normalize u) v = pairIdeal u v := by
  change Ideal.span {ι (normalize u), ySub v} = Ideal.span {ι u, ySub v}
  rw [Ideal.span_insert, Ideal.span_insert]
  congr 1
  apply le_antisymm <;> rw [Ideal.span_singleton_le_span_singleton]
  · exact map_dvd ι (dvd_normalize_iff.mpr (dvd_refl u))
  · exact map_dvd ι (normalize_dvd_iff.mpr (dvd_refl u))
lemma pairIdeal_congr {u v w : ℚ[X]} (h : u ∣ v - w) : pairIdeal u v = pairIdeal u w := by
  obtain ⟨q, hq⟩ := h
  have hw : ySub w = ySub v + ι u * ι q := by
    apply QuadraticAlgebra.ext <;> simp [ySub]
    linear_combination hq
  change Ideal.span {ι u, ySub v} = Ideal.span {ι u, ySub w}
  rw [hw, Ideal.span_pair_add_left_mul]
/-- The complementary factor yields an equivalent ideal after conjugating the ordinate. -/
lemma class_complement {u v t : ℚ[X]} (hu : u ≠ 0) (ht : curvePolynomial - v ^ 2 = u * t) :
    SameIdealClass (pairIdeal u v) (pairIdeal t (-v)) := by
  have hreg := poly_regular (curve_sub_sq_ne_zero v)
  rw [← ySub_product, mul_mem_nonZeroDivisors] at hreg
  refine ⟨⟨ySub (-v), hreg.1⟩, ⟨ι u, poly_regular hu⟩, ?_⟩
  change Ideal.span {ySub (-v)} * Ideal.span {ι u, ySub v} =
    Ideal.span {ι u} * Ideal.span {ι t, ySub (-v)}
  simp only [Ideal.span_mul_span, Set.singleton_mul, Set.image_insert_eq, Set.image_singleton,
    ySub_product, ht, map_mul]
  rw [mul_comm (ySub (-v)) (ι u), Ideal.span_pair_comm]
end Submission.Obl.Mazur__x13_affine_reduced_ideal
