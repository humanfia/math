import Submission.Obl.Mazur__x13_affine_reduced_ideal.Pair
namespace Submission.Obl.Mazur__x13_affine_reduced_ideal
open Polynomial Submission.Lib.LevelThirteenDescent Submodule.IsPrincipal
local notation "ι" => algebraMap ℚ[X] AffineRing
/-- Divide out the generator of the ideal of second coordinates. -/
lemma primitive_factor (I : Ideal AffineRing) (hI : I ≠ ⊥) :
    ∃ (J : Ideal AffineRing) (v : ℚ[X]), SameIdealClass I J ∧ ySub v ∈ J := by
  let D : Ideal ℚ[X] := (I.restrictScalars ℚ[X]).map (QuadraticAlgebra.imₗ curvePolynomial 0)
  let d := generator D
  have him (z : AffineRing) (hz : z ∈ I) : d ∣ z.im :=
    (mem_iff_generator_dvd D).mp ⟨z, hz, rfl⟩
  have hdiv (z : AffineRing) (hz : z ∈ I) : ι d ∣ z := by
    apply QuadraticAlgebra.algebraMap_dvd_iff.mpr
    refine ⟨?_, him z hz⟩
    simpa using him ((⟨0, 1⟩ : AffineRing) * z) (I.mul_mem_left _ hz)
  have hd : d ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hne⟩ := (Submodule.ne_bot_iff I).mp hI
    exact hne (by simpa [h0] using hdiv x hx)
  let J : Ideal AffineRing := Submodule.comap (LinearMap.mul AffineRing AffineRing (ι d)) I
  have hfactor : I = Ideal.span {ι d} * J := by
    apply (Ideal.eq_span_singleton_mul I J).mpr
    refine ⟨?_, fun _ hz => hz⟩
    intro x hx
    obtain ⟨q, hq⟩ := hdiv x hx
    exact ⟨q, show ι d * q ∈ I from hq ▸ hx, hq.symm⟩
  obtain ⟨z, hz, he⟩ : ∃ z ∈ I, z.im = d := generator_mem D
  obtain ⟨w, hw⟩ := hdiv z hz
  have hwim : w.im = 1 := by
    apply mul_left_cancel₀ hd
    simpa [hw] using he
  have hwJ : w ∈ J := show ι d * w ∈ I from hw ▸ hz
  refine ⟨J, -w.re, ⟨1, ⟨ι d, poly_regular hd⟩, by simpa using hfactor⟩, ?_⟩
  have heq : ySub (-w.re) = w := QuadraticAlgebra.ext (neg_neg _) hwim.symm
  rwa [heq]
/-- Once an ideal contains `Y - v`, contracting it to the polynomial ring gives its
other triangular generator. -/
lemma pair_of_ySub_mem (J : Ideal AffineRing) (v : ℚ[X]) (hv : ySub v ∈ J) :
    ∃ u : ℚ[X], u ∣ curvePolynomial - v ^ 2 ∧ J = pairIdeal u v := by
  let H := Ideal.comap ι J
  let u := generator H
  have hu (p : ℚ[X]) : ι p ∈ J ↔ u ∣ p := mem_iff_generator_dvd H
  have hdvd : u ∣ curvePolynomial - v ^ 2 := by
    apply (hu _).mp
    rw [← ySub_product]
    exact J.mul_mem_left _ hv
  refine ⟨u, hdvd, le_antisymm ?_ ?_⟩
  · intro z hz
    have he : z - ι z.im * ySub v = ι (z.re + z.im * v) := by
      apply QuadraticAlgebra.ext <;> simp [ySub]
    have hm := J.sub_mem hz (J.mul_mem_left (ι z.im) hv)
    rw [he] at hm
    obtain ⟨q, hq⟩ := (hu _).mp hm
    refine Ideal.mem_span_pair.mpr ⟨ι q, ι z.im, ?_⟩
    change ι q * ι u + ι z.im * ySub v = z
    rw [← map_mul, mul_comm q u, ← hq, ← he, sub_add_cancel]
  · apply Ideal.span_le.mpr
    rintro x (rfl | rfl)
    · exact generator_mem H
    · exact hv
end Submission.Obl.Mazur__x13_affine_reduced_ideal
