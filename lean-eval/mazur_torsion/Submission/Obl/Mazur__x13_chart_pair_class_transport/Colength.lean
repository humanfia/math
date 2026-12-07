import Submission.Lib.LevelThirteenChartPairs
import Submission.Obl.Mazur__x13_reduced_ideal_half.HalfNorm
namespace Submission.Obl.Mazur__x13_chart_pair_class_transport
open Polynomial Module Submission.Lib.LevelThirteenDescent Submission.Lib.LevelThirteenChartPairs
/-- The sextic has an odd valuation in the rational function field. Consequently
the norm vanishes only at zero in the affine coordinate ring. -/
theorem affine_norm_ne_zero {z : AffineRing} (hz : z ≠ 0) : z.norm ≠ 0 := by
  have hp := Mazur__x13_reduced_ideal_half.curvePolynomial_irreducible.prime
  intro h
  have he : z.re ^ 2 = curvePolynomial * z.im ^ 2 := by
    simpa [QuadraticAlgebra.norm_def, sub_eq_zero, sq, mul_assoc] using h
  by_cases hi : z.im = 0
  · have hr : z.re = 0 := by simpa [hi] using he
    exact hz (QuadraticAlgebra.ext hr hi)
  have hm := congrArg (multiplicity curvePolynomial) he
  rw [multiplicity_mul hp (.of_prime_left hp (mul_ne_zero hp.ne_zero (pow_ne_zero _ hi))),
    multiplicity_self (.of_prime_left hp hp.ne_zero), multiplicity_pow hp, multiplicity_pow hp] at hm
  omega
theorem affine_isDomain : IsDomain AffineRing := by
  have : NoZeroDivisors AffineRing := ⟨fun {a b} hab ↦ by
    by_contra! hn
    exact mul_ne_zero (affine_norm_ne_zero hn.1) (affine_norm_ne_zero hn.2)
      (by simpa using congrArg (fun z : AffineRing ↦ z.norm) hab)⟩
  exact NoZeroDivisors.to_isDomain _
attribute [local instance] affine_isDomain
/-- A nonzero ideal has finite colength in the polynomial lattice. -/
theorem finite_quotient (I : Ideal AffineRing) (hI : I ≠ ⊥) :
    FiniteDimensional ℚ (AffineRing ⧸ I) :=
  ((I.quotientEquivPiSpan (QuadraticAlgebra.basis _ _) hI).restrictScalars ℚ).symm.finiteDimensional
theorem principal_colength {z : AffineRing} (hz : z ≠ 0) :
    colength (Ideal.span {z}) = z.norm.natDegree := by
  rw [colength, finrank_quotient_span_eq_natDegree_norm (QuadraticAlgebra.basis _ _) hz,
    Algebra.norm_apply]
  exact congrArg natDegree (QuadraticAlgebra.det_toLinearMap_eq_norm z)
/-- The cokernel of multiplication by a scalar accounts for the change in colength
when all elements of an ideal are multiplied by that scalar. -/
theorem colength_span_mul {a : AffineRing} (ha : a ≠ 0) {I : Ideal AffineRing} (hI : I ≠ ⊥) :
    colength (Ideal.span {a} * I) = a.norm.natDegree + colength I := by
  let P := Ideal.span {a}
  let J := P * I
  have hP : P ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr ha
  have hJ : J ≠ ⊥ := mul_ne_zero hP hI
  have := finite_quotient J hJ
  let f := (Ideal.Quotient.factorₐ ℚ (show J ≤ P from Ideal.mul_le_left)).toLinearMap
  have hf : Function.Surjective f := Ideal.Quotient.factor_surjective (show J ≤ P from Ideal.mul_le_left)
  let t := (Ideal.Quotient.mkₐ ℚ J).toLinearMap.comp (LinearMap.mulLeft ℚ a)
  have ht : I.restrictScalars ℚ ≤ t.ker := fun x hx ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩)
  let g := (I.restrictScalars ℚ).liftQ t ht
  have hg (x : AffineRing) : g (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J (a*x) := rfl
  have hgi : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro v hv
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective v
    have hz := Ideal.Quotient.eq_zero_iff_mem.mp ((hg v).symm.trans hv)
    obtain ⟨w,hw,he⟩ := Ideal.mem_span_singleton_mul.mp hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mul_left_cancel₀ ha he ▸ hw)
  have hker : f.ker = g.range := by
    ext v
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective v
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
      exact ⟨Ideal.Quotient.mk I y, by rw [hg, ← hy]⟩
    · rintro ⟨y,hy⟩
      obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← hy, hg]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨_,rfl⟩)
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, hker, LinearMap.finrank_range_of_inj hgi] at h
  exact h.symm.trans (congrArg (· + colength I) (principal_colength ha))
end Submission.Obl.Mazur__x13_chart_pair_class_transport
