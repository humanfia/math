import Submission.Obl.Mazur__x13_affine_two_separation.SeedCharts
import Submission.Obl.Mazur__x13_chart_pair_class_transport.IntegralChart
import Submission.Obl.Mazur__x13_affine_two_separation.Model
namespace Submission.Obl.Mazur__x13_affine_two_separation.Seed
open Polynomial QuadraticAlgebra Submission.Lib.LevelThirteenChartPairs
open Submission.Obl.Mazur__x13_chart_pair_class_transport (chart_domain)
noncomputable section
abbrev F := ZMod 2
abbrev P := F[X]
/-- The change of variables X=1+t, Z=W+t²+1 identifies the two special charts. -/
theorem back_principal (hFront : IsPrincipalIdealRing (Chart F)) : IsPrincipalIdealRing (Back F) := by
  have h2 : (2:P) = 0 := CharP.cast_eq_zero P 2
  have h4 : (4:P) = 0 := by linear_combination 2*h2
  have h6 : (6:P) = 0 := by linear_combination 3*h2
  let σ := algEquivAevalXAddC (1:F)
  let f := σ.toRingEquiv.toRingHom
  have hX : f X = X+1 := by simp [f, σ, algEquivAevalXAddC_apply]
  let e := changeGeneratorEquiv (backG F) (-backH F) (1 : Pˣ) (X^2+1)
    (a' := f (gPoly F)) (b' := f (-hPoly F)) (by
      simp only [gPoly, backG, backH, map_mul, map_add, map_one, hX, Units.val_one]
      apply sub_eq_zero.mp
      ring_nf
      simp [h2]) (by
      simp only [hPoly, backH, map_neg, map_add, map_pow, map_one, hX, Units.val_one]
      apply sub_eq_zero.mp
      ring_nf
      simp [h4,h6])
  let g := mapRingHom f (gPoly F) (-hPoly F)
  exact IsPrincipalIdealRing.of_surjective (e.toRingEquiv.toRingHom.comp g)
    (e.surjective.comp (mapRingHom_surjective f _ _ σ.surjective))
theorem redA_star (z : Chart ℤ) : redA (star z) = star (redA z) := by
  let f := Int.castRingHom F
  apply QuadraticAlgebra.ext
  · change (z.re + (-hPoly ℤ) * z.im).map f = z.re.map f + (-hPoly F) * z.im.map f
    simp [hPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_pow]
  · exact Polynomial.map_neg _
theorem redA_X : redA x = scalar F X := by apply QuadraticAlgebra.ext <;> simp [redA,mapChart,x]
private theorem red_overZero : redA (overZero ℤ) = overZero F := by
  apply QuadraticAlgebra.ext <;>
    simp [redA,mapChart,overZero,Polynomial.map_pow,Polynomial.map_neg,Polynomial.map_add]
private theorem prime_of_norm_X (hFront : IsPrincipalIdealRing (Chart F)) {p : Chart F} (hp : p.norm = X) :
    Prime p := by
  let := chart_domain F
  apply Irreducible.prime
  refine ⟨fun h ↦ irreducible_X.not_isUnit (hp ▸ (h.map QuadraticAlgebra.norm)), ?_⟩
  intro a b h
  have he : (X : P) = a.norm*b.norm := by rw [← hp,h,map_mul]
  exact (irreducible_X.isUnit_or_isUnit he).imp isUnit_iff_norm_isUnit.mpr isUnit_iff_norm_isUnit.mpr
/-- A divisor of a power of X lifts up to a special-fibre unit.
The lifted factor has norm exactly (-X) raised to the sum of its multiplicities. -/
theorem lift_dvd_X_pow (hFront : IsPrincipalIdealRing (Chart F)) {τ : Chart F} {r : ℕ}
    (ht : τ ∣ (scalar F X)^r) :
    ∃ (h : Chart ℤ) (e : (Chart F)ˣ) (k : ℕ), τ = redA h * e ∧ h.norm = (-X)^k := by
  let := chart_domain F
  let p := overZero F
  have hn : p.norm = X := (norm_overZero F).trans (CharTwo.neg_eq X)
  have hp := prime_of_norm_X hFront hn
  have hq := prime_of_norm_X hFront ((QuadraticAlgebra.norm_star p).trans hn)
  rw [← hn, algebraMap_norm_eq_mul_star, mul_pow] at ht
  obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ht
  obtain ⟨i,_,hi⟩ := (dvd_prime_pow hp r).mp ha
  obtain ⟨j,_,hj⟩ := (dvd_prime_pow hq r).mp hb
  obtain ⟨e,he⟩ := hi.symm.mul_mul hj.symm
  refine ⟨(overZero ℤ)^i*(star (overZero ℤ))^j, e, i+j, ?_, ?_⟩
  · simpa only [map_mul,map_pow,redA_star,red_overZero] using he.symm
  · simp only [map_mul,map_pow,QuadraticAlgebra.norm_star,norm_overZero,pow_add]
end
end Submission.Obl.Mazur__x13_affine_two_separation.Seed
