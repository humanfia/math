import Mathlib
/-! Adapted from: here:o024 (eb3308a). -/
namespace Submission.Lib.NormalLineModel
open Polynomial Algebra
open scoped Polynomial
noncomputable section
/-- A coefficient with denominators dividing a prime power and an integer
prime to that prime has no denominator. -/
private theorem coefficient_of_two_denominators {D K : Type*} [CommRing D] [IsDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K] {p b : D}
    (hp : Prime p) (hb : ¬p ∣ b) (n : ℕ) (x : K)
    (h₁ : x * (algebraMap D K p)^n ∈ Set.range (algebraMap D K))
    (h₂ : x * (algebraMap D K b)^n ∈ Set.range (algebraMap D K)) :
    x ∈ Set.range (algebraMap D K) := by
  let i := algebraMap D K
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  have uv : u*b^n = p^n*v := IsFractionRing.injective D K (by
    simp only [map_mul, map_pow, hu, hv]
    ring)
  obtain ⟨a, ha⟩ := hp.pow_dvd_of_dvd_mul_right n (fun h ↦ hb (hp.dvd_of_dvd_pow h)) ⟨v, uv⟩
  refine ⟨a, mul_right_cancel₀ (pow_ne_zero n ((map_ne_zero_iff i (IsFractionRing.injective D K)).mpr hp.ne_zero)) ?_⟩
  rw [← hu, ha, map_mul, map_pow, mul_comm]
/-- Integral elements in a finite extension are saturated with respect to
denominators from two relatively prime scalars of the base. -/
theorem integral_of_two_denominators (D K L : Type*) [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Field K] [Field L] [Algebra D K] [IsFractionRing D K] [Algebra D L] [Algebra K L]
    [IsScalarTower D K L] [Algebra.IsAlgebraic K L] {p b : D} (hp : Prime p) (hb : ¬p ∣ b)
    (x : L) (h₁ : IsIntegral D (p • x)) (h₂ : IsIntegral D (b • x)) : IsIntegral D x := by
  let i := algebraMap D K
  let f := minpoly K x
  have hx : IsIntegral K x := isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic x)
  have hc (a : D) (ha : a ≠ 0) (hin : IsIntegral D (a • x)) (j : ℕ) :
      f.coeff j * (i a)^(f.natDegree-j) ∈ Set.range i := by
    refine ⟨(minpoly D (a • x)).coeff j, ?_⟩
    have hs : minpoly K (a • x) = f.scaleRoots (i a) := by
      rw [← IsScalarTower.algebraMap_smul K a x]
      exact IsIntegrallyClosed.minpoly_smul ((map_ne_zero_iff i (IsFractionRing.injective D K)).mpr ha) hx
    have e := (minpoly.isIntegrallyClosed_eq_field_fractions' K hin).symm.trans hs
    simpa only [coeff_map, coeff_scaleRoots] using congrArg (fun P : K[X] => P.coeff j) e
  have lift : f ∈ Polynomial.lifts i := (lifts_iff_coeff_lifts _).mpr fun j =>
    coefficient_of_two_denominators hp hb _ _ (hc p hp.ne_zero h₁ j)
      (hc b (fun h => hb (h ▸ dvd_zero p)) h₂ j)
  obtain ⟨F, hF⟩ := (Polynomial.mem_lifts _).mp lift
  refine ⟨F, (Function.Injective.monic_map_iff (IsFractionRing.injective D K)).mpr (hF ▸ minpoly.monic hx), ?_⟩
  change aeval x F = 0
  rw [← aeval_map_algebraMap K, hF]
  exact minpoly.aeval K x
/-- Multiplication by a base element prime to p introduces no p-divisibility in the normalization. -/
theorem prime_dvd_of_dvd_scalar_normalization (D K L N : Type*) [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] [Field K] [Field L] [CommRing N] [Algebra D K] [IsFractionRing D K]
    [Algebra D L] [Algebra K L] [IsScalarTower D K L] [Algebra.IsAlgebraic K L]
    [Algebra D N] [Algebra N L] [IsScalarTower D N L] [IsIntegralClosure N D L]
    {p b : D} (hp : Prime p) (hb : ¬p ∣ b) (a : N)
    (h : algebraMap D N p ∣ algebraMap D N b * a) : algebraMap D N p ∣ a := by
  let ι := algebraMap N L
  let π := algebraMap D L p
  have hπ : π ≠ 0 := by
    rw [show π = algebraMap K L (algebraMap D K p) from IsScalarTower.algebraMap_apply D K L p]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr hp.ne_zero)
  let x := ι a / π
  have hx : p • x = ι a := by
    rw [Algebra.smul_def]
    change π * (ι a / π) = ι a
    field_simp
  obtain ⟨c, hc⟩ := h
  have hc' : algebraMap D L b * ι a = π * ι c := by
    simpa only [ι, π, map_mul, ← IsScalarTower.algebraMap_apply] using congrArg ι hc
  have hbx : b • x = ι c := by
    rw [Algebra.smul_def]
    change algebraMap D L b * (ι a / π) = ι c
    rw [← mul_div_assoc, hc', mul_comm, mul_div_cancel_right₀ _ hπ]
  have hI : IsIntegral D x := integral_of_two_denominators D K L hp hb x
    (hx ▸ (IsIntegralClosure.isIntegral D L a).map (IsScalarTower.toAlgHom D N L))
    (hbx ▸ (IsIntegralClosure.isIntegral D L c).map (IsScalarTower.toAlgHom D N L))
  obtain ⟨z, hz⟩ := (IsIntegralClosure.isIntegral_iff (A := N) (R := D) (B := L)).mp hI
  refine ⟨z, IsIntegralClosure.algebraMap_injective N D L ?_⟩
  rw [map_mul, ← IsScalarTower.algebraMap_apply, hz]
  simpa only [Algebra.smul_def] using hx.symm
section Residue
variable {D N : Type*} [CommRing D] [CommRing N] [Algebra D N] (p : D)
private abbrev I := Ideal.span ({p} : Set D)
private abbrev J := (I p).map (algebraMap D N)
local instance : Algebra (D ⧸ I p) (N ⧸ J (N := N) p) :=
  Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
/-- Over a principal prime of a normal base the fiber of any integral closure
in an algebraic extension is torsion-free over the quotient of the base. -/
theorem normalization_quotient_torsionFree (K L : Type*) [IsDomain D] [IsIntegrallyClosed D]
    [Field K] [Field L] [Algebra D K] [IsFractionRing D K] [Algebra D L] [Algebra K L]
    [IsScalarTower D K L] [Algebra.IsAlgebraic K L] [Algebra N L] [IsScalarTower D N L]
    [IsIntegralClosure N D L] (hp : Prime p) :
    Module.IsTorsionFree (D ⧸ I p) (N ⧸ J (N := N) p) := by
  have : (I p).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro b a hz
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  by_cases hb : p ∣ b
  · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hb))
  right
  have hJ : J (N := N) p = Ideal.span {algebraMap D N p} := by
    simp only [J, I, Ideal.map_span, Set.image_singleton]
  change Ideal.Quotient.mk (J p) (b • a) = 0 at hz
  rw [Algebra.smul_def] at hz
  rw [Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_span_singleton] at hz ⊢
  exact prime_dvd_of_dvd_scalar_normalization D K L N hp hb a hz
end Residue
end
end Submission.Lib.NormalLineModel
