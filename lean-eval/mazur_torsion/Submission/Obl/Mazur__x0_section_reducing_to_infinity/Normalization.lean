import Mathlib
namespace Submission.Obl.Mazur__x0_section_reducing_to_infinity
open Algebra Polynomial Pointwise IsLocalRing
/-- The derivative of a minimal polynomial clears the denominators of the
integral closure in a simple separable extension. -/
theorem derivative_mul_mem_adjoin {A K L : Type*} [CommRing A] [IsDomain A]
    [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra K L]
    [IsScalarTower A K L] [IsFractionRing A K] [IsIntegrallyClosed A]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    {z b : L} (hgen : Algebra.adjoin K {z} = ⊤) (hz : IsIntegral A z) (hb : IsIntegral A b) :
    aeval z (minpoly A z).derivative * b ∈ Algebra.adjoin A {z} := by
  have hle : Algebra.adjoin A {z} ≤ integralClosure A L :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hz)
  have hdual : b ∈ (traceForm K L).dualSubmodule (Algebra.adjoin A {z}).toSubmodule := by
    apply (LinearMap.BilinForm.mem_dualSubmodule _).mpr
    intro y hy
    exact Submodule.mem_one.mpr (IsIntegrallyClosed.isIntegral_iff.mp
      (isIntegral_trace (L := K) (hb.mul (hle hy))))
  have hsep := (Algebra.IsSeparable.isSeparable K z).aeval_derivative_ne_zero (minpoly.aeval K z)
  rw [traceForm_dualSubmodule_adjoin A K hgen hz,
    Submodule.mem_smul_iff_inv_mul_mem (inv_ne_zero hsep), inv_inv,
    minpoly.isIntegrallyClosed_eq_field_fractions' K hz, derivative_map,
    aeval_map_algebraMap] at hdual
  exact hdual
/-- Extend a homomorphism from the image of `f` to all of `C` when a single
denominator clears every element and specializes to a unit. -/
theorem extend_of_denominator {A C R : Type*} [CommRing A] [CommRing C] [CommRing R]
    (f : A →+* C) (g : A →+* R) (d : A)
    (hker : ∀ a b, f a = f b → g a = g b) (hu : IsUnit (g d))
    (hden : ∀ c : C, ∃ a : A, f a = f d * c) :
    ∃ y : C →+* R, y.comp f = g := by
  classical
  choose num hn using hden
  let y (c : C) := (↑hu.unit⁻¹ : R) * g (num c)
  have hy (c : C) : g d * y c = g (num c) := by
    change g d * ((↑hu.unit⁻¹ : R) * _) = _
    rw [← mul_assoc, show g d * (↑hu.unit⁻¹ : R) = 1 from hu.unit.mul_inv, one_mul]
  have hadd (a b : C) : y (a + b) = y a + y b := by
    apply hu.mul_left_cancel
    rw [mul_add, hy, hy, hy, ← map_add]
    exact hker _ _ (by simp only [map_add, hn, mul_add])
  have hmul (a b : C) : y (a * b) = y a * y b := by
    apply (hu.mul hu).mul_left_cancel
    calc
      g d * g d * y (a * b) = g (d * num (a * b)) := by rw [mul_assoc, hy, map_mul]
      _ = g (num a * num b) := hker _ _ (by simp only [map_mul, hn]; ring)
      _ = g d * g d * (y a * y b) := by rw [map_mul, ← hy, ← hy]; ring
  have hcomp (a : A) : y (f a) = g a := by
    apply hu.mul_left_cancel
    rw [hy, ← map_mul]
    exact hker _ _ (by rw [map_mul, hn])
  let Y : C →+* R := {
    toFun := y
    map_one' := by simpa only [map_one] using hcomp 1
    map_zero' := by simpa only [map_zero] using hcomp 0
    map_add' := hadd
    map_mul' := hmul }
  exact ⟨Y, RingHom.ext hcomp⟩
/-- Lift a point of a plane equation near a simple residual root to the
normalization. The homomorphism `c` specifies the branch at the closed point. -/
theorem lift_simple_root {A C K L R : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing C] [Algebra A C] [Field K] [Field L] [Algebra A K] [Algebra A L]
    [Algebra K L] [IsScalarTower A K L] [IsFractionRing A K] [Module.IsTorsionFree A L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [CommRing R] [IsDomain R] [IsLocalRing R]
    (ι : C →ₐ[A] L) (hι : Function.Injective ι) (hint : ∀ b : C, IsIntegral A (ι b))
    (z : C) (hgen : Algebra.adjoin K {ι z} = ⊤)
    (F : A[X]) (hF : aeval z F = 0)
    (c : C →+* R) (g : A[X] →+* R) (hg : g F = 0)
    (hu : IsUnit (g F.derivative))
    (hred : ∀ P, residue R (g P) = residue R (c (aeval z P))) :
    ∃ y : C →+* R, (∀ P, y (aeval z P) = g P) ∧
      (∀ b, residue R (y b) = residue R (c b)) := by
  classical
  let f := (aeval (R := A) z).toRingHom
  let Q := minpoly A (ι z)
  have hf (P : A[X]) : ι (f P) = aeval (ι z) P := (aeval_algHom_apply ι z P).symm
  have hQ : f Q = 0 := hι (by rw [hf, map_zero]; exact minpoly.aeval ..)
  have hdvd {P : A[X]} (h : f P = 0) : Q ∣ P :=
    minpoly.isIntegrallyClosed_dvd (hint z) (by rw [← hf, h, map_zero])
  obtain ⟨H, heq⟩ := hdvd hF
  have hq₀ : residue R (g Q) = 0 := (hred Q).trans (by change residue R (c (f Q)) = 0; simp [hQ])
  have hder : g F.derivative = g Q.derivative * g H + g Q * g H.derivative := by
    rw [heq, derivative_mul, map_add, map_mul, map_mul]
  have hH : g H ≠ 0 := by
    intro h
    have hz : residue R (g F.derivative) = 0 := by simp [hder, h, hq₀]
    exact ((hu.map (residue R)).ne_zero hz)
  have hgQ : g Q = 0 := by simpa [heq, hH] using hg
  have huQ : IsUnit (g Q.derivative) := by
    exact isUnit_of_mul_isUnit_left (y := g H) (by simpa [hder, hgQ] using hu)
  have hker (P P' : A[X]) (h : f P = f P') : g P = g P' := by
    obtain ⟨T, hT⟩ := hdvd (P := P-P') (by simpa using sub_eq_zero.mpr h)
    apply sub_eq_zero.mp
    rw [← map_sub, hT, map_mul, hgQ, zero_mul]
  have hden (b : C) : ∃ P : A[X], f P = f Q.derivative * b := by
    have hm := derivative_mul_mem_adjoin hgen (hint z) (hint b)
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
    obtain ⟨P, hP⟩ := hm
    exact ⟨P, hι (by rw [map_mul, hf, hf]; exact hP)⟩
  obtain ⟨y, hy⟩ := extend_of_denominator f g Q.derivative hker huQ hden
  have hy' (P : A[X]) : y (f P) = g P := RingHom.congr_fun hy P
  refine ⟨y, hy', fun b => ?_⟩
  obtain ⟨P, hP⟩ := hden b
  apply (huQ.map (residue R)).mul_left_cancel
  calc
    residue R (g Q.derivative) * residue R (y b) = residue R (y (f P)) := by
      rw [hP, map_mul, map_mul, hy']
    _ = residue R (c (f P)) := (congrArg (residue R) (hy' P)).trans (hred P)
    _ = residue R (g Q.derivative) * residue R (c b) := by rw [hP, map_mul, map_mul, hred]; rfl
end Submission.Obl.Mazur__x0_section_reducing_to_infinity
