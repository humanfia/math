import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.TraceValuation

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open FunctionField
open scoped WithZero

section Trace

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Trace through a field endomorphism, transported back from its image to the original field. -/
noncomputable def endomorphismTrace (φ : K →ₐ[k] K) : K →ₗ[k] K :=
  φ.equivFieldRange.symm.toLinearMap.comp
    ((Algebra.trace φ.fieldRange K).restrictScalars k)

theorem endomorphismTrace_image (φ : K →ₐ[k] K) (x : K) :
    endomorphismTrace φ (φ x) = Module.finrank φ.fieldRange K • x := by
  change φ.equivFieldRange.symm (Algebra.trace φ.fieldRange K
    (algebraMap φ.fieldRange K (φ.equivFieldRange x))) = _
  rw [Algebra.trace_algebraMap, map_nsmul, AlgEquiv.symm_apply_apply]

theorem endomorphismTrace_mul_image (φ : K →ₐ[k] K) (a x : K) :
    endomorphismTrace φ (φ a * x) = a * endomorphismTrace φ x := by
  change φ.equivFieldRange.symm (Algebra.trace φ.fieldRange K
    (algebraMap φ.fieldRange K (φ.equivFieldRange a) * x)) = _
  rw [← Algebra.smul_def, map_smul, Algebra.smul_def, map_mul]
  change φ.equivFieldRange.symm (φ.equivFieldRange a) *
    φ.equivFieldRange.symm (Algebra.trace φ.fieldRange K x) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

theorem endomorphismTrace_surjective [CharZero K] (φ : K →ₐ[k] K)
    [FiniteDimensional φ.fieldRange K] : Function.Surjective (endomorphismTrace φ) := by
  have hd : (Module.finrank φ.fieldRange K : K) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := φ.fieldRange) (M := K)).ne'
  intro x
  refine ⟨φ ((Module.finrank φ.fieldRange K : K)⁻¹ * x), ?_⟩
  rw [endomorphismTrace_image, nsmul_eq_mul]
  field_simp

/-- At a place with a unique preimage, trace removes poles smaller than the local degree. -/
theorem endomorphismTrace_integral_of_unique_preimage (φ : K →ₐ[k] K)
    [FiniteDimensional φ.fieldRange K] [Algebra.IsSeparable φ.fieldRange K]
    (p q : Place k K) (hunique : ∀ r, placePullback φ r = q → r = p)
    (π : K) (hπ : q.valuation π = WithZero.exp (-1 : ℤ))
    (x : K) (hx : p.valuation (φ π * x) < 1) :
    q.valuation (endomorphismTrace φ x) ≤ 1 := by
  let e := φ.equivFieldRange
  let v : Valuation φ.fieldRange ℤᵐ⁰ := q.valuation.comap e.symm.toRingHom
  let : v.IsNontrivial := by
    obtain ⟨y, hy0, hy1⟩ := (inferInstance : q.valuation.IsNontrivial).exists_val_nontrivial
    refine ⟨e y, ?_, ?_⟩
    · change q.valuation (e.symm (e y)) ≠ 0
      rwa [e.symm_apply_apply]
    · change q.valuation (e.symm (e y)) ≠ 1
      rwa [e.symm_apply_apply]
  let : v.IsTrivialOn k := {
    eq_one := fun c hc => by
      change q.valuation (e.symm (algebraMap k φ.fieldRange c)) = 1
      rw [e.symm.commutes]
      exact Valuation.IsTrivialOn.eq_one c hc }
  have hu : ∀ u : Valuation K ℤᵐ⁰, u.IsNontrivial →
      (u.comap (algebraMap φ.fieldRange K)).IsEquiv v → u.IsEquiv p.valuation := by
    intro u hu hres
    let := hu
    let : u.IsTrivialOn k := {
      eq_one := fun c hc => by
        have hv : v (algebraMap k φ.fieldRange c) = 1 := Valuation.IsTrivialOn.eq_one c hc
        have h := hres.eq_one_iff_eq_one.mpr hv
        change u (algebraMap φ.fieldRange K (algebraMap k φ.fieldRange c)) = 1 at h
        rw [← IsScalarTower.algebraMap_apply] at h
        exact h }
    let r := placeOfValuation (k := k) u
    have hr : placePullback φ r = q := by
      apply Place.ext
      have hcomp : (u.comap φ.toRingHom).IsEquiv q.valuation := by
        intro a b
        have h := hres (e a) (e b)
        change u (φ a) ≤ u (φ b) ↔ q.valuation (e.symm (e a)) ≤
          q.valuation (e.symm (e b)) at h
        rw [e.symm_apply_apply, e.symm_apply_apply] at h
        exact h
      have hval : (r.valuation.comap φ.toRingHom).IsEquiv q.valuation := by
        intro a b
        exact ((placeOfValuation_isEquiv (k := k) u) (φ a) (φ b)).symm.trans (hcomp a b)
      change (r.valuation.comap φ.toRingHom).valuationSubring = q.toValuationSubring
      exact (Valuation.isEquiv_iff_valuationSubring _ _).mp hval |>.trans
        q.valuationSubring_valuation
    have heqr : r = p := hunique r hr
    have hh : u.IsEquiv r.valuation := placeOfValuation_isEquiv (k := k) u
    rw [heqr] at hh
    exact hh
  have hπ' : v (e π) = WithZero.exp (-1 : ℤ) := by
    change q.valuation (e.symm (e π)) = _
    rwa [e.symm_apply_apply]
  exact valuation_trace_integral_of_unique_extension v p.valuation hu (e π) hπ' x hx

/-- Trace is regular at a place if its input is regular at all preimage places. -/
theorem endomorphismTrace_integral_of_preimages (φ : K →ₐ[k] K)
    [FiniteDimensional φ.fieldRange K] [Algebra.IsSeparable φ.fieldRange K]
    (q : Place k K) (x : K)
    (hx : ∀ p, placePullback φ p = q → p.valuation x ≤ 1) :
    q.valuation (endomorphismTrace φ x) ≤ 1 := by
  let e := φ.equivFieldRange
  let v : Valuation φ.fieldRange ℤᵐ⁰ := q.valuation.comap e.symm.toRingHom
  let : v.IsNontrivial := by
    obtain ⟨y, hy0, hy1⟩ := (inferInstance : q.valuation.IsNontrivial).exists_val_nontrivial
    refine ⟨e y, ?_, ?_⟩
    · change q.valuation (e.symm (e y)) ≠ 0
      rwa [e.symm_apply_apply]
    · change q.valuation (e.symm (e y)) ≠ 1
      rwa [e.symm_apply_apply]
  let : v.IsTrivialOn k := {
    eq_one := fun c hc => by
      change q.valuation (e.symm (algebraMap k φ.fieldRange c)) = 1
      rw [e.symm.commutes]
      exact Valuation.IsTrivialOn.eq_one c hc }
  apply valuation_trace_integral_of_integral_extensions v x
  intro u hu hres
  let := hu
  let : u.IsTrivialOn k := {
    eq_one := fun c hc => by
      have hv : v (algebraMap k φ.fieldRange c) = 1 := Valuation.IsTrivialOn.eq_one c hc
      have h := hres.eq_one_iff_eq_one.mpr hv
      change u (algebraMap φ.fieldRange K (algebraMap k φ.fieldRange c)) = 1 at h
      rw [← IsScalarTower.algebraMap_apply] at h
      exact h }
  let r := placeOfValuation (k := k) u
  have hr : placePullback φ r = q := by
    apply Place.ext
    have hcomp : (u.comap φ.toRingHom).IsEquiv q.valuation := by
      intro a b
      have h := hres (e a) (e b)
      change u (φ a) ≤ u (φ b) ↔ q.valuation (e.symm (e a)) ≤
        q.valuation (e.symm (e b)) at h
      rw [e.symm_apply_apply, e.symm_apply_apply] at h
      exact h
    have hval : (r.valuation.comap φ.toRingHom).IsEquiv q.valuation := by
      intro a b
      exact ((placeOfValuation_isEquiv (k := k) u) (φ a) (φ b)).symm.trans (hcomp a b)
    change (r.valuation.comap φ.toRingHom).valuationSubring = q.toValuationSubring
    exact (Valuation.isEquiv_iff_valuationSubring _ _).mp hval |>.trans
      q.valuationSubring_valuation
  exact (placeOfValuation_isEquiv (k := k) u).le_one_iff_le_one.mpr (hx r hr)

/-- At a totally invariant place with local degree at least two, trace lowers every
positive integral pole bound by at least one. -/
theorem endomorphismTrace_pole_bound (φ : K →ₐ[k] K)
    [FiniteDimensional φ.fieldRange K] [Algebra.IsSeparable φ.fieldRange K]
    (p : Place k K) (hunique : ∀ q, placePullback φ q = p → q = p)
    (d : ℕ) (hd : 2 ≤ d) (hval : ∀ x, p.valuation (φ x) = p.valuation x ^ d)
    (n : ℕ) (x : K) (hx : p.valuation x ≤ WithZero.exp ((n + 1 : ℕ) : ℤ)) :
    p.valuation (endomorphismTrace φ x) ≤ WithZero.exp (n : ℤ) := by
  obtain ⟨π, hπ⟩ := place_valuation_surjective k K p (WithZero.exp (-1 : ℤ))
  have hbound : p.valuation (φ π * (φ (π ^ n) * x)) < 1 := by
    rw [← mul_assoc, ← map_mul, ← pow_succ', map_mul, hval, map_pow, hπ]
    apply lt_of_le_of_lt (mul_le_mul' le_rfl hx)
    rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    apply WithZero.exp_lt_one_iff.mpr
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hd' : (2 : ℤ) ≤ d := by exact_mod_cast hd
    nlinarith [show (0 : ℤ) ≤ n from Int.natCast_nonneg n]
  have ht := endomorphismTrace_integral_of_unique_preimage φ p p hunique π hπ
    (φ (π ^ n) * x) hbound
  rw [endomorphismTrace_mul_image, map_mul, map_pow, hπ, ← WithZero.exp_nsmul] at ht
  have hp : (0 : ℤᵐ⁰) < WithZero.exp (n • (-1 : ℤ)) := WithZero.exp_pos
  apply le_of_mul_le_mul_left _ hp
  calc
    WithZero.exp (n • (-1 : ℤ)) * p.valuation (endomorphismTrace φ x) ≤ 1 := ht
    _ = WithZero.exp (n • (-1 : ℤ)) * WithZero.exp (n : ℤ) := by
      rw [← WithZero.exp_add]
      simp

end Trace

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
