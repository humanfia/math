import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Inverse
import Mathlib.RingTheory.FractionalIdeal.Extended
import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# Fractional ideals as finitely supported prime exponents

Mathlib supplies the valuation `FractionalIdeal.count` and both directions of
unique factorization, but does not bundle the resulting coordinate map.  This
file records the small API needed for Galois descent of invariant fractional
ideals: a nonzero fractional ideal is uniquely determined by its integer
exponent at every height-one prime, and every finitely supported exponent
function reconstructs a nonzero fractional ideal.
-/

namespace Submission.Tower.FractionalIdealExponents

open scoped nonZeroDivisors
open IsDedekindDomain
open UniqueFactorizationMonoid

noncomputable section

set_option linter.style.haveILetI false

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- A nonzero fractional ideal is determined by all of its prime exponents. -/
theorem eq_of_count_eq
    {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0)
    (hcount : ∀ v : HeightOneSpectrum R,
      FractionalIdeal.count K v I = FractionalIdeal.count K v J) :
    I = J := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hJ]
  apply finprod_congr
  intro v
  rw [hcount v]

/-- The finitely supported function of prime exponents of a nonzero
fractional ideal. -/
noncomputable def exponent
    (I : (FractionalIdeal R⁰ K)ˣ) : HeightOneSpectrum R →₀ ℤ := by
  let s : Set (HeightOneSpectrum R) :=
    {v | FractionalIdeal.count K v (I : FractionalIdeal R⁰ K) ≠ 0}
  have hs : s.Finite := by
    simpa [s, Filter.eventually_cofinite] using
      (FractionalIdeal.finite_factors
        (I : FractionalIdeal R⁰ K))
  exact Finsupp.onFinset hs.toFinset
    (fun v ↦ FractionalIdeal.count K v (I : FractionalIdeal R⁰ K))
    (by
      intro v hv
      apply (Set.Finite.mem_toFinset hs).2
      exact hv)

@[simp]
theorem exponent_apply
    (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    exponent I v = FractionalIdeal.count K v
      (I : FractionalIdeal R⁰ K) :=
  rfl

/-- Reconstruct a fractional ideal from finitely supported integer prime
exponents. -/
noncomputable def ofExponent
    (e : HeightOneSpectrum R →₀ ℤ) : FractionalIdeal R⁰ K :=
  e.prod fun v n ↦
    (v.asIdeal : FractionalIdeal R⁰ K) ^ n

theorem ofExponent_ne_zero
    (e : HeightOneSpectrum R →₀ ℤ) :
    ofExponent (K := K) e ≠ 0 := by
  classical
  rw [ofExponent, Finsupp.prod]
  exact Finset.prod_ne_zero_iff.mpr fun v _ ↦
    zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)

@[simp]
theorem count_ofExponent
    (e : HeightOneSpectrum R →₀ ℤ) (v : HeightOneSpectrum R) :
    FractionalIdeal.count K v (ofExponent (K := K) e) = e v := by
  exact FractionalIdeal.count_finsuppProd K v e

@[simp]
theorem ofExponent_zero :
    ofExponent (K := K) (0 : HeightOneSpectrum R →₀ ℤ) = 1 := by
  simp [ofExponent]

@[simp]
theorem ofExponent_single
    (v : HeightOneSpectrum R) (n : ℤ) :
    ofExponent (K := K) (Finsupp.single v n) =
      (v.asIdeal : FractionalIdeal R⁰ K) ^ n := by
  simp [ofExponent, Finsupp.prod_single_index]

/-- Reconstruction turns addition of exponent functions into multiplication
of fractional ideals. -/
theorem ofExponent_add
    (e d : HeightOneSpectrum R →₀ ℤ) :
    ofExponent (K := K) (e + d) =
      ofExponent (K := K) e * ofExponent (K := K) d := by
  apply eq_of_count_eq (ofExponent_ne_zero (K := K) (e + d))
    (mul_ne_zero (ofExponent_ne_zero (K := K) e)
      (ofExponent_ne_zero (K := K) d))
  intro v
  rw [count_ofExponent, FractionalIdeal.count_mul K v
    (ofExponent_ne_zero (K := K) e) (ofExponent_ne_zero (K := K) d),
    count_ofExponent, count_ofExponent, Finsupp.add_apply]

/-- Reconstructing from the exponent function recovers the original
fractional ideal. -/
@[simp]
theorem ofExponent_exponent
    (I : (FractionalIdeal R⁰ K)ˣ) :
    ofExponent (K := K) (exponent I) =
      (I : FractionalIdeal R⁰ K) := by
  apply eq_of_count_eq (ofExponent_ne_zero (K := K) (exponent I)) I.ne_zero
  intro v
  rw [count_ofExponent, exponent_apply]

/-- Taking exponents after reconstruction recovers the original finitely
supported function. -/
@[simp]
theorem exponent_ofExponent
    (e : HeightOneSpectrum R →₀ ℤ) :
    exponent (Units.mk0 (ofExponent (K := K) e)
      (ofExponent_ne_zero (K := K) e)) = e := by
  ext v
  rw [exponent_apply, Units.val_mk0, count_ofExponent]

/-- Nonzero fractional ideals are equivalent, as types, to finitely
supported integer exponent functions on height-one primes. -/
noncomputable def equivExponent :
    (FractionalIdeal R⁰ K)ˣ ≃ (HeightOneSpectrum R →₀ ℤ) where
  toFun := exponent
  invFun e := Units.mk0 (ofExponent (K := K) e)
    (ofExponent_ne_zero (K := K) e)
  left_inv I := by
    apply Units.ext
    exact ofExponent_exponent I
  right_inv := exponent_ofExponent

section RingEquiv

variable {S L : Type*} [CommRing S] [IsDedekindDomain S]
  [Field L] [Algebra S L] [IsFractionRing S L]

/-- Transport of a height-one prime along a ring equivalence agrees with
transport of its associated fractional ideal. -/
theorem ringEquivOfRingEquiv_coe_heightOne
    (f : R ≃+* S) (v : HeightOneSpectrum R) :
    FractionalIdeal.ringEquivOfRingEquiv K L f
        (v.asIdeal : FractionalIdeal R⁰ K) =
      ((HeightOneSpectrum.equivOfRingEquiv f v).asIdeal :
        FractionalIdeal S⁰ L) := by
  letI : RingHomInvPair (f : R →+* S) f.symm :=
    RingHomInvPair.of_ringEquiv f
  letI : RingHomInvPair (f.symm : S →+* R) f :=
    RingHomInvPair.of_ringEquiv f.symm
  apply FractionalIdeal.coeToSubmodule_injective
  ext x
  simp only [FractionalIdeal.ringEquivOfRingEquiv_apply,
    FractionalIdeal.val_eq_coe, FractionalIdeal.coe_mk,
    Submodule.mem_map, HeightOneSpectrum.equivOfRingEquiv]
  constructor
  · rintro ⟨a, ha, hax⟩
    obtain ⟨r, hr, rfl⟩ :=
      (FractionalIdeal.mem_coeIdeal R⁰).mp ha
    refine ⟨f r, ?_, ?_⟩
    · change f.symm (f r) ∈ v.asIdeal
      simpa using hr
    · calc
        (algebraMap S L) (f r) =
            IsFractionRing.ringEquivOfRingEquiv f
              (algebraMap R K r) :=
          (IsFractionRing.ringEquivOfRingEquiv_algebraMap f r).symm
        _ = (IsFractionRing.semilinearEquivOfRingEquiv K L f).toLinearMap
              (algebraMap R K r) := rfl
        _ = x := hax
  · rintro ⟨b, hb, rfl⟩
    refine ⟨algebraMap R K (f.symm b), ?_, ?_⟩
    · apply (FractionalIdeal.mem_coeIdeal R⁰).2
      refine ⟨f.symm b, ?_, rfl⟩
      change f.symm b ∈ v.asIdeal at hb ⊢
      exact hb
    · calc
        (IsFractionRing.semilinearEquivOfRingEquiv K L f).toLinearMap
              (algebraMap R K (f.symm b)) =
            IsFractionRing.ringEquivOfRingEquiv f
              (algebraMap R K (f.symm b)) := rfl
        _ = (algebraMap S L) (f (f.symm b)) :=
          IsFractionRing.ringEquivOfRingEquiv_algebraMap f _
        _ = (algebraMap S L) b := by rw [RingEquiv.apply_symm_apply]

/-- Transporting a reconstructed fractional ideal simply transports the
domain of its prime-exponent function. -/
theorem ringEquivOfRingEquiv_ofExponent
    (f : R ≃+* S) (e : HeightOneSpectrum R →₀ ℤ) :
    FractionalIdeal.ringEquivOfRingEquiv K L f
        (ofExponent (K := K) e) =
      ofExponent (K := L)
        (e.mapDomain (HeightOneSpectrum.equivOfRingEquiv f)) := by
  induction e using Finsupp.induction with
  | zero => simp
  | single_add v n e hv hn ih =>
      rw [ofExponent_add, map_mul, ih, Finsupp.mapDomain_add,
        ofExponent_add, ofExponent_single]
      congr 1
      rw [map_zpow₀, ringEquivOfRingEquiv_coe_heightOne,
        Finsupp.mapDomain_single, ofExponent_single]

/-- Prime exponents are equivariant under simultaneous transport of the
coefficient ring, its fraction field, and the height-one prime. -/
theorem count_ringEquivOfRingEquiv
    (f : R ≃+* S) (I : (FractionalIdeal R⁰ K)ˣ)
    (v : HeightOneSpectrum R) :
    FractionalIdeal.count L (HeightOneSpectrum.equivOfRingEquiv f v)
        (FractionalIdeal.ringEquivOfRingEquiv K L f
          (I : FractionalIdeal R⁰ K)) =
      FractionalIdeal.count K v (I : FractionalIdeal R⁰ K) := by
  rw [← ofExponent_exponent I,
    ringEquivOfRingEquiv_ofExponent, count_ofExponent,
    Finsupp.mapDomain_apply_of_injective
      (HeightOneSpectrum.equivOfRingEquiv f).injective,
    exponent_apply]
  rw [ofExponent_exponent]

end RingEquiv

/-- For an integral ideal, the fractional-ideal exponent is the
multiplicity in its normalized prime factorization. -/
theorem count_coe_eq_normalizedFactors
    (v : HeightOneSpectrum R) {J : Ideal R} (hJ : J ≠ 0) :
    FractionalIdeal.count K v (J : FractionalIdeal R⁰ K) =
      (Multiset.count v.asIdeal (normalizedFactors J) : ℤ) := by
  rw [FractionalIdeal.count_coe K v hJ]
  congr 1
  rw [Associates.factors_mk _ hJ,
    Associates.count_some (Associates.irreducible_mk.mpr v.irreducible),
    ← Multiset.count_map_eq_count' _ _ Subtype.val_injective,
    Associates.map_subtype_coe_factors',
    factors_eq_normalizedFactors,
    ← Multiset.count_map_eq_count' _ _
      (Associates.mk_injective (M := Ideal R))]

section Extended

variable {S L : Type*} [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Algebra.IsIntegral R S] [Module.IsTorsionFree R S]
  [Field L] [Algebra S L] [IsFractionRing S L]

/-- If a height-one prime of the extension lies over `p`, its exponent in
the extension of `p` is the ramification index. -/
theorem count_extendedHom_coe_heightOne_of_eq
    (v : HeightOneSpectrum S) (p : HeightOneSpectrum R)
    (h : p = v.under R) :
    FractionalIdeal.count L v
        (FractionalIdeal.extendedHom L S
          (p.asIdeal : FractionalIdeal R⁰ K)) =
      (v.asIdeal.ramificationIdx R : ℤ) := by
  rw [FractionalIdeal.extendedHom_coeIdeal_eq_map,
    count_coe_eq_normalizedFactors v
      (Ideal.map_ne_bot_of_ne_bot p.ne_bot)]
  letI : v.asIdeal.LiesOver p.asIdeal :=
    ⟨congrArg HeightOneSpectrum.asIdeal h⟩
  exact_mod_cast
    (Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      p.asIdeal v.asIdeal (Ideal.map_ne_bot_of_ne_bot p.ne_bot)).symm

/-- A height-one prime not lying over `p` has exponent zero in the extension
of `p`. -/
theorem count_extendedHom_coe_heightOne_of_ne
    (v : HeightOneSpectrum S) (p : HeightOneSpectrum R)
    (h : p ≠ v.under R) :
    FractionalIdeal.count L v
        (FractionalIdeal.extendedHom L S
          (p.asIdeal : FractionalIdeal R⁰ K)) = 0 := by
  rw [FractionalIdeal.extendedHom_coeIdeal_eq_map,
    count_coe_eq_normalizedFactors v
      (Ideal.map_ne_bot_of_ne_bot p.ne_bot), Int.ofNat_eq_zero]
  apply Multiset.count_eq_zero.mpr
  intro hv
  have hmem : v.asIdeal ∈ p.asIdeal.primesOver S :=
    (Ideal.mem_primesOver_iff_mem_normalizedFactors
      S p.ne_bot).2 hv
  apply h
  apply HeightOneSpectrum.ext_iff.mpr
  letI : v.asIdeal.LiesOver p.asIdeal := hmem.2
  exact Ideal.over_def v.asIdeal p.asIdeal

/-- In an unramified extension, extending an ideal reconstructed from base
prime exponents preserves the exponent at a prime above the corresponding
base prime. -/
theorem count_extendedHom_ofExponent
    (e : HeightOneSpectrum R →₀ ℤ)
    (v : HeightOneSpectrum S)
    (hunr : v.asIdeal.ramificationIdx R = 1) :
    FractionalIdeal.count L v
        (FractionalIdeal.extendedHom L S (ofExponent (K := K) e)) =
      e (v.under R) := by
  induction e using Finsupp.induction with
  | zero =>
      rw [ofExponent_zero, map_one, FractionalIdeal.count_one]
      rfl
  | single_add p n e hp hn ih =>
      have hsingle0 : ofExponent (K := K) (Finsupp.single p n) ≠ 0 :=
        ofExponent_ne_zero _
      have he0 : ofExponent (K := K) e ≠ 0 :=
        ofExponent_ne_zero _
      have hsingleExt0 : FractionalIdeal.extendedHom L S
          (ofExponent (K := K) (Finsupp.single p n)) ≠ 0 :=
        (FractionalIdeal.extendedHom_eq_zero_iff L S).not.mpr hsingle0
      have heExt0 : FractionalIdeal.extendedHom L S
          (ofExponent (K := K) e) ≠ 0 :=
        (FractionalIdeal.extendedHom_eq_zero_iff L S).not.mpr he0
      rw [ofExponent_add, map_mul,
        FractionalIdeal.count_mul L v hsingleExt0 heExt0, ih,
        ofExponent_single, map_zpow₀,
        FractionalIdeal.count_zpow]
      by_cases hpv : p = v.under R
      · rw [count_extendedHom_coe_heightOne_of_eq v p hpv, hunr]
        simp [hpv]
      · rw [count_extendedHom_coe_heightOne_of_ne v p hpv]
        simp [hpv]

end Extended

end

end Submission.Tower.FractionalIdealExponents
