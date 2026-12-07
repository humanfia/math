import Submission.ProjectiveTwist
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Submission.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] Classical.propDecidable
attribute [local instance] Classical.decEq

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type) [CommRing R] (N : ℕ)

abbrev homogeneousPieces :
    ℕ → Submodule R (MvPolynomial (Fin (N + 1)) R) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R

abbrev LaurentExponent := Fin (N + 1) → ℤ

def totalDegree (e : LaurentExponent N) : ℤ :=
  ∑ i, e i

def degreeIndex (d : ℤ) :=
  {e : LaurentExponent N // totalDegree N e = d}

def negativeSupport (e : LaurentExponent N) : Finset (Fin (N + 1)) :=
  Finset.univ.filter fun i => e i < 0

def admissibleDegreeIndex (d : ℤ) (S : Finset (Fin (N + 1))) :=
  {e : degreeIndex N d // negativeSupport N e.1 ⊆ S}

abbrev LaurentPolynomial := AddMonoidAlgebra R (LaurentExponent N)

def natExponentEmbedding :
    (Fin (N + 1) →₀ ℕ) →+ LaurentExponent N where
  toFun e i := e i
  map_zero' := by
    funext i
    simp
  map_add' e f := by
    funext i
    simp

lemma natExponentEmbedding_injective :
    Function.Injective (natExponentEmbedding N) := by
  intro e f h
  ext i
  have hi := congrFun h i
  change (e i : ℤ) = (f i : ℤ) at hi
  exact Int.ofNat_inj.mp hi

def polynomialToLaurent :
    MvPolynomial (Fin (N + 1)) R →+* LaurentPolynomial R N :=
  AddMonoidAlgebra.mapDomainRingHom R (natExponentEmbedding N)

lemma polynomialToLaurent_injective :
    Function.Injective (polynomialToLaurent R N) :=
  AddMonoidAlgebra.mapDomain_injective (natExponentEmbedding_injective N)

def supportExponent (S : Finset (Fin (N + 1))) : LaurentExponent N :=
  fun i => if i ∈ S then 1 else 0

def supportNatExponent (S : Finset (Fin (N + 1))) :
    Fin (N + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ S then 1 else 0

def coordinateProduct (S : Finset (Fin (N + 1))) :
    MvPolynomial (Fin (N + 1)) R :=
  MvPolynomial.monomial (supportNatExponent N S) 1

lemma supportNatExponent_eq_indicator (S : Finset (Fin (N + 1))) :
    supportNatExponent N S = Finsupp.indicator S (fun _ _ => 1) := by
  ext i
  simp [supportNatExponent, Finsupp.indicator]

@[simp]
lemma natExponentEmbedding_supportNatExponent
    (S : Finset (Fin (N + 1))) :
    natExponentEmbedding N (supportNatExponent N S) = supportExponent N S := by
  ext i
  simp [natExponentEmbedding, supportNatExponent, supportExponent]

lemma supportNatExponent_degree (S : Finset (Fin (N + 1))) :
    (supportNatExponent N S).degree = S.card := by
  classical
  rw [Finsupp.degree_eq_sum]
  simp [supportNatExponent]

lemma coordinateProduct_mem (S : Finset (Fin (N + 1))) :
    coordinateProduct R N S ∈ homogeneousPieces R N S.card :=
  MvPolynomial.isHomogeneous_monomial 1 (supportNatExponent_degree N S)

@[simp]
lemma polynomialToLaurent_coordinateProduct (S : Finset (Fin (N + 1))) :
    polynomialToLaurent R N (coordinateProduct R N S) =
      AddMonoidAlgebra.single (supportExponent N S) 1 := by
  classical
  change AddMonoidAlgebra.mapDomain (natExponentEmbedding N)
      (AddMonoidAlgebra.single (supportNatExponent N S) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single,
    natExponentEmbedding_supportNatExponent]

def inverseCoordinateMonomial (S : Finset (Fin (N + 1))) :
    LaurentPolynomial R N :=
  AddMonoidAlgebra.single (-supportExponent N S) 1

lemma coordinateMonomial_mul_inverse (S : Finset (Fin (N + 1))) :
    polynomialToLaurent R N (coordinateProduct R N S) *
        inverseCoordinateMonomial R N S = 1 := by
  classical
  rw [polynomialToLaurent_coordinateProduct]
  rw [inverseCoordinateMonomial, AddMonoidAlgebra.single_mul_single]
  simp only [add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]

theorem coordinateProductIsUnit (S : Finset (Fin (N + 1))) :
    IsUnit (polynomialToLaurent R N (coordinateProduct R N S)) :=
  isUnit_iff_exists_inv.mpr
    ⟨inverseCoordinateMonomial R N S,
      coordinateMonomial_mul_inverse R N S⟩

noncomputable def localizationToLaurent (S : Finset (Fin (N + 1))) :
    Localization.Away (coordinateProduct R N S) →+* LaurentPolynomial R N :=
  Localization.awayLift (polynomialToLaurent R N)
    (coordinateProduct R N S) (coordinateProductIsUnit R N S)

@[simp]
lemma localizationToLaurent_algebraMap
    (S : Finset (Fin (N + 1)))
    (p : MvPolynomial (Fin (N + 1)) R) :
    localizationToLaurent R N S
        (algebraMap _ (Localization.Away (coordinateProduct R N S)) p) =
      polynomialToLaurent R N p :=
  IsLocalization.lift_eq _ p

lemma localizationToLaurent_injective (S : Finset (Fin (N + 1))) :
    Function.Injective (localizationToLaurent R N S) := by
  apply IsLocalization.injective_of_map_algebraMap_zero
    (M := Submonoid.powers (coordinateProduct R N S))
    (Localization.Away (coordinateProduct R N S))
  intro p hp
  rw [localizationToLaurent_algebraMap] at hp
  have : p = 0 := polynomialToLaurent_injective R N (by simpa using hp)
  subst p
  simp

noncomputable def awayToLaurent (S : Finset (Fin (N + 1))) :
    HomogeneousLocalization.Away (homogeneousPieces R N)
        (coordinateProduct R N S) →+* LaurentPolynomial R N :=
  (localizationToLaurent R N S).comp
    (algebraMap
      (HomogeneousLocalization.Away (homogeneousPieces R N)
        (coordinateProduct R N S))
      (Localization.Away (coordinateProduct R N S)))

lemma awayToLaurent_injective (S : Finset (Fin (N + 1))) :
    Function.Injective (awayToLaurent R N S) :=
  (localizationToLaurent_injective R N S).comp
    (HomogeneousLocalization.val_injective
      (Submonoid.powers (coordinateProduct R N S)))

@[simp]
lemma awayToLaurent_mk (S : Finset (Fin (N + 1))) (n : ℕ)
    (p : MvPolynomial (Fin (N + 1)) R)
    (hp : p ∈ homogeneousPieces R N (n * S.card)) :
    awayToLaurent R N S
        (HomogeneousLocalization.Away.mk (homogeneousPieces R N)
          (coordinateProduct_mem R N S) n p hp) =
      polynomialToLaurent R N p * (inverseCoordinateMonomial R N S) ^ n := by
  rw [awayToLaurent, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk]
  exact Localization.awayLift_mk (polynomialToLaurent R N)
    (coordinateProduct R N S) p (inverseCoordinateMonomial R N S)
    (coordinateMonomial_mul_inverse R N S) n

lemma coeff_mul_inverseCoordinateMonomial_pow
    (S : Finset (Fin (N + 1))) (n : ℕ)
    (p : LaurentPolynomial R N) (e : LaurentExponent N) :
    (p * (inverseCoordinateMonomial R N S) ^ n).coeff e =
      p.coeff (e + n • supportExponent N S) := by
  rw [inverseCoordinateMonomial, AddMonoidAlgebra.single_pow]
  have h := AddMonoidAlgebra.coeff_mul_single_add p (1 : R)
    (n • -supportExponent N S) (e + n • supportExponent N S)
  simpa only [neg_nsmul, one_pow, mul_one, add_assoc, add_neg_cancel,
    add_zero] using h

def admissibleZeroExponents (S : Finset (Fin (N + 1))) :
    Set (LaurentExponent N) :=
  {e | totalDegree N e = 0 ∧ negativeSupport N e ⊆ S}

lemma awayToLaurent_mem_supported (S : Finset (Fin (N + 1)))
    (z : HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S)) :
    awayToLaurent R N S z ∈
      AddMonoidAlgebra.supported R R (admissibleZeroExponents N S) := by
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (homogeneousPieces R N) (coordinateProduct_mem R N S) z
  intro e he
  have he' :
      (polynomialToLaurent R N p).coeff
        (e + n • supportExponent N S) ≠ 0 := by
    change e ∈ (awayToLaurent R N S
      (HomogeneousLocalization.Away.mk (homogeneousPieces R N)
        (coordinateProduct_mem R N S) n p hp)).coeff.support at he
    have heCoeff := Finsupp.mem_support_iff.mp he
    rw [awayToLaurent_mk,
      coeff_mul_inverseCoordinateMonomial_pow] at heCoeff
    exact heCoeff
  have heSupport : e + n • supportExponent N S ∈
      (Finsupp.mapDomain (natExponentEmbedding N)
        (AddMonoidAlgebra.coeff p)).support := by
    change (Finsupp.mapDomain (natExponentEmbedding N)
      (AddMonoidAlgebra.coeff p)) (e + n • supportExponent N S) ≠ 0 at he'
    exact Finsupp.mem_support_iff.mpr he'
  rw [Finsupp.mapDomain_support_of_injective
    (natExponentEmbedding_injective N)] at heSupport
  obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp heSupport
  have hpa : MvPolynomial.coeff a p ≠ 0 :=
    Finsupp.mem_support_iff.mp ha
  have haDegree : a.degree = n * S.card := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp hpa
  have hsumNat : ∑ i, a i = n * S.card := by
    rw [← Finsupp.degree_eq_sum]
    exact haDegree
  have hsum : ∑ i, (a i : ℤ) = (n * S.card : ℕ) := by
    exact_mod_cast hsumNat
  constructor
  · change ∑ i, e i = 0
    calc
      ∑ i, e i = ∑ i, ((a i : ℤ) - n * if i ∈ S then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h := congrFun hae i
        simp [natExponentEmbedding, supportExponent] at h
        by_cases hiS : i ∈ S <;> simp [hiS] at h ⊢ <;> omega
      _ = 0 := by
        rw [Finset.sum_sub_distrib, hsum]
        simp
        ring
  · intro i hi
    have hineg : e i < 0 := (Finset.mem_filter.mp hi).2
    by_contra hiS
    have h := congrFun hae i
    simp [natExponentEmbedding, supportExponent, hiS] at h
    omega

def clearingPower (e : LaurentExponent N) : ℕ :=
  Finset.univ.sup fun i => (-e i).toNat

lemma neg_toNat_le_clearingPower (e : LaurentExponent N)
    (i : Fin (N + 1)) :
    (-e i).toNat ≤ clearingPower N e := by
  exact Finset.le_sup (f := fun j => (-e j).toNat) (Finset.mem_univ i)

lemma admissible_nonneg_outside
    (S : Finset (Fin (N + 1)))
    (e : admissibleDegreeIndex N 0 S) {i : Fin (N + 1)}
    (hi : i ∉ S) : 0 ≤ e.1.1 i := by
  by_contra h
  have hi' : i ∈ negativeSupport N e.1.1 := by
    simp [negativeSupport, lt_of_not_ge h]
  exact hi (e.2 hi')

lemma admissible_shift_nonneg
    (S : Finset (Fin (N + 1)))
    (e : admissibleDegreeIndex N 0 S) (i : Fin (N + 1)) :
    0 ≤ e.1.1 i + if i ∈ S then clearingPower N e.1.1 else 0 := by
  by_cases hi : i ∈ S
  · simp only [hi, if_true]
    have h := neg_toNat_le_clearingPower N e.1.1 i
    omega
  · simpa [hi] using admissible_nonneg_outside N S e hi

def shiftedNatExponent
    (S : Finset (Fin (N + 1)))
    (e : admissibleDegreeIndex N 0 S) : Fin (N + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i =>
    (e.1.1 i + if i ∈ S then clearingPower N e.1.1 else 0).toNat

@[simp]
lemma shiftedNatExponent_apply
    (S : Finset (Fin (N + 1)))
    (e : admissibleDegreeIndex N 0 S) (i : Fin (N + 1)) :
    (shiftedNatExponent N S e i : ℤ) =
      e.1.1 i + if i ∈ S then clearingPower N e.1.1 else 0 := by
  have h := congrFun (Equiv.apply_symm_apply Finsupp.equivFunOnFinite
    (fun i => (e.1.1 i + if i ∈ S then clearingPower N e.1.1 else 0).toNat)) i
  change (shiftedNatExponent N S e i) =
    (e.1.1 i + if i ∈ S then clearingPower N e.1.1 else 0).toNat at h
  rw [h]
  exact Int.toNat_of_nonneg (admissible_shift_nonneg N S e i)

lemma shiftedNatExponent_degree
    (S : Finset (Fin (N + 1)))
    (e : admissibleDegreeIndex N 0 S) :
    (shiftedNatExponent N S e).degree = clearingPower N e.1.1 * S.card := by
  have htotal : ∑ i, e.1.1 i = 0 := e.1.2
  apply Nat.cast_injective (R := ℤ)
  rw [Finsupp.degree_eq_sum, Nat.cast_sum]
  simp only [shiftedNatExponent_apply, Nat.cast_mul]
  rw [Finset.sum_add_distrib, htotal]
  simp
  ring

noncomputable def admissibleMonomial
    (S : Finset (Fin (N + 1)))
    (e : admissibleDegreeIndex N 0 S) :
    HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S) :=
  HomogeneousLocalization.Away.mk (homogeneousPieces R N)
    (coordinateProduct_mem R N S) (clearingPower N e.1.1)
    (MvPolynomial.monomial (shiftedNatExponent N S e) 1)
    (MvPolynomial.isHomogeneous_monomial 1
      (shiftedNatExponent_degree N S e))

@[simp]
lemma polynomialToLaurent_monomial
    (a : Fin (N + 1) →₀ ℕ) (r : R) :
    polynomialToLaurent R N (MvPolynomial.monomial a r) =
      AddMonoidAlgebra.single (natExponentEmbedding N a) r := by
  exact AddMonoidAlgebra.mapDomain_single

lemma shiftedNatExponent_sub_shift
    (S : Finset (Fin (N + 1)))
    (e : admissibleDegreeIndex N 0 S) :
    natExponentEmbedding N (shiftedNatExponent N S e) +
        clearingPower N e.1.1 • -supportExponent N S = e.1.1 := by
  ext i
  change (shiftedNatExponent N S e i : ℤ) +
      (clearingPower N e.1.1 • -supportExponent N S) i = e.1.1 i
  rw [shiftedNatExponent_apply]
  by_cases hi : i ∈ S
  · simp [supportExponent, hi]
  · simp [supportExponent, hi]

@[simp]
lemma awayToLaurent_admissibleMonomial
    (S : Finset (Fin (N + 1)))
    (e : admissibleDegreeIndex N 0 S) :
    awayToLaurent R N S (admissibleMonomial R N S e) =
      AddMonoidAlgebra.single e.1.1 1 := by
  rw [admissibleMonomial, awayToLaurent_mk,
    polynomialToLaurent_monomial, inverseCoordinateMonomial,
    AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
  rw [shiftedNatExponent_sub_shift]
  simp

def admissibleZeroEquiv (S : Finset (Fin (N + 1))) :
    admissibleZeroExponents N S ≃ admissibleDegreeIndex N 0 S where
  toFun e := ⟨⟨e.1, e.2.1⟩, e.2.2⟩
  invFun e := ⟨e.1.1, e.1.2, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def supportedToAdmissibleLinearEquiv
    (S : Finset (Fin (N + 1))) :
    AddMonoidAlgebra.supported R R (admissibleZeroExponents N S) ≃ₗ[R]
      (admissibleDegreeIndex N 0 S →₀ R) :=
  (AddMonoidAlgebra.supportedEquivFinsupp (admissibleZeroExponents N S)).trans
    (Finsupp.domLCongr (admissibleZeroEquiv N S))

noncomputable instance coordinateAwayModule
    (S : Finset (Fin (N + 1))) :
    Module R (HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S)) :=
  Function.Injective.module R
    { toFun := HomogeneousLocalization.val
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := HomogeneousLocalization.val_add }
    (HomogeneousLocalization.val_injective
      (Submonoid.powers (coordinateProduct R N S)))
    (fun r x => HomogeneousLocalization.val_smul
      (Submonoid.powers (coordinateProduct R N S)) r x)

@[simp]
lemma polynomialToLaurent_C (r : R) :
    polynomialToLaurent R N (MvPolynomial.C r) =
      algebraMap R (LaurentPolynomial R N) r := by
  change AddMonoidAlgebra.mapDomain (natExponentEmbedding N)
      (AddMonoidAlgebra.single 0 r) = AddMonoidAlgebra.single 0 r
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

lemma polynomialToLaurent_smul (r : R)
    (p : MvPolynomial (Fin (N + 1)) R) :
    polynomialToLaurent R N (r • p) = r • polynomialToLaurent R N p := by
  exact map_smul (AddMonoidAlgebra.mapDomainLinearMap R R
    (natExponentEmbedding N)) r p

lemma awayToLaurent_smul
    (S : Finset (Fin (N + 1))) (r : R)
    (z : HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S)) :
    awayToLaurent R N S (r • z) = r • awayToLaurent R N S z := by
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (homogeneousPieces R N) (coordinateProduct_mem R N S) z
  change awayToLaurent R N S
      (HomogeneousLocalization.Away.mk (homogeneousPieces R N)
        (coordinateProduct_mem R N S) n (r • p) _) = _
  rw [awayToLaurent_mk, awayToLaurent_mk, polynomialToLaurent_smul]
  exact smul_mul_assoc r _ _

noncomputable def awayToSupportedLinear
    (S : Finset (Fin (N + 1))) :
    HomogeneousLocalization.Away (homogeneousPieces R N)
        (coordinateProduct R N S) →ₗ[R]
      AddMonoidAlgebra.supported R R (admissibleZeroExponents N S) where
  toFun z := ⟨awayToLaurent R N S z, awayToLaurent_mem_supported R N S z⟩
  map_add' x y := by
    apply Subtype.ext
    exact map_add (awayToLaurent R N S) x y
  map_smul' r x := by
    apply Subtype.ext
    exact awayToLaurent_smul R N S r x

noncomputable def awayToAdmissibleLinear
    (S : Finset (Fin (N + 1))) :
    HomogeneousLocalization.Away (homogeneousPieces R N)
        (coordinateProduct R N S) →ₗ[R]
      (admissibleDegreeIndex N 0 S →₀ R) :=
  (supportedToAdmissibleLinearEquiv R N S).toLinearMap.comp
    (awayToSupportedLinear R N S)

noncomputable def admissibleToAwayLinear
    (S : Finset (Fin (N + 1))) :
    (admissibleDegreeIndex N 0 S →₀ R) →ₗ[R]
      HomogeneousLocalization.Away (homogeneousPieces R N)
        (coordinateProduct R N S) :=
  Finsupp.linearCombination R (admissibleMonomial R N S)

@[simp]
lemma admissibleToAwayLinear_single
    (S : Finset (Fin (N + 1)))
    (e : admissibleDegreeIndex N 0 S) (r : R) :
    admissibleToAwayLinear R N S (Finsupp.single e r) =
      r • admissibleMonomial R N S e := by
  simp [admissibleToAwayLinear]

@[simp]
lemma awayToAdmissibleLinear_admissibleMonomial
    (S : Finset (Fin (N + 1)))
    (e : admissibleDegreeIndex N 0 S) :
    awayToAdmissibleLinear R N S (admissibleMonomial R N S e) =
      Finsupp.single e 1 := by
  ext e'
  simp [awayToAdmissibleLinear, awayToSupportedLinear,
    supportedToAdmissibleLinearEquiv, admissibleZeroEquiv,
    awayToLaurent_admissibleMonomial]
  by_cases h : e = e'
  · subst e'
    simp
  · have h' : e.1.1 ≠ e'.1.1 := by
      intro hraw
      apply h
      apply Subtype.ext
      apply Subtype.ext
      exact hraw
    simp [h, h']

lemma awayToAdmissibleLinear_injective
    (S : Finset (Fin (N + 1))) :
    Function.Injective (awayToAdmissibleLinear R N S) := by
  intro x y h
  apply awayToLaurent_injective R N S
  have h' := (supportedToAdmissibleLinearEquiv R N S).injective h
  exact congrArg Subtype.val h'

lemma awayToAdmissibleLinear_admissibleToAwayLinear
    (S : Finset (Fin (N + 1)))
    (v : admissibleDegreeIndex N 0 S →₀ R) :
    awayToAdmissibleLinear R N S (admissibleToAwayLinear R N S v) = v := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add e r v he hr ih =>
      simp only [map_add, ih, admissibleToAwayLinear_single, map_smul,
        awayToAdmissibleLinear_admissibleMonomial, Finsupp.smul_single,
        smul_eq_mul, mul_one]

lemma admissibleToAwayLinear_awayToAdmissibleLinear
    (S : Finset (Fin (N + 1)))
    (z : HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S)) :
    admissibleToAwayLinear R N S (awayToAdmissibleLinear R N S z) = z := by
  apply awayToAdmissibleLinear_injective R N S
  rw [awayToAdmissibleLinear_admissibleToAwayLinear]

noncomputable def awayAdmissibleLinearEquiv
    (S : Finset (Fin (N + 1))) :
    HomogeneousLocalization.Away (homogeneousPieces R N)
        (coordinateProduct R N S) ≃ₗ[R]
      (admissibleDegreeIndex N 0 S →₀ R) where
  __ := awayToAdmissibleLinear R N S
  invFun := admissibleToAwayLinear R N S
  left_inv := admissibleToAwayLinear_awayToAdmissibleLinear R N S
  right_inv := awayToAdmissibleLinear_admissibleToAwayLinear R N S

lemma awayAdmissibleLinearEquiv_apply
    (S : Finset (Fin (N + 1)))
    (z : HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S))
    (e : admissibleDegreeIndex N 0 S) :
    awayAdmissibleLinearEquiv R N S z e =
      (awayToLaurent R N S z).coeff e.1.1 := by
  simp [awayAdmissibleLinearEquiv, awayToAdmissibleLinear,
    awayToSupportedLinear, supportedToAdmissibleLinearEquiv,
    admissibleZeroEquiv]

def pivotExponent (i : Fin (N + 1)) : LaurentExponent N :=
  fun j => if j = i then 1 else 0

@[simp]
lemma polynomialToLaurent_coordinate (i : Fin (N + 1)) :
    polynomialToLaurent R N (MvPolynomial.X i) =
      AddMonoidAlgebra.single (pivotExponent N i) 1 := by
  rw [MvPolynomial.X, polynomialToLaurent_monomial]
  congr 2
  funext j
  by_cases h : j = i <;> simp [natExponentEmbedding, pivotExponent, h]

lemma totalDegree_pivotExponent (i : Fin (N + 1)) :
    totalDegree N (pivotExponent N i) = 1 := by
  simp [totalDegree, pivotExponent]

def shiftLaurentExponent (d : ℤ) (i : Fin (N + 1))
    (e : LaurentExponent N) : LaurentExponent N :=
  e + d • pivotExponent N i

lemma totalDegree_shiftLaurentExponent (d eDegree : ℤ)
    (i : Fin (N + 1)) (e : degreeIndex N eDegree) :
    totalDegree N (shiftLaurentExponent N d i e.1) = eDegree + d := by
  change ∑ j, (e.1 j + d * if j = i then 1 else 0) = eDegree + d
  rw [Finset.sum_add_distrib]
  have he : ∑ j, e.1 j = eDegree := e.2
  rw [he]
  simp

lemma shift_negativeSupport_subset
    (d eDegree : ℤ) (S : Finset (Fin (N + 1)))
    (i : Fin (N + 1)) (hi : i ∈ S)
    (e : admissibleDegreeIndex N eDegree S) :
    negativeSupport N (shiftLaurentExponent N d i e.1.1) ⊆ S := by
  intro j hj
  by_cases hji : j = i
  · simpa [hji] using hi
  · apply e.2
    simp only [negativeSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa [shiftLaurentExponent, pivotExponent, hji] using hj

def shiftAdmissibleDegreeEquiv (d : ℤ)
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S) :
    admissibleDegreeIndex N 0 S ≃ admissibleDegreeIndex N d S where
  toFun e :=
    ⟨⟨shiftLaurentExponent N d i e.1.1, by
        simpa using totalDegree_shiftLaurentExponent N d 0 i e.1⟩,
      shift_negativeSupport_subset N d 0 S i hi e⟩
  invFun e :=
    ⟨⟨shiftLaurentExponent N (-d) i e.1.1, by
        simpa using totalDegree_shiftLaurentExponent N (-d) d i e.1⟩,
      shift_negativeSupport_subset N (-d) d S i hi e⟩
  left_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    simp [shiftLaurentExponent, pivotExponent]
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    simp [shiftLaurentExponent, pivotExponent]

lemma shiftAdmissibleDegreeEquiv_symm_add (d : ℤ)
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S)
    (e : admissibleDegreeIndex N d S) :
    ((shiftAdmissibleDegreeEquiv N d S i hi).symm e).1.1 +
        d • pivotExponent N i = e.1.1 := by
  funext j
  simp [shiftAdmissibleDegreeEquiv, shiftLaurentExponent, pivotExponent]

noncomputable def shiftAdmissibleFinsuppLinearEquiv (d : ℤ)
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S) :
    (admissibleDegreeIndex N 0 S →₀ R) ≃ₗ[R]
      (admissibleDegreeIndex N d S →₀ R) :=
  Finsupp.domLCongr (shiftAdmissibleDegreeEquiv N d S i hi)

lemma shiftAdmissibleFinsuppLinearEquiv_apply (d : ℤ)
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S)
    (v : admissibleDegreeIndex N 0 S →₀ R)
    (e : admissibleDegreeIndex N d S) :
    shiftAdmissibleFinsuppLinearEquiv R N d S i hi v e =
      v ((shiftAdmissibleDegreeEquiv N d S i hi).symm e) := by
  simp [shiftAdmissibleFinsuppLinearEquiv]

end

end Submission.ProjectiveSpace
