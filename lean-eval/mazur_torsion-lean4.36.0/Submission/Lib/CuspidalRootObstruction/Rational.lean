import Submission.Lib.PrimeChartCusps
namespace Submission.Lib.CuspidalRootObstruction
open PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.ModularPolynomialChart
open Submission.Lib.PrimeModularPolynomial Submission.Lib.PrimeChartCusps
open scoped PowerSeries
noncomputable section
private abbrev ZS := PowerSeries ℤ
private abbrev ZF := FractionRing ZS
private abbrev iZ := algebraMap ZS ZF
private abbrev RS := PowerSeries BaseRing
private abbrev RF := FractionRing RS
private abbrev iR := algebraMap RS RF
private abbrev toBase := PowerSeries.map (Int.castRingHom BaseRing)
local instance : CharZero ZS := constantCoeff.charZero
local instance : CharZero ZF := IsFractionRing.charZero ZS
local instance : CharZero RS := constantCoeff.charZero
local instance : CharZero RF := IsFractionRing.charZero RS
/-- Embedding of fractions of integral power series in the ambient field of the chart. -/
def intSeriesEmbedding : ZF →+* RF :=
  IsFractionRing.lift (g := iR.comp toBase)
    ((IsFractionRing.injective RS RF).comp (PowerSeries.map_injective (Int.castRingHom BaseRing) Int.cast_injective))
theorem intSeriesEmbedding_apply (s : ZS) : intSeriesEmbedding (iZ s) = iR (toBase s) :=
  IsFractionRing.lift_algebraMap (g := iR.comp toBase) _ s
private def invJInt : ZS := X * jqInt.invOfUnit 1
private theorem toBase_invJInt : toBase invJInt = invJ := by
  have hi : jqInt * jqInt.invOfUnit 1 = 1 := mul_invOfUnit _ _ constantCoeff_jqInt
  have h : toBase jqInt * toBase (jqInt.invOfUnit 1) = 1 := by rw [← map_mul, hi, map_one]
  calc
    toBase invJInt = X * toBase (jqInt.invOfUnit 1) := by simp [invJInt]
    _ = invJ := by rw [← invJ_mul_jq, mul_assoc, h, mul_one]
/-- Even though the chart is defined over the local ring at 5, its function
field is contained in fractions of series with integer coefficients. -/
theorem functionField_le_intSeries (p : ℕ) [NeZero p] :
    functionField p ≤ intSeriesEmbedding.fieldRange := by
  let M := intSeriesEmbedding.fieldRange.comap (functionField p).subtype
  have hs : sourceParameter p ∈ M := ⟨iZ invJInt, by rw [intSeriesEmbedding_apply, toBase_invJInt]; rfl⟩
  have ht : targetParameter p ∈ M := by
    refine ⟨iZ (expand p (NeZero.ne p) invJInt), ?_⟩
    rw [intSeriesEmbedding_apply, PowerSeries.map_expand, toBase_invJInt, expand_apply]
    rfl
  have h := parameter_generators p M hs ht
  exact fun x hx => (show (⟨x, hx⟩ : functionField p) ∈ M from h ▸ Set.mem_univ _)
/-- The primitive part of Δ(q^p)/Δ(q), after removing its power of q. -/
def ratioUnit (p : ℕ) [NeZero p] : ZS :=
  expand p (NeZero.ne p) deltaTail * deltaTail.invOfUnit 1
theorem ratioUnit_const (p : ℕ) [NeZero p] : constantCoeff (ratioUnit p) = 1 := by
  simp [ratioUnit, constantCoeff_expand, constantCoeff_deltaTail, constantCoeff_invOfUnit]
private theorem deltaTail_linear : coeff 1 deltaTail = -24 := by
  have h := deltaInt_spec 2
  have hc : ∀ a b : ZS, coeff 2 (a*b) = coeff 0 a * coeff 2 b +
      coeff 1 a * coeff 1 b + coeff 2 a * coeff 0 b := by
    intro a b
    rw [coeff_mul]
    rw [show (2 : ℕ) = 1+1 from rfl, Finset.Nat.sum_antidiagonal_succ,
      show (1 : ℕ) = 0+1 from rfl, Finset.Nat.sum_antidiagonal_succ]
    simp [add_assoc]
  have ha (k : ℕ) : (coeff 2 (sigmaPS k)) = 1 + 2^k := by
    simp [sigmaPS, ArithmeticFunction.sigma_apply, Nat.prime_two.divisors]
  rw [deltaTail, coeff_mk]
  change coeff 2 deltaInt = -24
  simp only [map_sub, pow_succ, pow_zero, one_mul, hc, coeff_one_mul,
    coeff_zero_eq_constantCoeff_apply, map_mul] at h
  simp only [E4Z, E6Z, map_add, map_sub, ← map_ofNat (C (R := ℤ)) 240,
    ← map_ofNat (C (R := ℤ)) 504, coeff_C_mul, ha, map_mul] at h
  norm_num [sigmaPS, ArithmeticFunction.sigma_apply, constantCoeff_mk] at h
  omega
theorem ratioUnit_linear {p : ℕ} [NeZero p] (hp : 1 < p) : coeff 1 (ratioUnit p) = 24 := by
  have h := congrArg (coeff 1) (mul_invOfUnit deltaTail 1 constantCoeff_deltaTail)
  rw [coeff_one_mul, deltaTail_linear, constantCoeff_deltaTail, constantCoeff_invOfUnit] at h
  rw [ratioUnit, coeff_one_mul, coeff_expand_of_not_dvd _ _ _ (fun h => (not_le_of_gt hp) (Nat.le_of_dvd one_pos h)),
    constantCoeff_expand, constantCoeff_deltaTail]
  simp only [zero_mul, zero_add, mul_one] at *
  norm_num at h
  omega
/-- A rational constant multiplying a power of a unit series can be removed
without changing whether it is an m-th power in the fraction field. -/
private theorem remove_constant {m : ℕ} (hm : 0 < m) (s : ZS) (hs : constantCoeff s = 1)
    (v : ZF) (c : ℚ) (hc : c ≠ 0) (hv : v ^ m = (c : ZF) * iZ s) :
    ∃ u : ZF, u ^ m = iZ s := by
  let Q := PowerSeries ℚ
  let K := FractionRing Q
  have : CharZero Q := constantCoeff.charZero
  have : CharZero K := IsFractionRing.charZero Q
  let ι := algebraMap Q K
  let f := PowerSeries.map (Int.castRingHom ℚ)
  let j : ZF →+* K := IsFractionRing.lift (g := ι.comp f)
    ((IsFractionRing.injective Q K).comp (PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective))
  have hj (a : ZS) : j (iZ a) = ι (f a) := IsFractionRing.lift_algebraMap _ _
  have hC : ι.comp (C : ℚ →+* Q) = Rat.castHom K := Subsingleton.elim _ _
  have hp : j v ^ m = ι (C c * f s) := by
    rw [← map_pow, hv, map_mul j, map_ratCast, hj, map_mul]
    exact congrArg (· * ι (f s)) (RingHom.congr_fun hC c).symm
  obtain ⟨b, hb⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Q)).mp
    (IsIntegral.of_pow hm (hp ▸ isIntegral_algebraMap (x := C c * f s)))
  have hb' : b^m = C c * f s := IsFractionRing.injective Q K (by rw [map_pow, hb, hp])
  have hb₀ : constantCoeff b ^ m = c := by
    simpa only [map_pow, map_mul, constantCoeff_C, f, ← coeff_zero_eq_constantCoeff_apply (map _ s),
      coeff_map, coeff_zero_eq_constantCoeff_apply, hs, map_one, mul_one] using congrArg constantCoeff hb'
  refine ⟨v / (constantCoeff b : ℚ), ?_⟩
  rw [div_pow, ← Rat.cast_pow, hb₀, hv, mul_div_cancel_left₀ _ (Rat.cast_ne_zero.mpr hc)]
/-- The linear coefficient of a unit of ℤ[[q]] detects powers in its fraction
field. The root is integral by normality, even if initially given as a fraction. -/
theorem dvd_linear_of_power (s : ZS) (hs : constantCoeff s = 1)
    {m d : ℕ} (hm : 0 < m) (v : ZF) (c : ℚ) (hc : c ≠ 0)
    (hv : v^m = (c : ZF) * (iZ s)^d) : (m : ℤ) ∣ (d : ℤ) * coeff 1 s := by
  rw [← map_pow] at hv
  obtain ⟨u, hu⟩ := remove_constant hm (s^d) (by simp [hs]) v c hc hv
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ZS)).mp
    (IsIntegral.of_pow hm (hu ▸ isIntegral_algebraMap (x := s^d)))
  have h := IsFractionRing.injective ZS ZF (show iZ (w^m) = iZ (s^d) by rw [map_pow, hw, hu])
  have hlin := congrArg (coeff 1) h
  simp only [coeff_one_pow, hs, one_pow, mul_one] at hlin
  exact ⟨coeff 1 w * constantCoeff w ^ (m-1), hlin.symm.trans (mul_assoc ..)⟩
/-- The integral modular unit as a rational Laurent expansion. -/
def discrRatio (p : ℕ) [NeZero p] : ZF :=
  iZ (expand p (NeZero.ne p) deltaInt) / iZ deltaInt
theorem discrRatio_eq (p : ℕ) [NeZero p] : discrRatio p = iZ X^(p-1) * iZ (ratioUnit p) := by
  have hd : deltaTail ≠ 0 := fun h =>
    one_ne_zero (constantCoeff_deltaTail.symm.trans (by rw [h, map_zero]))
  have hδ : deltaInt ≠ 0 := deltaInt_eq_X_mul_deltaTail ▸ mul_ne_zero X_ne_zero hd
  apply (div_eq_iff ((map_ne_zero_iff iZ (IsFractionRing.injective _ _)).mpr hδ)).mpr
  rw [deltaInt_eq_X_mul_deltaTail, map_mul, expand_X, map_mul, map_mul, map_pow, ratioUnit, map_mul]
  have hi := congrArg iZ (mul_invOfUnit deltaTail 1 constantCoeff_deltaTail)
  rw [map_mul, map_one] at hi
  have hX : iZ X^p = iZ X^(p-1) * iZ X := by
    rw [← pow_succ, Nat.sub_one_add_one_eq_of_pos (NeZero.pos p)]
  rw [hX]
  linear_combination -(iZ X)^(p-1) * iZ X * iZ ((expand p (NeZero.ne p)) deltaTail) * (hi)
theorem levelPred_not_dvd_24 {p : ℕ} [Fact p.Prime] (hp : 13 < p) : ¬ p-1 ∣ 24 := by
  intro hd
  obtain ⟨k, hk⟩ := hd
  have hlow : 12 < p-1 := by omega
  have htwo : k < 2 := by
    by_contra! hh
    have := Nat.mul_le_mul hlow hh
    nlinarith
  have hk1 : k = 1 := by
    by_cases hk0 : k = 0
    · simp [hk0] at hk
    · omega
  rw [hk1, mul_one] at hk
  have h25 : p = 25 := by omega
  have hp' := Fact.out (p := p.Prime)
  rw [h25] at hp'
  norm_num at hp'
end
end Submission.Lib.CuspidalRootObstruction
