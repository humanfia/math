import Submission.ChenTheorem.DyadicInterval.IntervalRosser
import Submission.ChenTheorem.DyadicInterval.FrozenBridge
import Submission.ChenTheorem.Lemma9.LinearSieve.PowerSieveCutoff
import Submission.ChenTheorem.Main.KeyInequality

set_option maxRecDepth 4000

set_option autoImplicit false

open Filter Real Finset
open scoped Classical

namespace Chen.DyadicInterval

/-!
# Chen's weight on the dyadic interval

This file fixes the finite objects used in Steps 88--94 of the accepted
argument.  The analytic estimates are deliberately separated from the
pointwise factorization inequality.
-/

/-- Left endpoint of the inclusive dyadic interval. -/
def lowerEndpoint (x : ℕ) : ℕ := (x + 1) / 2

/-- Right endpoint of the inclusive dyadic interval. -/
def upperEndpoint (x : ℕ) : ℕ := x - 2

/-- The natural floor of `x^(1/8)`. -/
noncomputable def smallPrimeBound (x : ℕ) : ℕ :=
  LinearSieve.powerSieveCutoff ((1 : ℝ) / 8) x

/-- Rosser's exclusive cutoff corresponding to `smallPrimeBound`. -/
noncomputable def smallSieveCutoff (x : ℕ) : ℕ := smallPrimeBound x + 1

/-- The common level `D = floor(x^(4999/10000))` used throughout the
interval argument. -/
noncomputable def sieveLevel (x : ℕ) : ℕ :=
  LinearSieve.powerSieveCutoff ((4999 : ℝ) / 10000) x

/-- Odd primes at most `x^(1/8)`, with the real cutoff rounded down. -/
noncomputable def smallPrimes (x : ℕ) : Finset ℕ :=
  LinearSieve.oddPrimesLE (smallPrimeBound x)

/-- Primes between the small cutoff and `x^(1/3)`. -/
noncomputable def middlePrimes (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter fun q =>
    q.Prime ∧
      (x : ℝ) ^ ((1 : ℝ) / 8) < q ∧
      (q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3)

/-- The product by which the shifted integer is sifted. -/
noncomputable def smallPrimeProduct (x : ℕ) : ℕ :=
  ∏ q ∈ smallPrimes x, q

/-- The exact roughness predicate used by the dyadic weight. -/
def IsRough (x m : ℕ) : Prop := (smallPrimeProduct x).Coprime m

/-- Distinct prime divisors of `m` at most `x^(1/3)`. -/
noncomputable def smallFactorPrimes (x m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun q => (q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3)

/-- Number of distinct prime divisors of `m` at most `x^(1/3)`. -/
noncomputable def smallFactorCount (x m : ℕ) : ℕ :=
  (smallFactorPrimes x m).card

/-- Small prime divisors whose square divides `m`. -/
noncomputable def repeatedSmallFactorPrimes (x m : ℕ) : Finset ℕ :=
  (smallFactorPrimes x m).filter fun q => q ^ 2 ∣ m

/-- Number of repeated small prime divisors. -/
noncomputable def repeatedSmallFactorCount (x m : ℕ) : ℕ :=
  (repeatedSmallFactorPrimes x m).card

/-- Ordered prime triples used by Chen's switching term.  The first prime is
in the middle-prime range and the last two lie above `x^(1/3)`. -/
noncomputable def orderedTriples (x m : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (((range (m + 1)) ×ˢ range (m + 1)) ×ˢ range (m + 1)).filter fun q =>
    q.1.1.Prime ∧ q.1.2.Prime ∧ q.2.Prime ∧
      (x : ℝ) ^ ((1 : ℝ) / 8) < q.1.1 ∧
      (q.1.1 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) ∧
      (x : ℝ) ^ ((1 : ℝ) / 3) < q.1.2 ∧
      q.1.2 ≤ q.2 ∧ m = q.1.1 * q.1.2 * q.2

/-- Multiplicity of the ordered triple representation. -/
noncomputable def tripleMultiplicity (x m : ℕ) : ℕ :=
  (orderedTriples x m).card

/-- The logarithmic von Mangoldt weight after the small-prime sieve. -/
noncomputable def siftedWeight (x n : ℕ) : ℝ :=
  if IsRough x (n + 2) then ArithmeticFunction.vonMangoldt n else 0

theorem siftedWeight_nonneg (x n : ℕ) : 0 ≤ siftedWeight x n := by
  unfold siftedWeight
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

/-- `A₁`: total sifted logarithmic mass on the dyadic interval. -/
noncomputable def A₁ (x : ℕ) : ℝ :=
  ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x), siftedWeight x n

/-- `A₂(q)`: the portion of `A₁` for which `q ∣ n+2`. -/
noncomputable def A₂ (x q : ℕ) : ℝ :=
  ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
    if q ∣ n + 2 then siftedWeight x n else 0

/-- Sum of the middle-prime correction terms. -/
noncomputable def A₂Sum (x : ℕ) : ℝ :=
  ∑ q ∈ middlePrimes x, A₂ x q

/-- `A₃`: logarithmic mass weighted by ordered triple multiplicity. -/
noncomputable def A₃ (x : ℕ) : ℝ :=
  ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
    ArithmeticFunction.vonMangoldt n * tripleMultiplicity x (n + 2)

/-- Squareful correction on the sifted support. -/
noncomputable def squarefulError (x : ℕ) : ℝ :=
  ∑ n ∈ (Icc (lowerEndpoint x) (upperEndpoint x)).filter Odd,
    siftedWeight x n * repeatedSmallFactorCount x (n + 2)

/-- Even-index correction on the sifted support. -/
noncomputable def evenError (x : ℕ) : ℝ :=
  ∑ n ∈ (Icc (lowerEndpoint x) (upperEndpoint x)).filter Even,
    siftedWeight x n

/-- `W`: the sifted mass for which `n+2` has at most two prime factors. -/
noncomputable def W (x : ℕ) : ℝ :=
  ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
    if IsRough x (n + 2) ∧ ArithmeticFunction.cardFactors (n + 2) ≤ 2 then
      ArithmeticFunction.vonMangoldt n
    else 0

theorem lowerEndpoint_pos {x : ℕ} (hx : 1 ≤ x) : 0 < lowerEndpoint x := by
  unfold lowerEndpoint
  omega

theorem lowerEndpoint_le_upperEndpoint {x : ℕ} (hx : 5 ≤ x) :
    lowerEndpoint x ≤ upperEndpoint x := by
  unfold lowerEndpoint upperEndpoint
  omega

theorem upperEndpoint_add_two {x : ℕ} (hx : 2 ≤ x) :
    upperEndpoint x + 2 = x := by
  unfold upperEndpoint
  omega

theorem mem_smallPrimes_prime {x q : ℕ} (hq : q ∈ smallPrimes x) : q.Prime :=
  LinearSieve.oddPrimesLE_prime hq

theorem mem_smallPrimes_odd {x q : ℕ} (hq : q ∈ smallPrimes x) : 2 < q := by
  exact (Finset.mem_filter.mp hq).2

theorem mem_smallPrimes_lt_cutoff {x q : ℕ} (hq : q ∈ smallPrimes x) :
    q < smallSieveCutoff x := by
  have hqle := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).1
  unfold smallSieveCutoff
  omega

theorem mem_middlePrimes_prime {x q : ℕ} (hq : q ∈ middlePrimes x) : q.Prime :=
  (Finset.mem_filter.mp hq).2.1

theorem isRough_not_dvd {x m q : ℕ} (hm : IsRough x m)
    (hq : q ∈ smallPrimes x) : ¬q ∣ m := by
  have hqprod : q ∣ smallPrimeProduct x := by
    unfold smallPrimeProduct
    exact Finset.dvd_prod_of_mem id hq
  have hcop : q.Coprime m := Nat.Coprime.of_dvd_left hqprod hm
  exact (mem_smallPrimes_prime hq).coprime_iff_not_dvd.mp hcop

theorem natCast_le_rpow_third_of_cube_le {a x : ℕ} (h : a ^ 3 ≤ x) :
    (a : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [show (1 : ℝ) / 3 = (3 : ℝ)⁻¹ by norm_num,
    Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
      (by norm_num : (0 : ℝ) < 3)]
  simpa [Real.rpow_natCast] using (by exact_mod_cast h :
    (a : ℝ) ^ 3 ≤ x)

theorem rough_factor_classification {x m : ℕ} (hx : 1 ≤ x)
    (hmpos : 1 ≤ m) (hmx : m ≤ x) (hmodd : Odd m) (hrough : IsRough x m) :
    ArithmeticFunction.cardFactors m ≤ 2 ∨
      (¬ArithmeticFunction.cardFactors m ≤ 2 ∧
        2 ≤ smallFactorCount x m + repeatedSmallFactorCount x m +
          tripleMultiplicity x m) := by
  by_cases homega : ArithmeticFunction.cardFactors m ≤ 2
  · exact Or.inl homega
  · right
    refine ⟨homega, ?_⟩
    have hmzero : m ≠ 0 := by omega
    have hprod := Nat.prod_primeFactorsList hmzero
    have hsorted := Nat.primeFactorsList_sorted m
    rw [ArithmeticFunction.cardFactors_apply] at homega
    cases hlist : m.primeFactorsList with
    | nil => simp [hlist] at homega
    | cons a tail =>
        cases tail with
        | nil => simp [hlist] at homega
        | cons b tail =>
            cases tail with
            | nil => simp [hlist] at homega
            | cons c rest =>
                have haPrime : a.Prime := Nat.prime_of_mem_primeFactorsList (by
                  rw [hlist]
                  simp)
                have hbPrime : b.Prime := Nat.prime_of_mem_primeFactorsList (by
                  rw [hlist]
                  simp)
                have hcPrime : c.Prime := Nat.prime_of_mem_primeFactorsList (by
                  rw [hlist]
                  simp)
                rw [hlist] at hsorted hprod
                simp only [List.prod_cons] at hprod
                have hab : a ≤ b := by
                  simpa using hsorted.pairwise.rel_get_of_lt
                    (a := ⟨0, by simp⟩) (b := ⟨1, by simp⟩) (by simp)
                have hbc : b ≤ c := by
                  simpa using hsorted.pairwise.rel_get_of_lt
                    (a := ⟨1, by simp⟩) (b := ⟨2, by simp⟩)
                    (by change (1 : ℕ) < 2; norm_num)
                have habcDiv : a * b * c ∣ m := by
                  refine ⟨rest.prod, ?_⟩
                  calc
                    m = a * (b * (c * rest.prod)) := hprod.symm
                    _ = a * b * c * rest.prod := by ring
                have habcLe : a * b * c ≤ m := Nat.le_of_dvd (by omega) habcDiv
                have hacube : a ^ 3 ≤ x := by
                  calc
                    a ^ 3 = a * a * a := by ring
                    _ ≤ a * b * c := by
                      gcongr
                      exact hab.trans hbc
                    _ ≤ m := habcLe
                    _ ≤ x := hmx
                have haUpper :
                    (a : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) :=
                  natCast_le_rpow_third_of_cube_le hacube
                have haDiv : a ∣ m :=
                  (show a ∣ a * b * c from ⟨b * c, by ring⟩).trans habcDiv
                have hbDiv : b ∣ m :=
                  (show b ∣ a * b * c from ⟨a * c, by ring⟩).trans habcDiv
                have haTwo : 2 < a := by
                  have haTwoLe := haPrime.two_le
                  by_contra hnot
                  have hae : a = 2 := by omega
                  subst a
                  exact (Nat.not_even_iff_odd.mpr hmodd)
                    (even_iff_two_dvd.mpr haDiv)
                have haLower : (x : ℝ) ^ ((1 : ℝ) / 8) < a := by
                  by_contra hnot
                  have haleReal :
                      (a : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 8) := le_of_not_gt hnot
                  have hale : a ≤ smallPrimeBound x := by
                    unfold smallPrimeBound LinearSieve.powerSieveCutoff
                    exact Nat.le_floor haleReal
                  have haSmall : a ∈ smallPrimes x := by
                    unfold smallPrimes LinearSieve.oddPrimesLE
                    exact Finset.mem_filter.mpr
                      ⟨Nat.mem_primesLE.mpr ⟨hale, haPrime⟩, haTwo⟩
                  exact isRough_not_dvd hrough haSmall haDiv
                have haSmallFactor : a ∈ smallFactorPrimes x m := by
                  unfold smallFactorPrimes
                  exact Finset.mem_filter.mpr
                    ⟨Nat.mem_primeFactors.mpr ⟨haPrime, haDiv, hmzero⟩, haUpper⟩
                by_cases hbUpper :
                    (b : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3)
                · have hbSmallFactor : b ∈ smallFactorPrimes x m := by
                    unfold smallFactorPrimes
                    exact Finset.mem_filter.mpr
                      ⟨Nat.mem_primeFactors.mpr ⟨hbPrime, hbDiv, hmzero⟩,
                        hbUpper⟩
                  by_cases habEq : a = b
                  · subst b
                    have haaSqDiv : a ^ 2 ∣ m := by
                      refine ⟨c * rest.prod, ?_⟩
                      calc
                        m = a * (a * (c * rest.prod)) := hprod.symm
                        _ = a ^ 2 * (c * rest.prod) := by ring
                    have haRepeated : a ∈ repeatedSmallFactorPrimes x m := by
                      unfold repeatedSmallFactorPrimes
                      exact Finset.mem_filter.mpr ⟨haSmallFactor, haaSqDiv⟩
                    have hD : 0 < smallFactorCount x m := by
                      exact Finset.card_pos.mpr ⟨a, haSmallFactor⟩
                    have hR : 0 < repeatedSmallFactorCount x m := by
                      exact Finset.card_pos.mpr ⟨a, haRepeated⟩
                    omega
                  · have hD : 1 < smallFactorCount x m := by
                      exact Finset.one_lt_card_iff.mpr
                        ⟨a, b, haSmallFactor, hbSmallFactor, habEq⟩
                    omega
                · have hrest : rest = [] := by
                    by_contra hne
                    obtain ⟨d, tail, rfl⟩ := List.exists_cons_of_ne_nil hne
                    have hcd : c ≤ d := by
                      simpa using hsorted.pairwise.rel_get_of_lt
                        (a := ⟨2, by simp⟩) (b := ⟨3, by simp⟩) (by simp)
                    have habcdDiv : a * b * c * d ∣ m := by
                      refine ⟨tail.prod, ?_⟩
                      calc
                        m = a * (b * (c * (d * tail.prod))) := hprod.symm
                        _ = a * b * c * d * tail.prod := by ring
                    have habcdLe : a * b * c * d ≤ x :=
                      (Nat.le_of_dvd (by omega) habcdDiv).trans hmx
                    have hxone : (1 : ℝ) ≤ x := by exact_mod_cast hx
                    have hxpos : (0 : ℝ) < x := zero_lt_one.trans_le hxone
                    have hroot :
                        ((x : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = x := by
                      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
                      norm_num
                    have hbRoot : (x : ℝ) ^ ((1 : ℝ) / 3) < b :=
                      lt_of_not_ge hbUpper
                    have hbcd : (x : ℝ) < (b : ℝ) * c * d := by
                      calc
                        (x : ℝ) = ((x : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := hroot.symm
                        _ < (b : ℝ) ^ 3 :=
                          pow_lt_pow_left₀ hbRoot (by positivity) (by norm_num)
                        _ ≤ (b : ℝ) * c * d := by
                          exact_mod_cast (show b ^ 3 ≤ b * c * d by
                            calc
                              b ^ 3 = b * b * b := by ring
                              _ ≤ b * c * b := by gcongr
                              _ ≤ b * c * d := by
                                gcongr
                                exact hbc.trans hcd)
                    have haone : (1 : ℝ) ≤ a := by exact_mod_cast haPrime.one_le
                    have htooLarge : (x : ℝ) < a * b * c * d := by
                      calc
                        (x : ℝ) < (b : ℝ) * c * d := hbcd
                        _ ≤ (a : ℝ) * b * c * d := by
                          nlinarith [mul_nonneg
                            (show (0 : ℝ) ≤ b by positivity)
                            (show (0 : ℝ) ≤ (c : ℝ) * d by positivity)]
                    exact (not_lt_of_ge (by exact_mod_cast habcdLe)) htooLarge
                  subst rest
                  have habcm : a * b * c = m := by
                    calc
                      a * b * c = a * (b * c) := by ring
                      _ = m := by simpa using hprod
                  have haLe : a ≤ m := Nat.le_of_dvd (by omega) haDiv
                  have hbLe : b ≤ m := Nat.le_of_dvd (by omega) hbDiv
                  have hcDiv : c ∣ m := ⟨a * b, by rw [← habcm]; ring⟩
                  have hcLe : c ≤ m := Nat.le_of_dvd (by omega) hcDiv
                  have htriple : ((a, b), c) ∈ orderedTriples x m := by
                    unfold orderedTriples
                    apply Finset.mem_filter.mpr
                    refine ⟨?_, haPrime, hbPrime, hcPrime, haLower, haUpper,
                      lt_of_not_ge hbUpper, hbc, habcm.symm⟩
                    exact Finset.mem_product.mpr
                      ⟨Finset.mem_product.mpr
                        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le haLe),
                          Finset.mem_range.mpr (Nat.lt_succ_of_le hbLe)⟩,
                        Finset.mem_range.mpr (Nat.lt_succ_of_le hcLe)⟩
                  have hT : 0 < tripleMultiplicity x m :=
                    Finset.card_pos.mpr ⟨((a, b), c), htriple⟩
                  have hD : 0 < smallFactorCount x m :=
                    Finset.card_pos.mpr ⟨a, haSmallFactor⟩
                  omega

theorem rough_primeFactor_gt_smallCutoff {x m q : ℕ} (hmodd : Odd m)
    (hrough : IsRough x m) (hqPrime : q.Prime) (hqDiv : q ∣ m) :
    (x : ℝ) ^ ((1 : ℝ) / 8) < q := by
  have hqTwo : 2 < q := by
    have hqTwoLe := hqPrime.two_le
    by_contra hnot
    have hqe : q = 2 := by omega
    subst q
    exact (Nat.not_even_iff_odd.mpr hmodd) (even_iff_two_dvd.mpr hqDiv)
  by_contra hnot
  have hqleReal : (q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 8) := le_of_not_gt hnot
  have hqle : q ≤ smallPrimeBound x := by
    unfold smallPrimeBound LinearSieve.powerSieveCutoff
    exact Nat.le_floor hqleReal
  have hqSmall : q ∈ smallPrimes x := by
    unfold smallPrimes LinearSieve.oddPrimesLE
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hqle, hqPrime⟩, hqTwo⟩
  exact isRough_not_dvd hrough hqSmall hqDiv

theorem middlePrimeDivisors_eq_smallFactorPrimes {x m : ℕ}
    (hmpos : 1 ≤ m) (hmx : m ≤ x) (hmodd : Odd m) (hrough : IsRough x m) :
    (middlePrimes x).filter (fun q => q ∣ m) = smallFactorPrimes x m := by
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hqMiddle, hqDiv⟩
    have hqData := Finset.mem_filter.mp hqMiddle
    unfold smallFactorPrimes
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr
        ⟨hqData.2.1, hqDiv, by omega⟩, hqData.2.2.2⟩
  · rintro hqSmall
    have hqData := Finset.mem_filter.mp hqSmall
    have hqFactors := Nat.mem_primeFactors.mp hqData.1
    have hqLeM : q ≤ m := Nat.le_of_dvd (by omega) hqFactors.2.1
    refine ⟨?_, hqFactors.2.1⟩
    unfold middlePrimes
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hqFactors.1,
        rough_primeFactor_gt_smallCutoff hmodd hrough hqFactors.1 hqFactors.2.1,
        hqData.2⟩

theorem sum_middlePrime_divisor_weight {x m : ℕ} (w : ℝ)
    (hmpos : 1 ≤ m) (hmx : m ≤ x) (hmodd : Odd m) (hrough : IsRough x m) :
    (∑ q ∈ middlePrimes x, if q ∣ m then w else 0) =
      w * smallFactorCount x m := by
  rw [← Finset.sum_filter]
  rw [middlePrimeDivisors_eq_smallFactorPrimes hmpos hmx hmodd hrough]
  simp [smallFactorCount, mul_comm]

/-- Pointwise Chen weight, with the even and squareful corrections already
written in the form needed for summation. -/
theorem chenWeight_pointwise {x n : ℕ} (hx : 1 ≤ x)
    (hn : n ∈ Icc (lowerEndpoint x) (upperEndpoint x)) :
    siftedWeight x n -
          (1 / 2 : ℝ) *
            (∑ q ∈ middlePrimes x,
              if q ∣ n + 2 then siftedWeight x n else 0) -
          (1 / 2 : ℝ) *
            (ArithmeticFunction.vonMangoldt n * tripleMultiplicity x (n + 2)) -
          (1 / 2 : ℝ) *
            (if Odd n then
              siftedWeight x n * repeatedSmallFactorCount x (n + 2)
            else 0) -
          (if Even n then siftedWeight x n else 0) ≤
        if IsRough x (n + 2) ∧
            ArithmeticFunction.cardFactors (n + 2) ≤ 2 then
          ArithmeticFunction.vonMangoldt n
        else 0 := by
  have hnData := Finset.mem_Icc.mp hn
  have hmpos : 1 ≤ n + 2 := by omega
  have hmx : n + 2 ≤ x := by
    have hnpos : 1 ≤ n := (lowerEndpoint_pos hx).trans_le hnData.1
    unfold upperEndpoint at hnData
    omega
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n :=
    ArithmeticFunction.vonMangoldt_nonneg
  by_cases hnEven : Even n
  · have hqsum :
        0 ≤ ∑ q ∈ middlePrimes x,
          if q ∣ n + 2 then siftedWeight x n else 0 := by
      exact Finset.sum_nonneg fun q _ => by
        split_ifs
        · exact siftedWeight_nonneg x n
        · exact le_rfl
    have htriple :
        0 ≤ ArithmeticFunction.vonMangoldt n * tripleMultiplicity x (n + 2) :=
      mul_nonneg hΛ (by positivity)
    have htarget :
        0 ≤ if IsRough x (n + 2) ∧
            ArithmeticFunction.cardFactors (n + 2) ≤ 2 then
          ArithmeticFunction.vonMangoldt n
        else 0 := by
      split_ifs
      · exact hΛ
      · exact le_rfl
    have hnNotOdd : ¬Odd n := Nat.not_odd_iff_even.mpr hnEven
    simp only [ite_eq_left hnEven, ite_eq_right hnNotOdd]
    linarith [siftedWeight_nonneg x n]
  · have hnOdd : Odd n := Nat.not_even_iff_odd.mp hnEven
    have hmOdd : Odd (n + 2) := hnOdd.add_even (by norm_num)
    by_cases hrough : IsRough x (n + 2)
    · have hsifted : siftedWeight x n = ArithmeticFunction.vonMangoldt n := by
        simp [siftedWeight, hrough]
      have hqsum := sum_middlePrime_divisor_weight
        (ArithmeticFunction.vonMangoldt n) hmpos hmx hmOdd hrough
      rcases rough_factor_classification hx hmpos hmx hmOdd hrough with
        homega | ⟨homega, hcounts⟩
      · simp only [hnEven, hnOdd, hrough, homega, and_self, ite_false, ite_true]
        rw [hsifted, hqsum]
        have hD : 0 ≤ (smallFactorCount x (n + 2) : ℝ) := by positivity
        have hT : 0 ≤ (tripleMultiplicity x (n + 2) : ℝ) := by positivity
        have hR : 0 ≤ (repeatedSmallFactorCount x (n + 2) : ℝ) := by positivity
        nlinarith
      · have hcountsReal :
            (2 : ℝ) ≤ smallFactorCount x (n + 2) +
              repeatedSmallFactorCount x (n + 2) +
                tripleMultiplicity x (n + 2) := by
          exact_mod_cast hcounts
        simp only [hnEven, hnOdd, hrough, homega, and_false, ite_false, ite_true]
        rw [hsifted, hqsum]
        nlinarith [mul_nonneg hΛ
          (sub_nonneg.mpr hcountsReal)]
    · have hsifted : siftedWeight x n = 0 := by simp [siftedWeight, hrough]
      have htriple :
          0 ≤ ArithmeticFunction.vonMangoldt n * tripleMultiplicity x (n + 2) :=
        mul_nonneg hΛ (by positivity)
      simp [hnEven, hnOdd, hrough, hsifted]
      positivity

/-- Summed form of the pointwise Chen weight (equation (4) in the accepted
argument). -/
theorem chenWeight_summed (x : ℕ) (hx : 1 ≤ x) :
    A₁ x - (1 / 2 : ℝ) * A₂Sum x - (1 / 2 : ℝ) * A₃ x -
        (1 / 2 : ℝ) * squarefulError x - evenError x ≤ W x := by
  have hswap :
      (∑ q ∈ middlePrimes x,
          ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
            if q ∣ n + 2 then siftedWeight x n else 0) =
        ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
          ∑ q ∈ middlePrimes x,
            if q ∣ n + 2 then siftedWeight x n else 0 := by
    rw [Finset.sum_comm]
  have heven :
      (∑ n ∈ (Icc (lowerEndpoint x) (upperEndpoint x)).filter Even,
          siftedWeight x n) =
        ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
          if Even n then siftedWeight x n else 0 := by
    rw [Finset.sum_filter]
  have hodd :
      (∑ n ∈ (Icc (lowerEndpoint x) (upperEndpoint x)).filter Odd,
          siftedWeight x n * repeatedSmallFactorCount x (n + 2)) =
        ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
          if Odd n then
            siftedWeight x n * repeatedSmallFactorCount x (n + 2)
          else 0 := by
    rw [Finset.sum_filter]
  have hpointwise := Finset.sum_le_sum
    (fun n hn => chenWeight_pointwise hx hn)
  unfold A₁ A₂Sum A₂ A₃ squarefulError evenError W
  rw [hswap, heven, hodd]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact hpointwise

noncomputable def nonprimeMangoldtPrefix (x : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 x,
    if n.Prime then 0 else ArithmeticFunction.vonMangoldt n

theorem nonprimeMangoldtPrefix_eq (x : ℕ) :
    nonprimeMangoldtPrefix x =
      Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ) := by
  unfold nonprimeMangoldtPrefix
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  simp only [Nat.floor_natCast]
  rw [show Icc 1 x = Ioc 0 x by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n.Prime <;> simp [hn]

theorem nonprimeMangoldtPrefix_nonneg (x : ℕ) :
    0 ≤ nonprimeMangoldtPrefix x := by
  unfold nonprimeMangoldtPrefix
  exact Finset.sum_nonneg fun n _ => by
    split_ifs
    · exact le_rfl
    · exact ArithmeticFunction.vonMangoldt_nonneg

theorem nonprimeMangoldtPrefix_isLittleO :
    nonprimeMangoldtPrefix =o[atTop]
      (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ)) := by
  have hprefixBigO :
      nonprimeMangoldtPrefix =O[atTop]
        (fun x : ℕ => Real.sqrt (x : ℝ)) := by
    have h := Chebyshev.isBigO_psi_sub_theta_sqrt.comp_tendsto
      (tendsto_natCast_atTop_atTop :
        Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop)
    refine h.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with x
    simpa [Function.comp_def, Pi.sub_apply] using
      (nonprimeMangoldtPrefix_eq x).symm
  have hsqrtReal :
      Real.sqrt =o[atTop] (fun x : ℝ => x / Real.log x) := by
    have hne : ∀ᶠ x : ℝ in atTop,
        x / Real.log x = 0 → Real.sqrt x = 0 := by
      filter_upwards [eventually_gt_atTop 2] with x hx hzero
      exact absurd hzero
        (div_ne_zero (by linarith) (Real.log_pos (by linarith)).ne')
    rw [Asymptotics.isLittleO_iff_tendsto' hne]
    have hquot :
        (fun x : ℝ => Real.sqrt x / (x / Real.log x)) =ᶠ[atTop]
          (fun x : ℝ => Real.log x / Real.sqrt x) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      have hsqrtNe : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      calc
        Real.sqrt x / (x / Real.log x) = Real.sqrt x * Real.log x / x :=
          div_div_eq_mul_div _ _ _
        _ = Real.sqrt x * Real.log x / (Real.sqrt x * Real.sqrt x) := by
          rw [Real.mul_self_sqrt hx.le]
        _ = Real.log x / Real.sqrt x := mul_div_mul_left _ _ hsqrtNe
    have hzero : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x)
        atTop (nhds 0) := by
      simpa [Real.sqrt_eq_rpow] using
        (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
    exact Tendsto.congr' hquot.symm hzero
  have hsqrtNat :
      (fun x : ℕ => Real.sqrt (x : ℝ)) =o[atTop]
        (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ)) := by
    simpa using hsqrtReal.natCast_atTop
  exact hprefixBigO.trans_isLittleO hsqrtNat

theorem evenError_le_nonprimeMangoldtPrefix {x : ℕ} (hx : 7 ≤ x) :
    evenError x ≤ nonprimeMangoldtPrefix x := by
  let S := (Icc (lowerEndpoint x) (upperEndpoint x)).filter Even
  let w : ℕ → ℝ := fun n =>
    if n.Prime then 0 else ArithmeticFunction.vonMangoldt n
  have hterm : ∀ n ∈ S, siftedWeight x n ≤ w n := by
    intro n hn
    have hnData := Finset.mem_filter.mp hn
    have hnI := Finset.mem_Icc.mp hnData.1
    have hnLower : 4 ≤ n := by
      unfold lowerEndpoint at hnI
      omega
    have hnNotPrime : ¬n.Prime := by
      intro hnPrime
      have hnNe : n ≠ 2 := by omega
      have hnOdd := hnPrime.odd_of_ne_two hnNe
      exact (Nat.not_odd_iff_even.mpr hnData.2) hnOdd
    simp only [w, ite_eq_right hnNotPrime]
    unfold siftedWeight
    split_ifs
    · exact le_rfl
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have hsubset : S ⊆ Icc 1 x := by
    intro n hn
    have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    apply Finset.mem_Icc.mpr
    constructor
    · exact (lowerEndpoint_pos (by omega)).trans_le hnI.1
    · unfold upperEndpoint at hnI
      omega
  calc
    evenError x = ∑ n ∈ S, siftedWeight x n := by rfl
    _ ≤ ∑ n ∈ S, w n := Finset.sum_le_sum hterm
    _ ≤ ∑ n ∈ Icc 1 x, w n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun n _ _ => by
        dsimp only [w]
        split_ifs
        · exact le_rfl
        · exact ArithmeticFunction.vonMangoldt_nonneg)
    _ = nonprimeMangoldtPrefix x := by rfl

theorem evenError_isLittleO :
    evenError =o[atTop]
      (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [nonprimeMangoldtPrefix_isLittleO.bound hc,
      eventually_ge_atTop 7] with x hbound hx
  have heven0 : 0 ≤ evenError x := by
    unfold evenError
    exact Finset.sum_nonneg fun n _ => siftedWeight_nonneg x n
  have hprefix0 := nonprimeMangoldtPrefix_nonneg x
  have hle := evenError_le_nonprimeMangoldtPrefix hx
  rw [Real.norm_eq_abs, abs_of_nonneg heven0]
  rw [Real.norm_eq_abs, abs_of_nonneg hprefix0] at hbound
  exact hle.trans hbound

/-- Pairs `(n,q)` on the odd sifted support for which `q² ∣ n+2`. -/
noncomputable def roughRepeatedWitnesses (x : ℕ) : Finset (Σ _n : ℕ, ℕ) :=
  ((Icc (lowerEndpoint x) (upperEndpoint x)).filter Odd).filter
      (fun n => IsRough x (n + 2)) |>.sigma fun n =>
    repeatedSmallFactorPrimes x (n + 2)

@[simp] theorem roughRepeatedWitnesses_card (x : ℕ) :
    (roughRepeatedWitnesses x).card =
      ∑ n ∈ ((Icc (lowerEndpoint x) (upperEndpoint x)).filter Odd).filter
          (fun n => IsRough x (n + 2)),
        repeatedSmallFactorCount x (n + 2) := by
  unfold roughRepeatedWitnesses repeatedSmallFactorCount
  rw [Finset.card_sigma]

def roughRepeatedWitness (w : Σ _n : ℕ, ℕ) : Σ _q : ℕ, ℕ :=
  ⟨w.2, (w.1 + 2) / (w.2 * w.2)⟩

theorem roughRepeatedWitness_mem {x : ℕ} (hx : 1 ≤ x)
    {w : Σ _n : ℕ, ℕ} (hw : w ∈ roughRepeatedWitnesses x) :
    roughRepeatedWitness w ∈ keyRoughSquareWitnesses x := by
  rw [roughRepeatedWitnesses] at hw
  have hwData := Finset.mem_sigma.mp hw
  have hnData := Finset.mem_filter.mp hwData.1
  have hnOddData := Finset.mem_filter.mp hnData.1
  have hnI := Finset.mem_Icc.mp hnOddData.1
  have hqData := Finset.mem_filter.mp hwData.2
  have hqSmall := Finset.mem_filter.mp hqData.1
  have hqFactors := Nat.mem_primeFactors.mp hqSmall.1
  have hqPrime := hqFactors.1
  have hqSqDiv := hqData.2
  have hmpos : 0 < w.1 + 2 := by omega
  have hmx : w.1 + 2 ≤ x := by
    have hnpos : 1 ≤ w.1 := (lowerEndpoint_pos hx).trans_le hnI.1
    unfold upperEndpoint at hnI
    omega
  have hqSqLe : w.2 * w.2 ≤ w.1 + 2 :=
    Nat.le_of_dvd hmpos (by simpa [pow_two] using hqSqDiv)
  have hqLe : w.2 ≤ x := by
    have hqq : w.2 ≤ w.2 * w.2 := by nlinarith [hqPrime.two_le]
    omega
  have hqLowerEighth :
      (x : ℝ) ^ ((1 : ℝ) / 8) < w.2 :=
    rough_primeFactor_gt_smallCutoff
      (hnOddData.2.add_even (by norm_num)) hnData.2 hqPrime hqFactors.2.1
  have hxBase : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hpowCompare :
      (x : ℝ) ^ ((1 : ℝ) / 10) ≤ (x : ℝ) ^ ((1 : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_le hxBase (by norm_num)
  have hqLowerReal :
      (x : ℝ) ^ ((1 : ℝ) / 10) < w.2 :=
    hpowCompare.trans_lt hqLowerEighth
  have hqLower :
      ⌊(x : ℝ) ^ ((1 : ℝ) / 10)⌋₊ + 1 ≤ w.2 := by
    have hfloor : ⌊(x : ℝ) ^ ((1 : ℝ) / 10)⌋₊ < w.2 :=
      (Nat.floor_lt (Real.rpow_nonneg (by positivity) _)).2 hqLowerReal
    omega
  unfold roughRepeatedWitness keyRoughSquareWitnesses
  apply Finset.mem_sigma.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨hqLower, hqLe⟩, ?_⟩
  apply Finset.mem_Icc.mpr
  constructor
  · exact Nat.div_pos hqSqLe
      (Nat.mul_pos hqPrime.pos hqPrime.pos)
  · exact Nat.div_le_div_right hmx

theorem roughRepeatedWitness_injective (x : ℕ) :
    Set.InjOn roughRepeatedWitness (roughRepeatedWitnesses x) := by
  intro w hw v hv hwv
  rw [roughRepeatedWitnesses] at hw hv
  have hwData := Finset.mem_sigma.mp hw
  have hvData := Finset.mem_sigma.mp hv
  have hwSq := (Finset.mem_filter.mp hwData.2).2
  have hvSq := (Finset.mem_filter.mp hvData.2).2
  have hq : w.2 = v.2 := congrArg Sigma.fst hwv
  have hk : (w.1 + 2) / (w.2 * w.2) =
      (v.1 + 2) / (v.2 * v.2) := congrArg Sigma.snd hwv
  have hk' : (w.1 + 2) / (v.2 * v.2) =
      (v.1 + 2) / (v.2 * v.2) := by simpa only [hq] using hk
  have hwProd : w.2 * w.2 * ((w.1 + 2) / (w.2 * w.2)) = w.1 + 2 :=
    Nat.mul_div_cancel' (by simpa [pow_two] using hwSq)
  have hvProd : v.2 * v.2 * ((v.1 + 2) / (v.2 * v.2)) = v.1 + 2 :=
    Nat.mul_div_cancel' (by simpa [pow_two] using hvSq)
  have hnAdd : w.1 + 2 = v.1 + 2 := by
    calc
      w.1 + 2 = w.2 * w.2 * ((w.1 + 2) / (w.2 * w.2)) := hwProd.symm
      _ = v.2 * v.2 * ((v.1 + 2) / (v.2 * v.2)) := by rw [hq, hk']
      _ = v.1 + 2 := hvProd
  have hn : w.1 = v.1 := Nat.add_right_cancel hnAdd
  exact Sigma.ext hn (by
    simp only [heq_eq_eq]
    exact hq)

theorem roughRepeatedWitnesses_card_le_key (x : ℕ) (hx : 1 ≤ x) :
    (roughRepeatedWitnesses x).card ≤ (keyRoughSquareWitnesses x).card := by
  let f := fun w : {w // w ∈ roughRepeatedWitnesses x} =>
    (⟨roughRepeatedWitness w,
      roughRepeatedWitness_mem hx w.property⟩ :
        {v // v ∈ keyRoughSquareWitnesses x})
  have hf : Function.Injective f := by
    intro w v hwv
    apply Subtype.ext
    apply roughRepeatedWitness_injective x w.property v.property
    exact congrArg Subtype.val hwv
  simpa using Fintype.card_le_of_injective f hf

theorem squarefulError_eq_witness_sum (x : ℕ) :
    squarefulError x =
      ∑ w ∈ roughRepeatedWitnesses x,
        ArithmeticFunction.vonMangoldt w.1 := by
  calc
    squarefulError x =
        ∑ n ∈ (Icc (lowerEndpoint x) (upperEndpoint x)).filter Odd,
          if IsRough x (n + 2) then
            ArithmeticFunction.vonMangoldt n *
              repeatedSmallFactorCount x (n + 2)
          else 0 := by
      unfold squarefulError siftedWeight
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> simp_all
    _ = ∑ n ∈ ((Icc (lowerEndpoint x) (upperEndpoint x)).filter Odd).filter
            (fun n => IsRough x (n + 2)),
          ArithmeticFunction.vonMangoldt n *
            repeatedSmallFactorCount x (n + 2) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    _ = ∑ w ∈ roughRepeatedWitnesses x,
          ArithmeticFunction.vonMangoldt w.1 := by
      unfold roughRepeatedWitnesses repeatedSmallFactorCount
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro n _
      simp [mul_comm]

theorem squarefulError_le_rpow (x : ℕ) (hx : 1 ≤ x)
    (hroot : 2 ≤ (x : ℝ) ^ ((1 : ℝ) / 10)) :
    squarefulError x ≤
      2 * (x : ℝ) ^ (0.9 : ℝ) * Real.log (x : ℝ) := by
  have hlog0 : 0 ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hx)
  have hcard := roughRepeatedWitnesses_card_le_key x hx
  have hcardReal :
      ((roughRepeatedWitnesses x).card : ℝ) ≤
        (keyRoughSquareWitnesses x).card := by
    exact_mod_cast hcard
  have hkey := keyRoughSquareWitnesses_card_real_le x hroot
  rw [squarefulError_eq_witness_sum]
  calc
    (∑ w ∈ roughRepeatedWitnesses x,
        ArithmeticFunction.vonMangoldt w.1) ≤
        ∑ _w ∈ roughRepeatedWitnesses x, Real.log (x : ℝ) := by
      apply Finset.sum_le_sum
      intro w hw
      rw [roughRepeatedWitnesses] at hw
      have hwData := Finset.mem_sigma.mp hw
      have hnData := Finset.mem_filter.mp hwData.1
      have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hnData.1).1
      have hnpos : 0 < w.1 :=
        (lowerEndpoint_pos hx).trans_le hnI.1
      have hnle : w.1 ≤ x := by
        unfold upperEndpoint at hnI
        omega
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hnpos) (by exact_mod_cast hnle))
    _ = ((roughRepeatedWitnesses x).card : ℝ) * Real.log (x : ℝ) := by
      simp
    _ ≤ ((keyRoughSquareWitnesses x).card : ℝ) * Real.log (x : ℝ) :=
      mul_le_mul_of_nonneg_right hcardReal hlog0
    _ ≤ (2 * (x : ℝ) ^ (0.9 : ℝ)) * Real.log (x : ℝ) :=
      mul_le_mul_of_nonneg_right hkey hlog0
    _ = 2 * (x : ℝ) ^ (0.9 : ℝ) * Real.log (x : ℝ) := rfl

theorem squarefulMajorant_isLittleO :
    (fun x : ℕ => 2 * (x : ℝ) ^ (0.9 : ℝ) * Real.log (x : ℝ)) =o[atTop]
      (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ)) := by
  have hne : ∀ᶠ x : ℕ in atTop,
      (x : ℝ) / Real.log (x : ℝ) = 0 →
        2 * (x : ℝ) ^ (0.9 : ℝ) * Real.log (x : ℝ) = 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx hzero
    exfalso
    exact (div_ne_zero (by positivity)
      (Real.log_pos (by exact_mod_cast hx)).ne') hzero
  rw [Asymptotics.isLittleO_iff_tendsto' hne]
  have hquot :
      (fun x : ℕ =>
        (2 * (x : ℝ) ^ (0.9 : ℝ) * Real.log (x : ℝ)) /
          ((x : ℝ) / Real.log (x : ℝ))) =ᶠ[atTop]
        (fun x : ℕ =>
          2 * Real.log (x : ℝ) ^ 2 / (x : ℝ) ^ (0.1 : ℝ)) := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hxpos : (0 : ℝ) < x := by positivity
    have hpowNine : 0 < (x : ℝ) ^ (0.9 : ℝ) :=
      Real.rpow_pos_of_pos hxpos _
    have hpowOne : 0 < (x : ℝ) ^ (0.1 : ℝ) :=
      Real.rpow_pos_of_pos hxpos _
    have hpow :
        (x : ℝ) ^ (0.9 : ℝ) * (x : ℝ) ^ (0.1 : ℝ) = x := by
      rw [← Real.rpow_add hxpos]
      norm_num
    calc
      (2 * (x : ℝ) ^ (0.9 : ℝ) * Real.log (x : ℝ)) /
          ((x : ℝ) / Real.log (x : ℝ)) =
          (2 * (x : ℝ) ^ (0.9 : ℝ) * Real.log (x : ℝ)) *
            Real.log (x : ℝ) / (x : ℝ) :=
        div_div_eq_mul_div _ _ _
      _ = (2 * (x : ℝ) ^ (0.9 : ℝ) * Real.log (x : ℝ)) *
            Real.log (x : ℝ) /
          ((x : ℝ) ^ (0.9 : ℝ) * (x : ℝ) ^ (0.1 : ℝ)) := by rw [hpow]
      _ = 2 * Real.log (x : ℝ) ^ 2 / (x : ℝ) ^ (0.1 : ℝ) := by
        field_simp [hpowNine.ne', hpowOne.ne']
  have hzeroReal :
      Tendsto (fun y : ℝ =>
        2 * Real.log y ^ 2 / y ^ (0.1 : ℝ)) atTop (nhds 0) := by
    have h :=
      (isLittleO_log_rpow_rpow_atTop
        (2 : ℝ) (by norm_num : (0 : ℝ) < 0.1)).tendsto_div_nhds_zero
    have h' : Tendsto (fun y : ℝ =>
        2 * (Real.log y ^ (2 : ℝ) / y ^ (0.1 : ℝ))) atTop (nhds 0) := by
      simpa only [mul_zero] using h.const_mul 2
    refine Tendsto.congr' ?_ h'
    filter_upwards with y
    have hp : Real.log y ^ (2 : ℝ) = Real.log y ^ (2 : ℕ) :=
      Real.rpow_natCast _ 2
    rw [hp]
    ring
  exact Tendsto.congr' hquot.symm
    (hzeroReal.comp tendsto_natCast_atTop_atTop)

theorem squarefulError_isLittleO :
    squarefulError =o[atTop]
      (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hrootReal : ∀ᶠ y : ℝ in atTop,
      2 ≤ y ^ ((1 : ℝ) / 10) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually
      (eventually_ge_atTop 2)
  have hroot := tendsto_natCast_atTop_atTop.eventually hrootReal
  filter_upwards [squarefulMajorant_isLittleO.bound hc, hroot,
      eventually_ge_atTop 1] with x hbound hroot hx
  have hsquare0 : 0 ≤ squarefulError x := by
    unfold squarefulError
    exact Finset.sum_nonneg fun n _ =>
      mul_nonneg (siftedWeight_nonneg x n) (by positivity)
  have hmajor0 :
      0 ≤ 2 * (x : ℝ) ^ (0.9 : ℝ) * Real.log (x : ℝ) := by
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hsquare0]
  rw [Real.norm_eq_abs, abs_of_nonneg hmajor0] at hbound
  exact (squarefulError_le_rpow x hx (by simpa using hroot)).trans hbound

theorem A₁_nonneg (x : ℕ) : 0 ≤ A₁ x := by
  exact Finset.sum_nonneg fun n _ => siftedWeight_nonneg x n

theorem A₂_nonneg (x q : ℕ) : 0 ≤ A₂ x q := by
  unfold A₂
  apply Finset.sum_nonneg
  intro n _
  split_ifs
  · exact siftedWeight_nonneg x n
  · exact le_rfl

theorem A₃_nonneg (x : ℕ) : 0 ≤ A₃ x := by
  unfold A₃
  exact Finset.sum_nonneg fun n _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

theorem squarefulError_nonneg (x : ℕ) : 0 ≤ squarefulError x := by
  unfold squarefulError
  exact Finset.sum_nonneg fun n _ =>
    mul_nonneg (siftedWeight_nonneg x n) (by positivity)

theorem evenError_nonneg (x : ℕ) : 0 ≤ evenError x := by
  exact Finset.sum_nonneg fun n _ => siftedWeight_nonneg x n

end Chen.DyadicInterval
