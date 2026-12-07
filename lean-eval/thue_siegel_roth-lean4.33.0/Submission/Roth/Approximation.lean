import Submission.Roth.Parameters
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Real.Irrational

namespace Submission.Roth

open Set

def exceptionalPairs (x epsilon : ℝ) : Set (ℤ × ℤ) :=
  {z | 0 < z.2 ∧
    |x - (z.1 : ℝ) / (z.2 : ℝ)| ≤
      1 / (z.2 : ℝ) ^ ((2 : ℝ) + epsilon)}

def rationalValue (z : ℤ × ℤ) : ℚ :=
  (z.1 : ℚ) / (z.2 : ℚ)

def exceptionalRationals (x epsilon : ℝ) : Set ℚ :=
  rationalValue '' exceptionalPairs x epsilon

def reducedPair (value : ℚ) : ℤ × ℤ :=
  (value.num, value.den)

def reducedExceptionalPairs (x epsilon : ℝ) : Set (ℤ × ℤ) :=
  reducedPair '' exceptionalRationals x epsilon

theorem reducedPair_injective : Function.Injective reducedPair := by
  intro left right hequal
  have hnumerator : left.num = right.num := congrArg Prod.fst hequal
  have hdenominator_int : (left.den : ℤ) = right.den := congrArg Prod.snd hequal
  have hdenominator : left.den = right.den := by exact_mod_cast hdenominator_int
  rw [← left.num_div_den, ← right.num_div_den, hnumerator, hdenominator]

@[simp]
theorem rationalValue_reducedPair (value : ℚ) :
    rationalValue (reducedPair value) = value := by
  simpa [rationalValue, reducedPair] using value.num_div_den

theorem exceptionalPairs_mono_exponent
    (x : ℝ) {delta epsilon : ℝ} (h_delta_epsilon : delta ≤ epsilon) :
    exceptionalPairs x epsilon ⊆ exceptionalPairs x delta := by
  rintro ⟨p, q⟩ hz
  have hq_real_pos : 0 < (q : ℝ) := by exact_mod_cast hz.1
  have hq_real_one : (1 : ℝ) ≤ q := by exact_mod_cast hz.1
  have hpow_le :
      (q : ℝ) ^ ((2 : ℝ) + delta) ≤ (q : ℝ) ^ ((2 : ℝ) + epsilon) :=
    Real.rpow_le_rpow_of_exponent_le hq_real_one (by linarith)
  have hreciprocal_le :
      1 / (q : ℝ) ^ ((2 : ℝ) + epsilon) ≤
        1 / (q : ℝ) ^ ((2 : ℝ) + delta) :=
    one_div_le_one_div_of_le
      (Real.rpow_pos_of_pos hq_real_pos ((2 : ℝ) + delta)) hpow_le
  exact ⟨hz.1, hz.2.trans hreciprocal_le⟩

theorem finite_exceptionalPairs_of_le_exponent
    (x : ℝ) {delta epsilon : ℝ} (h_delta_epsilon : delta ≤ epsilon)
    (h_finite : (exceptionalPairs x delta).Finite) :
    (exceptionalPairs x epsilon).Finite :=
  h_finite.subset (exceptionalPairs_mono_exponent x h_delta_epsilon)

theorem finite_exceptionalPairs_bounded_denominator
    (x epsilon : ℝ) (h_exponent : 0 < (2 : ℝ) + epsilon) (bound : ℕ) :
    Set.Finite {z ∈ exceptionalPairs x epsilon | z.2 ≤ (bound : ℤ)} := by
  obtain ⟨numeratorBound, h_numeratorBound⟩ :=
    exists_nat_gt ((bound : ℝ) * (|x| + 1))
  let box : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(numeratorBound : ℤ)) numeratorBound).product
      (Finset.Icc 1 (bound : ℤ))
  apply box.finite_toSet.subset
  rintro ⟨p, q⟩ hz
  have h_exceptional : (p, q) ∈ exceptionalPairs x epsilon := hz.1
  have hq_pos : 0 < q := h_exceptional.1
  have hq_bound : q ≤ (bound : ℤ) := hz.2
  have hq_real_pos : 0 < (q : ℝ) := by exact_mod_cast hq_pos
  have hq_real_one : (1 : ℝ) ≤ q := by exact_mod_cast hq_pos
  have hq_real_bound : (q : ℝ) ≤ bound := by exact_mod_cast hq_bound
  have hpow_pos : 0 < (q : ℝ) ^ ((2 : ℝ) + epsilon) :=
    Real.rpow_pos_of_pos hq_real_pos _
  have hpow_one : 1 ≤ (q : ℝ) ^ ((2 : ℝ) + epsilon) :=
    Real.one_le_rpow hq_real_one h_exponent.le
  have herror_one : |x - (p : ℝ) / (q : ℝ)| ≤ 1 := by
    exact h_exceptional.2.trans <| by
      apply (div_le_iff₀ hpow_pos).2
      simpa using hpow_one
  have hratio_bound : |(p : ℝ) / (q : ℝ)| ≤ |x| + 1 := by
    calc
      |(p : ℝ) / (q : ℝ)| = |x - (x - (p : ℝ) / (q : ℝ))| := by ring_nf
      _ ≤ |x| + |x - (p : ℝ) / (q : ℝ)| := abs_sub _ _
      _ ≤ |x| + 1 := by
        simpa [add_comm] using add_le_add_left herror_one |x|
  have hp_identity : (p : ℝ) = (q : ℝ) * ((p : ℝ) / (q : ℝ)) := by
    field_simp
  have hp_bound : |(p : ℝ)| < numeratorBound := by
    calc
      |(p : ℝ)| = |(q : ℝ) * ((p : ℝ) / (q : ℝ))| := congrArg abs hp_identity
      _ = (q : ℝ) * |(p : ℝ) / (q : ℝ)| := by
        rw [abs_mul, abs_of_pos hq_real_pos]
      _ ≤ (bound : ℝ) * (|x| + 1) := by
        gcongr
      _ < numeratorBound := h_numeratorBound
  have hp_bounds_real :
      (-(numeratorBound : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) ≤ numeratorBound :=
    abs_le.mp hp_bound.le
  have hp_bounds_int :
      (-(numeratorBound : ℤ)) ≤ p ∧ p ≤ numeratorBound := by
    exact_mod_cast hp_bounds_real
  have hq_bounds_int : (1 : ℤ) ≤ q ∧ q ≤ bound := by
    exact ⟨hq_pos, hq_bound⟩
  change (p, q) ∈
    (Finset.Icc (-(numeratorBound : ℤ)) numeratorBound).product
      (Finset.Icc 1 (bound : ℤ))
  rw [Finset.product_eq_sprod, Finset.mem_product]
  exact ⟨Finset.mem_Icc.mpr hp_bounds_int, Finset.mem_Icc.mpr hq_bounds_int⟩

theorem finite_exceptionalPairs_rationalValue_fiber
    (x epsilon : ℝ) (h_irr : Irrational x)
    (h_exponent : 0 < (2 : ℝ) + epsilon) (value : ℚ) :
    (exceptionalPairs x epsilon ∩ rationalValue ⁻¹' {value}).Finite := by
  let error : ℝ := |x - (value : ℝ)|
  have herror : 0 < error := by
    exact abs_pos.mpr (sub_ne_zero.mpr (h_irr.ne_rat value))
  let realBound : ℝ := (1 / error) ^ (1 / ((2 : ℝ) + epsilon))
  let bound : ℕ := ⌈realBound⌉₊
  apply (finite_exceptionalPairs_bounded_denominator
    x epsilon h_exponent bound).subset
  intro z hz
  have hexceptional : z ∈ exceptionalPairs x epsilon := hz.1
  have hvalue : rationalValue z = value := by
    simpa using hz.2
  have hvalue_real : (z.1 : ℝ) / (z.2 : ℝ) = (value : ℝ) := by
    have hcast := congrArg (fun rational : ℚ ↦ (rational : ℝ)) hvalue
    simpa [rationalValue] using hcast
  have hdenominator : 0 < (z.2 : ℝ) := by
    exact_mod_cast hexceptional.1
  have hpower : 0 < (z.2 : ℝ) ^ ((2 : ℝ) + epsilon) :=
    Real.rpow_pos_of_pos hdenominator _
  have herror_le : error ≤
      1 / (z.2 : ℝ) ^ ((2 : ℝ) + epsilon) := by
    simpa [error, hvalue_real] using hexceptional.2
  have hpower_le : (z.2 : ℝ) ^ ((2 : ℝ) + epsilon) ≤ 1 / error := by
    apply (le_div_iff₀ herror).2
    rw [mul_comm]
    exact (le_div_iff₀ hpower).1 herror_le
  have hinverseExponent : 0 ≤ 1 / ((2 : ℝ) + epsilon) := by
    positivity
  have hdenominator_le : (z.2 : ℝ) ≤ realBound := by
    have hexponent_inverse : ((2 : ℝ) + epsilon) *
        (1 / ((2 : ℝ) + epsilon)) = 1 := by
      field_simp
    calc
      (z.2 : ℝ) =
          (z.2 : ℝ) ^ (((2 : ℝ) + epsilon) *
            (1 / ((2 : ℝ) + epsilon))) := by
              rw [hexponent_inverse, Real.rpow_one]
      _ = ((z.2 : ℝ) ^ ((2 : ℝ) + epsilon)) ^
          (1 / ((2 : ℝ) + epsilon)) :=
            Real.rpow_mul hdenominator.le _ _
      _ ≤ (1 / error) ^ (1 / ((2 : ℝ) + epsilon)) :=
        Real.rpow_le_rpow hpower.le hpower_le hinverseExponent
      _ = realBound := rfl
  have hdenominator_bound_real : (z.2 : ℝ) ≤ bound :=
    hdenominator_le.trans (Nat.le_ceil realBound)
  have hdenominator_bound : z.2 ≤ (bound : ℤ) := by
    exact_mod_cast hdenominator_bound_real
  exact ⟨hexceptional, hdenominator_bound⟩

theorem exceptionalRationals_infinite
    (x epsilon : ℝ) (h_irr : Irrational x)
    (h_exponent : 0 < (2 : ℝ) + epsilon)
    (h_infinite : (exceptionalPairs x epsilon).Infinite) :
    (exceptionalRationals x epsilon).Infinite := by
  intro hfinite
  apply h_infinite
  apply Set.Finite.of_finite_fibers rationalValue
  · simpa [exceptionalRationals] using hfinite
  · intro value _
    exact finite_exceptionalPairs_rationalValue_fiber
      x epsilon h_irr h_exponent value

theorem reducedPair_mem_exceptionalPairs
    (x epsilon : ℝ) (h_exponent : 0 < (2 : ℝ) + epsilon)
    {value : ℚ} (hvalue : value ∈ exceptionalRationals x epsilon) :
    reducedPair value ∈ exceptionalPairs x epsilon := by
  obtain ⟨z, hz, hzvalue⟩ := hvalue
  have hzdenominator : 0 < z.2 := hz.1
  have hdenominator_dvd : (value.den : ℤ) ∣ z.2 := by
    have hdivisor := Rat.den_dvd z.1 z.2
    have hvalue' : Rat.divInt z.1 z.2 = value := by
      simpa [rationalValue, Rat.intCast_div_eq_divInt] using hzvalue
    rwa [hvalue'] at hdivisor
  have hdenominator_abs : value.den ≤ z.2.natAbs := by
    simpa using Int.natAbs_le_of_dvd_ne_zero
      hdenominator_dvd (ne_of_gt hzdenominator)
  have hdenominator_le : (value.den : ℤ) ≤ z.2 := by
    calc
      (value.den : ℤ) ≤ (z.2.natAbs : ℕ) := by exact_mod_cast hdenominator_abs
      _ = z.2 := by rw [Int.natCast_natAbs, abs_of_pos hzdenominator]
  have hdenominator_real_pos : (0 : ℝ) < value.den := by
    exact_mod_cast value.pos
  have hzdenominator_real_pos : (0 : ℝ) < z.2 := by
    exact_mod_cast hzdenominator
  have hdenominator_real_one : (1 : ℝ) ≤ value.den := by
    exact_mod_cast value.pos
  have hdenominator_real_le : (value.den : ℝ) ≤ z.2 := by
    exact_mod_cast hdenominator_le
  have hpower_le : (value.den : ℝ) ^ ((2 : ℝ) + epsilon) ≤
      (z.2 : ℝ) ^ ((2 : ℝ) + epsilon) := by
    exact Real.rpow_le_rpow hdenominator_real_pos.le hdenominator_real_le h_exponent.le
  have hreciprocal_le :
      1 / (z.2 : ℝ) ^ ((2 : ℝ) + epsilon) ≤
        1 / (value.den : ℝ) ^ ((2 : ℝ) + epsilon) := by
    exact one_div_le_one_div_of_le
      (Real.rpow_pos_of_pos hdenominator_real_pos _) hpower_le
  have hvalue_real : (z.1 : ℝ) / (z.2 : ℝ) = (value : ℝ) := by
    have hcast := congrArg (fun rational : ℚ ↦ (rational : ℝ)) hzvalue
    simpa [rationalValue] using hcast
  have hreduced_real : (value.num : ℝ) / (value.den : ℝ) = (value : ℝ) := by
    exact_mod_cast value.num_div_den
  refine ⟨?_, ?_⟩
  · change 0 < (value.den : ℤ)
    exact_mod_cast value.pos
  · change |x - (value.num : ℝ) / (value.den : ℝ)| ≤
      1 / (value.den : ℝ) ^ ((2 : ℝ) + epsilon)
    rw [hreduced_real, ← hvalue_real]
    exact hz.2.trans hreciprocal_le

theorem reducedExceptionalPairs_subset
    (x epsilon : ℝ) (h_exponent : 0 < (2 : ℝ) + epsilon) :
    reducedExceptionalPairs x epsilon ⊆ exceptionalPairs x epsilon := by
  rintro _ ⟨value, hvalue, rfl⟩
  exact reducedPair_mem_exceptionalPairs x epsilon h_exponent hvalue

theorem reducedExceptionalPairs_infinite
    (x epsilon : ℝ) (h_irr : Irrational x)
    (h_exponent : 0 < (2 : ℝ) + epsilon)
    (h_infinite : (exceptionalPairs x epsilon).Infinite) :
    (reducedExceptionalPairs x epsilon).Infinite := by
  apply Set.Infinite.image reducedPair_injective.injOn
  exact exceptionalRationals_infinite x epsilon h_irr h_exponent h_infinite

theorem exists_exceptionalPair_denominator_gt
    {x epsilon : ℝ} (h_exponent : 0 < (2 : ℝ) + epsilon)
    (h_infinite : (exceptionalPairs x epsilon).Infinite) (bound : ℕ) :
    ∃ z ∈ exceptionalPairs x epsilon, (bound : ℤ) < z.2 := by
  by_contra! h_bounded
  apply h_infinite
  apply (finite_exceptionalPairs_bounded_denominator x epsilon h_exponent bound).subset
  intro z hz
  exact ⟨hz, h_bounded z hz⟩

theorem exists_reducedExceptionalPair_denominator_gt
    {x epsilon : ℝ} (h_irr : Irrational x)
    (h_exponent : 0 < (2 : ℝ) + epsilon)
    (h_infinite : (exceptionalPairs x epsilon).Infinite) (bound : ℕ) :
    ∃ z ∈ reducedExceptionalPairs x epsilon, (bound : ℤ) < z.2 := by
  have hreduced_infinite := reducedExceptionalPairs_infinite
    x epsilon h_irr h_exponent h_infinite
  by_contra! h_bounded
  apply hreduced_infinite
  apply (finite_exceptionalPairs_bounded_denominator x epsilon h_exponent bound).subset
  intro z hz
  exact ⟨reducedExceptionalPairs_subset x epsilon h_exponent hz,
    h_bounded z hz⟩

noncomputable def exceptionalPairAbove
    (x epsilon : ℝ) (h_irr : Irrational x)
    (h_exponent : 0 < (2 : ℝ) + epsilon)
    (h_infinite : (exceptionalPairs x epsilon).Infinite) (bound : ℕ) : ℤ × ℤ :=
  Classical.choose
    (exists_reducedExceptionalPair_denominator_gt h_irr h_exponent h_infinite bound)

theorem exceptionalPairAbove_mem
    (x epsilon : ℝ) (h_irr : Irrational x)
    (h_exponent : 0 < (2 : ℝ) + epsilon)
    (h_infinite : (exceptionalPairs x epsilon).Infinite) (bound : ℕ) :
    exceptionalPairAbove x epsilon h_irr h_exponent h_infinite bound ∈
      exceptionalPairs x epsilon :=
  reducedExceptionalPairs_subset x epsilon h_exponent
    (Classical.choose_spec
      (exists_reducedExceptionalPair_denominator_gt h_irr h_exponent h_infinite bound)).1

theorem exceptionalPairAbove_reduced
    (x epsilon : ℝ) (h_irr : Irrational x)
    (h_exponent : 0 < (2 : ℝ) + epsilon)
    (h_infinite : (exceptionalPairs x epsilon).Infinite) (bound : ℕ) :
    exceptionalPairAbove x epsilon h_irr h_exponent h_infinite bound ∈
      reducedExceptionalPairs x epsilon :=
  (Classical.choose_spec
    (exists_reducedExceptionalPair_denominator_gt h_irr h_exponent h_infinite bound)).1

theorem exceptionalPairAbove_denominator_gt
    (x epsilon : ℝ) (h_irr : Irrational x)
    (h_exponent : 0 < (2 : ℝ) + epsilon)
    (h_infinite : (exceptionalPairs x epsilon).Infinite) (bound : ℕ) :
    (bound : ℤ) <
      (exceptionalPairAbove x epsilon h_irr h_exponent h_infinite bound).2 :=
  (Classical.choose_spec
    (exists_reducedExceptionalPair_denominator_gt h_irr h_exponent h_infinite bound)).2

noncomputable def exceptionalSequence
    (x epsilon : ℝ) (h_irr : Irrational x)
    (h_exponent : 0 < (2 : ℝ) + epsilon)
    (h_infinite : (exceptionalPairs x epsilon).Infinite)
    (initialBound : ℕ) (nextBound : ℕ → ℕ) : ℕ → ℤ × ℤ
  | 0 => exceptionalPairAbove x epsilon h_irr h_exponent h_infinite initialBound
  | n + 1 => exceptionalPairAbove x epsilon h_irr h_exponent h_infinite
      (nextBound
        (exceptionalSequence x epsilon h_irr h_exponent h_infinite
          initialBound nextBound n).2.natAbs)

theorem exceptionalSequence_mem
    (x epsilon : ℝ) (h_irr : Irrational x)
    (h_exponent : 0 < (2 : ℝ) + epsilon)
    (h_infinite : (exceptionalPairs x epsilon).Infinite)
    (initialBound : ℕ) (nextBound : ℕ → ℕ) (n : ℕ) :
    exceptionalSequence x epsilon h_irr h_exponent h_infinite initialBound nextBound n ∈
      exceptionalPairs x epsilon := by
  cases n with
  | zero =>
      exact exceptionalPairAbove_mem x epsilon h_irr h_exponent h_infinite initialBound
  | succ n =>
      exact exceptionalPairAbove_mem x epsilon h_irr h_exponent h_infinite _

theorem exceptionalSequence_reduced
    (x epsilon : ℝ) (h_irr : Irrational x)
    (h_exponent : 0 < (2 : ℝ) + epsilon)
    (h_infinite : (exceptionalPairs x epsilon).Infinite)
    (initialBound : ℕ) (nextBound : ℕ → ℕ) (n : ℕ) :
    exceptionalSequence x epsilon h_irr h_exponent h_infinite initialBound nextBound n ∈
      reducedExceptionalPairs x epsilon := by
  cases n with
  | zero =>
      exact exceptionalPairAbove_reduced x epsilon h_irr h_exponent h_infinite initialBound
  | succ n =>
      exact exceptionalPairAbove_reduced x epsilon h_irr h_exponent h_infinite _

theorem exceptionalSequence_growth
    (x epsilon : ℝ) (h_irr : Irrational x)
    (h_exponent : 0 < (2 : ℝ) + epsilon)
    (h_infinite : (exceptionalPairs x epsilon).Infinite)
    (initialBound : ℕ) (nextBound : ℕ → ℕ) (n : ℕ) :
    (nextBound
      (exceptionalSequence x epsilon h_irr h_exponent h_infinite
        initialBound nextBound n).2.natAbs : ℤ) <
      (exceptionalSequence x epsilon h_irr h_exponent h_infinite initialBound nextBound
        (n + 1)).2 := by
  exact exceptionalPairAbove_denominator_gt x epsilon h_irr h_exponent h_infinite _

theorem exceptionalSequence_initial_denominator_gt
    (x epsilon : ℝ) (h_irr : Irrational x)
    (h_exponent : 0 < (2 : ℝ) + epsilon)
    (h_infinite : (exceptionalPairs x epsilon).Infinite)
    (initialBound : ℕ) (nextBound : ℕ → ℕ) :
    (initialBound : ℤ) <
      (exceptionalSequence x epsilon h_irr h_exponent h_infinite
        initialBound nextBound 0).2 :=
  exceptionalPairAbove_denominator_gt x epsilon h_irr h_exponent h_infinite initialBound

structure SeparatedTuple
    (x epsilon : ℝ) (initialBound : ℕ) (nextBound : ℕ → ℕ) (count : ℕ) where
  point : Fin (count + 1) → ℤ × ℤ
  mem_exceptional : ∀ i, point i ∈ exceptionalPairs x epsilon
  mem_reduced : ∀ i, point i ∈ reducedExceptionalPairs x epsilon
  initial_denominator : (initialBound : ℤ) < (point 0).2
  denominator_pos : ∀ i, 0 < (point i).2
  denominator_growth : ∀ i : Fin count,
    (nextBound (point i.castSucc).2.natAbs : ℤ) < (point i.succ).2

noncomputable def separatedTuple
    (x epsilon : ℝ) (h_irr : Irrational x)
    (h_exponent : 0 < (2 : ℝ) + epsilon)
    (h_infinite : (exceptionalPairs x epsilon).Infinite)
    (initialBound : ℕ) (nextBound : ℕ → ℕ) (count : ℕ) :
    SeparatedTuple x epsilon initialBound nextBound count where
  point i := exceptionalSequence x epsilon h_irr h_exponent h_infinite
    initialBound nextBound i
  mem_exceptional i :=
    exceptionalSequence_mem x epsilon h_irr h_exponent h_infinite initialBound nextBound i
  mem_reduced i :=
    exceptionalSequence_reduced x epsilon h_irr h_exponent h_infinite
      initialBound nextBound i
  initial_denominator :=
    exceptionalSequence_initial_denominator_gt x epsilon h_irr h_exponent h_infinite
      initialBound nextBound
  denominator_pos i :=
    (exceptionalSequence_mem x epsilon h_irr h_exponent h_infinite
      initialBound nextBound i).1
  denominator_growth i := by
    simpa using
      exceptionalSequence_growth x epsilon h_irr h_exponent h_infinite
        initialBound nextBound i

noncomputable def rothSeparationExponent {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon) : ℝ :=
  2 / parameters.eta ^ (2 ^ (parameters.arity - 1))

theorem rothSeparationExponent_pos {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon) :
    0 < rothSeparationExponent parameters := by
  unfold rothSeparationExponent
  apply div_pos (by norm_num)
  exact pow_pos parameters.eta_pos _

theorem one_lt_rothSeparationExponent {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon) :
    1 < rothSeparationExponent parameters := by
  unfold rothSeparationExponent
  have heta_one : parameters.eta < 1 :=
    parameters.eta_lt_half.trans (by norm_num)
  have hpow_pos : 0 < parameters.eta ^ (2 ^ (parameters.arity - 1)) :=
    pow_pos parameters.eta_pos _
  have hpow_lt : parameters.eta ^ (2 ^ (parameters.arity - 1)) < 1 := by
    exact pow_lt_one₀ parameters.eta_pos.le heta_one (pow_ne_zero _ (by norm_num))
  apply (lt_div_iff₀ hpow_pos).2
  nlinarith

noncomputable def rothNextBound {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon) (denominator : ℕ) : ℕ :=
  ⌈(denominator : ℝ) ^ rothSeparationExponent parameters⌉₊

/-- An exceptional tuple with the denominator separation used in the
Roth--Dyson index estimate. -/
structure ParameterSeparatedTuple
    (x : ℝ) {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon) (initialBound : ℕ) where
  point : Fin parameters.arity → ℤ × ℤ
  mem_exceptional : ∀ i, point i ∈ exceptionalPairs x parameters.delta
  mem_reduced : ∀ i, point i ∈ reducedExceptionalPairs x parameters.delta
  initial_denominator :
    (initialBound : ℤ) < (point ⟨0, lt_of_lt_of_le (by omega) parameters.two_le_arity⟩).2
  denominator_pos : ∀ i, 0 < (point i).2
  denominator_separation : ∀ (i : Fin parameters.arity)
    (hi : i.val + 1 < parameters.arity),
    ((point i).2 : ℝ) ^ rothSeparationExponent parameters <
      ((point ⟨i.val + 1, hi⟩).2 : ℝ)

theorem ParameterSeparatedTuple.numerator_eq_ratNum
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound)
    (i : Fin parameters.arity) :
    (tuple.point i).1 = (rationalValue (tuple.point i)).num := by
  obtain ⟨value, _, hpoint⟩ := tuple.mem_reduced i
  rw [← hpoint, rationalValue_reducedPair]
  rfl

theorem ParameterSeparatedTuple.denominator_eq_ratDen
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound)
    (i : Fin parameters.arity) :
    (tuple.point i).2 = ((rationalValue (tuple.point i)).den : ℤ) := by
  obtain ⟨value, _, hpoint⟩ := tuple.mem_reduced i
  rw [← hpoint, rationalValue_reducedPair]
  rfl

noncomputable def parameterSeparatedTuple
    (x : ℝ) {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon)
    (h_irr : Irrational x)
    (initialBound : ℕ)
    (h_infinite : (exceptionalPairs x parameters.delta).Infinite) :
    ParameterSeparatedTuple x parameters initialBound where
  point i := exceptionalSequence x parameters.delta
    h_irr (by linarith [parameters.delta_pos]) h_infinite
      initialBound (rothNextBound parameters) i.val
  mem_exceptional i := exceptionalSequence_mem x parameters.delta
    h_irr (by linarith [parameters.delta_pos]) h_infinite
      initialBound (rothNextBound parameters) i.val
  mem_reduced i := exceptionalSequence_reduced x parameters.delta
    h_irr (by linarith [parameters.delta_pos]) h_infinite
      initialBound (rothNextBound parameters) i.val
  initial_denominator := exceptionalSequence_initial_denominator_gt
    x parameters.delta h_irr (by linarith [parameters.delta_pos]) h_infinite
      initialBound (rothNextBound parameters)
  denominator_pos i := (exceptionalSequence_mem x parameters.delta
    h_irr (by linarith [parameters.delta_pos]) h_infinite
      initialBound (rothNextBound parameters) i.val).1
  denominator_separation i hi := by
    let h_exponent : 0 < (2 : ℝ) + parameters.delta := by
      linarith [parameters.delta_pos]
    let sequence := exceptionalSequence x parameters.delta h_irr h_exponent h_infinite
      initialBound (rothNextBound parameters)
    have hcurrent_mem : sequence i.val ∈ exceptionalPairs x parameters.delta :=
      exceptionalSequence_mem x parameters.delta h_irr h_exponent h_infinite
        initialBound (rothNextBound parameters) i.val
    have hcurrent_pos : 0 < (sequence i.val).2 := hcurrent_mem.1
    have hgrowth := exceptionalSequence_growth x parameters.delta h_irr h_exponent h_infinite
      initialBound (rothNextBound parameters) i.val
    have hgrowth_real :
        (rothNextBound parameters (sequence i.val).2.natAbs : ℝ) <
          ((sequence (i.val + 1)).2 : ℝ) := by
      exact_mod_cast hgrowth
    calc
      ((sequence i.val).2 : ℝ) ^ rothSeparationExponent parameters =
          ((sequence i.val).2.natAbs : ℝ) ^ rothSeparationExponent parameters := by
            have hbase : (((sequence i.val).2.natAbs : ℕ) : ℝ) =
                ((sequence i.val).2 : ℝ) := by
              rw [Nat.cast_natAbs, abs_of_pos hcurrent_pos]
            rw [hbase]
      _ ≤ (rothNextBound parameters (sequence i.val).2.natAbs : ℝ) := by
            exact Nat.le_ceil _
      _ < ((sequence (i.val + 1)).2 : ℝ) := hgrowth_real

theorem ParameterSeparatedTuple.denominator_gt_one
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound)
    (hbound : 2 ≤ initialBound) (i : Fin parameters.arity) :
    (1 : ℤ) < (tuple.point i).2 := by
  have hnat : ∀ n (hn : n < parameters.arity),
      (1 : ℤ) < (tuple.point ⟨n, hn⟩).2 := by
    intro n
    induction n with
    | zero =>
        intro _hn
        have hinitial := tuple.initial_denominator
        omega
    | succ n ih =>
        intro hn
        have hnprev : n < parameters.arity := Nat.lt_of_succ_lt hn
        have hprev := ih hnprev
        have hprev_real : (1 : ℝ) < ((tuple.point ⟨n, hnprev⟩).2 : ℝ) := by
          exact_mod_cast hprev
        have hpow : (1 : ℝ) <
            ((tuple.point ⟨n, hnprev⟩).2 : ℝ) ^
              rothSeparationExponent parameters :=
          Real.one_lt_rpow hprev_real (rothSeparationExponent_pos parameters)
        have hseparation := tuple.denominator_separation ⟨n, hnprev⟩ hn
        exact_mod_cast hpow.trans hseparation
  exact hnat i.val i.isLt

theorem ParameterSeparatedTuple.denominator_lt_succ
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound)
    (hbound : 2 ≤ initialBound) (i : Fin parameters.arity)
    (hi : i.val + 1 < parameters.arity) :
    (tuple.point i).2 < (tuple.point ⟨i.val + 1, hi⟩).2 := by
  have hcurrent : (1 : ℝ) < (tuple.point i).2 := by
    exact_mod_cast tuple.denominator_gt_one hbound i
  have hpow : ((tuple.point i).2 : ℝ) <
      ((tuple.point i).2 : ℝ) ^ rothSeparationExponent parameters := by
    nth_rewrite 1 [← Real.rpow_one ((tuple.point i).2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt hcurrent
      (one_lt_rothSeparationExponent parameters)
  exact_mod_cast hpow.trans (tuple.denominator_separation i hi)

theorem ParameterSeparatedTuple.initialBound_lt_denominator
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound)
    (hbound : 2 ≤ initialBound) (i : Fin parameters.arity) :
    (initialBound : ℤ) < (tuple.point i).2 := by
  have hall : ∀ n (hn : n < parameters.arity),
      (initialBound : ℤ) < (tuple.point ⟨n, hn⟩).2 := by
    intro n
    induction n with
    | zero =>
        intro hn
        simpa using tuple.initial_denominator
    | succ n inductionHypothesis =>
        intro hn
        have hnprev : n < parameters.arity := Nat.lt_of_succ_lt hn
        exact (inductionHypothesis hnprev).trans
          (tuple.denominator_lt_succ hbound ⟨n, hnprev⟩ hn)
  exact hall i.val i.isLt

theorem ParameterSeparatedTuple.log_initialBound_lt_log_denominator
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound)
    (hbound : 2 ≤ initialBound) (i : Fin parameters.arity) :
    Real.log (initialBound : ℝ) < Real.log ((tuple.point i).2 : ℝ) := by
  apply Real.log_lt_log
  · exact_mod_cast (show 0 < initialBound by omega)
  · exact_mod_cast tuple.initialBound_lt_denominator hbound i

noncomputable def denominatorLogSum
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound) : ℝ :=
  ∑ i, Real.log ((tuple.point i).2 : ℝ)

noncomputable def degreeScale
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound) : ℝ :=
  denominatorLogSum tuple / parameters.eta

noncomputable def balancedDegree
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound)
    (i : Fin parameters.arity) : ℕ :=
  ⌊degreeScale tuple / Real.log ((tuple.point i).2 : ℝ)⌋₊

theorem ParameterSeparatedTuple.log_denominator_pos
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound)
    (hbound : 2 ≤ initialBound) (i : Fin parameters.arity) :
    0 < Real.log ((tuple.point i).2 : ℝ) := by
  apply Real.log_pos
  exact_mod_cast tuple.denominator_gt_one hbound i

theorem denominatorLogSum_pos
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound)
    (hbound : 2 ≤ initialBound) : 0 < denominatorLogSum tuple := by
  unfold denominatorLogSum
  let first : Fin parameters.arity :=
    ⟨0, lt_of_lt_of_le (by omega) parameters.two_le_arity⟩
  exact Finset.sum_pos (fun i _ ↦ tuple.log_denominator_pos hbound i)
    ⟨first, Finset.mem_univ first⟩

theorem degreeScale_pos
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound)
    (hbound : 2 ≤ initialBound) : 0 < degreeScale tuple := by
  exact div_pos (denominatorLogSum_pos tuple hbound) parameters.eta_pos

theorem log_denominator_le_eta_mul_degreeScale
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound)
    (hbound : 2 ≤ initialBound) (i : Fin parameters.arity) :
    Real.log ((tuple.point i).2 : ℝ) ≤ parameters.eta * degreeScale tuple := by
  have hsingle := Finset.single_le_sum (s := Finset.univ)
    (f := fun j : Fin parameters.arity ↦ Real.log ((tuple.point j).2 : ℝ))
    (fun j _ ↦ (tuple.log_denominator_pos hbound j).le) (Finset.mem_univ i)
  have hle : Real.log ((tuple.point i).2 : ℝ) ≤ denominatorLogSum tuple := by
    simpa [denominatorLogSum] using hsingle
  rw [degreeScale]
  convert hle using 1
  field_simp [ne_of_gt parameters.eta_pos]

theorem balancedDegree_pos
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound)
    (hbound : 2 ≤ initialBound) (i : Fin parameters.arity) :
    0 < balancedDegree tuple i := by
  rw [balancedDegree, Nat.floor_pos]
  have hlog := tuple.log_denominator_pos hbound i
  apply le_of_lt
  rw [one_lt_div hlog]
  have hle := log_denominator_le_eta_mul_degreeScale tuple hbound i
  have hscale := degreeScale_pos tuple hbound
  nlinarith [parameters.eta_lt_half]

theorem balancedDegree_mul_log_le
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound)
    (hbound : 2 ≤ initialBound) (i : Fin parameters.arity) :
    (balancedDegree tuple i : ℝ) * Real.log ((tuple.point i).2 : ℝ) ≤
      degreeScale tuple := by
  have hlog := tuple.log_denominator_pos hbound i
  have hscale := degreeScale_pos tuple hbound
  have hfloor : (balancedDegree tuple i : ℝ) ≤
      degreeScale tuple / Real.log ((tuple.point i).2 : ℝ) := by
    exact Nat.floor_le (div_nonneg hscale.le hlog.le)
  apply (mul_le_mul_of_nonneg_right hfloor hlog.le).trans_eq
  field_simp

theorem one_sub_eta_mul_degreeScale_le_balancedDegree_mul_log
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound)
    (hbound : 2 ≤ initialBound) (i : Fin parameters.arity) :
    (1 - parameters.eta) * degreeScale tuple ≤
      (balancedDegree tuple i : ℝ) * Real.log ((tuple.point i).2 : ℝ) := by
  have hlog := tuple.log_denominator_pos hbound i
  have hlower := Nat.sub_one_lt_floor
    (degreeScale tuple / Real.log ((tuple.point i).2 : ℝ))
  have hlower_mul := mul_lt_mul_of_pos_right hlower hlog
  have hratio :
      (degreeScale tuple / Real.log ((tuple.point i).2 : ℝ) - 1) *
          Real.log ((tuple.point i).2 : ℝ) =
        degreeScale tuple - Real.log ((tuple.point i).2 : ℝ) := by
    field_simp
  rw [hratio] at hlower_mul
  have hlog_le := log_denominator_le_eta_mul_degreeScale tuple hbound i
  exact (by linarith : (1 - parameters.eta) * degreeScale tuple ≤
    degreeScale tuple - Real.log ((tuple.point i).2 : ℝ)).trans hlower_mul.le

theorem exp_one_sub_eta_mul_degreeScale_le_denominator_pow_balancedDegree
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound)
    (hbound : 2 ≤ initialBound) (i : Fin parameters.arity) :
    Real.exp ((1 - parameters.eta) * degreeScale tuple) ≤
      ((tuple.point i).2 : ℝ) ^ balancedDegree tuple i := by
  have hdenominator : (0 : ℝ) < (tuple.point i).2 := by
    exact_mod_cast tuple.denominator_pos i
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hdenominator]
  apply Real.exp_le_exp.mpr
  simpa [mul_comm] using
    one_sub_eta_mul_degreeScale_le_balancedDegree_mul_log tuple hbound i

theorem denominator_pow_balancedDegree_le_exp_degreeScale
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (tuple : ParameterSeparatedTuple x parameters initialBound)
    (hbound : 2 ≤ initialBound) (i : Fin parameters.arity) :
    ((tuple.point i).2 : ℝ) ^ balancedDegree tuple i ≤
      Real.exp (degreeScale tuple) := by
  have hdenominator : (0 : ℝ) < (tuple.point i).2 := by
    exact_mod_cast tuple.denominator_pos i
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hdenominator]
  apply Real.exp_le_exp.mpr
  simpa [mul_comm] using balancedDegree_mul_log_le tuple hbound i

/-- A separated exceptional tuple together with the individual degrees used by
the auxiliary polynomial and the common logarithmic scale controlling them. -/
structure BalancedTupleData
    (x : ℝ) {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon) (initialBound : ℕ) where
  tuple : ParameterSeparatedTuple x parameters initialBound
  initialBound_two : 2 ≤ initialBound
  scale : ℝ
  scale_eq : scale = degreeScale tuple
  scale_pos : 0 < scale
  individualDegree : Fin parameters.arity → ℕ
  individualDegree_eq : individualDegree = balancedDegree tuple
  individualDegree_pos : ∀ i, 0 < individualDegree i
  lower_balance : ∀ i,
    (1 - parameters.eta) * scale ≤
      (individualDegree i : ℝ) * Real.log ((tuple.point i).2 : ℝ)
  upper_balance : ∀ i,
    (individualDegree i : ℝ) * Real.log ((tuple.point i).2 : ℝ) ≤ scale
  lower_power : ∀ i,
    Real.exp ((1 - parameters.eta) * scale) ≤
      ((tuple.point i).2 : ℝ) ^ individualDegree i
  upper_power : ∀ i,
    ((tuple.point i).2 : ℝ) ^ individualDegree i ≤ Real.exp scale

theorem BalancedTupleData.sum_degree_mul_log_initialBound_lt
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (data : BalancedTupleData x parameters initialBound) :
    ((∑ i, data.individualDegree i : ℕ) : ℝ) *
        Real.log (initialBound : ℝ) <
      (parameters.arity : ℝ) * data.scale := by
  let first : Fin parameters.arity :=
    ⟨0, lt_of_lt_of_le (by omega) parameters.two_le_arity⟩
  haveI : Nonempty (Fin parameters.arity) := ⟨first⟩
  rw [Nat.cast_sum, Finset.sum_mul]
  calc
    ∑ i, (data.individualDegree i : ℝ) * Real.log (initialBound : ℝ) <
        ∑ i, (data.individualDegree i : ℝ) *
          Real.log ((data.tuple.point i).2 : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      exact mul_lt_mul_of_pos_left
        (data.tuple.log_initialBound_lt_log_denominator data.initialBound_two i)
        (by exact_mod_cast data.individualDegree_pos i)
    _ ≤ ∑ _i : Fin parameters.arity, data.scale := by
      exact Finset.sum_le_sum fun i _ ↦ data.upper_balance i
    _ = (parameters.arity : ℝ) * data.scale := by simp

noncomputable def balancedTupleData
    (x : ℝ) {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon) (h_irr : Irrational x)
    (initialBound : ℕ)
    (hbound : 2 ≤ initialBound)
    (h_infinite : (exceptionalPairs x parameters.delta).Infinite) :
    BalancedTupleData x parameters initialBound := by
  let tuple := parameterSeparatedTuple x parameters h_irr initialBound h_infinite
  refine {
    tuple := tuple
    initialBound_two := hbound
    scale := degreeScale tuple
    scale_eq := rfl
    scale_pos := degreeScale_pos tuple hbound
    individualDegree := balancedDegree tuple
    individualDegree_eq := rfl
    individualDegree_pos := balancedDegree_pos tuple hbound
    lower_balance := one_sub_eta_mul_degreeScale_le_balancedDegree_mul_log
      tuple hbound
    upper_balance := balancedDegree_mul_log_le tuple hbound
    lower_power :=
      exp_one_sub_eta_mul_degreeScale_le_denominator_pow_balancedDegree tuple hbound
    upper_power := denominator_pow_balancedDegree_le_exp_degreeScale tuple hbound }

end Submission.Roth
