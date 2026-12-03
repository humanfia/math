module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Real.Sqrt

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/CyclicProgressionCount.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open Finset
open scoped BigOperators ComplexConjugate

namespace ZMod

open _root_.ZMod

variable {modulus : ℕ} [NeZero modulus]

@[expose]
noncomputable def normalizedDft (weight : ZMod modulus → ℂ) (frequency : ZMod modulus) : ℂ :=
  (modulus : ℂ)⁻¹ * ZMod.dft weight frequency

@[expose]
noncomputable def progressionAverage (first middle last : ZMod modulus → ℂ) : ℂ :=
  ((modulus : ℂ) ^ 2)⁻¹ * ∑ firstEntry : ZMod modulus, ∑ middleEntry : ZMod modulus,
    first firstEntry * middle middleEntry * last (middleEntry + middleEntry - firstEntry)

theorem normalizedDft_apply (weight : ZMod modulus → ℂ) (frequency : ZMod modulus) :
    normalizedDft weight frequency =
      ∑ entry : ZMod modulus, stdAddChar (-(entry * frequency)) *
        ((modulus : ℂ)⁻¹ * weight entry) := by
  rw [normalizedDft, dft_apply, mul_sum]
  exact sum_congr rfl fun entry _ ↦ by simp only [smul_eq_mul]; ring

theorem normalizedDft_sub (left right : ZMod modulus → ℂ) (frequency : ZMod modulus) :
    normalizedDft (left - right) frequency =
      normalizedDft left frequency - normalizedDft right frequency := by
  rw [normalizedDft, normalizedDft, normalizedDft,
    map_sub (ZMod.dft : (ZMod modulus → ℂ) ≃ₗ[ℂ] _), Pi.sub_apply, mul_sub]

theorem sum_stdAddChar_mul_normalizedDft (weight : ZMod modulus → ℂ) (entry : ZMod modulus) :
    ∑ frequency : ZMod modulus, stdAddChar (frequency * entry) *
      normalizedDft weight frequency = weight entry := by
  have hinv := congr_fun (LinearEquiv.symm_apply_apply ZMod.dft weight) entry
  rw [ZMod.invDFT_apply, smul_eq_mul, mul_sum] at hinv
  simpa only [normalizedDft, smul_eq_mul, mul_left_comm (modulus : ℂ)⁻¹] using hinv

theorem progressionAverage_eq_sum_normalizedDft (first middle last : ZMod modulus → ℂ) :
    progressionAverage first middle last =
      ∑ frequency : ZMod modulus, normalizedDft first frequency *
        normalizedDft middle (-(2 * frequency)) * normalizedDft last frequency := by
  classical
  let term : ZMod modulus → ZMod modulus → ZMod modulus → ℂ :=
    fun firstEntry middleEntry frequency ↦
      stdAddChar (-(firstEntry * frequency)) * ((modulus : ℂ)⁻¹ * first firstEntry) *
        (stdAddChar (-(middleEntry * -(2 * frequency))) *
          ((modulus : ℂ)⁻¹ * middle middleEntry)) * normalizedDft last frequency
  have hsums : ∑ frequency, ∑ firstEntry, ∑ middleEntry, term firstEntry middleEntry frequency =
      ∑ firstEntry, ∑ middleEntry, ∑ frequency, term firstEntry middleEntry frequency := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  rw [progressionAverage_expanded, ← hsums]
  simp only [term, normalizedDft_apply first, normalizedDft_apply middle, sum_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_comm
  where
    progressionAverage_expanded : progressionAverage first middle last =
      ∑ firstEntry : ZMod modulus, ∑ middleEntry : ZMod modulus,
        ∑ frequency : ZMod modulus,
          stdAddChar (-(firstEntry * frequency)) * ((modulus : ℂ)⁻¹ * first firstEntry) *
            (stdAddChar (-(middleEntry * -(2 * frequency))) *
              ((modulus : ℂ)⁻¹ * middle middleEntry)) * normalizedDft last frequency := by
      simp only [progressionAverage, mul_sum]
      refine sum_congr rfl fun firstEntry _ ↦ ?_
      refine sum_congr rfl fun middleEntry _ ↦ ?_
      rw [← sum_stdAddChar_mul_normalizedDft last (middleEntry + middleEntry - firstEntry)]
      simp only [mul_sum]
      refine sum_congr rfl fun frequency _ ↦ ?_
      have hfrequency :
          -(firstEntry * frequency) + -(middleEntry * -(2 * frequency)) =
            frequency * (middleEntry + middleEntry - firstEntry) := by ring
      rw [← hfrequency, AddChar.map_add_eq_mul, ← inv_pow]
      ring

private theorem conj_stdAddChar (entry : ZMod modulus) :
    conj (stdAddChar entry) = stdAddChar (-entry) := by
  rw [stdAddChar_apply, stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem sum_norm_normalizedDft_sq (weight : ZMod modulus → ℂ) :
    ∑ frequency : ZMod modulus, ‖normalizedDft weight frequency‖ ^ 2 =
      (modulus : ℝ)⁻¹ * ∑ entry : ZMod modulus, ‖weight entry‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj']
  have hexpand :
      (∑ frequency : ZMod modulus, normalizedDft weight frequency *
        conj (normalizedDft weight frequency)) =
        ∑ frequency : ZMod modulus, ∑ entry : ZMod modulus,
          stdAddChar (-(entry * frequency)) * ((modulus : ℂ)⁻¹ * weight entry) *
            conj (normalizedDft weight frequency) :=
    sum_congr rfl fun frequency _ ↦
      (congrArg (fun value ↦ value * conj (normalizedDft weight frequency))
        (normalizedDft_apply weight frequency)).trans (sum_mul ..)
  rw [hexpand]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun entry _ ↦ ?_
  have hinv := congrArg (conj : ℂ → ℂ) (sum_stdAddChar_mul_normalizedDft weight entry)
  simp only [map_sum, map_mul, conj_stdAddChar] at hinv
  rw [← hinv]
  simp only [mul_sum]
  refine sum_congr rfl fun frequency _ ↦ ?_
  rw [mul_comm frequency entry]
  ring

theorem sum_norm_normalizedDft_sq_le_one {weight : ZMod modulus → ℂ}
    (hweight : ∀ entry, ‖weight entry‖ ≤ 1) :
    ∑ frequency : ZMod modulus, ‖normalizedDft weight frequency‖ ^ 2 ≤ 1 := by
  have hmodulus : 0 < (modulus : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne modulus)
  rw [sum_norm_normalizedDft_sq, inv_mul_le_iff₀ hmodulus, mul_one]
  calc
    ∑ entry : ZMod modulus, ‖weight entry‖ ^ 2 ≤ ∑ _entry : ZMod modulus, (1 : ℝ) :=
      sum_le_sum fun entry _ ↦ by simpa using pow_le_pow_left₀ (norm_nonneg _) (hweight entry) 2
    _ = modulus := by simp

theorem card_filter_le_of_norm_normalizedDft_ge {weight : ZMod modulus → ℂ}
    (hweight : ∀ entry, ‖weight entry‖ ≤ 1) {threshold : ℝ} (hthreshold : 0 ≤ threshold) :
    ((univ.filter fun frequency ↦ threshold ≤ ‖normalizedDft weight frequency‖).card : ℝ) *
      threshold ^ 2 ≤ 1 := by
  let large := univ.filter fun frequency ↦ threshold ≤ ‖normalizedDft weight frequency‖
  calc
    (large.card : ℝ) * threshold ^ 2 = ∑ _frequency ∈ large, threshold ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ frequency ∈ large, ‖normalizedDft weight frequency‖ ^ 2 := by
      refine sum_le_sum fun frequency hfrequency ↦ ?_
      exact pow_le_pow_left₀ hthreshold (mem_filter.mp hfrequency).2 2
    _ ≤ ∑ frequency : ZMod modulus, ‖normalizedDft weight frequency‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    _ ≤ 1 := sum_norm_normalizedDft_sq_le_one hweight

private theorem card_filter_neg_two_mul (frequency : ZMod modulus) :
    #(univ.filter (fun entry ↦ -(2 * entry) = frequency)) ≤ 2 := by
  classical
  let part : ZMod modulus → Bool := fun entry ↦ decide (2 * entry.val < modulus)
  have hcard := card_le_card_of_injOn part
    (s := univ.filter (fun entry ↦ -(2 * entry) = frequency)) (t := (univ : Finset Bool))
    (fun _ _ ↦ mem_univ _) ?_
  · simpa using hcard
  · intro leftEntry hleft rightEntry hright hpart
    have heq : 2 * leftEntry = 2 * rightEntry := neg_injective
      ((mem_filter.mp hleft).2.trans (mem_filter.mp hright).2.symm)
    have hval (entry : ZMod modulus) : (2 * entry).val = (2 * entry.val) % modulus := by
      rw [← val_natCast]
      congr 1
      simp only [Nat.cast_mul, Nat.cast_ofNat, natCast_zmod_val]
    have hmod := congrArg ZMod.val heq
    rw [hval, hval] at hmod
    apply val_injective modulus
    have hleftlt := val_lt leftEntry
    have hrightlt := val_lt rightEntry
    by_cases hlt : 2 * leftEntry.val < modulus
    · have hrt : 2 * rightEntry.val < modulus := by simpa [part, hlt] using hpart.symm
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hrt] at hmod
      omega
    · have hrt : ¬ 2 * rightEntry.val < modulus := by simpa [part, hlt] using hpart.symm
      rw [Nat.mod_eq_sub_mod (by omega : modulus ≤ 2 * leftEntry.val),
        Nat.mod_eq_sub_mod (by omega : modulus ≤ 2 * rightEntry.val),
        Nat.mod_eq_of_lt (by omega : 2 * leftEntry.val - modulus < modulus),
        Nat.mod_eq_of_lt (by omega : 2 * rightEntry.val - modulus < modulus)] at hmod
      omega

private theorem sum_comp_neg_two_mul_le (weight : ZMod modulus → ℝ)
    (hweight : ∀ frequency, 0 ≤ weight frequency) :
    ∑ frequency : ZMod modulus, weight (-(2 * frequency)) ≤
      2 * ∑ frequency : ZMod modulus, weight frequency := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := fun frequency : ZMod modulus ↦ -(2 * frequency)) (fun _ _ ↦ mem_univ _), mul_sum]
  refine sum_le_sum fun frequency _ ↦ ?_
  have hcard := card_filter_neg_two_mul frequency
  calc
    ∑ entry ∈ univ with -(2 * entry) = frequency, weight (-(2 * entry)) =
        ∑ _entry ∈ univ with -(2 * _entry) = frequency, weight frequency :=
      sum_congr rfl fun entry hentry ↦ by rw [(mem_filter.mp hentry).2]
    _ ≤ 2 * weight frequency := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hweight frequency)

private theorem norm_sub_sum_triple_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {first middle last firstApprox middleApprox lastApprox : ι → ℂ}
    {firstError middleError lastError firstEnergy middleEnergy lastEnergy : ℝ}
    (hfirst : ∀ index, ‖first index - firstApprox index‖ ≤ firstError)
    (hmiddle : ∀ index, ‖middle index - middleApprox index‖ ≤ middleError)
    (hlast : ∀ index, ‖last index - lastApprox index‖ ≤ lastError)
    (hfirstApprox : ∑ index, ‖firstApprox index‖ ^ 2 ≤ firstEnergy)
    (hmiddleEnergy : ∑ index, ‖middle index‖ ^ 2 ≤ middleEnergy)
    (hmiddleApprox : ∑ index, ‖middleApprox index‖ ^ 2 ≤ middleEnergy)
    (hlastEnergy : ∑ index, ‖last index‖ ^ 2 ≤ lastEnergy) :
    ‖(∑ index, first index * middle index * last index) -
      (∑ index, firstApprox index * middleApprox index * lastApprox index)‖ ≤
      firstError * (√middleEnergy * √lastEnergy) + middleError * (√firstEnergy * √lastEnergy) +
        lastError * (√firstEnergy * √middleEnergy) := by
  have hbound (error left right : ι → ℂ) (bound leftEnergy rightEnergy : ℝ)
      (herror : ∀ index, ‖error index‖ ≤ bound)
      (hleft : ∑ index, ‖left index‖ ^ 2 ≤ leftEnergy)
      (hright : ∑ index, ‖right index‖ ^ 2 ≤ rightEnergy) :
      ∑ index, ‖error index * left index * right index‖ ≤
        bound * (√leftEnergy * √rightEnergy) := by
    calc
      _ = ∑ index, ‖error index‖ * (‖left index‖ * ‖right index‖) := by
        simp only [norm_mul, mul_assoc]
      _ ≤ ∑ index, bound * (‖left index‖ * ‖right index‖) :=
        sum_le_sum fun index _ ↦ mul_le_mul_of_nonneg_right (herror index) (by positivity)
      _ = bound * ∑ index, ‖left index‖ * ‖right index‖ := (mul_sum ..).symm
      _ ≤ _ := by
        obtain ⟨index⟩ := ‹Nonempty ι›
        apply mul_le_mul_of_nonneg_left _ ((norm_nonneg (error index)).trans (herror index))
        exact (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
          (mul_le_mul (Real.sqrt_le_sqrt hleft) (Real.sqrt_le_sqrt hright)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ index, (‖(first index - firstApprox index) * middle index * last index‖ +
        ‖(middle index - middleApprox index) * firstApprox index * last index‖ +
        ‖(last index - lastApprox index) * firstApprox index * middleApprox index‖) := by
      refine sum_le_sum fun index _ ↦ ?_
      rw [show first index * middle index * last index -
        firstApprox index * middleApprox index * lastApprox index =
          (first index - firstApprox index) * middle index * last index +
          (middle index - middleApprox index) * firstApprox index * last index +
          (last index - lastApprox index) * firstApprox index * middleApprox index by ring]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by
      simp only [sum_add_distrib]
      exact add_le_add (add_le_add (hbound _ _ _ _ _ _ hfirst hmiddleEnergy hlastEnergy)
        (hbound _ _ _ _ _ _ hmiddle hfirstApprox hlastEnergy))
        (hbound _ _ _ _ _ _ hlast hfirstApprox hmiddleApprox)

theorem norm_progressionAverage_sub_le
    (first middle last firstApprox middleApprox lastApprox : ZMod modulus → ℂ)
    (hweight : ∀ weight ∈
      ({first, middle, last, firstApprox, middleApprox, lastApprox} : Set (ZMod modulus → ℂ)),
      ∀ entry, ‖weight entry‖ ≤ 1)
    (firstError middleError lastError : ℝ)
    (hfirst : ∀ frequency, ‖normalizedDft first frequency -
      normalizedDft firstApprox frequency‖ ≤ firstError)
    (hmiddle : ∀ frequency, ‖normalizedDft middle frequency -
      normalizedDft middleApprox frequency‖ ≤ middleError)
    (hlast : ∀ frequency, ‖normalizedDft last frequency -
      normalizedDft lastApprox frequency‖ ≤ lastError) :
    ‖progressionAverage first middle last -
      progressionAverage firstApprox middleApprox lastApprox‖ ≤
      Real.sqrt 2 * firstError + middleError + Real.sqrt 2 * lastError := by
  have henergy {weight : ZMod modulus → ℂ} (hw : ∀ entry, ‖weight entry‖ ≤ 1) :
      ∑ frequency : ZMod modulus, ‖normalizedDft weight (-(2 * frequency))‖ ^ 2 ≤ 2 := by
    calc
      _ ≤ 2 * ∑ frequency : ZMod modulus, ‖normalizedDft weight frequency‖ ^ 2 :=
        sum_comp_neg_two_mul_le _ (fun _ ↦ sq_nonneg _)
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (sum_norm_normalizedDft_sq_le_one hw) (by norm_num)
      _ = 2 := mul_one _
  rw [progressionAverage_eq_sum_normalizedDft, progressionAverage_eq_sum_normalizedDft]
  simpa only [Real.sqrt_one, mul_one, one_mul, mul_comm firstError, mul_comm lastError] using
    norm_sub_sum_triple_le hfirst (fun frequency ↦ hmiddle (-(2 * frequency))) hlast
      (sum_norm_normalizedDft_sq_le_one (hweight firstApprox (by simp)))
      (henergy (hweight middle (by simp))) (henergy (hweight middleApprox (by simp)))
      (sum_norm_normalizedDft_sq_le_one (hweight last (by simp)))

end ZMod

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
