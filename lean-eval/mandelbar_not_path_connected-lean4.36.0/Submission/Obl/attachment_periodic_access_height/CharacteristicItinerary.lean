import Submission.Port.RealIrreducible
import Mathlib

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The finite itinerary calculation for the candidate characteristic pair

Under angle multiplication by `-2`, the numerators `371` and `404` modulo
`1023` are exchanged after five steps and have period ten. For a critical
angle `θ` in `[0,1]`, their itineraries relative to the two preimages of `θ`
agree exactly when `371/1023 < θ < 404/1023`.

This is only the combinatorial calculation. It does not assert the dynamical
realization of the portrait or its identification with the marked component.
-/

open Set Function

namespace Submission.Obl.attachment_periodic_access_height

/-- The numerator of a periodic angle after `n` antiholomorphic doubling steps. -/
def portraitNumerator (k : ℤ) (n : ℕ) : ℤ := ((-2 : ℤ) ^ n * k) % 1023

lemma portraitNumerator_add_ten (k : ℤ) (n : ℕ) :
    portraitNumerator k (n + 10) = portraitNumerator k n := by
  unfold portraitNumerator
  rw [pow_add]
  have h : ((-2 : ℤ) ^ 10) ≡ 1 [ZMOD 1023] := by norm_num [Int.ModEq]
  simpa only [mul_one] using ((h.mul_left ((-2 : ℤ) ^ n)).mul_right k).eq

lemma portraitNumerator_mod_ten (k : ℤ) (n : ℕ) :
    portraitNumerator k n = portraitNumerator k (n % 10) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 10
    · rw [Nat.mod_eq_of_lt hn]
    · have hle : 10 ≤ n := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [Nat.add_comm 10 m, portraitNumerator_add_ten, Nat.add_mod]
      simpa using ih m (by omega)

lemma portraitNumerator_five_371 (n : ℕ) :
    portraitNumerator 371 (n + 5) = portraitNumerator 404 n := by
  unfold portraitNumerator
  rw [pow_add, mul_assoc]
  have h : ((-2 : ℤ) ^ 5 * 371) ≡ 404 [ZMOD 1023] := by norm_num [Int.ModEq]
  exact (h.mul_left ((-2 : ℤ) ^ n)).eq

lemma portraitNumerator_five_404 (n : ℕ) :
    portraitNumerator 404 (n + 5) = portraitNumerator 371 n := by
  unfold portraitNumerator
  rw [pow_add, mul_assoc]
  have h : ((-2 : ℤ) ^ 5 * 404) ≡ 371 [ZMOD 1023] := by norm_num [Int.ModEq]
  exact (h.mul_left ((-2 : ℤ) ^ n)).eq

/-- One of the two open half-circles cut out by the preimages of a normalized
critical angle. All angles here are represented in `[0,1]`. -/
def criticalAngleSide (θ x : ℝ) : Prop := (1 - θ) / 2 < x ∧ x < 1 - θ / 2

/-- Equality of the infinite binary itineraries of two periodic angles. -/
def samePortraitItinerary (θ : ℝ) (k l : ℤ) : Prop :=
  ∀ n : ℕ, criticalAngleSide θ ((portraitNumerator k n : ℝ) / 1023) ↔
    criticalAngleSide θ ((portraitNumerator l n : ℝ) / 1023)

lemma criticalAngleSide_821 {θ : ℝ} (hθ : 0 ≤ θ) :
    criticalAngleSide θ (821 / 1023) ↔ θ < 404 / 1023 := by
  dsimp [criticalAngleSide]
  constructor
  · rintro ⟨_, h⟩
    linarith
  · intro h
    constructor <;> linarith

lemma criticalAngleSide_326 {θ : ℝ} (hθ : θ ≤ 1) :
    criticalAngleSide θ (326 / 1023) ↔ 371 / 1023 < θ := by
  dsimp [criticalAngleSide]
  constructor
  · rintro ⟨h, _⟩
    linarith
  · intro h
    constructor <;> linarith

/-- The fifth entry already forces the critical angle into the characteristic
interval. -/
theorem critical_interval_of_same_itinerary {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (h : samePortraitItinerary θ 371 404) : θ ∈ Ioo (371 / 1023) (404 / 1023) := by
  have h4 := h 4
  norm_num only [portraitNumerator] at h4
  rw [criticalAngleSide_821 hθ.1, criticalAngleSide_326 hθ.2] at h4
  by_cases ht : θ < 404 / 1023
  · exact ⟨h4.mp ht, ht⟩
  · have hl : ¬ 371 / 1023 < θ := fun hx => ht (h4.mpr hx)
    push Not at ht hl
    linarith

/-- Every angle strictly between the two candidates gives the same itinerary
for the pair. This is the finite arithmetic part of portrait realization. -/
theorem same_itinerary_of_critical_interval {θ : ℝ}
    (hθ : θ ∈ Ioo (371 / 1023 : ℝ) (404 / 1023)) :
    samePortraitItinerary θ 371 404 := by
  intro n
  rw [portraitNumerator_mod_ten 371 n, portraitNumerator_mod_ten 404 n]
  have hn : n % 10 < 10 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 10 <;>
    norm_num [portraitNumerator, criticalAngleSide] <;>
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith [hθ.1, hθ.2]

/-- The itinerary has least period five: each smaller shift differs in one
of its first five entries. -/
theorem distinct_itinerary_of_small_shift {θ : ℝ}
    (hθ : θ ∈ Ioo (371 / 1023 : ℝ) (404 / 1023)) {m : ℕ}
    (hm0 : 0 < m) (hm5 : m < 5) :
    ¬ samePortraitItinerary θ 371 (portraitNumerator 371 m) := by
  intro h
  interval_cases m
  · have hj := h 0
    norm_num [portraitNumerator, criticalAngleSide] at hj
    have hin : (1 - θ) / 2 < 371 / 1023 ∧ 371 / 1023 < 1 - θ / 2 :=
      ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩
    obtain ⟨h1, h2⟩ := hj.mp hin
    linarith [hθ.1, hθ.2]
  · have hj := h 3
    norm_num [portraitNumerator, criticalAngleSide] at hj
    have hin : (1 - θ) / 2 < 404 / 1023 ∧ 404 / 1023 < 1 - θ / 2 :=
      ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩
    obtain ⟨h1, h2⟩ := hj.mpr hin
    linarith [hθ.1, hθ.2]
  · have hj := h 0
    norm_num [portraitNumerator, criticalAngleSide] at hj
    have hin : (1 - θ) / 2 < 371 / 1023 ∧ 371 / 1023 < 1 - θ / 2 :=
      ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩
    obtain ⟨h1, h2⟩ := hj.mp hin
    linarith [hθ.1, hθ.2]
  · have hj := h 1
    norm_num [portraitNumerator, criticalAngleSide] at hj
    have hin : (1 - θ) / 2 < 404 / 1023 ∧ 404 / 1023 < 1 - θ / 2 :=
      ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩
    obtain ⟨h1, h2⟩ := hj.mpr hin
    linarith [hθ.1, hθ.2]

/-- Both candidate angles have exact period ten under multiplication by `-2`. -/
theorem characteristic_angles_exact_period :
    (∀ n : ℕ, 0 < n → n < 10 → portraitNumerator 371 n ≠ 371) ∧
    (∀ n : ℕ, 0 < n → n < 10 → portraitNumerator 404 n ≠ 404) ∧
    portraitNumerator 371 10 = 371 ∧ portraitNumerator 404 10 = 404 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn0 hn10
    interval_cases n <;> norm_num [portraitNumerator]
  · intro n hn0 hn10
    interval_cases n <;> norm_num [portraitNumerator]
  · norm_num [portraitNumerator]
  · norm_num [portraitNumerator]

/-- Exact characterization of the common-itinerary parameter-angle interval. -/
theorem same_itinerary_iff_critical_interval {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    samePortraitItinerary θ 371 404 ↔ θ ∈ Ioo (371 / 1023) (404 / 1023) :=
  ⟨critical_interval_of_same_itinerary hθ, same_itinerary_of_critical_interval⟩

end Submission.Obl.attachment_periodic_access_height
