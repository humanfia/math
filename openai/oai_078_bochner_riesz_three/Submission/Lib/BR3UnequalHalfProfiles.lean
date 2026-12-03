/-
Adapted from: here:o202
Own x0823 scalar proof. It strengthens the unequal-half-pencil alternative
by using only the concave soft envelope inside the TUBE expression.
The classical rate is retained in the separate BALL expression. Thus the
accepted BR3HalfProfile concave chart formulas remain applicable; no
concavity of max(classical,soft) is assumed.
This is not a geometric window extraction or a conditional NC theorem.
-/
import Submission.Lib.BR3HalfProfile

set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 10000

namespace Submission.Lib.BR3UnequalHalfProfiles

noncomputable def rate (s γ x : ℝ) : ℝ :=
  min x (min 1 (max s ((x + s) / 2 - γ)))

noncomputable def soft (s γ x : ℝ) : ℝ :=
  min x (min 1 ((x + s) / 2 - γ))


theorem half_gain {s d γ A u v e I J K L : ℝ}
    (hγ : 0 ≤ γ) (hd : s + 2 * γ ≤ d) (hd1 : d + s ≤ 2)
    (hA : d / 2 ≤ A) (hu : s ≤ u) (hu1 : u ≤ 1) (huv : 2 * s ≤ u + v)
    (heA : 8 * e ≤ A - d / 2) (heγ : 8 * e ≤ γ)
    (hI : I = soft u γ (2 * A)) (hJ : J = soft u γ (2 * (d - A)))
    (hK : K = rate u γ (2 * A)) (hL : L = rate u γ (2 * (d - A))) :
    (d + s) / 2 - γ + e ≤
      max ((K + L) / 2) ((I + soft v γ (2 * A + J - I)) / 2) := by
  by_contra h
  have hb : (K + L) / 2 < (d + s) / 2 - γ + e :=
    (le_max_left _ _).trans_lt (lt_of_not_ge h)
  have ht : (I + soft v γ (2 * A + J - I)) / 2 < (d + s) / 2 - γ + e :=
    (le_max_right _ _).trans_lt (lt_of_not_ge h)
  unfold soft at hI hJ ht
  unfold rate at hK hL
  simp only [min_def, max_def] at hI hJ hK hL ht
  split_ifs at hI <;> split_ifs at hJ <;> split_ifs at hK <;>
    first | linarith | (split_ifs at hL <;> split_ifs at ht <;> linarith)



noncomputable def score (γ d A u v : ℝ) : ℝ :=
  max ((rate u γ (2 * A) + rate u γ (2 * (d - A))) / 2)
    ((soft u γ (2 * A) +
      soft v γ (2 * A + soft u γ (2 * (d - A)) - soft u γ (2 * A))) / 2)

/-- A fixed positive excess in a concave point profile gives a uniform
ball-or-soft-tube gain for unequal pencil half-rates. -/
theorem uniform_gain {s d γ θ : ℝ}
    (hγ : 0 < γ) (hd : s + 2 * γ ≤ d) (hd1 : d + s ≤ 2) (hθ : 0 < θ) :
    ∃ e : ℝ, 0 < e ∧ ∀ f : ℝ → ℝ,
      ConcaveOn ℝ (Set.Icc 0 1) f → f 0 = 0 → f 1 = d →
      (∃ z ∈ Set.Icc 0 1, d * z + θ ≤ f z) →
      ∀ u v : ℝ, s ≤ u → u ≤ 1 → 2 * s ≤ u + v →
      (d + s) / 2 - γ + e ≤ score γ d (f (1 / 2)) u v := by
  let e := min (θ / 16) (γ / 8)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have heθ : e ≤ θ / 16 := min_le_left _ _
  have heγ : e ≤ γ / 8 := min_le_right _ _
  refine ⟨e, he, ?_⟩
  intro f hf hf0 hf1 hexcess u v hu hu1 huv
  obtain ⟨z, hz, hzx⟩ := hexcess
  have hhalf := Submission.Lib.BR3HalfProfile.excess_at_half hf hf0 hf1 hz hθ.le hzx
  exact half_gain hγ.le hd hd1 (by linarith) hu hu1 huv
    (by linarith) (by linarith) rfl rfl rfl rfl

/-- Actual half-chords of a concave pencil profile satisfy the coupled
rate budget. Equal growth of the two halves is unnecessary. -/
theorem uniform_concave_pair {s d γ θ : ℝ}
    (hγ : 0 < γ) (hd : s + 2 * γ ≤ d) (hd1 : d + s ≤ 2) (hθ : 0 < θ) :
    ∃ e : ℝ, 0 < e ∧ ∀ f F : ℝ → ℝ,
      ConcaveOn ℝ (Set.Icc 0 1) f → f 0 = 0 → f 1 = d →
      (∃ z ∈ Set.Icc 0 1, d * z + θ ≤ f z) →
      ConcaveOn ℝ (Set.Icc 0 1) F → F 0 = 0 → F 1 = s → F (1 / 2) ≤ 1 / 2 →
      (d + s) / 2 - γ + e ≤
        score γ d (f (1 / 2)) (2 * F (1 / 2)) (2 * (s - F (1 / 2))) := by
  obtain ⟨e, he, hbound⟩ := uniform_gain hγ hd hd1 hθ
  refine ⟨e, he, ?_⟩
  intro f F hf hf0 hf1 hexcess hF hF0 hF1 hFhalf
  have hmid : s / 2 ≤ F (1 / 2) := by
    have hh := Submission.Lib.BR3HalfProfile.excess_at_half
      (f := F) (d := s) (θ := 0) (v := 0) hF hF0 hF1
      (show (0 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
      (by norm_num) (by simp [hF0])
    simpa only [zero_div, add_zero] using hh
  exact hbound f hf hf0 hf1 hexcess _ _ (by linarith) (by linarith) (by linarith)

end Submission.Lib.BR3UnequalHalfProfiles

namespace Submission.Lib.BR3UnequalHalfProfiles

/-- This is the same clipped soft envelope used by the accepted chart
concavity lemmas, with its pencil dimension written explicitly. -/
theorem soft_eq_envelope (s γ x : ℝ) :
    soft s γ x = Submission.Lib.BR3HalfProfile.envelope (s / 2 - γ) x := by
  unfold soft Submission.Lib.BR3HalfProfile.envelope
  congr 2
  ring

/-- Keep the classical alternative as well as the supplied soft rate. -/
theorem rate_eq_max_classical {s γ x : ℝ} (hs : s ≤ 1) :
    rate s γ x = max (min s x) (soft s γ x) := by
  unfold rate soft
  simp only [min_def, max_def]
  split_ifs <;> linarith

end Submission.Lib.BR3UnequalHalfProfiles
