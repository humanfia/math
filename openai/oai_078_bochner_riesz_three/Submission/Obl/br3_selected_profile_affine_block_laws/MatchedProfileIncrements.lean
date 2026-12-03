/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedProfileIncrements.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedProfileIncrements.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedProfileIncrements.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedProfile
import Submission.Obl.br3_selected_profile_affine_block_laws.DepthCoordinates

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory

noncomputable def matchedProfileError (ρ : ℝ) : ℝ :=
  (2 * Real.log ((19 ^ 4 : ℕ) : ℝ) + 2 * Real.log 2) / Real.log (1 / ρ)

def matchedCoordinateCapacity (m : ℝ) : Fin 5 → ℝ :=
  Fin.snoc (fun _ : Fin 4 => 1) (1 + m)

lemma matchedProfileError_bounds {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 ≤ matchedProfileError ρ ∧
      Real.log 2 / Real.log (1 / ρ) ≤ matchedProfileError ρ ∧
      (2 * Real.log 2 + Real.log ((19 ^ 4 : ℕ) : ℝ)) / Real.log (1 / ρ) ≤
        matchedProfileError ρ ∧
      Real.log ((19 ^ 4 : ℕ) : ℝ) / Real.log (1 / ρ) ≤ matchedProfileError ρ ∧
      2 * Real.log ((19 ^ 4 : ℕ) : ℝ) / Real.log (1 / ρ) ≤ matchedProfileError ρ := by
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK : 0 ≤ Real.log ((19 ^ 4 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  unfold matchedProfileError
  refine ⟨div_nonneg (by positivity) hℓ.le, ?_, ?_, ?_, ?_⟩ <;>
    apply div_le_div_of_nonneg_right _ hℓ.le <;> linarith

section

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- Every scalar data or label coordinate of the actual finite physical
profile has its stated capacity, with a single uniform vanishing error. -/
lemma matchedPhysicalProfile_coordinate_increment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (V A : I → ℂ) {ρ m : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (time normal : Ω → ℝ)
    (z : Fin 5 → ℝ) (hz : z ∈ matchedProfileDomain m) (i : Fin 5) {t : ℝ} (ht : 0 ≤ t) :
    -matchedProfileError ρ ≤
        matchedPhysicalProfile μ particle V A ρ m time normal (z + t • Pi.single i 1) -
          matchedPhysicalProfile μ particle V A ρ m time normal z ∧
      matchedPhysicalProfile μ particle V A ρ m time normal (z + t • Pi.single i 1) -
          matchedPhysicalProfile μ particle V A ρ m time normal z ≤
        matchedCoordinateCapacity m i * t + matchedProfileError ρ := by
  let L := (depthTimeSplit z).1
  let v := (depthTimeSplit z).2
  let F (q : (Fin 4 → ℝ) × ℝ) := finiteObservationDepthProfile μ particle
    (finiteGridTag (matchedLabelGrid ρ m q.2 time normal)) ρ
    (matchedPrefixData ρ m q.2 time normal (V ∘ particle) (A ∘ particle)) q.1
  have hD : matchedDepthAdmissible m L v := hz
  have he := matchedProfileError_bounds hρ hρ1
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hrec := matchedPrefixData_recovery_entropy μ hρ hρ1.le hm hD.1
      (le_add_of_nonneg_right ht) time normal (V ∘ particle) (A ∘ particle) L hD.2
    have hh := finiteObservationDepthProfile_label_increment μ particle hρ hρ1 hm
      (le_add_of_nonneg_right ht) time normal
      (matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle))
      (matchedPrefixData ρ m (v + t) time normal (V ∘ particle) (A ∘ particle)) L hrec.2 hrec.1
    simp only [add_sub_cancel_left] at hh
    rw [neg_div] at hh
    change -(Real.log ((19 ^ 4 : ℕ) : ℝ) / Real.log (1 / ρ)) ≤ F (L, v + t) - F (L, v) ∧
      F (L, v + t) - F (L, v) ≤ (1 + m) * t +
        (2 * Real.log 2 + Real.log ((19 ^ 4 : ℕ) : ℝ)) / Real.log (1 / ρ) at hh
    change -matchedProfileError ρ ≤ F (depthTimeSplit (z + t • Pi.single (Fin.last 4) 1)) -
        F (depthTimeSplit z) ∧
      F (depthTimeSplit (z + t • Pi.single (Fin.last 4) 1)) - F (depthTimeSplit z) ≤ _
    rw [depthTimeSplit_add_label]
    simp only [matchedCoordinateCapacity, Fin.snoc_last]
    constructor <;> linarith [hh.1, hh.2, he.2.2.1, he.2.2.2.1]
  · have hh := finiteObservationDepthProfile_coordinate_increment μ particle
      (finiteGridTag (matchedLabelGrid ρ m v time normal)) hρ hρ1 L j
      (le_add_of_nonneg_right ht)
      (matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle))
    simp only [add_sub_cancel_left] at hh
    change 0 ≤ F (Function.update L j (L j + t), v) - F (L, v) ∧
      F (Function.update L j (L j + t), v) - F (L, v) ≤ t +
        Real.log 2 / Real.log (1 / ρ) at hh
    change -matchedProfileError ρ ≤ F (depthTimeSplit (z + t • Pi.single j.castSucc 1)) -
        F (depthTimeSplit z) ∧
      F (depthTimeSplit (z + t • Pi.single j.castSucc 1)) - F (depthTimeSplit z) ≤ _
    rw [depthTimeSplit_add_data]
    simp only [matchedCoordinateCapacity, Fin.snoc_castSucc, one_mul]
    constructor <;> linarith [hh.1, hh.2, he.1, he.2.1]

end

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
