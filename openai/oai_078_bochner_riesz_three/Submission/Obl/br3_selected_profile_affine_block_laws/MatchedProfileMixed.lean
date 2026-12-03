/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedProfileMixed.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedProfileMixed.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedProfileMixed.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedProfileIncrements

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory

section

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- All native five-coordinate mixed rectangles of the actual physical
profile have one uniform error, including data/label rectangles. -/
lemma matchedPhysicalProfile_mixed_rectangle (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (V A : I → ℂ) {ρ m : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (time normal : Ω → ℝ)
    (z : Fin 5 → ℝ) (hz : z ∈ matchedProfileDomain m) (i j : Fin 5) (hij : i ≠ j)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hzt : z + t • Pi.single i 1 ∈ matchedProfileDomain m)
    (hzs : z + s • Pi.single j 1 ∈ matchedProfileDomain m) :
    matchedPhysicalProfile μ particle V A ρ m time normal
        (z + t • Pi.single i 1 + s • Pi.single j 1) -
      matchedPhysicalProfile μ particle V A ρ m time normal (z + t • Pi.single i 1) -
      matchedPhysicalProfile μ particle V A ρ m time normal (z + s • Pi.single j 1) +
      matchedPhysicalProfile μ particle V A ρ m time normal z ≤ matchedProfileError ρ := by
  let L := (depthTimeSplit z).1
  let v := (depthTimeSplit z).2
  let F (q : (Fin 4 → ℝ) × ℝ) := finiteObservationDepthProfile μ particle
    (finiteGridTag (matchedLabelGrid ρ m q.2 time normal)) ρ
    (matchedPrefixData ρ m q.2 time normal (V ∘ particle) (A ∘ particle)) q.1
  have hD : matchedDepthAdmissible m L v := hz
  have he := matchedProfileError_bounds hρ hρ1
  have hup (a : Fin 4) (r : ℝ) (hr : 0 ≤ r) :
      ∀ k, L k ≤ Function.update L a (L a + r) k := by
    intro k
    by_cases hka : k = a
    · subst k
      simpa using (le_add_of_nonneg_right hr : L a ≤ L a + r)
    · simp [hka]
  change F (depthTimeSplit (z + t • Pi.single i 1 + s • Pi.single j 1)) -
      F (depthTimeSplit (z + t • Pi.single i 1)) -
      F (depthTimeSplit (z + s • Pi.single j 1)) + F (depthTimeSplit z) ≤ matchedProfileError ρ
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · exact False.elim (hij rfl)
  · rename_i j
    have hD' : matchedDepthAdmissible m (Function.update L j (L j + s)) v := by
      simpa [matchedProfileDomain, depthTimeSplit_add_data] using hzs
    have hh := matchedPrefixData_label_mixed_le μ particle V A hρ hρ1 hm hD.1
      (le_add_of_nonneg_right ht) time normal L (Function.update L j (L j + s))
      (hup j s hs) hD.2 hD'.2
    change F (Function.update L j (L j + s), v + t) - F (L, v + t) -
      F (Function.update L j (L j + s), v) + F (L, v) ≤
        2 * Real.log ((19 ^ 4 : ℕ) : ℝ) / Real.log (1 / ρ) at hh
    simp only [depthTimeSplit_add_data, depthTimeSplit_add_label]
    linarith [he.2.2.2.2]
  · rename_i i
    have hD' : matchedDepthAdmissible m (Function.update L i (L i + t)) v := by
      simpa [matchedProfileDomain, depthTimeSplit_add_data] using hzt
    have hh := matchedPrefixData_label_mixed_le μ particle V A hρ hρ1 hm hD.1
      (le_add_of_nonneg_right hs) time normal L (Function.update L i (L i + t))
      (hup i t ht) hD.2 hD'.2
    change F (Function.update L i (L i + t), v + s) - F (L, v + s) -
      F (Function.update L i (L i + t), v) + F (L, v) ≤
        2 * Real.log ((19 ^ 4 : ℕ) : ℝ) / Real.log (1 / ρ) at hh
    simp only [depthTimeSplit_add_data, depthTimeSplit_add_label]
    linarith [he.2.2.2.2]
  · rename_i i j
    have hij' : i ≠ j := fun h => hij (congrArg Fin.castSucc h)
    have hcorner := coordinate_update_min_max L i j hij' ht hs
    have hh := matchedPrefixData_observation_submodular μ particle V A hρ hρ1 m v time normal
      (Function.update L i (L i + t)) (Function.update L j (L j + s))
    change F ((fun k => max (Function.update L i (L i + t) k)
        (Function.update L j (L j + s) k)), v) -
      F (Function.update L i (L i + t), v) - F (Function.update L j (L j + s), v) +
      F ((fun k => min (Function.update L i (L i + t) k)
        (Function.update L j (L j + s) k)), v) ≤ 0 at hh
    rw [hcorner.1, hcorner.2] at hh
    have hji : Function.update L i (L i + t) j = L j := by simp [hij'.symm]
    simp only [depthTimeSplit_add_data]
    change F (Function.update (Function.update L i (L i + t)) j
        (Function.update L i (L i + t) j + s), v) - F (Function.update L i (L i + t), v) -
      F (Function.update L j (L j + s), v) + F (L, v) ≤ matchedProfileError ρ
    rw [hji]
    exact hh.trans he.1

end

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
