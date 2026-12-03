/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedProfileLimits.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedProfileLimits.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedProfileLimits.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedProfileMixed
import Submission.Lib.BR3DepthProfiles.DepthProfile

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory Filter Topology
open scoped NNReal

/-- The exact coordinate capacities and mixed rectangle signs needed by
the characteristic-plane argument on the matched depth domain. -/
structure MatchedProfileBounds (m : ℝ) (g : (Fin 5 → ℝ) → ℝ) : Prop where
  coordinate : ∀ z j (t : ℝ), z ∈ matchedProfileDomain m → 0 ≤ t →
    z + t • Pi.single j 1 ∈ matchedProfileDomain m →
      0 ≤ g (z + t • Pi.single j 1) - g z ∧
        g (z + t • Pi.single j 1) - g z ≤ matchedCoordinateCapacity m j * t
  mixed : ∀ z j k (t s : ℝ), j ≠ k → 0 ≤ t → 0 ≤ s → z ∈ matchedProfileDomain m →
    z + t • Pi.single j 1 ∈ matchedProfileDomain m →
    z + s • Pi.single k 1 ∈ matchedProfileDomain m →
    z + t • Pi.single j 1 + s • Pi.single k 1 ∈ matchedProfileDomain m →
      g (z + t • Pi.single j 1 + s • Pi.single k 1) - g (z + t • Pi.single j 1) -
        g (z + s • Pi.single k 1) + g z ≤ 0

private theorem profile_bounds_of_limits (m : ℝ) (f : ℕ → (Fin 5 → ℝ) → ℝ)
    (g : (Fin 5 → ℝ) → ℝ) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hpoint : ∀ z ∈ matchedProfileDomain m, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (hinc : ∀ n z j (t : ℝ), z ∈ matchedProfileDomain m → 0 ≤ t →
      z + t • Pi.single j 1 ∈ matchedProfileDomain m →
        -e n ≤ f n (z + t • Pi.single j 1) - f n z ∧
          f n (z + t • Pi.single j 1) - f n z ≤ matchedCoordinateCapacity m j * t + e n)
    (hmix : ∀ n z j k (t s : ℝ), j ≠ k → 0 ≤ t → 0 ≤ s → z ∈ matchedProfileDomain m →
      z + t • Pi.single j 1 ∈ matchedProfileDomain m →
      z + s • Pi.single k 1 ∈ matchedProfileDomain m →
      z + t • Pi.single j 1 + s • Pi.single k 1 ∈ matchedProfileDomain m →
        f n (z + t • Pi.single j 1 + s • Pi.single k 1) - f n (z + t • Pi.single j 1) -
          f n (z + s • Pi.single k 1) + f n z ≤ e n) : MatchedProfileBounds m g := by
  have hh := Submission.Lib.BR3DepthProfiles.depth_profile_increment_limits
    (matchedProfileDomain m) (matchedCoordinateCapacity m) f g e he hpoint hinc (by
      intro n z j k t s hjk ht hs hz hzt hzs hzts
      have hzt' : z + (t : ℝ) • Pi.single j 1 ∈ matchedProfileDomain m := by
        simpa only [Nat.cast_smul_eq_nsmul] using hzt
      have hzs' : z + (s : ℝ) • Pi.single k 1 ∈ matchedProfileDomain m := by
        simpa only [Nat.cast_smul_eq_nsmul] using hzs
      have hzts' : z + (t : ℝ) • Pi.single j 1 + (s : ℝ) • Pi.single k 1 ∈
          matchedProfileDomain m := by simpa only [Nat.cast_smul_eq_nsmul] using hzts
      simpa only [Nat.cast_smul_eq_nsmul] using
        hmix n z j k (t : ℝ) (s : ℝ) hjk (Nat.cast_nonneg t) (Nat.cast_nonneg s)
          hz hzt' hzs' hzts')
  refine ⟨hh.1, ?_⟩
  -- The accepted helper's mixed times are natural numbers. Pass the real
  -- mixed rectangles directly through their four pointwise limits.
  intro z j k t s hjk ht hs hz hzt hzs hzts
  have hrect := (((hpoint _ hzts).sub (hpoint _ hzt)).sub (hpoint _ hzs)).add (hpoint z hz)
  exact le_of_tendsto_of_tendsto hrect he
    (Eventually.of_forall fun n => hmix n z j k t s hjk ht hs hz hzt hzs hzts)

lemma matchedProfileError_tendsto {ρ : ℕ → ℝ}
    (hρ : ∀ n, 0 < ρ n) (hlim : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun n => matchedProfileError (ρ n)) atTop (𝓝 0) := by
  let C : ℝ := 2 * Real.log ((19 ^ 4 : ℕ) : ℝ) + 2 * Real.log 2
  change Tendsto (fun n => C / Real.log (1 / ρ n)) atTop (𝓝 0)
  exact (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim).const_div_atTop C

section

variable {Ω I : ℕ → Type*}
  [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
  [∀ n, Fintype (I n)] [∀ n, MeasurableSpace (I n)] [∀ n, MeasurableSingletonClass (I n)]

/-- Capacities and mixed signs pass to the very same physical profile
and precision subsequence; no new conditional limiting law is selected. -/
theorem matchedPhysicalProfile_limit_bounds
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (particle : (n : ℕ) → Ω n → I n) (V A : (n : ℕ) → I n → ℂ)
    (time normal : (n : ℕ) → Ω n → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hρlim : Tendsto ρ atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (g : (Fin 5 → ℝ) → ℝ)
    (hconv : TendstoLocallyUniformlyOn
      (fun n => matchedPhysicalProfile (μ (φ n)) (particle (φ n)) (V (φ n)) (A (φ n))
        (ρ (φ n)) m (time (φ n)) (normal (φ n))) g atTop (matchedProfileDomain m)) :
    MatchedProfileBounds m g := by
  let f (n : ℕ) := matchedPhysicalProfile (μ (φ n)) (particle (φ n)) (V (φ n)) (A (φ n))
    (ρ (φ n)) m (time (φ n)) (normal (φ n))
  have he : Tendsto (fun n => matchedProfileError (ρ (φ n))) atTop (𝓝 0) :=
    matchedProfileError_tendsto (fun n => hρ (φ n)) (hρlim.comp hφ.tendsto_atTop)
  apply profile_bounds_of_limits m f g (fun n => matchedProfileError (ρ (φ n))) he
  · intro z hz
    exact hconv.tendsto_at (a := z) hz
  · intro n z j t hz ht _
    exact matchedPhysicalProfile_coordinate_increment (μ (φ n)) (particle (φ n))
      (V (φ n)) (A (φ n)) (hρ (φ n)) (hρ1 (φ n)) hm (time (φ n)) (normal (φ n)) z hz j ht
  · intro n z j k t s hjk ht hs hz hzt hzs _
    have hh := matchedPhysicalProfile_mixed_rectangle
      (Ω := Ω (φ n)) (I := I (φ n)) (ρ := ρ (φ n)) (m := m) (t := t) (s := s)
      (μ (φ n)) (particle (φ n))
      (V (φ n)) (A (φ n)) (hρ (φ n)) (hρ1 (φ n)) hm (time (φ n)) (normal (φ n))
      z hz j k hjk ht hs hzt hzs
    exact hh

/-- Construct the complete Lipschitz depth profile and all finite-information
hypotheses of the plane argument directly from bounded physical laws. -/
theorem exists_matchedPhysicalProfile_with_bounds
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (particle : (n : ℕ) → Ω n → I n) (V A : (n : ℕ) → I n → ℂ)
    (time normal : (n : ℕ) → Ω n → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hℓ : ∀ n, 1 ≤ Real.log (1 / ρ n)) (hlim : Tendsto ρ atTop (𝓝 0))
    (N : ℕ) (htime : ∀ n ω, |time n ω| ≤ 1) (hnormal : ∀ n ω, |normal n ω| ≤ 1)
    (hV : ∀ n i, ‖V n i‖ ≤ (N : ℝ)) (hA : ∀ n i, ‖A n i‖ ≤ (N : ℝ)) :
    ∃ g : (Fin 5 → ℝ) → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      LipschitzWith (⟨5 + m, by linarith⟩ : ℝ≥0) g ∧
      |g 0| ≤ Real.log (((8 * N + 1) ^ 4 : ℕ) : ℝ) + Real.log 9 ∧
      TendstoLocallyUniformlyOn
        (fun n => matchedPhysicalProfile (μ (φ n)) (particle (φ n)) (V (φ n)) (A (φ n))
          (ρ (φ n)) m (time (φ n)) (normal (φ n))) g atTop (matchedProfileDomain m) ∧
      MatchedProfileBounds m g := by
  obtain ⟨g, φ, hφ, hglip, hgB, hconv⟩ := exists_matchedPhysicalProfile_limit
    μ particle V A time normal hm ρ hρ hρ1 hℓ hlim N htime hnormal hV hA
  exact ⟨g, φ, hφ, hglip, hgB, hconv,
    matchedPhysicalProfile_limit_bounds μ particle V A time normal hm ρ hρ hρ1 hlim φ hφ g hconv⟩

end

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
