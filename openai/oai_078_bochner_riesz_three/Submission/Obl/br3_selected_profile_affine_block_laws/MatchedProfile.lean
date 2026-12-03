/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedProfile.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedProfile.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedProfile.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ClockProfile
import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfileBounds
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedPrefixData
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory Filter Topology
open scoped NNReal

/-- The exact closed-sided cone for the four data depths and label clock. -/
def matchedDepthAdmissible (m : ℝ) (L : Fin 4 → ℝ) (v : ℝ) : Prop :=
  0 ≤ v ∧ L 1 - L 0 ≤ v ∧ L 2 - L 0 ≤ m * v ∧
    L 3 - L 2 ≤ v ∧ L 3 - L 1 ≤ m * v

def matchedProfileDomain (m : ℝ) : Set (Fin 5 → ℝ) :=
  {z | matchedDepthAdmissible m (depthTimeSplit z).1 (depthTimeSplit z).2}

lemma zero_mem_matchedProfileDomain (m : ℝ) : (0 : Fin 5 → ℝ) ∈ matchedProfileDomain m := by
  simp [matchedProfileDomain, matchedDepthAdmissible, depthTimeSplit]

/-- The finite profile is constructed directly from the particle law,
its original time/slope variables, and their exact common prefixes. -/
noncomputable def matchedPhysicalProfile {Ω I : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSpace I]
    (μ : Measure Ω) (particle : Ω → I) (V A : I → ℂ) (ρ m : ℝ)
    (time normal : Ω → ℝ) : (Fin 5 → ℝ) → ℝ :=
  finiteClockProfile μ particle ρ m time normal
    (fun v => matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle))

section FiniteLaw

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

lemma matchedPhysicalProfile_modulus (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (V A : I → ℂ) {ρ m : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (time normal : Ω → ℝ)
    (x y : Fin 5 → ℝ) (hx : x ∈ matchedProfileDomain m) (hy : y ∈ matchedProfileDomain m) :
    |matchedPhysicalProfile μ particle V A ρ m time normal x -
        matchedPhysicalProfile μ particle V A ρ m time normal y| ≤
      (5 + m) * dist x y +
        (6 * Real.log 2 + Real.log ((19 ^ 4 : ℕ) : ℝ)) / Real.log (1 / ρ) := by
  apply finiteClockProfile_modulus μ particle hρ hρ1 hm time normal
    (fun v => matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle))
    {q | matchedDepthAdmissible m q.1 q.2} ?_ x y hx hy
  intro L a b ha hab
  have hh := matchedPrefixData_recovery_entropy μ hρ hρ1.le hm ha.1 hab
    time normal (V ∘ particle) (A ∘ particle) L ha.2
  exact ⟨hh.2, hh.1⟩

lemma matchedPhysicalProfile_anchor (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (V A : I → ℂ) {ρ m : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hℓ : 1 ≤ Real.log (1 / ρ)) (time normal : Ω → ℝ) (N : ℕ)
    (htime : ∀ ω, |time ω| ≤ 1) (hnormal : ∀ ω, |normal ω| ≤ 1)
    (hV : ∀ i, ‖V i‖ ≤ (N : ℝ)) (hA : ∀ i, ‖A i‖ ≤ (N : ℝ)) :
    |matchedPhysicalProfile μ particle V A ρ m time normal 0| ≤
      Real.log (((8 * N + 1) ^ 4 : ℕ) : ℝ) + Real.log 9 := by
  apply physical_profile_initial_anchor μ particle hρ hρ1 hℓ time normal
    (fun ω => scalarDepthRepresentative ρ 0 (time ω))
    (fun ω => scalarDepthRepresentative ρ (m * 0) (normal ω))
    (V ∘ particle) (A ∘ particle) N htime hnormal
  · intro ω
    simpa only [Nat.cast_one] using scalarDepthRepresentative_abs_le_nat ρ 0 (time ω) 1
      (by simpa only [Nat.cast_one] using htime ω)
  · intro ω
    simpa only [Nat.cast_one] using scalarDepthRepresentative_abs_le_nat ρ (m * 0) (normal ω) 1
      (by simpa only [Nat.cast_one] using hnormal ω)
  · intro ω
    exact hV (particle ω)
  · intro ω
    exact hA (particle ω)

end FiniteLaw

section Sequence

variable {Ω I : ℕ → Type*}
  [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
  [∀ n, Fintype (I n)] [∀ n, MeasurableSpace (I n)] [∀ n, MeasurableSingletonClass (I n)]

/-- Every bounded sequence of actual finite matched physical laws has a
single global Lipschitz profile and locally uniform convergence on the
whole closed-sided depth domain. No finite-profile or coding hypothesis
is assumed: the grids, prefix frames, modulus, and anchor are constructed. -/
theorem exists_matchedPhysicalProfile_limit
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
          (ρ (φ n)) m (time (φ n)) (normal (φ n))) g atTop (matchedProfileDomain m) := by
  let C := 6 * Real.log 2 + Real.log ((19 ^ 4 : ℕ) : ℝ)
  let F (n : ℕ) := matchedPhysicalProfile (μ n) (particle n) (V n) (A n) (ρ n) m
    (time n) (normal n)
  let e (n : ℕ) := C / Real.log (1 / ρ n)
  have hC : 0 ≤ C := by
    exact add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      (Real.log_nonneg (by norm_num))
  have he (n : ℕ) : 0 ≤ e n :=
    div_nonneg hC (lt_of_lt_of_le zero_lt_one (hℓ n)).le
  have heC (n : ℕ) : e n ≤ C := by
    exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hℓ n))).mpr
      (le_mul_of_one_le_right hC (hℓ n))
  have helim : Tendsto e atTop (𝓝 0) :=
    (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim).const_div_atTop C
  apply Submission.Lib.BR3DepthProfiles.exists_approximate_profile_limit_on
    (matchedProfileDomain m) 0 (zero_mem_matchedProfileDomain m)
    (⟨5 + m, by linarith⟩ : ℝ≥0) F e C
    (Real.log (((8 * N + 1) ^ 4 : ℕ) : ℝ) + Real.log 9) he heC helim
  · intro n x hx y hy
    have hh := matchedPhysicalProfile_modulus (μ n) (particle n) (V n) (A n)
      (hρ n) (hρ1 n) hm (time n) (normal n) x y hx hy
    have hu := le_abs_self (F n x - F n y)
    change F n x ≤ F n y + (5 + m) * dist x y + e n
    change |F n x - F n y| ≤ (5 + m) * dist x y + e n at hh
    linarith
  · intro n
    exact matchedPhysicalProfile_anchor (μ n) (particle n) (V n) (A n)
      (hρ n) (hρ1 n) (hℓ n) (time n) (normal n) N (htime n) (hnormal n) (hV n) (hA n)

end Sequence

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
