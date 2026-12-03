/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DataCompactness.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/DataCompactness.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/DataCompactness.lean.
Relocated into o080; original provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DataProfiles
import Submission.Obl.br3_selected_profile_affine_block_laws.CoordinateBounds
import Submission.Lib.BR3DepthProfiles.ProfileCompactness

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open MeasureTheory Filter Topology
open scoped NNReal

section FiniteLaw

variable {Ω I J : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

lemma finiteDataDepthProfile_monotone (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (data : Ω → Fin d → ℝ) :
    Monotone (finiteDataDepthProfile μ particle Z ρ data) := by
  intro x y hxy
  exact sub_nonneg.mp (coordinate_increment_sum _ (Real.log 2 / Real.log (1 / ρ))
    (fun L i b hb => finiteDataDepthProfile_coordinate_increment μ particle Z
      hρ hρ1 L i hb data) x y hxy).1

/-- A concrete finite data profile has a dimension-only continuity modulus,
uniformly in the finite sample, particle, and coarse-label alphabets. -/
lemma finiteDataDepthProfile_modulus (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (data : Ω → Fin d → ℝ)
    (x y : Fin d → ℝ) :
    |finiteDataDepthProfile μ particle Z ρ data x -
        finiteDataDepthProfile μ particle Z ρ data y| ≤
      (d : ℝ) * dist x y + (d : ℝ) * (Real.log 2 / Real.log (1 / ρ)) := by
  simpa only [Fintype.card_fin] using
    abs_sub_le_dist_of_coordinate_increments _ (Real.log 2 / Real.log (1 / ρ))
      (fun L i b hb => finiteDataDepthProfile_coordinate_increment μ particle Z
        hρ hρ1 L i hb data) x y

lemma finiteObservationDepthProfile_modulus (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (data : Ω → Fin d → ℝ)
    (x y : Fin d → ℝ) :
    |finiteObservationDepthProfile μ particle Z ρ data x -
        finiteObservationDepthProfile μ particle Z ρ data y| ≤
      (d : ℝ) * dist x y + (d : ℝ) * (Real.log 2 / Real.log (1 / ρ)) := by
  simpa only [finiteObservationDepthProfile_eq, add_sub_add_right_eq_sub] using
    finiteDataDepthProfile_modulus μ particle Z hρ hρ1 data x y

end FiniteLaw

section Compactness

/-- Coordinate capacities give compactness and pass to exact capacities
in the limit, without continuity of any finite approximation. -/
theorem exists_coordinate_capacity_profile_limit
    {d : ℕ} (F : ℕ → (Fin d → ℝ) → ℝ) (η : ℕ → ℝ)
    (hη : ∀ n, 0 ≤ η n) (hsmall : ∀ n, η n ≤ 1)
    (herror : Tendsto η atTop (𝓝 0)) (B : ℝ)
    (hinc : ∀ n L i b, L i ≤ b →
      0 ≤ F n (Function.update L i b) - F n L ∧
        F n (Function.update L i b) - F n L ≤ b - L i + η n)
    (hB : ∀ n, |F n 0| ≤ B) :
    ∃ g : (Fin d → ℝ) → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      LipschitzWith (d : ℝ≥0) g ∧ |g 0| ≤ B ∧
      TendstoLocallyUniformly (fun n => F (φ n)) g atTop ∧
      ∀ L i b, L i ≤ b →
        0 ≤ g (Function.update L i b) - g L ∧
          g (Function.update L i b) - g L ≤ b - L i := by
  have hηlim : Tendsto (fun n => (d : ℝ) * η n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (d : ℝ))).mul herror
  have hmod (n : ℕ) (x y : Fin d → ℝ) :
      F n x ≤ F n y + ((d : ℝ≥0) : ℝ) * dist x y + (d : ℝ) * η n := by
    have hh := abs_sub_le_dist_of_coordinate_increments (F n) (η n) (hinc n) x y
    simp only [Fintype.card_fin] at hh
    have hh' : F n x - F n y ≤ (d : ℝ) * dist x y + (d : ℝ) * η n :=
      (le_abs_self _).trans hh
    simpa only [NNReal.coe_natCast] using (by linarith :
      F n x ≤ F n y + (d : ℝ) * dist x y + (d : ℝ) * η n)
  obtain ⟨g, φ, hφ, hglip, hgB, hlim⟩ :=
    Submission.Lib.BR3DepthProfiles.exists_approximate_profile_limit
      (0 : Fin d → ℝ) (d : ℝ≥0) F (fun n => (d : ℝ) * η n) (d : ℝ) B
      (fun n => mul_nonneg (Nat.cast_nonneg d) (hη n))
      (fun n => by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hsmall n) (Nat.cast_nonneg d))
      hηlim hmod hB
  refine ⟨g, φ, hφ, hglip, hgB, hlim, ?_⟩
  intro L i b hb
  have hpoint (x : Fin d → ℝ) :
      Tendsto (fun n => F (φ n) x) atTop (𝓝 (g x)) :=
    hlim.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ x)
  have hdiff := (hpoint (Function.update L i b)).sub (hpoint L)
  have hfinite (n : ℕ) := hinc (φ n) L i b hb
  constructor
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds hdiff
      (Eventually.of_forall fun n => (hfinite n).1)
  · exact le_of_tendsto_of_tendsto hdiff
      (by simpa only [add_zero, Function.comp_def] using
        (tendsto_const_nhds (x := b - L i)).add (herror.comp hφ.tendsto_atTop))
      (Eventually.of_forall fun n => (hfinite n).2)

end Compactness

section Sequence

variable {Ω I J : ℕ → Type*}
  [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
  [∀ n, Fintype (I n)] [∀ n, MeasurableSpace (I n)] [∀ n, MeasurableSingletonClass (I n)]
  [∀ n, Fintype (J n)] [∀ n, MeasurableSpace (J n)] [∀ n, MeasurableSingletonClass (J n)]

/-- Actual finite data-grid profiles have one locally uniform limit.
The sample, particle, and label alphabets may vary with precision. -/
theorem exists_finiteDataDepthProfile_limit
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (particle : (n : ℕ) → Ω n → I n) (Z : (n : ℕ) → Ω n → J n)
    {d : ℕ} (data : (n : ℕ) → Ω n → Fin d → ℝ)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hsmall : ∀ n, Real.log 2 / Real.log (1 / ρ n) ≤ 1)
    (herror : Tendsto (fun n => Real.log 2 / Real.log (1 / ρ n)) atTop (𝓝 0))
    (B : ℝ)
    (hB : ∀ n, |finiteDataDepthProfile (μ n) (particle n) (Z n) (ρ n) (data n) 0| ≤ B) :
    ∃ g : (Fin d → ℝ) → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      LipschitzWith (d : ℝ≥0) g ∧ |g 0| ≤ B ∧
      TendstoLocallyUniformly
        (fun n => finiteDataDepthProfile (μ (φ n)) (particle (φ n)) (Z (φ n))
          (ρ (φ n)) (data (φ n))) g atTop ∧
      ∀ L i b, L i ≤ b →
        0 ≤ g (Function.update L i b) - g L ∧
          g (Function.update L i b) - g L ≤ b - L i := by
  apply exists_coordinate_capacity_profile_limit _
    (fun n => Real.log 2 / Real.log (1 / ρ n)) _ hsmall herror B _ hB
  · intro n
    exact div_nonneg (Real.log_nonneg (by norm_num))
      (Real.log_pos ((one_lt_div (hρ n)).mpr (hρ1 n))).le
  · intro n L i b hb
    exact finiteDataDepthProfile_coordinate_increment (μ n) (particle n) (Z n)
      (hρ n) (hρ1 n) L i hb (data n)

/-- The same compactness keeps the full label information in the profile. -/
theorem exists_finiteObservationDepthProfile_limit
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (particle : (n : ℕ) → Ω n → I n) (Z : (n : ℕ) → Ω n → J n)
    {d : ℕ} (data : (n : ℕ) → Ω n → Fin d → ℝ)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hsmall : ∀ n, Real.log 2 / Real.log (1 / ρ n) ≤ 1)
    (herror : Tendsto (fun n => Real.log 2 / Real.log (1 / ρ n)) atTop (𝓝 0))
    (B : ℝ)
    (hB : ∀ n, |finiteObservationDepthProfile (μ n) (particle n) (Z n)
      (ρ n) (data n) 0| ≤ B) :
    ∃ g : (Fin d → ℝ) → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      LipschitzWith (d : ℝ≥0) g ∧ |g 0| ≤ B ∧
      TendstoLocallyUniformly
        (fun n => finiteObservationDepthProfile (μ (φ n)) (particle (φ n)) (Z (φ n))
          (ρ (φ n)) (data (φ n))) g atTop ∧
      ∀ L i b, L i ≤ b →
        0 ≤ g (Function.update L i b) - g L ∧
          g (Function.update L i b) - g L ≤ b - L i := by
  apply exists_coordinate_capacity_profile_limit _
    (fun n => Real.log 2 / Real.log (1 / ρ n)) _ hsmall herror B _ hB
  · intro n
    exact div_nonneg (Real.log_nonneg (by norm_num))
      (Real.log_pos ((one_lt_div (hρ n)).mpr (hρ1 n))).le
  · intro n L i b hb
    exact finiteObservationDepthProfile_coordinate_increment (μ n) (particle n) (Z n)
      (hρ n) (hρ1 n) L i hb (data n)

end Sequence

end Submission.Obl.br3_selected_profile_affine_block_laws
