/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/TimeProfile.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/TimeProfile.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/TimeProfile.lean.
Relocated into o080; original provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DataCompactness
import Submission.Obl.br3_selected_profile_affine_block_laws.DataBounds
import Submission.Obl.br3_selected_profile_affine_block_laws.MixedDataProfiles
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open MeasureTheory Filter Topology
open Submission.Lib.BR3PacketFinite.Information
open scoped NNReal

/-- The conditional time-prefix entropy, in normalized information units. -/
noncomputable def finiteTimeProfile {Ω I : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSpace I]
    (μ : Measure Ω) (particle : Ω → I) (ρ : ℝ) (time : Ω → ℝ) (v : ℝ) : ℝ :=
  finiteDataDepthProfile μ id particle ρ (fun ω (_ : Fin 1) => time ω) (fun _ => v)

section FiniteLaw

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

lemma finiteTimeProfile_eq_conditional (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (ρ : ℝ) (time : Ω → ℝ) (v : ℝ) :
    finiteTimeProfile μ particle ρ time v =
      conditional μ (finiteGridTag (fun ω (_ : Fin 1) => scalarDepthBin ρ v (time ω)))
        particle / Real.log (1 / ρ) := by
  unfold finiteTimeProfile finiteDataDepthProfile gridInformation
  rw [information_symm μ Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete,
    information_eq_conditional]
  have hz := conditional_eq_zero_of_ae_recovery μ
    (finiteGridTag (dataDepthGrid ρ (fun _ : Fin 1 => v) (fun ω _ => time ω)))
    (fun ω => (id ω, particle ω)) Measurable.of_discrete
    (fun q => finiteGridTag (dataDepthGrid ρ (fun _ : Fin 1 => v) (fun ω _ => time ω)) q.1)
    (Filter.Eventually.of_forall fun _ => rfl)
  rw [hz, sub_zero]
  rfl

lemma finiteTimeProfile_increment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hab : a ≤ b) (time : Ω → ℝ) :
    0 ≤ finiteTimeProfile μ particle ρ time b - finiteTimeProfile μ particle ρ time a ∧
      finiteTimeProfile μ particle ρ time b - finiteTimeProfile μ particle ρ time a ≤
        b - a + Real.log 2 / Real.log (1 / ρ) := by
  have hu : Function.update (fun _ : Fin 1 => a) 0 b = (fun _ => b) := by
    funext i
    fin_cases i
    simp
  have hh := finiteDataDepthProfile_coordinate_increment μ id particle hρ hρ1
    (fun _ : Fin 1 => a) 0 hab (fun ω (_ : Fin 1) => time ω)
  rw [hu] at hh
  exact hh

/-- The time-profile increment is exactly the entropy of the fine prefix
conditional on the particle and the old prefix, on the same law. -/
lemma finiteTimeProfile_increment_eq_conditional (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hab : a ≤ b) (time : Ω → ℝ) :
    finiteTimeProfile μ particle ρ time b - finiteTimeProfile μ particle ρ time a =
      conditional μ (finiteGridTag (fun ω (_ : Fin 1) => scalarDepthBin ρ b (time ω)))
        (fun ω => (finiteGridTag (fun v (_ : Fin 1) => scalarDepthBin ρ a (time v)) ω,
          particle ω)) / Real.log (1 / ρ) := by
  let f := dataDepthGrid ρ (fun _ : Fin 1 => b) (fun ω _ => time ω)
  let g := dataDepthGrid ρ (fun _ : Fin 1 => a) (fun ω _ => time ω)
  have hrec : Function.FactorsThrough (finiteGridTag g) (finiteGridTag f) :=
    dataDepthGrid_monotone_factors hρ hρ1 (fun _ => a) (fun _ => b) (fun _ => hab)
      (fun ω (_ : Fin 1) => time ω)
  have hh := information_increment_of_coarsening μ id (finiteGridTag f) (finiteGridTag g) particle hrec
  have hi : information μ id (finiteGridTag f) (fun ω => (finiteGridTag g ω, particle ω)) =
      conditional μ (finiteGridTag f) (fun ω => (finiteGridTag g ω, particle ω)) := by
    rw [information_symm μ Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete,
      information_eq_conditional]
    have hz := conditional_eq_zero_of_ae_recovery μ (finiteGridTag f)
      (fun ω => (id ω, finiteGridTag g ω, particle ω)) Measurable.of_discrete
      (fun q => finiteGridTag f q.1) (Filter.Eventually.of_forall fun _ => rfl)
    rw [hz, sub_zero]
  change information μ id (finiteGridTag f) particle / Real.log (1 / ρ) -
      information μ id (finiteGridTag g) particle / Real.log (1 / ρ) =
      conditional μ (finiteGridTag f) (fun ω => (finiteGridTag g ω, particle ω)) / Real.log (1 / ρ)
  rw [← sub_div, hh, hi]

lemma finiteTimeProfile_modulus (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (time : Ω → ℝ) (a b : ℝ) :
    |finiteTimeProfile μ particle ρ time a - finiteTimeProfile μ particle ρ time b| ≤
      dist a b + Real.log 2 / Real.log (1 / ρ) := by
  simpa only [finiteTimeProfile, Nat.cast_one, one_mul, dist_pi_const] using
    finiteDataDepthProfile_modulus μ id particle hρ hρ1
      (fun ω (_ : Fin 1) => time ω) (fun _ => a) (fun _ => b)

lemma finiteTimeProfile_zero_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (time : Ω → ℝ)
    (htime : ∀ ω, |time ω| ≤ 1) :
    0 ≤ finiteTimeProfile μ particle ρ time 0 ∧
      finiteTimeProfile μ particle ρ time 0 ≤ Real.log 3 / Real.log (1 / ρ) := by
  have hh := finiteDataDepthProfile_zero_bounds μ id particle hρ hρ1
    (fun ω (_ : Fin 1) => time ω) 1
    (Filter.Eventually.of_forall fun ω _ => by simpa only [Nat.cast_one] using htime ω)
  rw [show (0 : Fin 1 → ℝ) = (fun _ => 0) by rfl] at hh
  simpa [finiteTimeProfile] using hh

end FiniteLaw

section Sequence

variable {Ω I : ℕ → Type*}
  [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
  [∀ n, Fintype (I n)] [∀ n, MeasurableSpace (I n)] [∀ n, MeasurableSingletonClass (I n)]

/-- The actual conditional time-prefix profiles have a common Lipschitz,
monotone limit anchored at zero, without an entropy bound on the particle. -/
theorem exists_finiteTimeProfile_limit
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (particle : (n : ℕ) → Ω n → I n) (time : (n : ℕ) → Ω n → ℝ)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hℓ : ∀ n, 1 ≤ Real.log (1 / ρ n)) (hlim : Tendsto ρ atTop (𝓝 0))
    (htime : ∀ n ω, |time n ω| ≤ 1) :
    ∃ S : ℝ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ LipschitzWith 1 S ∧ S 0 = 0 ∧
      Monotone S ∧ TendstoLocallyUniformly
        (fun n => finiteTimeProfile (μ (φ n)) (particle (φ n)) (ρ (φ n)) (time (φ n))) S atTop := by
  let F (n : ℕ) := finiteTimeProfile (μ n) (particle n) (ρ n) (time n)
  let e (n : ℕ) := Real.log 2 / Real.log (1 / ρ n)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hℓlim := Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim
  have he (n : ℕ) : 0 ≤ e n := div_nonneg hlog2 (by linarith [hℓ n])
  have heA (n : ℕ) : e n ≤ Real.log 2 := by
    exact (div_le_iff₀ (by linarith [hℓ n])).mpr (le_mul_of_one_le_right hlog2 (hℓ n))
  have heB (n : ℕ) : |F n 0| ≤ Real.log 3 := by
    have hh := finiteTimeProfile_zero_bounds (μ n) (particle n) (hρ n) (hρ1 n) (time n) (htime n)
    rw [abs_of_nonneg hh.1]
    exact hh.2.trans ((div_le_iff₀ (by linarith [hℓ n])).mpr
      (le_mul_of_one_le_right hlog3 (hℓ n)))
  have hmod (n : ℕ) (a b : ℝ) : F n a ≤ F n b + ((1 : ℝ≥0) : ℝ) * dist a b + e n := by
    have hh := finiteTimeProfile_modulus (μ n) (particle n) (hρ n) (hρ1 n) (time n) a b
    have hu := le_abs_self (F n a - F n b)
    change F n a ≤ F n b + 1 * dist a b + e n
    change |F n a - F n b| ≤ dist a b + e n at hh
    linarith
  obtain ⟨S, φ, hφ, hSlip, _, hconv⟩ :=
    Submission.Lib.BR3DepthProfiles.exists_approximate_profile_limit (0 : ℝ) 1 F e
      (Real.log 2) (Real.log 3) he heA (hℓlim.const_div_atTop (Real.log 2)) hmod heB
  have hpoint (a : ℝ) : Tendsto (fun n => F (φ n) a) atTop (𝓝 (S a)) :=
    hconv.tendstoLocallyUniformlyOn.tendsto_at (a := a) (Set.mem_univ a)
  have hzero : Tendsto (fun n => F n 0) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hℓlim.const_div_atTop (Real.log 3))
    · intro n
      exact (finiteTimeProfile_zero_bounds (μ n) (particle n) (hρ n) (hρ1 n) (time n) (htime n)).1
    · intro n
      exact (finiteTimeProfile_zero_bounds (μ n) (particle n) (hρ n) (hρ1 n) (time n) (htime n)).2
  refine ⟨S, φ, hφ, hSlip, tendsto_nhds_unique (hpoint 0) (hzero.comp hφ.tendsto_atTop), ?_, hconv⟩
  intro a b hab
  exact le_of_tendsto_of_tendsto (hpoint a) (hpoint b) (Eventually.of_forall fun n =>
    sub_nonneg.mp (finiteTimeProfile_increment (μ (φ n)) (particle (φ n))
      (hρ (φ n)) (hρ1 (φ n)) hab (time (φ n))).1)

end Sequence

end Submission.Obl.br3_selected_profile_affine_block_laws
