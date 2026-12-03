/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshTimeEntropy.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshTimeEntropy.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshTimeLimits
import Submission.Obl.br3_selected_profile_affine_block_laws.EntropyBridge
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsCongruence
import Submission.Obl.br3_isotropic_uniform_rate_gap.Star

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh

/-- At an actual binary depth, upward rounding recovers precisely the
same integer level as the clock used in the finite mesh construction. -/
theorem parameterDepthLevel_dyadicTimeDepth {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (N : ℕ) :
    parameterDepthLevel ρ (dyadicTimeDepth ρ N) = N := by
  have hℓ : Real.log (1 / ρ) ≠ 0 := (Real.log_pos ((one_lt_div hρ).mpr hρ1)).ne'
  have htwo : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  unfold parameterDepthLevel dyadicTimeDepth
  have hh : (N : ℝ) * Real.log 2 / Real.log (1 / ρ) *
      (Real.log (1 / ρ) / Real.log 2) = N := by field_simp
  rw [hh]
  exact Nat.ceil_natCast N

theorem scalarDepthBin_dyadicTimeDepth {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (N : ℕ) (x : ℝ) :
    scalarDepthBin ρ (dyadicTimeDepth ρ N) x = dyadicTimeCell N x := by
  simp only [scalarDepthBin, parameterDepthLevel_dyadicTimeDepth hρ hρ1,
    dyadicTimeCell, mul_comm]

theorem finiteGridTag_scalar_eq_iff {Ω : Type*} [Fintype Ω]
    (f : Ω → ℤ) (ω ω' : Ω) :
    finiteGridTag (fun v (_ : Fin 1) => f v) ω =
      finiteGridTag (fun v (_ : Fin 1) => f v) ω' ↔ f ω = f ω' := by
  constructor
  · intro h
    exact congrFun (congrArg Subtype.val h) 0
  · intro h
    apply Subtype.ext
    funext _
    exact h

theorem obs_condEnt_congr_support {Ω A B : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B] {p : Ω → ℝ} (X X' : Ω → A) (Y : Ω → B)
    (h : ∀ ω, p ω ≠ 0 → X ω = X' ω) :
    Obs.condEnt p X Y = Obs.condEnt p X' Y := by
  unfold Obs.condEnt
  rw [Obs.ent_congr_support (fun ω => (X ω, Y ω))
    (fun ω => (X' ω, Y ω)) (fun ω hω => Prod.ext (h ω hω) rfl)]

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}
  (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)

noncomputable def prefixTimeEntropy (N : ℕ) : ℝ :=
  Obs.condEnt M.p (fun ω => dyadicTimeCell N (c (M.source ω).2))
    (fun ω => (M.source ω).1) / Real.log (1 / ρ)

noncomputable def observationTimeEntropy (i : I) : ℝ :=
  Obs.condEnt M.p (fun ω => (M.observation i).obs.c ((M.observation i).obs.label ω))
    (fun ω => (M.source ω).1) / Real.log (1 / ρ)

theorem timeProfile_scalar (v : ℝ) :
    M.timeProfile v = Obs.condEnt M.p (fun ω => scalarDepthBin ρ v (c (M.source ω).2))
      (fun ω => (M.source ω).1) / Real.log (1 / ρ) := by
  classical
  letI := tableMeasure_probability M.p M.nonneg M.prob
  unfold timeProfile sampleMeasure
  rw [finiteTimeProfile_eq_conditional, conditional_tableMeasure_eq_obs M.p M.nonneg M.prob]
  apply congrArg (fun x : ℝ => x / Real.log (1 / ρ))
  exact Obs.condEnt_congr M.p _ _ _ _
    (fun ω ω' => finiteGridTag_scalar_eq_iff _ ω' ω) (fun _ _ => Iff.rfl)

theorem timeProfile_dyadicTimeDepth (hρ : 0 < ρ) (hρ1 : ρ < 1) (N : ℕ) :
    M.timeProfile (dyadicTimeDepth ρ N) = M.prefixTimeEntropy N := by
  classical
  rw [M.timeProfile_scalar]
  simp only [scalarDepthBin_dyadicTimeDepth hρ hρ1, prefixTimeEntropy]

theorem observationTimeEntropy_some (i : I) {N : ℕ} (hi : stages i = some N) :
    M.observationTimeEntropy i = M.prefixTimeEntropy N := by
  classical
  unfold observationTimeEntropy prefixTimeEntropy
  apply congrArg (fun x : ℝ => x / Real.log (1 / ρ))
  calc
    _ = Obs.condEnt M.p (fun ω => dyadicTimeRep N (c (M.source ω).2))
        (fun ω => (M.source ω).1) := by
      apply obs_condEnt_congr_support
      intro ω hω
      have hh := M.clock i ω (lt_of_le_of_ne (M.nonneg ω) (Ne.symm hω))
      simpa only [hi, stageTime] using hh
    _ = _ := by
      apply Obs.condEnt_congr
      · intro ω ω'
        simp only [dyadicTimeRep, div_left_inj' (by positivity : (2 : ℝ) ^ N ≠ 0),
          Int.cast_inj]
      · intro _ _
        rfl

theorem observationTimeEntropy_eq_timeProfile_some (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (i : I) {N : ℕ} (hi : stages i = some N) :
    M.observationTimeEntropy i = M.timeProfile (stageDuration ρ (stages i)) := by
  rw [hi]
  exact (M.observationTimeEntropy_some i hi).trans (M.timeProfile_dyadicTimeDepth hρ hρ1 N).symm

theorem observationTimeEntropy_eq_timeProfile_none (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hsep : ∀ j k, c j ≠ c k → ρ ≤ |c j - c k|)
    (i : I) (hi : stages i = none) :
    M.observationTimeEntropy i = M.timeProfile (stageDuration ρ (stages i)) := by
  classical
  have hp : ρ⁻¹ ≤ (2 : ℝ) ^ parameterDepthLevel ρ 1 := by
    simpa only [neg_mul, neg_one_mul, Real.rpow_neg_one] using
      (parameterDepthLevel_precision_comparison hρ hρ1.le (by norm_num : (0 : ℝ) ≤ 1)).1
  have hwidth : dyadicTimeWidth (parameterDepthLevel ρ 1) ≤ ρ := by
    rw [dyadicTimeWidth, ← one_div]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ parameterDepthLevel ρ 1)).mpr
    have hh := (div_le_iff₀ hρ).mp (show 1 / ρ ≤ (2 : ℝ) ^ parameterDepthLevel ρ 1 by
      simpa only [one_div] using hp)
    nlinarith only [hh]
  have hpart (j k : Fin m) : scalarDepthBin ρ 1 (c j) = scalarDepthBin ρ 1 (c k) ↔ c j = c k := by
    constructor
    · intro h
      by_contra hne
      have he : dyadicTimeCell (parameterDepthLevel ρ 1) (c j) =
          dyadicTimeCell (parameterDepthLevel ρ 1) (c k) := by
        simpa only [scalarDepthBin, dyadicTimeCell, mul_comm] using h
      exact not_lt_of_ge ((hsep j k hne).trans' hwidth) (dyadicTimeCell_eq_bounds he)
    · intro h
      rw [h]
  rw [hi]
  change M.observationTimeEntropy i = M.timeProfile 1
  rw [M.timeProfile_scalar]
  unfold observationTimeEntropy
  apply congrArg (fun x : ℝ => x / Real.log (1 / ρ))
  calc
    _ = Obs.condEnt M.p (fun ω => c (M.source ω).2) (fun ω => (M.source ω).1) := by
      apply obs_condEnt_congr_support
      intro ω hω
      have hh := M.clock i ω (lt_of_le_of_ne (M.nonneg ω) (Ne.symm hω))
      simpa only [hi, stageTime] using hh
    _ = _ := Obs.condEnt_congr M.p _ _ _ _
      (fun ω ω' => (hpart (M.source ω').2 (M.source ω).2).symm) (fun _ _ => Iff.rfl)

theorem observationTimeEntropy_eq_timeProfile (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hsep : ∀ j k, c j ≠ c k → ρ ≤ |c j - c k|) (i : I) :
    M.observationTimeEntropy i = M.timeProfile (stageDuration ρ (stages i)) := by
  cases hi : stages i with
  | none => simpa only [hi] using M.observationTimeEntropy_eq_timeProfile_none hρ hρ1 hsep i hi
  | some N => simpa only [hi] using M.observationTimeEntropy_eq_timeProfile_some hρ hρ1 i hi

end FiniteApertureMesh

namespace DyadicShapeTimeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  (R : DyadicShapeTimeLimits S)

theorem observationTimeEntropy_tendsto (q : DyadicTimeIndex) :
    Tendsto (fun n => (S.mesh (R.shape.index n)).observationTimeEntropy
      (dyadicObservationIndex q (R.shape.index n))) atTop (𝓝 (R.time (dyadicIndexTime q))) := by
  have hd := (S.duration_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop
  have hh := R.time_tendsto.tendsto_comp R.time_lipschitz.continuous.continuousAt hd
  apply hh.congr'
  exact Eventually.of_forall fun n =>
    ((S.mesh (R.shape.index n)).observationTimeEntropy_eq_timeProfile
      (F.seq.precision_pos (S.index (R.shape.index n)))
      (F.seq.precision_lt_one (S.index (R.shape.index n)))
      (F.seq.data (S.index (R.shape.index n))).sep
      (dyadicObservationIndex q (R.shape.index n))).symm

end DyadicShapeTimeLimits

end Submission.Obl.br3_selected_profile_affine_block_laws
