/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshOriginalLabelPrediction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshOriginalLabelPrediction.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshOriginalNormalPrediction
import Submission.Obl.br3_selected_profile_affine_block_laws.LabelPrefixes

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}
  (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)

theorem time_prefix_factors_on_positive (hρ : 0 < ρ) (hρ1 : ρ < 1) (i : I)
    (ω ω' : M.Ω) (hω : 0 < M.p ω) (hω' : 0 < M.p ω')
    (hlabel : (M.observation i).obs.label ω' = (M.observation i).obs.label ω) :
    scalarDepthBin ρ (stageDuration ρ (stages i)) (c (M.source ω').2) =
      scalarDepthBin ρ (stageDuration ρ (stages i)) (c (M.source ω).2) := by
  have hclock : stageTime (stages i) (c (M.source ω').2) =
      stageTime (stages i) (c (M.source ω).2) := by
    rw [← M.clock i ω' hω', ← M.clock i ω hω, hlabel]
  cases hs : stages i with
  | none =>
    simp only [hs, stageTime] at hclock
    rw [hclock]
  | some N =>
    simp only [hs, stageTime, dyadicTimeRep,
      div_left_inj' (by positivity : (2 : ℝ) ^ N ≠ 0), Int.cast_inj] at hclock
    simp only [hs, stageDuration, scalarDepthBin_dyadicTimeDepth hρ hρ1, hclock]

/-- The raw aperture label already determines the original time prefix.
Consequently the joint time/normal grid has exactly the normal's
conditional entropy, including after all retained law restrictions. -/
theorem matched_label_condEnt_eq_normal (hρ : 0 < ρ) (hρ1 : ρ < 1) (i : I) (aspect : ℝ) :
    Obs.condEnt M.p
      (finiteGridTag (PhysicalProfile.matchedLabelGrid ρ aspect (stageDuration ρ (stages i))
        (fun ω => c (M.source ω).2) M.originalSlope)) (M.observation i).obs.label =
    Obs.condEnt M.p
      (fun ω => scalarDepthBin ρ (aspect * stageDuration ρ (stages i)) (M.originalSlope ω))
      (M.observation i).obs.label := by
  classical
  unfold Obs.condEnt
  apply congrArg (fun H => H - Obs.ent M.p (M.observation i).obs.label)
  apply obs_ent_congr_positive_partitions M.nonneg
  intro ω ω' hω hω'
  constructor
  · intro hh
    have hbase := congrArg Prod.snd hh
    have hgrid := congrArg Prod.fst hh
    have hnormal := congrFun (congrArg Subtype.val hgrid) (1 : Fin 2)
    exact Prod.ext hnormal hbase
  · intro hh
    have hbase := congrArg Prod.snd hh
    have hnormal := congrArg Prod.fst hh
    refine Prod.ext ?_ hbase
    apply Subtype.ext
    funext j
    fin_cases j
    · exact M.time_prefix_factors_on_positive hρ hρ1 i ω ω' hω hω' hbase
    · exact hnormal

end FiniteApertureMesh

namespace ScalarShapePath

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : ScalarShapePath R.shape)

/-- The full actual canonical time/normal prefix is recovered from each
original dyadic aperture label at zero normalized cost on the SAME laws. -/
theorem original_label_prefix_tendsto_zero (hγ : 0 < γ) (hγ1 : γ < 1)
    (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    (hchart : ∀ n i j, 0 < (F.seq.data n).p i j →
      |((F.seq.data n).r j).im| ≤ |((F.seq.data n).r j).re|)
    {K : NNReal} (b : ℝ → ℝ) (hb : LipschitzWith K b)
    (heq : EqOn P.b b (Ioc 0 1))
    (hmatch : ∀ u ∈ Ioc (0 : ℝ) 1, P.a u - P.b u = m * u)
    (q : DyadicTimeIndex) (hq : dyadicIndexTime q < 1) :
    let ρ := fun l => F.seq.ρ (S.index (R.shape.index l))
    let i := fun l => dyadicObservationIndex q (R.shape.index l)
    let v := fun l => stageDuration (ρ l)
      (roundedClockStages (ρ l) (dyadicMenuTime (R.shape.index l)) (i l))
    Tendsto (fun l => Obs.condEnt (S.mesh (R.shape.index l)).p
      (finiteGridTag (PhysicalProfile.matchedLabelGrid (ρ l) m (v l)
        (fun ω => (F.seq.data (S.index (R.shape.index l))).c ((S.mesh (R.shape.index l)).source ω).2)
        (S.mesh (R.shape.index l)).originalSlope))
      ((S.mesh (R.shape.index l)).observation (i l)).obs.label / Real.log (1 / ρ l)) atTop (𝓝 0) := by
  dsimp only
  let ρ := fun l => F.seq.ρ (S.index (R.shape.index l))
  let i := fun l => dyadicObservationIndex q (R.shape.index l)
  let v := fun l => stageDuration (ρ l)
    (roundedClockStages (ρ l) (dyadicMenuTime (R.shape.index l)) (i l))
  have hv : Tendsto v atTop (𝓝 (dyadicIndexTime q)) :=
    (S.duration_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop
  have hh := P.original_normal_prefix_tendsto_zero hγ hγ1 hβ hm Hbase hchart b hb heq hmatch
    q hq (fun l => m * v l) (hv.const_mul m)
  apply hh.congr'
  apply Eventually.of_forall
  intro l
  exact congrArg (fun H => H / Real.log (1 / ρ l))
    ((S.mesh (R.shape.index l)).matched_label_condEnt_eq_normal
      (F.seq.precision_pos _) (F.seq.precision_lt_one _) (i l) m).symm

end ScalarShapePath

end Submission.Obl.br3_selected_profile_affine_block_laws
