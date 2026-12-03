/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshNormalGrowth.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AngularNormalGrowth
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshAngularResidual

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}
  (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)

/-- Normal uncertainty on the actual whole mesh law, over the original
particle and an original binary time prefix. -/
noncomputable def normalUncertainty (j : I) (N : ℕ) (d : ℝ) : ℝ :=
  Obs.condEnt M.p
    (fun ω => Submission.Obl.br3_fixed_shape_cap_standardization.gridIndex (16 * ρ ^ d)
      (((M.observation j).obs.r) ((M.observation j).obs.label ω)))
    (fun ω => ((M.source ω).1, dyadicTimeCell N (c (M.source ω).2))) / Real.log (1 / ρ)

theorem constantTable_normalUncertainty (j : I) (N : ℕ)
    (hpj : PrefixBelow N (stages j)) (d : ℝ) :
    anisoAngularEntropy (M.constantTable j) N d / Real.log (1 / ρ) =
      M.normalUncertainty j N d := by
  classical
  rw [constantTable, ApertureObservation.toConstantTable_anisoAngularEntropy]
  unfold normalUncertainty
  apply congrArg (fun x : ℝ => x / Real.log (1 / ρ))
  apply obs_condEnt_congr_positive_partitions M.nonneg
  · intro _ _ _ _
    rfl
  · intro ω ω' hω hω'
    dsimp only
    rw [M.clock j ω hω, M.clock j ω' hω', dyadicTimeCell_stage hpj, dyadicTimeCell_stage hpj]

end FiniteApertureMesh

namespace DyadicShapeTimeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  (R : DyadicShapeTimeLimits S)

/-- A strict improvement at aspect zero gives positive normal-child
entropy on the SAME selected mesh laws, at every positive earlier clock.
No entropy convergence or positive-growth certificate is an input. -/
theorem normal_growth_dyadic_eventually (hγ : 0 < γ) (hγ1 : γ < 1)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    {δ : ℝ} (Hbetter : FiniteBound γ (β - δ) 0)
    (q : DyadicTimeIndex) {r : ℝ} (hr : 0 < r) (hrt : r < dyadicIndexTime q)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l in atTop,
      δ * (dyadicIndexTime q - r) / 2 - ε ≤
        (S.mesh (R.shape.index l)).normalUncertainty
          (dyadicObservationIndex q (R.shape.index l))
          (dyadicTimeLevel (F.seq.ρ (S.index (R.shape.index l))) r)
          (((S.mesh (R.shape.index l)).observation
            (dyadicObservationIndex q (R.shape.index l))).a -
           ((S.mesh (R.shape.index l)).observation
            (dyadicObservationIndex q (R.shape.index l))).b) := by
  let M := fun l => S.mesh (R.shape.index l)
  let i := fun l => dyadicObservationIndex q (R.shape.index l)
  let ρ := fun l => F.seq.ρ (S.index (R.shape.index l))
  let T := fun l => stageDuration (ρ l)
    (roundedClockStages (ρ l) (dyadicMenuTime (R.shape.index l)) (i l))
  let N := fun l => dyadicTimeLevel (ρ l) r
  have hρ (l : ℕ) : 0 < ρ l := F.seq.precision_pos (S.index (R.shape.index l))
  have hρ1 (l : ℕ) : ρ l < 1 := F.seq.precision_lt_one (S.index (R.shape.index l))
  have hρlim : Tendsto ρ atTop (𝓝 0) :=
    (F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp R.shape.index_strict.tendsto_atTop
  have hT : Tendsto T atTop (𝓝 (dyadicIndexTime q)) :=
    (S.duration_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop
  have hR : Tendsto (fun l => dyadicTimeDepth (ρ l) (N l)) atTop (𝓝 r) :=
    dyadicTimeDepth_level_tendsto hρ hρ1 hρlim hr.le
  have hU := hT.sub hR
  have hprefix : ∀ᶠ l in atTop, PrefixBelow (N l)
      (roundedClockStages (ρ l) (dyadicMenuTime (R.shape.index l)) (i l)) := by
    filter_upwards [hU.eventually (lt_mem_nhds (sub_pos.mpr hrt))] with l hl
    apply prefixBelow_of_depth_le (hρ l) (hρ1 l)
    change dyadicTimeDepth (ρ l) (N l) ≤ T l
    linarith only [hl]
  have hlevel := S.level_tendsto.comp R.shape.index_strict.tendsto_atTop
  have hscore : Tendsto (fun l => ((M l).constantTable (i l)).score) atTop
      (𝓝 (F.τ + β * dyadicIndexTime q)) := by
    simp_rw [FiniteApertureMesh.constantTable_score]
    exact (S.score_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop
  have hdef : Tendsto (fun l => ((M l).constantTable (i l)).level + β * T l -
      ((M l).constantTable (i l)).score) atTop (𝓝 0) := by
    simpa only [FiniteApertureMesh.constantTable_level, Function.comp_def, sub_self] using!
      (hlevel.add (hT.const_mul β)).sub hscore
  have hh := normal_increment_eventually_ge (K := 1 + m) hγ hγ1 hr (sub_pos.mpr hrt)
    Hbase Hbetter ρ T (fun l => 1 + F.seq.a (S.index (R.shape.index l)))
    (fun l => ((M l).observation (i l)).b) (fun l => ((M l).observation (i l)).a) N
    (fun l => (M l).constantTable (i l)) hρ hρlim hR hU
    (fun l => ⟨((M l).observation (i l)).bounds.1, ((M l).observation (i l)).bounds.2.1,
      ((M l).observation (i l)).bounds.2.2,
      by linarith only [F.seq.aspect_le (S.index (R.shape.index l))]⟩)
    (fun l => ((M l).observation (i l)).obs.norm) hdef ε hε
  filter_upwards [hh, hprefix] with l hl hp
  exact ((M l).constantTable_normalUncertainty (i l) (N l) hp _ ) ▸ hl

end DyadicShapeTimeLimits

end Submission.Obl.br3_selected_profile_affine_block_laws
