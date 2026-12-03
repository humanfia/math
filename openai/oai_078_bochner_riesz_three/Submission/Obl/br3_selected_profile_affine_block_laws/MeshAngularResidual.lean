/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshAngularResidual.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshAngularPrediction
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshPrediction
import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicMinimality

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh

namespace ApertureObservation

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {ρ t L : ℝ}
  {p : Ω → ℝ} {particle : Ω → Fin n} {V A : Fin n → ℂ}

theorem toConstantTable_anisoAngularEntropy (F : ApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {γ h b a : ℝ}
    (hb : ∀ j, F.b j = b) (ha : ∀ j, F.a j = a)
    (hcap : CapMassBound ρ γ L (fiberMass p particle) V A h) (N : ℕ) (d : ℝ) :
    anisoAngularEntropy (F.toConstantTable hp hp1 hb ha hcap) N d =
      Obs.condEnt p
        (fun ω => Submission.Obl.br3_fixed_shape_cap_standardization.gridIndex (16 * ρ ^ d) (F.r (F.label ω)))
        (fun ω => (particle ω, dyadicTimeCell N (F.c (F.label ω)))) := by
  classical
  change Obs.condEnt (Obs.push p (fun ω => (particle ω, F.label ω)))
    (fun q => Submission.Obl.br3_fixed_shape_cap_standardization.gridIndex (16 * ρ ^ d) (F.r q.2))
    (fun q => (q.1, dyadicTimeCell N (F.c q.2))) = _
  rw [Obs.condEnt_push]

end ApertureObservation

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}
  (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)

theorem constantTable_anisoAngularEntropy (i j : I) (N : ℕ) (hi : stages i = some N)
    (hpj : PrefixBelow N (stages j)) (d : ℝ) :
    anisoAngularEntropy (M.constantTable j) N d / Real.log (1 / ρ) = M.angularPredictionEntropy i j d := by
  classical
  rw [constantTable, ApertureObservation.toConstantTable_anisoAngularEntropy]
  unfold angularPredictionEntropy
  simp only [hi, Option.getD_some]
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

/-- Endpoint angular prediction on the actual first particle/time base
supplies the precise residual-aspect lower bound on the same laws. -/
theorem residual_aspect_ge_of_angular_prediction (hγ : 0 < γ) (hγ1 : γ < 1)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    {q t : DyadicTimeIndex} (hqt : dyadicIndexTime q < dyadicIndexTime t)
    {d : ℝ} (hd : 0 ≤ d) (hdt : d < R.shape.a t - R.shape.b t)
    (hangle : Tendsto (fun l => (S.mesh (R.shape.index l)).angularPredictionEntropy
      (dyadicObservationIndex q (R.shape.index l)) (dyadicObservationIndex t (R.shape.index l)) d)
      atTop (𝓝 0)) :
    m * (dyadicIndexTime t - dyadicIndexTime q) ≤ R.shape.a t - R.shape.b t - d := by
  have hordered := R.shape.index_strict.tendsto_atTop.eventually (S.eventually_dyadic_stages_lt hqt)
  have hasp := (R.shape.a_tendsto t).sub (R.shape.b_tendsto t)
  have hdaspect := (hasp.eventually (lt_mem_nhds hdt)).mono fun l hl => hl.le
  obtain ⟨offset, hoffset⟩ := eventually_atTop.mp (hordered.and hdaspect)
  let shift := fun l : ℕ => l + offset
  have hshift : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h offset
  let idx := fun l => R.shape.index (shift l)
  have hidx : StrictMono idx := R.shape.index_strict.comp hshift
  let M := fun l => S.mesh (idx l)
  let i := fun l => dyadicObservationIndex q (idx l)
  let j := fun l => dyadicObservationIndex t (idx l)
  let ρ := fun l => F.seq.ρ (S.index (idx l))
  let N := fun l => (roundedClockStages (ρ l) (dyadicMenuTime (idx l)) (i l)).getD 0
  let T := fun l => stageDuration (ρ l) (roundedClockStages (ρ l) (dyadicMenuTime (idx l)) (j l))
  have htail (l : ℕ) := hoffset (shift l) (by dsimp [shift]; omega)
  have hi (l : ℕ) : roundedClockStages (ρ l) (dyadicMenuTime (idx l)) (i l) = some (N l) := by
    obtain ⟨v, hv⟩ := (htail l).1.left_is_some
    change roundedClockStages (ρ l) (dyadicMenuTime (idx l)) (i l) = some v at hv
    simp only [N, hv, Option.getD_some]
  have hpj (l : ℕ) : PrefixBelow (N l)
      (roundedClockStages (ρ l) (dyadicMenuTime (idx l)) (j l)) := by
    have hh := (htail l).1
    rw [hi l] at hh
    exact hh.prefix
  have hρlim : Tendsto ρ atTop (𝓝 0) :=
    (F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp hidx.tendsto_atTop
  have hqdur := (S.duration_at_dyadic_tendsto q).comp hidx.tendsto_atTop
  have htdur := (S.duration_at_dyadic_tendsto t).comp hidx.tendsto_atTop
  have hR : Tendsto (fun l => dyadicTimeDepth (ρ l) (N l)) atTop (𝓝 (dyadicIndexTime q)) := by
    apply hqdur.congr'
    apply Eventually.of_forall
    intro l
    change stageDuration (ρ l) (roundedClockStages (ρ l) (dyadicMenuTime (idx l)) (i l)) = _
    rw [hi l]
    rfl
  have hlevel := S.level_tendsto.comp hidx.tendsto_atTop
  have hscore := (S.score_at_dyadic_tendsto t).comp hidx.tendsto_atTop
  have hdef : Tendsto (fun l => ((M l).constantTable (j l)).level + β * T l -
      ((M l).constantTable (j l)).score) atTop (𝓝 0) := by
    simp_rw [FiniteApertureMesh.constantTable_level, FiniteApertureMesh.constantTable_score]
    simpa only [Function.comp_def, sub_self] using! (hlevel.add (htdur.const_mul β)).sub hscore
  have hangle' : Tendsto (fun l => anisoAngularEntropy ((M l).constantTable (j l)) (N l) d /
      Real.log (1 / ρ l)) atTop (𝓝 0) := by
    apply (hangle.comp hshift.tendsto_atTop).congr'
    exact Eventually.of_forall fun l =>
      ((M l).constantTable_anisoAngularEntropy (i l) (j l) (N l) (hi l) (hpj l) d).symm
  exact anisotropic_residual_aspect_ge (K := 1 + m) hγ hγ1 (dyadicIndexTime_mem q).1
    (sub_pos.mpr hqt) Hbase Hbelow ρ T
    (fun l => 1 + F.seq.a (S.index (idx l)))
    (fun l => ((M l).observation (j l)).b) (fun l => ((M l).observation (j l)).a)
    (fun _ => d) N (fun l => (M l).constantTable (j l))
    (fun l => F.seq.precision_pos (S.index (idx l))) hρlim hR (htdur.sub hR)
    ((hasp.comp hshift.tendsto_atTop).sub_const d)
    (fun l => ⟨((M l).observation (j l)).bounds.1, hd, (htail l).2,
      ((M l).observation (j l)).bounds.2.2, by linarith only [F.seq.aspect_le (S.index (idx l))]⟩)
    (fun l => ((M l).observation (j l)).obs.norm) hdef hangle'

end DyadicShapeTimeLimits

end Submission.Obl.br3_selected_profile_affine_block_laws
