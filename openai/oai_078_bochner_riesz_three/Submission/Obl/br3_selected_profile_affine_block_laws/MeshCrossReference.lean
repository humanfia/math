/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshCrossReference.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshCrossTime
import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalReference
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshDependence

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh KernelReference Classical

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}
  (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)

theorem crossTimePair_clock_partition (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (i j : I) (N : ℕ) (hi : stages i = some N) (hpj : PrefixBelow N (stages j)) :
    SamePositivePartition (finiteRecodeLaw M.p)
      (M.crossTimePair hρ hρ1 i j N hi hpj).time
      (fun ω => dyadicTimeCell ((stages i).getD 0)
        (c (M.source ((Fintype.equivFin M.Ω).symm ω)).2)) := by
  intro ω ω' hω hω'
  change (apertureTimeCode (M.constantTable i)
    ((M.observation i).obs.label ((Fintype.equivFin M.Ω).symm ω')) =
    apertureTimeCode (M.constantTable i)
      ((M.observation i).obs.label ((Fintype.equivFin M.Ω).symm ω))) ↔ _
  erw [apertureTimeCode_eq_iff]
  change (M.observation i).obs.c ((M.observation i).obs.label ((Fintype.equivFin M.Ω).symm ω')) =
    (M.observation i).obs.c ((M.observation i).obs.label ((Fintype.equivFin M.Ω).symm ω)) ↔ _
  rw [M.clock i _ hω', M.clock i _ hω, hi]
  simp only [stageTime, Option.getD_some, dyadicTimeRep,
    div_left_inj' (by positivity : (2 : ℝ) ^ N ≠ 0), Int.cast_inj]

/-- Discharge the exact reference hypothesis under every internally
constructed positive angle band. The law is the actual restriction,
with its inverse-mass cost and no independence assertion. -/
theorem crossTimePair_angleConditionalDependence (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (i j : I) (N : ℕ) (hi : stages i = some N) (hpj : PrefixBelow N (stages j))
    (hij : StageLT (stages i) (stages j)) (E ξ : ℝ) :
    (M.crossTimePair hρ hρ1 i j N hi hpj).angleConditionalDependence hρ E ξ (Real.log M.densityBound) := by
  let P := M.crossTimePair hρ hρ1 i j N hi hpj
  let f := (Fintype.equivFin M.Ω).symm
  let p := finiteRecodeLaw M.p
  have hp : ∀ ω, 0 ≤ p ω := finiteRecodeLaw_nonneg M.p M.nonneg
  have hp1 : ∑ ω, p ω = 1 := (finiteRecodeLaw_sum M.p).trans M.prob
  let R := KernelPairReference.pullback (M.reference i j hij) p f (finiteRecodeLaw_push M.p)
    (fun ω hω => hω)
  intro k hk
  let tag := P.angleTag hρ E ξ
  let Q := P.anglePartition hρ E ξ
  have hmass : Submission.Lib.BR3PacketFinite.Information.fiberMass P.p tag (some k) =
      fiberMass p tag (some k) := (transport_fiberMass_eq_information p tag (some k)).symm
  have hk' : 0 < fiberMass p tag (some k) := by rw [← hmass]; exact hk
  have hlaw : Q.law (some k) = Obs.condLaw p tag (some k) :=
    Q.law_eq_condLaw (some k) hk'
  have htime := M.crossTimePair_clock_partition hρ hρ1 i j N hi hpj
  have hh := KernelPairReference.conditioned_information_le R hp hp1 tag (some k) hk' P.time htime
  have hpos : 0 < R.density := lt_of_lt_of_le zero_lt_one (R.toKernelReference.one_le_density hp hp1)
  have hlog : Real.log R.density ≤ Real.log M.densityBound :=
    Real.log_le_log hpos (M.reference_bound i j hij)
  change Submission.Lib.BR3PacketFinite.Information.information
      (Submission.Lib.BR3PacketFinite.Information.tableMeasure (Q.law (some k))) P.left P.right P.T ≤
    Submission.Lib.BR3PacketFinite.Information.conditional
      (Submission.Lib.BR3PacketFinite.Information.tableMeasure (Q.law (some k))) P.time P.T +
      Real.log M.densityBound + Real.log (1 / Submission.Lib.BR3PacketFinite.Information.fiberMass P.p tag (some k))
  rw [information_tableMeasure_eq_obs (Q.law (some k)) (Q.nonneg (some k)) (Q.prob (some k)),
    conditional_tableMeasure_eq_obs (Q.law (some k)) (Q.nonneg (some k)) (Q.prob (some k))]
  rw [hlaw, hmass]
  change Obs.condMutInf (Obs.condLaw p tag (some k)) P.left P.right P.T ≤
    Obs.condEnt (Obs.condLaw p tag (some k)) P.time P.T + Real.log M.densityBound +
      Real.log (1 / fiberMass p tag (some k))
  change Obs.condMutInf (Obs.condLaw p tag (some k)) P.left P.right P.T ≤
    Obs.condEnt (Obs.condLaw p tag (some k)) P.time P.T + Real.log R.density +
      Real.log (1 / fiberMass p tag (some k)) at hh
  linarith only [hh, hlog]

end FiniteApertureMesh

end Submission.Obl.br3_selected_profile_affine_block_laws
