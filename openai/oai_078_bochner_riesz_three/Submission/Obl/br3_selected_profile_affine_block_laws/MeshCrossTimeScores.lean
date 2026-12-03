/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshCrossTimeScores.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshCrossTime
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshRootLimits

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh Classical

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}
  (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)

theorem recode_information_score (i : I) :
    finiteLawApertureScore ρ (apertureWeight γ (M.observation i).b (M.observation i).a)
      (finiteRecodeLaw M.p) (fun ω => (M.source ((Fintype.equivFin M.Ω).symm ω)).1)
      (fun ω => (M.observation i).obs.label ((Fintype.equivFin M.Ω).symm ω))
      (fun ω => apertureTimeCode (M.constantTable i)
        ((M.observation i).obs.label ((Fintype.equivFin M.Ω).symm ω))) = (M.observation i).score γ := by
  let E := (Fintype.equivFin M.Ω).symm
  let p := finiteRecodeLaw M.p
  have hp : ∀ ω, 0 ≤ p ω := finiteRecodeLaw_nonneg M.p M.nonneg
  have hp1 : ∑ ω, p ω = 1 := (finiteRecodeLaw_sum M.p).trans M.prob
  have heq := finiteRecodeLaw_push M.p
  have hi := Obs.mutInf_push p E (fun ω => (M.source ω).1) (M.observation i).obs.label
  have ht := Obs.condEnt_push p E
    (fun ω => (M.observation i).obs.c ((M.observation i).obs.label ω)) (fun ω => (M.source ω).1)
  rw [heq] at hi ht
  have hc : Obs.condEnt p (fun ω => apertureTimeCode (M.constantTable i) ((M.observation i).obs.label (E ω)))
      (fun ω => (M.source (E ω)).1) =
      Obs.condEnt p (fun ω => (M.observation i).obs.c ((M.observation i).obs.label (E ω)))
        (fun ω => (M.source (E ω)).1) := by
    apply Obs.condEnt_congr
    · intro ω ω'
      exact apertureTimeCode_eq_iff (M.constantTable i) _ _
    · intro _ _
      rfl
  unfold finiteLawApertureScore
  rw [mutualInformation_tableMeasure_eq_obs p hp hp1, conditional_tableMeasure_eq_obs p hp hp1]
  rw [hc, ← hi, ← ht, M.score_eq_information]
  unfold spatialInformation observationTimeEntropy
  ring

theorem crossTimePair_leftScore (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (i j : I) (N : ℕ) (hi : stages i = some N) (hpj : PrefixBelow N (stages j)) :
    (M.crossTimePair hρ hρ1 i j N hi hpj).leftScore γ = (M.observation i).score γ := by
  change finiteLawApertureScore ρ
    (apertureWeight γ (M.observation i).b ((M.observation i).b + ((M.observation i).a - (M.observation i).b)))
    (finiteRecodeLaw M.p) (fun ω => (M.source ((Fintype.equivFin M.Ω).symm ω)).1)
    (fun ω => (M.observation i).obs.label ((Fintype.equivFin M.Ω).symm ω))
    (fun ω => apertureTimeCode (M.constantTable i)
      ((M.observation i).obs.label ((Fintype.equivFin M.Ω).symm ω))) = _
  rw [show (M.observation i).b + ((M.observation i).a - (M.observation i).b) = (M.observation i).a by ring]
  exact M.recode_information_score i

theorem crossTimePair_rightScore (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (i j : I) (N : ℕ) (hi : stages i = some N) (hpj : PrefixBelow N (stages j)) :
    (M.crossTimePair hρ hρ1 i j N hi hpj).rightScore γ = (M.observation j).score γ := by
  change finiteLawApertureScore ρ
    (apertureWeight γ (M.observation j).b ((M.observation j).b + ((M.observation j).a - (M.observation j).b)))
    (finiteRecodeLaw M.p) (fun ω => (M.source ((Fintype.equivFin M.Ω).symm ω)).1)
    (fun ω => (M.observation j).obs.label ((Fintype.equivFin M.Ω).symm ω))
    (fun ω => apertureTimeCode (M.constantTable j)
      ((M.observation j).obs.label ((Fintype.equivFin M.Ω).symm ω))) = _
  rw [show (M.observation j).b + ((M.observation j).a - (M.observation j).b) = (M.observation j).a by ring]
  exact M.recode_information_score j

theorem crossTimePair_root (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (i j : I) (N : ℕ) (hi : stages i = some N) (hpj : PrefixBelow N (stages j)) :
    (M.crossTimePair hρ hρ1 i j N hi hpj).root γ = M.rootLevel := by
  change rootSupremum ρ γ L
    (Submission.Lib.BR3PacketFinite.Information.fiberMass (finiteRecodeLaw M.p)
      (fun ω => (M.source ((Fintype.equivFin M.Ω).symm ω)).1)) V A = _
  unfold rootLevel
  apply congrArg (fun μ : Fin n → ℝ => rootSupremum ρ γ L μ V A)
  funext v
  rw [← transport_fiberMass_eq_information]
  exact finiteRecodeLaw_marginal M.p (fun ω => (M.source ω).1) v

theorem crossTimePair_leftDeficit (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (i j : I) (N : ℕ) (hi : stages i = some N) (hpj : PrefixBelow N (stages j)) (β : ℝ) :
    (M.crossTimePair hρ hρ1 i j N hi hpj).leftDeficit γ β =
      M.rootLevel + β * stageDuration ρ (stages i) - (M.observation i).score γ := by
  unfold CrossTimeAperturePair.leftDeficit
  rw [M.crossTimePair_root hρ hρ1 i j N hi hpj, M.crossTimePair_leftScore hρ hρ1 i j N hi hpj]
  simp only [hi, stageDuration]

theorem crossTimePair_rightDeficit (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (i j : I) (N : ℕ) (hi : stages i = some N) (hpj : PrefixBelow N (stages j)) (β : ℝ) :
    (M.crossTimePair hρ hρ1 i j N hi hpj).rightDeficit γ β =
      M.rootLevel + β * stageDuration ρ (stages j) - (M.observation j).score γ := by
  unfold CrossTimeAperturePair.rightDeficit
  rw [M.crossTimePair_root hρ hρ1 i j N hi hpj, M.crossTimePair_rightScore hρ hρ1 i j N hi hpj]

end FiniteApertureMesh

end Submission.Obl.br3_selected_profile_affine_block_laws
