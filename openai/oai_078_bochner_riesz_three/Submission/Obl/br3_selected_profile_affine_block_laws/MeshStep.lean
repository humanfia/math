/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshStep.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/- Original terminal-frame invariant and its preservation additionally adapted
from this LOT tree, o080/x0559, commit f5e5a654358a127b507c113a82365eb1f7ac5a9f,
MeshStep.lean. Original attributions below are retained. -/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshStep.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshBackward

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh MeshIncoming

/-- A full backward mesh step: construct the root predecessor, extend the
whole old law, and select one shape cell preserving every saturation and
every original reference law. All finite errors and density costs are explicit. -/
theorem uniform_saturated_mesh_step {I : Type} [Fintype I] {γ β K τ κ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < min ρ₀ 1 →
      ∀ (n m : ℕ) (V A : Fin n → ℂ) (c : Fin m → ℝ)
        (p₀ : (Fin n × Fin m) → ℝ) (stages : I → Option ℕ) (L : ℝ), L ≤ K →
      ∀ (M : FiniteApertureMesh γ ρ L V A c p₀ stages) (i₀ : I) (N : ℕ),
      (∀ i, StageLT (some N) (stages i)) →
      (∀ i, i₀ = i ∨ StageLT (stages i₀) (stages i)) →
      τ ≤ stageDuration ρ (stages i₀) - dyadicTimeDepth ρ N →
      (∀ i : Option I, τ ≤ stageDuration ρ (FiniteApertureMesh.prependStages stages N i) ∧
        stageDuration ρ (FiniteApertureMesh.prependStages stages N i) ≤ L) →
      ∀ (δ ε ν η : ℝ), 0 ≤ ε → 0 < ν → 0 < η → κ ≤ ε →
      M.Saturated β δ →
      δ + 2 * κ + (Real.log 14641 + 4 * Real.log (Fintype.card
        (Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1)) : ℝ)) / Real.log (1 / ρ) ≤ ε →
      2 * (Fintype.card (Option I) : ℝ) * ε ≤ ν / 2 →
      ∃ M' : FiniteApertureMesh γ ρ L V A c p₀ (FiniteApertureMesh.prependStages stages N),
        M'.Saturated β (ν + 2 * η) ∧
        M'.densityBound ≤ M.densityBound *
          (2 * (Fintype.card (Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1)) : ℝ)) ∧
        M.level ≤ M'.level ∧ M'.level ≤ M.level +
          Real.log (2 * (Fintype.card (Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1)) : ℝ)) /
            Real.log (1 / ρ) ∧
        (∀ i, (M'.observation (some i)).b = (M.observation i).b ∧
          (M'.observation (some i)).a = (M.observation i).a) ∧
        M'.originalFrame = M.originalFrame := by
  obtain ⟨ρa, hρa, Ha⟩ := uniform_mesh_incoming (I := I) hγ hγ1 hτ hτK hκ Hbase
  obtain ⟨ρb, hρb, Hb⟩ := exists_apertureBoundAt hγ hγ1 hτ hτK hκ Hbase
  refine ⟨min ρa ρb, lt_min hρa hρb, ?_⟩
  intro ρ hρ hsmall n m V A c p₀ stages L hLK M i₀ N hafter hfirst hgap ht
    δ ε ν η hε hν hη hκε hsat hδε hsmallE
  have hρ1 : ρ < 1 := hsmall.trans_le (min_le_right _ _)
  have hsmallA : ρ < min ρa 1 := lt_min
    (hsmall.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hρ1
  have hsmallB : ρ < min ρb 1 := lt_min
    (hsmall.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hρ1
  have hNt : 0 < dyadicTimeDepth ρ N := hτ.trans_le (ht none).1
  obtain ⟨E, hnew⟩ := Ha ρ hρ hsmallA n m V A c p₀ stages L hLK M i₀ N
    hafter hfirst hNt hgap
  let err := 2 * κ + Real.log 14641 / Real.log (1 / ρ)
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have herr : 0 ≤ err := add_nonneg (by positivity)
    (div_nonneg (Real.log_nonneg (by norm_num)) hell.le)
  have hnew' : (M.observation i₀).score γ ≤ E.obs.score γ +
      β * (stageDuration ρ (stages i₀) - dyadicTimeDepth ρ N) + err := by
    dsimp only [err]
    linarith only [hnew]
  have hraw := E.family_saturated i₀ hsat herr hnew'
  have hδε' : δ + err + 4 * Real.log (Fintype.card
      (Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1)) : ℝ) / Real.log (1 / ρ) ≤ ε := by
    dsimp only [err]
    convert hδε using 1 <;> ring
  obtain ⟨atom, hatom, hmass, hsat', hdensity⟩ := E.exists_saturated_selection
    (Hb ρ hρ hsmallB) hρ hρ1 hγ.le hγ1.le hτ hLK hη ht hε hν hκε hδε' hraw hsmallE
  have hC : 0 < 2 * (Fintype.card
      (Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1)) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    positivity
  have hlevel := E.select_level_bounds hρ hρ1 hη hC atom hatom hmass
  refine ⟨E.select hρ hρ1 hη atom hatom, hsat', hdensity, hlevel.1, hlevel.2, ?_, rfl⟩
  intro i
  exact ⟨rfl, rfl⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
