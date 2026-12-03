/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshOriginalFrame.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshOriginalFrame.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CriticalDyadicMeshes
import Submission.Obl.br3_selected_profile_affine_block_laws.UnitSlopeNormal

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport
open scoped FiniteApertureMesh

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}
  (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)

theorem source_positive (ω : M.Ω) (hω : 0 < M.p ω) : 0 < originalLaw (M.source ω) := by
  have hh := (le_fiberMass M.p M.source M.nonneg ω).trans (M.original_domination (M.source ω))
  by_contra! h
  have hc := mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans M.one_le_density) h
  exact not_lt_of_ge hc (hω.trans_le hh)

/-- One globally bounded actual normal, read from the original sampled
frame on the same original particle/time source. -/
noncomputable def originalSlope (ω : M.Ω) : ℝ := boundedUnitSlope (M.originalFrame (M.source ω).2)

theorem originalSlope_abs (ω : M.Ω) : |M.originalSlope ω| ≤ 1 := boundedUnitSlope_abs _

theorem originalSlope_terminal (i : I) (ω : M.Ω) (hi : stages i = none) :
    M.originalSlope ω = boundedUnitSlope ((M.observation i).obs.r ((M.observation i).obs.label ω)) := by
  unfold originalSlope
  rw [M.terminal_frame i ω hi]

end FiniteApertureMesh

namespace CriticalDyadicMeshes

variable {γ β m : ℝ} {F : CriticalInput γ β m} (S : CriticalDyadicMeshes F)

theorem originalSlope_eq_input (n : ℕ) (ω : (S.mesh n).Ω) :
    (S.mesh n).originalSlope ω = boundedUnitSlope ((F.seq.data (S.index n)).r ((S.mesh n).source ω).2) := by
  unfold FiniteApertureMesh.originalSlope
  rw [S.originalFrame_eq n]

theorem originalSlope_exact_on_positive
    (hchart : ∀ n i j, 0 < (F.seq.data n).p i j →
      |((F.seq.data n).r j).im| ≤ |((F.seq.data n).r j).re|)
    (n : ℕ) (ω : (S.mesh n).Ω) (hω : 0 < (S.mesh n).p ω) :
    (S.mesh n).originalSlope ω = unitChartSlope true ((F.seq.data (S.index n)).r ((S.mesh n).source ω).2) := by
  rw [S.originalSlope_eq_input]
  have hp := (S.mesh n).source_positive ω hω
  exact boundedUnitSlope_eq ((F.seq.data (S.index n)).time _).2 (hchart _ _ _ hp)

end CriticalDyadicMeshes

end Submission.Obl.br3_selected_profile_affine_block_laws
