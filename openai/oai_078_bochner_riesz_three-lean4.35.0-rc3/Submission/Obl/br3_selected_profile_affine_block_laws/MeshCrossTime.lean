/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshCrossTime.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CrossTimeLimit
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshPrediction
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteRecode

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh Classical

noncomputable def finiteClockCoarsen {kc kf : ℕ} (coarse : Fin kc → ℝ) (fine : Fin kf → ℝ)
    (N : ℕ) (fallback : Fin kc) (j : Fin kf) : Fin kc :=
  if h : ∃ k, coarse k = dyadicTimeRep N (fine j) then Classical.choose h else fallback

theorem finiteClockCoarsen_spec {kc kf : ℕ} (coarse : Fin kc → ℝ) (fine : Fin kf → ℝ)
    (N : ℕ) (fallback : Fin kc) (j : Fin kf) (h : ∃ k, coarse k = dyadicTimeRep N (fine j)) :
    coarse (finiteClockCoarsen coarse fine N fallback j) = dyadicTimeRep N (fine j) := by
  unfold finiteClockCoarsen
  rw [dif_pos h]
  exact Classical.choose_spec h

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}
  (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)

noncomputable def crossClockFallback (i : I) : Fin (Fintype.card (ActualTimeCell (M.constantTable i).c)) :=
  apertureTimeCode (M.constantTable i) ((M.observation i).obs.label (Classical.choice inferInstance))

noncomputable def crossClockCoarsen (i j : I) (N : ℕ) :=
  finiteClockCoarsen (apertureTimeClock (M.constantTable i)) (apertureTimeClock (M.constantTable j))
    N (M.crossClockFallback i)

theorem cross_clock_relation (i j : I) (N : ℕ) (hi : stages i = some N)
    (hpj : PrefixBelow N (stages j)) (ω : M.Ω) (hω : 0 < M.p ω) :
    apertureTimeClock (M.constantTable i)
      (apertureTimeCode (M.constantTable i) ((M.observation i).obs.label ω)) =
    dyadicTimeRep N (apertureTimeClock (M.constantTable j)
      (apertureTimeCode (M.constantTable j) ((M.observation j).obs.label ω))) := by
  erw [apertureTimeClock_code, apertureTimeClock_code]
  change (M.observation i).obs.c ((M.observation i).obs.label ω) =
    dyadicTimeRep N ((M.observation j).obs.c ((M.observation j).obs.label ω))
  rw [M.clock i ω hω, M.clock j ω hω, hi]
  exact (dyadicTimeRep_stage hpj _).symm

theorem cross_coarsen_time (i j : I) (N : ℕ) (hi : stages i = some N)
    (hpj : PrefixBelow N (stages j)) (ω : M.Ω) (hω : 0 < M.p ω) :
    apertureTimeCode (M.constantTable i) ((M.observation i).obs.label ω) =
      M.crossClockCoarsen i j N
        (apertureTimeCode (M.constantTable j) ((M.observation j).obs.label ω)) := by
  apply apertureTimeClock_injective (M.constantTable i)
  exact (M.cross_clock_relation i j N hi hpj ω hω).trans
    (finiteClockCoarsen_spec _ _ N _ _ ⟨_, M.cross_clock_relation i j N hi hpj ω hω⟩).symm

/-- An actual cross-time pair keeps both ORIGINAL observations, frames,
particle coordinates and sampled clock fibers. Only the finite coding of
the whole sample and physical clock values is changed. -/
noncomputable abbrev crossTimePair (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (i j : I) (N : ℕ) (hi : stages i = some N) (hpj : PrefixBelow N (stages j)) :
    CrossTimeAperturePair ρ (dyadicTimeDepth ρ N) (stageDuration ρ (stages j)) L
      (M.observation i).b ((M.observation i).a - (M.observation i).b)
      (M.observation j).b ((M.observation j).a - (M.observation j).b) := by
  let E := (Fintype.equivFin M.Ω).symm
  let F := M.constantTable i
  let G := M.constantTable j
  have heqF : (M.observation i).b + ((M.observation i).a - (M.observation i).b) = (M.observation i).a := by ring
  have heqG : (M.observation j).b + ((M.observation j).a - (M.observation j).b) = (M.observation j).a := by ring
  refine {
    n := n
    N := Fintype.card M.Ω
    M := (M.observation i).obs.k
    K := (M.observation j).obs.k
    kc := Fintype.card (ActualTimeCell F.c)
    kf := Fintype.card (ActualTimeCell G.c)
    p := finiteRecodeLaw M.p
    T := fun ω => (M.source (E ω)).1
    left := fun ω => (M.observation i).obs.label (E ω)
    right := fun ω => (M.observation j).obs.label (E ω)
    time := fun ω => apertureTimeCode F ((M.observation i).obs.label (E ω))
    leftTime := apertureTimeCode F
    fineTime := apertureTimeCode G
    coarsen := M.crossClockCoarsen i j N
    coarsePhysical := apertureTimeClock F
    finePhysical := apertureTimeClock G
    V := V
    A₀ := A
    r₁ := (M.observation i).obs.r
    z₁ := (M.observation i).obs.z
    w₁ := (M.observation i).obs.w
    r₂ := (M.observation j).obs.r
    z₂ := (M.observation j).obs.z
    w₂ := (M.observation j).obs.w
    nonneg := finiteRecodeLaw_nonneg M.p M.nonneg
    prob := (finiteRecodeLaw_sum M.p).trans M.prob
    norm := (M.observation i).obs.norm
    frame₁ := fun k => ((M.observation i).obs.shape k).2.2.2.2
    frame₂ := fun k => ((M.observation j).obs.shape k).2.2.2.2
    shape₁ := ⟨(M.observation i).bounds.1, sub_nonneg.mpr (M.observation i).bounds.2.1, ?_⟩
    shape₂ := ⟨(M.observation j).bounds.1, sub_nonneg.mpr (M.observation j).bounds.2.1, ?_⟩
    coarse_injective := apertureTimeClock_injective F
    fine_injective := apertureTimeClock_injective G
    coarse_bounds := ?_
    coarse_sep := ?_
    fine_sep := ?_
    left_time := fun _ _ => rfl
    coarse_time := fun ω hω => M.cross_coarsen_time i j N hi hpj (E ω) hω
    clock_close := ?_
    compat₁ := ?_
    compat₂ := ?_ }
  · rw [heqF]
    have hh := (M.observation i).bounds.2.2
    simpa only [hi, stageDuration] using hh
  · rw [heqG]
    exact (M.observation j).bounds.2.2
  · intro k
    obtain ⟨v, hv⟩ := apertureTimeClock_mem F k
    exact hv ▸ (F.time v).1
  · intro k l hkl
    obtain ⟨v, hv⟩ := apertureTimeClock_mem F k
    obtain ⟨w, hw⟩ := apertureTimeClock_mem F l
    have hh := F.sep v w (by simpa only [hv, hw] using hkl)
    rw [hv, hw] at hh
    simpa only [hi, stageDuration] using hh
  · intro k l hkl
    obtain ⟨v, hv⟩ := apertureTimeClock_mem G k
    obtain ⟨w, hw⟩ := apertureTimeClock_mem G l
    have hh := G.sep v w (by simpa only [hv, hw] using hkl)
    simpa only [hv, hw] using hh
  · intro ω hω
    have hclock := M.cross_clock_relation i j N hi hpj (E ω) hω
    have hc := finiteClockCoarsen_spec (apertureTimeClock F) (apertureTimeClock G) N
      (M.crossClockFallback i) _ ⟨_, hclock⟩
    erw [hc]
    rw [dyadicTimeDepth_width hρ hρ1]
    have hh := dyadicTimeRep_bounds N (apertureTimeClock G
      (apertureTimeCode G ((M.observation j).obs.label (E ω))))
    rw [abs_of_nonpos (sub_nonpos.mpr hh.1)]
    linarith only [hh.2]
  · intro ω hω
    rw [heqF]
    erw [apertureTimeClock_code]
    have hh := (M.observation i).obs.compat (E ω) hω
    simp_rw [(M.observation i).b_eq, (M.observation i).a_eq] at hh
    simpa only [F, constantTable, ApertureObservation.toConstantTable, hi, stageDuration] using hh
  · intro ω hω
    rw [heqG]
    erw [apertureTimeClock_code]
    have hh := (M.observation j).obs.compat (E ω) hω
    simpa only [G, constantTable, ApertureObservation.toConstantTable,
      (M.observation j).b_eq, (M.observation j).a_eq] using hh

theorem crossTimePair_law (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (i j : I) (N : ℕ) (hi : stages i = some N) (hpj : PrefixBelow N (stages j)) :
    (M.crossTimePair hρ hρ1 i j N hi hpj).p = finiteRecodeLaw M.p := rfl

theorem crossTimePair_fine_bounds (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (i j : I) (N : ℕ) (hi : stages i = some N) (hpj : PrefixBelow N (stages j))
    (k : Fin (M.crossTimePair hρ hρ1 i j N hi hpj).kf) :
    (M.crossTimePair hρ hρ1 i j N hi hpj).finePhysical k ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨v, hv⟩ := apertureTimeClock_mem (M.constantTable j) k
  change apertureTimeClock (M.constantTable j) k ∈ Set.Icc (0 : ℝ) 1
  rw [← hv]
  exact ((M.constantTable j).time v).1

end FiniteApertureMesh

end Submission.Obl.br3_selected_profile_affine_block_laws
