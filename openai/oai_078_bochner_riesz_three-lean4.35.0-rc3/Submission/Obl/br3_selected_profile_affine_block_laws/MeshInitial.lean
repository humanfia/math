/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshInitial.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/- Original terminal-frame invariant and its preservation additionally adapted
from this LOT tree, o080/x0559, commit f5e5a654358a127b507c113a82365eb1f7ac5a9f,
MeshInitial.lean. Original attributions below are retained. -/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshInitial.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteMeshes
import Submission.Obl.br3_selected_profile_affine_block_laws.CriticalPredecessors

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh

/-- The one-point mesh is the original finite cap system, on its original
joint particle/time law. It requires no additional conditional selection. -/
noncomputable def initialMesh {γ ρ a : ℝ} (F : FiniteCapData γ ρ a) (ha : 0 ≤ a) :
    FiniteApertureMesh γ ρ (1 + a) F.V F.A₀ F.c (Function.uncurry F.p)
      (fun _ : Fin 1 => (none : Option ℕ)) := by
  classical
  have hμ : fiberMass (Function.uncurry F.p) Prod.fst = F.μ := by
    funext i
    exact (Obs.fiberMass_tableLaw_fst F.p i).trans (F.row i).symm
  refine {
    Ω := Fin F.n × Fin F.m
    finite := inferInstanceAs (Fintype (Fin F.n × Fin F.m))
    decidable := inferInstanceAs (DecidableEq (Fin F.n × Fin F.m))
    p := Function.uncurry F.p
    source := id
    originalFrame := F.r
    originalFrame_unit := fun j => (F.time j).2
    nonneg := fun z => F.nonneg z.1 z.2
    prob := by
      have hh : (∑ z : Fin F.n × Fin F.m, F.p z.1 z.2) = 1 := by
        rw [Fintype.sum_prod_type]
        exact F.prob
      exact hh
    level := F.h
    cap := ?_
    observation := fun _ => fixedObservationOfTable (finiteCapAperture F) F.norm
      (by norm_num) ha (by linarith)
    terminal_shape := fun _ _ => ⟨rfl, by dsimp [fixedObservationOfTable]; ring⟩
    terminal_frame := fun _ _ _ => rfl
    clock := fun _ _ _ => rfl
    time_range := fun _ => ⟨zero_lt_one, le_rfl⟩
    nesting := fun _ _ h => False.elim h
    densityBound := 1
    one_le_density := le_rfl
    original_domination := ?_
    reference := fun _ _ h => False.elim h
    reference_bound := fun _ _ h => False.elim h }
  · change CapMassBound ρ γ (1 + a) (fiberMass (Function.uncurry F.p) Prod.fst) F.V F.A₀ F.h
    rw [hμ]
    exact F.cap
  · intro z
    simp only [Obs.push, fiberMass, id_eq, sum_ite_eq', mem_univ, ite_true, one_mul, le_refl]

theorem initialMesh_saturated {γ ρ a β δ : ℝ} (F : FiniteCapData γ ρ a) (ha : 0 ≤ a)
    (hsat : β - δ ≤ F.excess) : (initialMesh F ha).Saturated β δ := by
  intro i
  change F.h + β * 1 - δ ≤
    (fixedObservationOfTable (finiteCapAperture F) F.norm (by norm_num) ha (by linarith)).score γ
  calc
    _ ≤ F.excess + F.h := by linarith only [hsat]
    _ = (finiteCapAperture F).score := (finiteCapAperture_score F).symm
    _ = _ := (fixedObservationOfTable_score (finiteCapAperture F) F.norm
      (by norm_num) ha (by linarith)).symm

namespace FiniteApertureMesh

variable {I J : Type} [Fintype I] [Fintype J] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ} {p₀ : (Fin n × Fin m) → ℝ}
  {stages : I → Option ℕ}

/-- Relabel a finite menu of times while retaining the exact sample,
source map, all observation laws, and their kernel references. -/
def reindex (M : FiniteApertureMesh γ ρ L V A c p₀ stages) (f : J → I) :
    FiniteApertureMesh γ ρ L V A c p₀ (fun j => stages (f j)) where
  Ω := M.Ω
  p := M.p
  source := M.source
  originalFrame := M.originalFrame
  originalFrame_unit := M.originalFrame_unit
  nonneg := M.nonneg
  prob := M.prob
  level := M.level
  cap := M.cap
  observation := fun j => M.observation (f j)
  terminal_shape := fun j => M.terminal_shape (f j)
  terminal_frame := fun j => M.terminal_frame (f j)
  clock := fun j => M.clock (f j)
  time_range := fun j => M.time_range (f j)
  nesting := fun j k => M.nesting (f j) (f k)
  densityBound := M.densityBound
  one_le_density := M.one_le_density
  original_domination := M.original_domination
  reference := fun j k => M.reference (f j) (f k)
  reference_bound := fun j k => M.reference_bound (f j) (f k)

theorem reindex_saturated (M : FiniteApertureMesh γ ρ L V A c p₀ stages) (f : J → I)
    {β δ : ℝ} (hsat : M.Saturated β δ) : (M.reindex f).Saturated β δ :=
  fun j => hsat (f j)

theorem saturated_mono (M : FiniteApertureMesh γ ρ L V A c p₀ stages)
    {β δ ε : ℝ} (h : M.Saturated β δ) (hδε : δ ≤ ε) : M.Saturated β ε := by
  intro i
  linarith only [h i, hδε]

def changeStages (M : FiniteApertureMesh γ ρ L V A c p₀ stages)
    {stages' : I → Option ℕ} (h : stages = stages') :
    FiniteApertureMesh γ ρ L V A c p₀ stages' := h ▸ M

theorem changeStages_saturated (M : FiniteApertureMesh γ ρ L V A c p₀ stages)
    {stages' : I → Option ℕ} (h : stages = stages') {β δ : ℝ}
    (hsat : M.Saturated β δ) : (M.changeStages h).Saturated β δ := by
  cases h
  exact hsat

theorem changeStages_level (M : FiniteApertureMesh γ ρ L V A c p₀ stages)
    {stages' : I → Option ℕ} (h : stages = stages') :
    (M.changeStages h).level = M.level := by cases h; rfl

theorem changeStages_density (M : FiniteApertureMesh γ ρ L V A c p₀ stages)
    {stages' : I → Option ℕ} (h : stages = stages') :
    (M.changeStages h).densityBound = M.densityBound := by cases h; rfl

theorem changeStages_originalFrame (M : FiniteApertureMesh γ ρ L V A c p₀ stages)
    {stages' : I → Option ℕ} (h : stages = stages') :
    (M.changeStages h).originalFrame = M.originalFrame := by cases h; rfl

end FiniteApertureMesh

end Submission.Obl.br3_selected_profile_affine_block_laws
