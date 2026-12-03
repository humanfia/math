/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteMenuConstruction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/- Original terminal-frame invariant and its preservation additionally adapted
from this LOT tree, o080/x0559, commit f5e5a654358a127b507c113a82365eb1f7ac5a9f,
FiniteMenuConstruction.lean. Original attributions below are retained. -/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteMenuConstruction.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshMenus

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel
open scoped FiniteApertureMesh

/-- Every fixed finite time menu carries one actual saturated joint law.
The precision cutoff and the density bound precede every particle and label
alphabet, every cap level, and the particular binary clock menu. -/
theorem finite_mesh_exists_uniform {γ β K τ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hK : 1 ≤ K)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    ∀ k : ℕ, ∀ Δ : ℝ, 0 < Δ → ∃ δ₀ ρ₀ B : ℝ,
      0 < δ₀ ∧ 0 < ρ₀ ∧ 1 ≤ B ∧
      ∀ (ρ : ℝ), 0 < ρ → ρ < min ρ₀ 1 → ∀ (a : ℝ) (F : FiniteCapData γ ρ a),
      0 ≤ a → 1 + a ≤ K → β - δ₀ ≤ F.excess → ∀ menu : ClockMenu ρ τ k,
      ∃ M : FiniteApertureMesh γ ρ (1 + a) F.V F.A₀ F.c (Function.uncurry F.p) menu.stage,
        M.Saturated β Δ ∧ F.h ≤ M.level ∧ M.level ≤ F.h + Δ ∧ M.densityBound ≤ B ∧
          M.originalFrame = F.r := by
  intro k
  induction k with
  | zero =>
    intro Δ hΔ
    refine ⟨Δ, 1, 1, hΔ, zero_lt_one, le_rfl, ?_⟩
    intro ρ hρ hsmall a F ha haK hex menu
    let M₀ := initialMesh F ha
    let M := M₀.changeStages menu.zero_stages.symm
    have hs := M₀.changeStages_saturated menu.zero_stages.symm (initialMesh_saturated F ha hex)
    have hl : M.level = F.h := M₀.changeStages_level menu.zero_stages.symm
    have hd : M.densityBound = 1 := M₀.changeStages_density menu.zero_stages.symm
    have hf : M.originalFrame = F.r := M₀.changeStages_originalFrame menu.zero_stages.symm
    exact ⟨M, hs, hl.ge, by linarith only [hl, hΔ], hd.le, hf⟩
  | succ k ih =>
    intro Δ hΔ
    let ν := Δ / 2
    let η := Δ / 8
    let Q : ℝ := (k + 2 : ℕ)
    let ε := ν / (4 * Q)
    let κ := ε / 8
    let θ := min (ε / 4) (Δ / 2)
    have hQ : 0 < Q := by dsimp [Q]; positivity
    have hν : 0 < ν := by dsimp [ν]; positivity
    have hη : 0 < η := by dsimp [η]; positivity
    have hε : 0 < ε := div_pos hν (by positivity)
    have hκ : 0 < κ := by dsimp [κ]; positivity
    have hθ : 0 < θ := lt_min (by positivity) (by positivity)
    obtain ⟨δ₀, ρold, Bold, hδ₀, hρold, hBold, Hold⟩ := ih θ hθ
    obtain ⟨ρstep, hρstep, Hstep⟩ := uniform_saturated_mesh_step (I := Fin (k + 1))
      hγ hγ1 hτ (hτ1.trans hK) hκ Hbase
    obtain ⟨ρerr, hρerr, Herr⟩ := exists_precision_threshold
      (C := Real.log 14641 + 4 * Real.log (meshShapeCount K η))
      (κ := ε / 2) (by positivity)
    obtain ⟨ρlevel, hρlevel, Hlevel⟩ := exists_precision_threshold
      (C := Real.log (2 * meshShapeCount K η)) (κ := Δ / 2) (by positivity)
    let C := 2 * meshShapeCount K η
    have hC1 : 1 ≤ C := by
      dsimp only [C]
      linarith only [one_le_meshShapeCount K η]
    have hBnew : 1 ≤ Bold * C := by
      simpa only [one_mul] using mul_le_mul hBold hC1 zero_le_one (zero_le_one.trans hBold)
    refine ⟨δ₀, min ρold (min ρstep (min ρerr ρlevel)), Bold * C, hδ₀,
      lt_min hρold (lt_min hρstep (lt_min hρerr hρlevel)), hBnew, ?_⟩
    intro ρ hρ hsmall a F ha haK hex menu
    rcases lt_min_iff.mp hsmall with ⟨hcut, hρ1⟩
    rcases lt_min_iff.mp hcut with ⟨hsmallOld, hrest⟩
    rcases lt_min_iff.mp hrest with ⟨hsmallStep, hrest⟩
    rcases lt_min_iff.mp hrest with ⟨hsmallErr, hsmallLevel⟩
    obtain ⟨M, hsat, hlow, hupp, hden, hframe⟩ := Hold ρ hρ (lt_min hsmallOld hρ1)
      a F ha haK hex menu.tail
    obtain ⟨N, hN⟩ := menu.first_some
    have hafter (i : Fin (k + 1)) : StageLT (some N) (menu.tail.stage i) := by
      change StageLT (some N) (menu.stage i.succ)
      rw [← hN]
      exact menu.sorted 0 i.succ (Nat.succ_pos i.val)
    have hfirst (i : Fin (k + 1)) : (0 : Fin (k + 1)) = i ∨
        StageLT (menu.tail.stage 0) (menu.tail.stage i) := by
      by_cases hi : (0 : Fin (k + 1)) = i
      · exact Or.inl hi
      · apply Or.inr
        have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h.symm))
        exact menu.tail.sorted 0 i hi0
    have hgap : τ ≤ stageDuration ρ (menu.tail.stage 0) - dyadicTimeDepth ρ N := by
      have hh := menu.gap 0 ((0 : Fin (k + 1)).succ) (Nat.zero_lt_succ 0)
      change τ ≤ stageDuration ρ (menu.tail.stage 0) - stageDuration ρ (menu.stage 0) at hh
      simpa only [hN, stageDuration] using hh
    have ht (i : Option (Fin (k + 1))) :
        τ ≤ stageDuration ρ (FiniteApertureMesh.prependStages menu.tail.stage N i) ∧
        stageDuration ρ (FiniteApertureMesh.prependStages menu.tail.stage N i) ≤ 1 + a := by
      have htime : τ ≤ stageDuration ρ (FiniteApertureMesh.prependStages menu.tail.stage N i) ∧
          stageDuration ρ (FiniteApertureMesh.prependStages menu.tail.stage N i) ≤ 1 := by
        cases i with
        | none => simpa only [FiniteApertureMesh.prependStages, ← hN] using menu.duration 0
        | some j => exact menu.tail.duration j
      exact ⟨htime.1, htime.2.trans (by linarith)⟩
    have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
    have hcount := meshShapeCount_mono hη haK
    have hcountpos : 0 < meshShapeCount (1 + a) η :=
      zero_lt_one.trans_le (one_le_meshShapeCount (1 + a) η)
    have hlog := Real.log_le_log hcountpos hcount
    have hcover : (Real.log 14641 + 4 * Real.log (meshShapeCount (1 + a) η)) /
        Real.log (1 / ρ) ≤ ε / 2 :=
      (div_le_div_of_nonneg_right (by linarith only [hlog]) hell.le).trans
        (Herr ρ hρ (lt_min hsmallErr hρ1)).le
    have hδε : θ + 2 * κ + (Real.log 14641 + 4 * Real.log (meshShapeCount (1 + a) η)) /
        Real.log (1 / ρ) ≤ ε := by
      have hθe : θ ≤ ε / 4 := min_le_left _ _
      dsimp only [κ]
      linarith only [hθe, hcover]
    have hκε : κ ≤ ε := by dsimp only [κ]; linarith only [hε]
    have hcard : (Fintype.card (Option (Fin (k + 1))) : ℝ) = Q := by
      simp [Q, Nat.add_assoc]
    have hsmallE : 2 * (Fintype.card (Option (Fin (k + 1))) : ℝ) * ε ≤ ν / 2 := by
      rw [hcard]
      have heq : 2 * Q * ε = ν / 2 := by
        dsimp only [ε]
        field_simp [hQ.ne'] <;> ring
      exact heq.le
    obtain ⟨M', hsat', hden', hlo', hup', hshapes, hframe'⟩ :=
      Hstep ρ hρ (lt_min hsmallStep hρ1) F.n F.m F.V F.A₀ F.c (Function.uncurry F.p)
        menu.tail.stage (1 + a) haK M 0 N hafter hfirst hgap ht θ ε ν η hε.le hν hη hκε
        hsat hδε hsmallE
    have hcost : Real.log (2 * meshShapeCount (1 + a) η) / Real.log (1 / ρ) ≤ Δ / 2 :=
      (div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left hcount (by norm_num))) hell.le).trans
        (Hlevel ρ hρ (lt_min hsmallLevel hρ1)).le
    change M'.level ≤ M.level + Real.log (2 * meshShapeCount (1 + a) η) /
      Real.log (1 / ρ) at hup'
    change M'.densityBound ≤ M.densityBound * (2 * meshShapeCount (1 + a) η) at hden'
    have hlevel : M'.level ≤ F.h + Δ := by
      have hθΔ : θ ≤ Δ / 2 := min_le_right _ _
      linarith only [hupp, hup', hcost, hθΔ]
    have hdensity : M'.densityBound ≤ Bold * C := hden'.trans
      (mul_le_mul hden (mul_le_mul_of_nonneg_left hcount (by norm_num))
        (by positivity) (zero_le_one.trans hBold))
    have hsfinal : M'.Saturated β Δ := M'.saturated_mono hsat' (by
      dsimp only [ν, η]
      linarith only [hΔ])
    let f : Fin (k + 2) → Option (Fin (k + 1)) := fun j => Fin.cases none some j
    have hstages : (fun j => FiniteApertureMesh.prependStages menu.tail.stage N (f j)) =
        menu.stage := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hN.symm
      · rfl
    let Mr := M'.reindex f
    let Mf := Mr.changeStages hstages
    have hsatf := Mr.changeStages_saturated hstages (M'.reindex_saturated f hsfinal)
    have hlf : Mf.level = M'.level := Mr.changeStages_level hstages
    have hdf : Mf.densityBound = M'.densityBound := Mr.changeStages_density hstages
    have hff : Mf.originalFrame = M'.originalFrame := Mr.changeStages_originalFrame hstages
    exact ⟨Mf, hsatf, (hlow.trans hlo').trans_eq hlf.symm, hlf.le.trans hlevel,
      hdf.le.trans hdensity, hff.trans (hframe'.trans hframe)⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
