/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ConditionalSystems.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ConditionalSystems.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SupportCompletion
import Submission.Obl.br3_selected_profile_affine_block_laws.CoarseObservation
import Submission.Obl.br3_selected_profile_affine_block_laws.TimeDepth
import Submission.Obl.br3_selected_profile_affine_block_laws.ApertureBound
import Submission.Obl.br3_isotropic_uniform_rate_gap.ConditionalStrip

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_fixed_shape_cap_standardization
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- The actual conditional joint law in an earlier Cartesian cell, expressed
as a bounded local line system. Its sampled time remains the original time,
translated and rescaled inside that cell. -/
noncomputable def conditionalLocalAperture {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hba : b ≤ a)
    (N : ℕ)
    (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c)
    (hq : 0 < fiberMass (Function.uncurry F.p)
      (coarseObservation N (ρ ^ b) F.V F.A₀ F.c) q) :
    SupportedApertureData ρ (t - dyadicTimeDepth ρ N)
      ((a - b) + (t - dyadicTimeDepth ρ N)) := by
  classical
  let s : ℝ := ρ ^ b
  let P : ℝ := dyadicTimeWidth N
  let τ : ℝ := t - dyadicTimeDepth ρ N
  let C := coarseObservation N s F.V F.A₀ F.c
  let p : Fin F.n → Fin F.m → ℝ := fun i j =>
    Obs.condLaw (Function.uncurry F.p) C q (i, j)
  let v₀ := gridOrigin s q.val.2.1
  let x₀ := gridOrigin (s * P) q.val.2.2
  let c₀ : ℝ := (q.val.1 : ℝ) / (2 : ℝ) ^ N
  let V := fun i => rescale s v₀ (F.V i)
  let A := fun i => rescale (s * P) x₀ (F.A₀ i + c₀ • F.V i)
  let c := fun j => (F.c j - c₀) / P
  have hs : 0 < s := Real.rpow_pos_of_pos hρ b
  have hP : 0 < P := dyadicTimeWidth_pos N
  have hp : ∀ i j, 0 ≤ p i j := fun i j =>
    Obs.condLaw_nonneg (P := Function.uncurry F.p)
      (fun ω => F.nonneg ω.1 ω.2) C q (i, j)
  have hpos (i : Fin F.n) (j : Fin F.m) (hij : 0 < p i j) :
      C (i, j) = q ∧ 0 < F.p i j :=
    (condLaw_pos_iff (Function.uncurry F.p) C q hq (i, j)).mp hij
  have hgeom (i : Fin F.n) (j : Fin F.m) (hij : 0 < p i j) :
      ‖V i‖ ≤ 2 ∧ ‖A i‖ ≤ 2 ∧ c j ∈ Set.Ico (0 : ℝ) 1 := by
    have heq := (hpos i j hij).1
    dsimp only [V, A, c, v₀, x₀, c₀]
    rw [← heq]
    have hn := coarseCell_normalized_bounds hs hP
      (dyadicTimeRep N (F.c j)) (F.V i) (F.A₀ i)
    exact ⟨hn.1, hn.2, dyadicTime_local_time N (F.c j)⟩
  refine {
    n := F.n, m := F.m, p := p, V := V, A₀ := A
    b := fun _ => 0, a := fun _ => a - b, c := c, r := F.r
    z := fun j => rescale s v₀ (F.z j)
    w := fun j => rescale (s * P) (x₀ + (F.c j - c₀) • v₀) (F.w j)
    nonneg := hp
    prob := ?_
    norm := ?_
    shape := fun j => ⟨le_rfl, sub_nonneg.mpr hba, le_rfl, (F.time j).2⟩
    time := ?_, sep := ?_, compat := ?_
  }
  · simpa only [Fintype.sum_prod_type] using
      Obs.sum_condLaw (P := Function.uncurry F.p) C hq.ne'
  · intro i hi
    obtain ⟨j, _, hij⟩ := (sum_pos_iff_of_nonneg (fun j _ => hp i j)).mp hi
    exact ⟨(hgeom i j hij).1, (hgeom i j hij).2.1⟩
  · intro j hj
    obtain ⟨i, _, hij⟩ := (sum_pos_iff_of_nonneg (fun i _ => hp i j)).mp hj
    exact ⟨(hgeom i j hij).2.2.1, (hgeom i j hij).2.2.2.le⟩
  · intro j k hne
    have hcne : F.c j ≠ F.c k := by
      intro heq
      apply hne
      dsimp [c]
      rw [heq]
    have heq : c j - c k = (F.c j - F.c k) / P := by dsimp [c]; ring
    rw [heq, abs_div, abs_of_pos hP]
    rw [← dyadicTime_local_precision hρ hρ1 N t]
    exact div_le_div_of_nonneg_right (F.sep j k hcne) hP.le
  · intro i j hij
    have horig := F.width i j (hpos i j hij).2
    have hx : InRectangle (F.A₀ i + F.c j • F.V i) (F.w j) (F.r j)
        (s * ρ ^ t) (ρ ^ a * ρ ^ t) := by
      simpa only [s, Real.rpow_add hρ] using horig.2
    have hh := coarseCell_local_compatibility hs hP (ρ ^ a) (ρ ^ t)
      (F.c j) c₀ v₀ x₀ (F.V i) (F.A₀ i) (F.z j) (F.w j) (F.r j) horig.1 hx
    have hminor : ρ ^ a / s = ρ ^ (a - b) := by
      dsimp only [s]
      rw [Real.rpow_sub hρ]
    have htime : ρ ^ t / P = ρ ^ τ := dyadicTime_local_precision hρ hρ1 N t
    rw [hminor, htime, ← Real.rpow_add hρ] at hh
    simpa only [Real.rpow_zero, zero_add] using hh

end Submission.Obl.br3_selected_profile_affine_block_laws
