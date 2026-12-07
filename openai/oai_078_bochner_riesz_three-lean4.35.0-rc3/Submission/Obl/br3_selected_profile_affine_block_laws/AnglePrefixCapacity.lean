/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnglePrefixCapacity.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, o080/x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/AnglePrefixCapacity.lean.
Generalizes x0483's original angular capacity to arbitrary depth order; nested attribution retained.
-/

/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 37a85db257950ab557991831608f3c226898599f.
Source: Submission/Obl/br3_selected_critical_information_profile/AnglePrefixCapacity.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnglePrefixAlphabet
import Submission.Obl.br3_selected_profile_affine_block_laws.EntropyBridge
import Submission.Lib.BR3PacketCut.IntersectionEntropy
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsCongruence

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory
open Submission.Obl.br3_fixed_shape_cap_standardization (gridIndex)
open Submission.Obl.br3_isotropic_uniform_rate_gap
open Submission.Lib.BR3PacketFinite.Information (tableMeasure conditional)

/-- Refining the actual two-coordinate angular grid costs at most twice
the depth increment, uniformly under every current probability law. -/
theorem angular_prefix_refinement_cost_all {Ω : Type*} [Fintype Ω] {m : ℕ}
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (label : Ω → Fin m) (R : Fin m → ℂ) {ρ coarse fine : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Obs.condEnt p (fun ω => gridIndex (16 * ρ ^ fine) (R (label ω)))
      (fun ω => gridIndex (16 * ρ ^ coarse) (R (label ω))) ≤
      2 * (max 0 (fine - coarse) * Real.log (1 / ρ) + Real.log 7) := by
  classical
  letI : MeasurableSpace Ω := ⊤
  letI : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  letI : IsProbabilityMeasure (tableMeasure p) := Submission.Lib.BR3PacketFinite.Information.tableMeasure_probability p hp hp1
  let X := fun ω => anglePrefixValue (ρ ^ fine) R (label ω)
  let Y := fun ω => anglePrefixValue (ρ ^ coarse) R (label ω)
  let index : AnglePrefixAlphabet (ρ ^ fine) R → Fin 2 → ℤ := fun q => ![q.val.1, q.val.2]
  let coordinate := fun ω => ![(R (label ω)).re / 16, (R (label ω)).im / 16]
  let reference : AnglePrefixAlphabet (ρ ^ coarse) R → Fin 2 → ℝ := fun q =>
    ![ρ ^ coarse * (q.val.1 : ℝ), ρ ^ coarse * (q.val.2 : ℝ)]
  have hinj : Function.Injective index := by
    intro q q' h
    apply Subtype.ext
    exact Prod.ext (congrFun h 0) (congrFun h 1)
  have hindex (ω : Ω) (j : Fin 2) : index (X ω) j = ⌊coordinate ω j / ρ ^ fine⌋ := by
    fin_cases j <;>
      simp [index, X, coordinate, anglePrefixValue, gridIndex,
        Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex, div_div]
  have hfloor (x : ℝ) : |x / 16 - ρ ^ coarse * (⌊x / (16 * ρ ^ coarse)⌋ : ℝ)| ≤ ρ ^ coarse := by
    have hs := Real.rpow_pos_of_pos hρ coarse
    have he : x / 16 - ρ ^ coarse * (⌊x / (16 * ρ ^ coarse)⌋ : ℝ) =
        ρ ^ coarse * Int.fract (x / (16 * ρ ^ coarse)) := by
      unfold Int.fract
      field_simp
    rw [he, abs_mul, abs_of_pos hs, abs_of_nonneg (Int.fract_nonneg _)]
    nlinarith [Int.fract_lt_one (x / (16 * ρ ^ coarse))]
  have hgeom : ∀ᵐ ω ∂tableMeasure p, ∀ j,
      |coordinate ω j - reference (Y ω) j| ≤ (1 : ℝ) * ρ ^ (fine - max 0 (fine - coarse)) := by
    apply Filter.Eventually.of_forall
    intro ω j
    rw [one_mul]
    apply le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge hρ hρ1
      (show fine - max 0 (fine - coarse) ≤ coarse by linarith only [le_max_right 0 (fine - coarse)]))
    fin_cases j <;>
      simpa [coordinate, reference, Y, anglePrefixValue, gridIndex,
        Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hfloor _
  have hpositive : 0 < ∑ ω, p ω := by rw [hp1]; norm_num
  obtain ⟨ω₀, _, _⟩ := (sum_pos_iff_of_nonneg (fun ω _ => hp ω)).mp hpositive
  letI : Nonempty (AnglePrefixAlphabet (ρ ^ fine) R) := ⟨anglePrefixValue _ R (label ω₀)⟩
  letI : Nonempty (AnglePrefixAlphabet (ρ ^ coarse) R) := ⟨anglePrefixValue _ R (label ω₀)⟩
  have hh := Submission.Lib.BR3PacketCut.Information.conditional_grid_entropy_le
    (tableMeasure p) X Y index hinj coordinate reference hρ hρ1 (le_max_left 0 (fine - coarse))
      (by norm_num : (0 : ℝ) ≤ 1) hindex hgeom
  rw [conditional_tableMeasure_eq_obs p hp hp1] at hh
  have heq : Obs.condEnt p X Y = Obs.condEnt p
      (fun ω => gridIndex (16 * ρ ^ fine) (R (label ω)))
      (fun ω => gridIndex (16 * ρ ^ coarse) (R (label ω))) := by
    apply Obs.condEnt_congr
    · intro ω ω'
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    · intro ω ω'
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [heq] at hh
  norm_num at hh
  simpa only [one_div, Real.log_inv, mul_neg] using hh

/-- The ordered version of the angular grid capacity bound. -/
theorem angular_prefix_refinement_cost {Ω : Type*} [Fintype Ω] {m : ℕ}
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (label : Ω → Fin m) (R : Fin m → ℂ) {ρ coarse fine : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hdepth : coarse ≤ fine) :
    Obs.condEnt p (fun ω => gridIndex (16 * ρ ^ fine) (R (label ω)))
      (fun ω => gridIndex (16 * ρ ^ coarse) (R (label ω))) ≤
      2 * ((fine - coarse) * Real.log (1 / ρ) + Real.log 7) := by
  simpa only [max_eq_right (sub_nonneg.mpr hdepth)] using
    angular_prefix_refinement_cost_all p hp hp1 label R (coarse := coarse) (fine := fine) hρ hρ1

/-- The same capacity estimate with an arbitrary retained particle/time
conditioning variable. No angular nesting or independence is assumed. -/
theorem angular_prefix_condEnt_increment {Ω Y : Type*} [Fintype Ω] [DecidableEq Y] {m : ℕ}
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (label : Ω → Fin m) (R : Fin m → ℂ) (base : Ω → Y) {ρ coarse fine : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hdepth : coarse ≤ fine) :
    Obs.condEnt p (fun ω => gridIndex (16 * ρ ^ fine) (R (label ω))) base ≤
      Obs.condEnt p (fun ω => gridIndex (16 * ρ ^ coarse) (R (label ω))) base +
        2 * ((fine - coarse) * Real.log (1 / ρ) + Real.log 7) := by
  classical
  have hh := angular_prefix_refinement_cost p hp hp1 label R hρ hρ1 hdepth
  have hc := Obs.condEnt_sub_condEnt_le hp hp1 base
    (fun ω => gridIndex (16 * ρ ^ coarse) (R (label ω)))
    (fun ω => gridIndex (16 * ρ ^ fine) (R (label ω)))
  linarith only [hh, hc]

end Submission.Obl.br3_selected_profile_affine_block_laws
