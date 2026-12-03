/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousPartTag.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/HomogeneousPartTag.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 50d9ef21321ffbd83252e32dedb364ddc289bf54.
Source: Submission/Obl/br3_transport_of_cap_bounds/HomogeneousPartTag.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FinitePartTag
import Submission.Lib.BR3Homogenization.CountableHomogenization
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3Transport
open Submission.Lib.BR3Homogenization.CountablePartitions

noncomputable local instance (A₀ : ℕ → ℝ) (k : ℕ) : DecidableEq (Tag A₀ k) :=
  fun a b => Classical.propDecidable (a = b)

variable {Ω : ℕ → Type*} {Parent Child : ℕ → ℕ → Type*}
  [∀ l, Fintype (Ω l)] [∀ l j, Fintype (Parent l j)] [∀ l j, Fintype (Child l j)]
  {A ρ : ℕ → ℝ} {p : ∀ l, Ω l → ℝ}
  {X : ∀ l j, Ω l → Parent l j} {Y : ∀ l j, Ω l → Child l j}

noncomputable def homogeneousPartTag (P : Partition A ρ p X Y) (l : ℕ) :
    Ω l → Option (Tag A (P.stage l)) :=
  finitePartTag (fun z => (P.parts l z).event) (P.kept l)

theorem homogeneousPartTag_mass (P : Partition A ρ p X Y) (l : ℕ)
    {z : Tag A (P.stage l)} (hz : z ∈ P.kept l) :
    fiberMass (p l) (homogeneousPartTag P l) (some z) = (P.parts l z).mass :=
  finitePartTag_fiber_mass (fun z => (P.parts l z).event) (P.kept l) (P.disjoint l) (p l) hz

theorem homogeneousPartTag_retained_mass (P : Partition A ρ p X Y) (l : ℕ) :
    (∑ z ∈ (P.kept l).image some, fiberMass (p l) (homogeneousPartTag P l) z) =
      ∑ z ∈ P.kept l, (P.parts l z).mass := by
  classical
  rw [sum_image (fun _ _ _ _ h => Option.some.inj h)]
  exact sum_congr rfl (fun z hz => homogeneousPartTag_mass P l hz)

theorem homogeneousPartTag_complete_law (P : Partition A ρ p X Y) (l : ℕ)
    {z : Tag A (P.stage l)} (hz : z ∈ P.kept l) :
    completeFiberLaw (p l) (homogeneousPartTag P l) (some z) = (P.parts l z).law :=
  finitePartTag_complete_law (P.parts l) (P.kept l) (P.disjoint l) hz (P.part_mass_pos l z hz)

/-- Adding one discarded-class label does not spoil the subpower
conditioning cost. This uniform estimate precedes every choice of part. -/
theorem homogeneousPartTag_log_card_tendsto (P : Partition A ρ p X Y)
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1)
    (hlim : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun l => Real.log (Fintype.card (Option (Tag A (P.stage l)))) / Real.log (1 / ρ l))
      atTop (𝓝 0) := by
  have he (l : ℕ) : 0 < Real.log (1 / ρ l) := Real.log_pos ((one_lt_div (hρ l)).mpr (hρ1 l))
  have hmesh (k : ℕ) : mesh k ≤ 1 := by
    unfold mesh
    exact (div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hupper (l : ℕ) :
      Real.log (Fintype.card (Option (Tag A (P.stage l)))) / Real.log (1 / ρ l) ≤
        Real.log 2 / Real.log (1 / ρ l) + mesh (P.stage l) := by
    have hbin : 1 ≤ binCount A (P.stage l) := by
      haveI : Nonempty (Tag A (P.stage l)) := ⟨fun _ => 0⟩
      change (1 : ℝ) ≤ (Fintype.card (Tag A (P.stage l)) : ℝ)
      exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos : 0 < Fintype.card (Tag A (P.stage l))))
    have hcard : (Fintype.card (Option (Tag A (P.stage l))) : ℝ) ≤ 2 * binCount A (P.stage l) := by
      rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
      change binCount A (P.stage l) + 1 ≤ 2 * binCount A (P.stage l)
      linarith only [hbin]
    have hquot : binCount A (P.stage l) ≤ binCount A (P.stage l) / mesh (P.stage l) :=
      (le_div_iff₀ (mesh_pos _)).mpr (mul_le_of_le_one_right (binCount_pos _ _).le (hmesh _))
    have hlog : Real.log (Fintype.card (Option (Tag A (P.stage l)))) ≤
        Real.log 2 + Real.log (binCount A (P.stage l) / mesh (P.stage l)) := by
      calc
        _ ≤ Real.log (2 * binCount A (P.stage l)) := Real.log_le_log (by positivity) hcard
        _ = Real.log 2 + Real.log (binCount A (P.stage l)) :=
          Real.log_mul (by norm_num) (binCount_pos _ _).ne'
        _ ≤ _ := add_le_add le_rfl (Real.log_le_log (binCount_pos _ _) hquot)
    have hdiv := div_le_div_of_nonneg_right hlog (he l).le
    rw [add_div] at hdiv
    exact hdiv.trans (add_le_add le_rfl (P.count_cost l))
  have hupperlim : Tendsto (fun l => Real.log 2 / Real.log (1 / ρ l) + mesh (P.stage l)) atTop (𝓝 0) := by
    simpa only [add_zero, Function.comp_def] using
      (tendsto_const_nhds.div_atTop (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim)).add
        (mesh_tendsto.comp P.stage_tendsto)
  apply squeeze_zero (fun l => div_nonneg (Real.log_natCast_nonneg _) (he l).le) hupper hupperlim

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
