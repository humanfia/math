/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/ReversePopulation.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, commit4a255645.
-- Existing source attributions are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.TerminalGraph
import Submission.Lib.BR3AffineGain.SamplingCore.PointGrid

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PreparedDualGain (reverseFibre)
open Submission.Lib.BR3AffineGain.SamplingCore (pointCell pointCell_close pointCell_card)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning (grid)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Duality

/-- An original incidence ball cap extends above the unit radius using
the total original edge population. -/
theorem forward_ball_bound_all {ρ C d I : ℝ}
    (hC : 1 ≤ C) (hd : 0 ≤ d) (hI : 0 ≤ I)
    (P : Finset Plane) (G : Plane → Finset Plane)
    (hmass : (∑ x ∈ P, ((G x).card : ℝ)) ≤ I)
    (hball : ∀ z r, ρ ≤ r → r ≤ 1 →
      (∑ x ∈ P, (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤ C * r ^ d * I) :
    ∀ z r, ρ ≤ r → 0 ≤ r →
      (∑ x ∈ P, (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤ C * r ^ d * I := by
  classical
  intro z r hρr hr
  by_cases hr1 : r ≤ 1
  · exact hball z r hρr hr1
  · have hpow : 1 ≤ r ^ d := Real.one_le_rpow (le_of_not_ge hr1) hd
    have hcoef : 1 ≤ C * r ^ d := by nlinarith only [hC, hpow, mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hpow)]
    calc
      _ ≤ ∑ x ∈ P, ((G x).card : ℝ) := sum_le_sum (fun _ _ => Nat.cast_le.mpr (card_filter_le _ _))
      _ ≤ I := hmass
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef hI

/-- Terminal rounding enlarges line balls by at most one original
precision. All mass remains charged to the original forward graph. -/
theorem terminal_forward_ball_le {ρ h C d I : ℝ}
    (hρ : 0 < ρ) (hh : 0 < h) (hsmall : 2 * h ≤ ρ)
    (hC : 0 ≤ C) (hd : 0 ≤ d) (hI : 0 ≤ I)
    (P : Finset Plane) (T G F : Plane → Finset Plane)
    (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hF : ∀ x ∈ P, F x ⊆ terminalSubpencil h P T G x)
    (hball : ∀ z r, ρ ≤ r → 0 ≤ r →
      (∑ x ∈ P, (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤ C * r ^ d * I) :
    ∀ z r, ρ ≤ r →
      (∑ x ∈ P, (((F x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤
        (C * (2 : ℝ) ^ d) * r ^ d * I := by
  intro z r hρr
  have hr : 0 < r := hρ.trans_le hρr
  have hrad : r + 2 * h ≤ 2 * r := by linarith
  calc
    _ ≤ ∑ x ∈ P, (((G x).filter (fun l => dist l z ≤ r + 2 * h)).card : ℝ) :=
      terminalSubpencil_incidence_ball_le hh P T G F hGT hF z r
    _ ≤ C * (r + 2 * h) ^ d * I := hball z _ (by linarith) (by positivity)
    _ ≤ C * (2 * r) ^ d * I := by gcongr
    _ = _ := by rw [Real.mul_rpow (by norm_num) hr.le]; ring

/-- Unit ball caps bound the total population in the bounded chart.
The finite cover uses actual witnesses in occupied quarter-unit cells. -/
theorem card_le_of_unit_ball_cap {C : ℝ} (hC : 0 ≤ C) (A : Finset Plane)
    (hbox : ∀ x ∈ A, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hcap : ∀ z : Plane, ((A.filter (fun x => dist x z ≤ 1)).card : ℝ) ≤ C) :
    (A.card : ℝ) ≤ 256 * C := by
  classical
  let B := A.image (pointCell (1 / 4))
  have hB : (B.card : ℝ) ≤ 256 := by
    convert (pointCell_card (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) A hbox) using 1 <;> norm_num
  have hcell (b : Fin 2 → ℤ) (hb : b ∈ B) :
      ((A.filter (fun x => pointCell (1 / 4) x = b)).card : ℝ) ≤ C := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    apply le_trans (b := ((A.filter (fun y => dist y x ≤ 1)).card : ℝ)) ?_ (hcap x)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y hy
    obtain ⟨hyA, hyx⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hyA, (pointCell_close (by norm_num : (0 : ℝ) < 1 / 4) hyx).le.trans
      (by norm_num)⟩
  calc
    (A.card : ℝ) = ∑ b ∈ B, ((A.filter (fun x => pointCell (1 / 4) x = b)).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_fiberwise (s := A) (f := pointCell (1 / 4))
        (t := B) (fun x hx => mem_image_of_mem _ hx)
    _ ≤ ∑ _b ∈ B, C := sum_le_sum hcell
    _ = (B.card : ℝ) * C := by simp
    _ ≤ 256 * C := mul_le_mul_of_nonneg_right hB hC

/-- The sharp terminal support bound passes to every actual reverse
fibre of a selected rounded graph. Original points are never rounded. -/
theorem terminal_reverse_ball_le {ρ : ℝ} (N n : ℕ)
    (P : Finset Plane) (T G F : Plane → Finset Plane)
    (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hF : ∀ x ∈ P, F x ⊆ terminalSubpencil (mesh N n) P T G x)
    (K : Plane → ℝ → ℝ)
    (hcell : ∀ (b : ℤ × ℤ) (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => (∃ v ∈ G x, grid (mesh N n) v = b) ∧ dist x z ≤ r)).card : ℝ) ≤ K z r) :
    ∀ (l z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      (((reverseFibre P F l).filter (fun x => dist x z ≤ r)).card : ℝ) ≤ K z r := by
  classical
  intro l z r hρr hr1
  refine le_trans (b := ((P.filter (fun x =>
      (∃ v ∈ G x, grid (mesh N n) v = grid (mesh N n) l) ∧ dist x z ≤ r)).card : ℝ))
    ?_ (hcell _ z r hρr hr1)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hxR, hxball⟩ := mem_filter.mp hx
  obtain ⟨hxP, hl⟩ := mem_filter.mp hxR
  obtain ⟨v, hv, hvl⟩ := mem_image.mp (hF x hxP hl)
  have hvU : v ∈ P.biUnion T := mem_biUnion.mpr ⟨x, hxP, hGT x hxP hv⟩
  exact mem_filter.mpr ⟨hxP, ⟨v, hv,
    ((Submission.Obl.br3_rw_sharp_joint_reverse_pruning.gridRep_spec hvU).2).symm.trans
      (congrArg (grid (mesh N n)) hvl)⟩, hxball⟩

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
