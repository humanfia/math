/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/SelectedCells.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Config
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.CoarsePopulations
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GridIncidences

/-!
# Coarse configurations after selecting actual rows and cells

The population bounds refer to the original point set and attached pencils.
The selected point representatives may be chosen from an arbitrary retained
row set. The two displayed retention bounds pay for that selection.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open Submission.Obl.br3_rw_critical_endpoint.Boot (SameRes rep_sep)

theorem cfg_of_selected_cells {δ h A s d ηc L : ℝ} {pP pT mc : ℕ}
    (hδ : 0 < δ) (hδh : δ ≤ h) (hA : 0 ≤ A)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hloss : 8 * A * L ≤ (3 * h) ^ (-ηc))
    (P : Finset Plane) (T : Plane → Finset Plane)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hpP : 0 < pP) (hpT : 0 < pT) (hmc : 0 < mc)
    (hPpop : ∀ v ∈ P.image (grid h), (P.filter (fun x => grid h x = v)).card = pP)
    (hPfrost : ∀ (z : Plane) (r : ℝ), δ ≤ r →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A * r ^ d * P.card)
    (Cp : Finset (ℤ × ℤ)) (hCp : Cp ⊆ P.image (grid h)) (hCpne : Cp.Nonempty)
    (hCpres : ∀ v ∈ Cp, ∀ v' ∈ Cp, SameRes v v')
    (repP : ℤ × ℤ → Plane) (hrepP : ∀ v ∈ Cp, repP v ∈ P ∧ grid h (repP v) = v)
    (hPretain : ((P.image (grid h)).card : ℝ) ≤ L * Cp.card)
    (Cl : Plane → Finset (ℤ × ℤ))
    (hCl : ∀ x ∈ Cp.image repP, Cl x ⊆ (T x).image (grid h))
    (hClres : ∀ x ∈ Cp.image repP, ∀ v ∈ Cl x, ∀ v' ∈ Cl x, SameRes v v')
    (repU : ℤ × ℤ → Plane)
    (hrepU : ∀ x ∈ Cp.image repP, ∀ v ∈ Cl x,
      (|repU v 0| ≤ 1 ∧ |repU v 1| ≤ 1) ∧ grid h (repU v) = v)
    (hTpop : ∀ x ∈ Cp.image repP, ∀ v ∈ (T x).image (grid h),
      ((T x).filter (fun l => grid h l = v)).card = pT)
    (hTfrost : ∀ x ∈ Cp.image repP, ∀ (z : Plane) (r : ℝ), δ ≤ r →
      (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ A * r ^ s * (T x).card)
    (hTretain : ∀ x ∈ Cp.image repP, (((T x).image (grid h)).card : ℝ) ≤ L * mc)
    (hinc : ∀ x ∈ Cp.image repP, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ δ)
    (Q : Plane → Finset Plane)
    (hQ : ∀ x ∈ Cp.image repP, Q x ⊆ (Cl x).image repU ∧ (Q x).card = mc) :
    Cfg (3 * h) ηc s d (Cp.image repP) mc Q := by
  classical
  let Pc := Cp.image repP
  have hh : 0 < h := hδ.trans_le hδh
  have hPcP : Pc ⊆ P := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact (hrepP v hv).1
  have hPcnc := coarse_rep_nonconcentrated hδ hδh hA hd hd2 P hpP hPpop hPfrost
    Cp hCp repP (fun v hv => (hrepP v hv).2) hPretain
  refine ⟨hCpne.image _, fun x hx => hPbox x (hPcP hx), ?_, ?_, hmc, ?_⟩
  · exact rep_sep hh hCpres repP (fun v hv => (hrepP v hv).2)
  · intro z r hr hr1
    exact (hPcnc z r hr hr1).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hloss (Real.rpow_nonneg (by linarith : 0 ≤ r) d))
        (Nat.cast_nonneg _))
  · intro x hx
    refine ⟨(hQ x hx).2, ?_, ?_, ?_, ?_⟩
    · intro l hl
      obtain ⟨v, hv, rfl⟩ := mem_image.mp ((hQ x hx).1 hl)
      exact (hrepU x hx v hv).1
    · intro l hl l' hl' hne
      exact rep_sep hh (hClres x hx) repU (fun v hv => (hrepU x hx v hv).2)
        l ((hQ x hx).1 hl) l' ((hQ x hx).1 hl') hne
    · intro z r hr _
      have hr0 : 0 < r := by linarith
      have hnear := coarse_rep_ball_le hδ hδh hA hs hs2 (T x) hpT
        (hTpop x hx) (hTfrost x hx) (Cl x) (hCl x hx) repU
        (fun v hv => (hrepU x hx v hv).2) z r (by linarith)
      rw [(hQ x hx).2]
      calc
        _ ≤ ((((Cl x).image repU).filter (fun l => dist l z ≤ r)).card : ℝ) := by
          exact_mod_cast card_le_card (filter_subset_filter _ (hQ x hx).1)
        _ ≤ 8 * A * r ^ s * ((T x).image (grid h)).card := hnear
        _ ≤ 8 * A * r ^ s * (L * mc) :=
          mul_le_mul_of_nonneg_left (hTretain x hx) (by positivity)
        _ = (8 * A * L) * r ^ s * mc := by ring
        _ ≤ (3 * h) ^ (-ηc) * r ^ s * mc := by gcongr
    · intro l hl
      obtain ⟨v, hv, rfl⟩ := mem_image.mp ((hQ x hx).1 hl)
      obtain ⟨l₀, hl₀, hl₀v⟩ := mem_image.mp ((hCl x hx) hv)
      have hclose := Submission.Obl.br3_rw_critical_endpoint.Boot.coord_close_of_cell_eq hh
        ((hrepU x hx v hv).2.trans hl₀v.symm)
      have hchange := residual_line_change (hPbox x (hPcP hx)).1 hclose.1.le hclose.2.le
      have hbase := hinc x hx l₀ hl₀
      have htriangle := abs_sub_le (Submission.Lib.BR3Incidence.residual x (repU v))
        (Submission.Lib.BR3Incidence.residual x l₀) 0
      simp only [sub_zero] at htriangle
      change |Submission.Lib.BR3Incidence.residual x (repU v)| ≤ 3 * h
      change |Submission.Lib.BR3Incidence.residual x l₀| ≤ δ at hbase
      linarith

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
