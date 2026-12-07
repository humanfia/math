/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/CoarseDense.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.CoarseRegular
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GraphPruning
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.SelectedCells

/-!
# The coarse estimate on a retained incidence graph

The selected points need not have equal cell populations. Their occupied
cells are measured against the original equal-population point set.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators
open Submission.Obl.br3_rw_critical_endpoint.Boot
  (cellRep cellRep_mem_image cellRep_spec SameRes card_image_rep)

theorem coarse_dense_bound {δ h A s d ηc c b q : ℝ} {F pP pT : ℕ}
    (hδ : 0 < δ) (hδh : δ ≤ h) (hA : 0 ≤ A)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hc : 0 ≤ c) (hq : 0 < q) (hloss : 256 * A / q ≤ (3 * h) ^ (-ηc))
    (hB : ∀ (Pc : Finset Plane) (mc : ℕ) (Tc : Plane → Finset Plane),
      Cfg (3 * h) ηc s d Pc mc Tc →
        c * (3 * h) ^ b * mc ≤ ((Pc.biUnion Tc).card : ℝ))
    (P : Finset Plane) (T : Plane → Finset Plane)
    (hP : P.Nonempty) (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hpP : 0 < pP) (hpT : 0 < pT) (hF : 0 < F)
    (hPpop : ∀ v ∈ P.image (grid h), (P.filter (fun x => grid h x = v)).card = pP)
    (hPfrost : ∀ (z : Plane) (r : ℝ), δ ≤ r →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A * r ^ d * P.card)
    (hTcount : ∀ x ∈ P, ((T x).image (grid h)).card = F)
    (hTpop : ∀ x ∈ P, ∀ v ∈ (T x).image (grid h),
      ((T x).filter (fun l => grid h l = v)).card = pT)
    (hTbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hTfrost : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), δ ≤ r →
      (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ A * r ^ s * (T x).card)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ δ)
    (H : Finset (ℤ × ℤ))
    (hmass : q * (P.card : ℝ) * F ≤
      ∑ x ∈ P, ((((T x).image (grid h)) ∩ H).card : ℝ)) :
    c * (3 * h) ^ b * (q * F / 32) ≤ (H.card : ℝ) := by
  classical
  have hh : 0 < h := hδ.trans_le hδh
  let D := fun x => ((T x).image (grid h)) ∩ H
  have hcap : ∀ x ∈ P, ((D x).card : ℝ) ≤ F := by
    intro x hx
    rw [← hTcount x hx]
    exact_mod_cast card_le_card inter_subset_left
  obtain ⟨G, hGP, hG, hGcard, hGdegree⟩ :=
    exists_many_large_rows P (fun x => ((D x).card : ℝ)) hP hq
      (Nat.cast_pos.mpr hF) hcap hmass
  have hGcells := occupied_cells_retained P G (grid h) hpP hGP hPpop hGcard
  obtain ⟨Cp, hCp, hCpne, hCpcard, hCpres⟩ :=
    exists_cell_residue_class (G.image (grid h)) (hG.image _)
  let repG := cellRep G h
  let Pc := Cp.image repG
  have hrepG : ∀ v ∈ Cp, repG v ∈ G ∧ grid h (repG v) = v :=
    fun v hv => cellRep_mem_image (hCp hv)
  have hPcG : Pc ⊆ G := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact (hrepG v hv).1
  have hPcP : Pc ⊆ P := hPcG.trans hGP
  have hPretain : ((P.image (grid h)).card : ℝ) ≤ (32 / q) * Cp.card := by
    calc
      _ ≤ (32 * (Cp.card : ℝ)) / q := by
        apply (le_div_iff₀ hq).mpr
        nlinarith [hGcells.trans hCpcard]
      _ = _ := by ring
  have hsel : ∀ x : Plane, ∃ C : Finset (ℤ × ℤ), x ∈ G →
      C ⊆ D x ∧ C.Nonempty ∧ q * F / 32 ≤ (C.card : ℝ) ∧
        ∀ v ∈ C, ∀ v' ∈ C, SameRes v v' := by
    intro x
    by_cases hx : x ∈ G
    · have hD : (D x).Nonempty := by
        apply card_pos.mp
        have : (0 : ℝ) < (D x).card :=
          (by positivity : (0 : ℝ) < (q / 2) * F).trans_le (hGdegree x hx)
        exact_mod_cast this
      obtain ⟨C, hC, hCne, hCcard, hCres⟩ := exists_cell_residue_class _ hD
      exact ⟨C, fun _ => ⟨hC, hCne, by linarith [hGdegree x hx], hCres⟩⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  choose Cl hCl using hsel
  let U := P.biUnion T
  let repU := cellRep U h
  have hrepU : ∀ x ∈ G, ∀ v ∈ Cl x, repU v ∈ U ∧ grid h (repU v) = v := by
    intro x hx v hv
    have hvT := (mem_inter.mp ((hCl x hx).1 hv)).1
    obtain ⟨l, hl, hlv⟩ := mem_image.mp hvT
    exact cellRep_spec ⟨l, mem_biUnion.mpr ⟨x, hGP hx, hl⟩, hlv⟩
  let Tc : Plane → Finset Plane := fun x => (Cl x).image repU
  have hTccard : ∀ x ∈ G, (Tc x).card = (Cl x).card :=
    fun x hx => card_image_rep repU (fun v hv => (hrepU x hx v hv).2)
  let mc : ℕ := ⌈q * F / 32⌉₊
  have hmc : 0 < mc := Nat.ceil_pos.mpr (by positivity)
  have hmcF : q * F / 32 ≤ (mc : ℝ) := Nat.le_ceil _
  have hmcTc : ∀ x ∈ Pc, mc ≤ (Tc x).card := by
    intro x hx
    apply Nat.ceil_le.mpr
    rw [hTccard x (hPcG hx)]
    exact (hCl x (hPcG hx)).2.2.1
  have hprune : ∀ x : Plane, ∃ Q : Finset Plane, Q ⊆ Tc x ∧ (x ∈ Pc → Q.card = mc) := by
    intro x
    by_cases hx : x ∈ Pc
    · obtain ⟨Q, hQ, hQcard⟩ := exists_subset_card_eq (hmcTc x hx)
      exact ⟨Q, hQ, fun _ => hQcard⟩
    · exact ⟨∅, empty_subset _, fun h => (hx h).elim⟩
  choose Q hQ using hprune
  have hcfg : Cfg (3 * h) ηc s d Pc mc Q := by
    apply cfg_of_selected_cells hδ hδh hA hs hs2 hd hd2
      (show 8 * A * (32 / q) ≤ (3 * h) ^ (-ηc) by convert hloss using 1; ring)
      P T hPbox hpP hpT hmc hPpop hPfrost Cp
      (hCp.trans (image_subset_image hGP)) hCpne hCpres repG
      (fun v hv => ⟨hGP (hrepG v hv).1, (hrepG v hv).2⟩) hPretain
      Cl (fun x hx => (hCl x (hPcG hx)).1.trans inter_subset_left)
      (fun x hx => (hCl x (hPcG hx)).2.2.2) repU
      (fun x hx v hv => ?_) (fun x hx => hTpop x (hPcP hx))
      (fun x hx => hTfrost x (hPcP hx)) (fun x hx => ?_)
      (fun x hx => hinc x (hPcP hx)) Q (fun x hx => ⟨(hQ x).1, (hQ x).2 hx⟩)
    · obtain ⟨y, hy, hl⟩ := mem_biUnion.mp (hrepU x (hPcG hx) v hv).1
      exact ⟨hTbox y hy _ hl, (hrepU x (hPcG hx) v hv).2⟩
    · rw [hTcount x (hPcP hx)]
      calc
        (F : ℝ) ≤ (32 * (mc : ℝ)) / q := by
          apply (le_div_iff₀ hq).mpr
          nlinarith
        _ = (32 / q) * mc := by ring
  have hunion : Pc.biUnion Q ⊆ H.image repU := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ((hQ x).1 hl)
    exact mem_image_of_mem _ (mem_inter.mp ((hCl x (hPcG hx)).1 hv)).2
  have hU : ((Pc.biUnion Q).card : ℝ) ≤ (H.card : ℝ) := by
    exact_mod_cast (card_le_card hunion).trans card_image_le
  exact (mul_le_mul_of_nonneg_left hmcF (by positivity : 0 ≤ c * (3 * h) ^ b)).trans
    ((hB Pc mc Q hcfg).trans hU)

/-- Dense coarse graph transfer in the shared frozen-input wrapper. -/
theorem coarse_dense_cfg_bound {ρ h η s d ηc c b q : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρh : ρ ≤ h) (hη : 0 ≤ η)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hc : 0 ≤ c) (hq : 0 < q) (hloss : 256 * ρ ^ (-η) / q ≤ (3 * h) ^ (-ηc))
    (hB : ∀ (Pc : Finset Plane) (mc : ℕ) (Tc : Plane → Finset Plane),
      Cfg (3 * h) ηc s d Pc mc Tc →
        c * (3 * h) ^ b * mc ≤ ((Pc.biUnion Tc).card : ℝ))
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane)
    (hcfg : Cfg ρ η s d P m T)
    (hregP : ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => grid h z = grid h x)).card =
        (P.filter (fun z => grid h z = grid h y)).card)
    (hregT : ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => grid h z = grid h l)).card =
        ((T y).filter (fun z => grid h z = grid h l')).card)
    {x₀ : Plane} (hx₀ : x₀ ∈ P) (H : Finset (ℤ × ℤ))
    (hmass : q * (P.card : ℝ) * ((T x₀).image (grid h)).card ≤
      ∑ x ∈ P, ((((T x).image (grid h)) ∩ H).card : ℝ)) :
    c * (3 * h) ^ b * (q * ((T x₀).image (grid h)).card / 32) ≤ (H.card : ℝ) := by
  classical
  obtain ⟨hne, hbox, _, hPnc, hm, hT⟩ := hcfg
  let pP := (P.filter (fun z => grid h z = grid h x₀)).card
  have hpP : 0 < pP := card_pos.mpr ⟨x₀, mem_filter.mpr ⟨hx₀, rfl⟩⟩
  have hPpop : ∀ v ∈ P.image (grid h),
      (P.filter (fun x => grid h x = v)).card = pP := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact hregP x hx x₀ hx₀
  obtain ⟨pT, F, hpT, hF, _, hcount, hpop, _⟩ :=
    exists_common_cell_data hne hm (fun x hx => (hT x hx).1) hregT
  have hA : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  rw [hcount x₀ hx₀] at hmass ⊢
  exact coarse_dense_bound hρ hρh (by positivity : 0 ≤ ρ ^ (-η)) hs hs2 hd hd2
    hc hq hloss hB P T hne hbox hpP hpT hF hPpop
    (count_frostman_all_radii P hA hd hPnc) hcount
    (fun x hx v hv => hpop v x (mem_filter.mpr ⟨hx, hv⟩))
    (fun x hx => (hT x hx).2.1)
    (fun x hx => count_frostman_all_radii (T x) hA hs (hT x hx).2.2.2.1)
    (fun x hx => (hT x hx).2.2.2.2) H hmass

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
