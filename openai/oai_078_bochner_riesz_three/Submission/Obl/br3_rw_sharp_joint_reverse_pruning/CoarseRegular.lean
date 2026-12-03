/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/CoarseRegular.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Config
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.CoarsePopulations
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.SelectedCells

/-!
# A coarse configuration with its actual occupied pencil count

Exact populations eliminate the logarithmic cell-population loss. Each
pencil may choose its own residue class, because the configuration requires
separation within each attached pencil.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators
open Submission.Obl.br3_rw_critical_endpoint.Boot
  (cellRep cellRep_spec cellRep_mem_image SameRes rep_sep card_image_rep)

theorem exists_cell_residue_class (I : Finset (ℤ × ℤ)) (hI : I.Nonempty) :
    ∃ C : Finset (ℤ × ℤ), C ⊆ I ∧ C.Nonempty ∧
      (I.card : ℝ) ≤ 16 * C.card ∧ ∀ c ∈ C, ∀ c' ∈ C, SameRes c c' := by
  classical
  let col : ℤ × ℤ → ZMod 4 × ZMod 4 := fun c => (c.1, c.2)
  have hb : (univ : Finset (ZMod 4 × ZMod 4)).card • ((I.card : ℝ) / 16) ≤ I.card := by
    norm_num [nsmul_eq_mul]
    exact le_of_eq (by ring)
  obtain ⟨b, _, hmean⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (fun _ (_ : _ ∈ I) => mem_univ (col _)) univ_nonempty hb
  let C := I.filter (fun c => col c = b)
  have hcard : (I.card : ℝ) ≤ 16 * C.card := by
    change (I.card : ℝ) / 16 ≤ C.card at hmean
    linarith
  have hC : C.Nonempty := by
    apply card_pos.mp
    have hIp : (0 : ℝ) < I.card := Nat.cast_pos.mpr hI.card_pos
    have : (0 : ℝ) < C.card := by nlinarith
    exact_mod_cast this
  refine ⟨C, filter_subset _ _, hC, hcard, ?_⟩
  intro c hc c' hc'
  have heq : col c = col c' := (mem_filter.mp hc).2.trans (mem_filter.mp hc').2.symm
  exact ⟨(ZMod.intCast_eq_intCast_iff' _ _ 4).mp (congrArg Prod.fst heq),
    (ZMod.intCast_eq_intCast_iff' _ _ 4).mp (congrArg Prod.snd heq)⟩

/-- Transfer an estimate at the original dimensions to actual coarse cells,
retaining the entire common occupied-pencil count up to a fixed factor. -/
theorem coarse_regular_bound {δ h A s d ηc c b : ℝ} {F pP pT : ℕ}
    (hδ : 0 < δ) (hδh : δ ≤ h) (hA : 0 ≤ A)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hc : 0 ≤ c) (hloss : 128 * A ≤ (3 * h) ^ (-ηc))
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
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ δ) :
    c * (3 * h) ^ b * ((F : ℝ) / 16) ≤
      (((P.biUnion T).image (grid h)).card : ℝ) := by
  classical
  have hh : 0 < h := hδ.trans_le hδh
  let U := P.biUnion T
  obtain ⟨Cp, hCp, hCpne, hCpcard, hCpres⟩ :=
    exists_cell_residue_class (P.image (grid h)) (hP.image _)
  let repP := cellRep P h
  have hrepP : ∀ v ∈ Cp, repP v ∈ P ∧ grid h (repP v) = v :=
    fun v hv => cellRep_mem_image (hCp hv)
  let Pc := Cp.image repP
  have hPcP : Pc ⊆ P := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact (hrepP v hv).1
  have hsel : ∀ x : Plane, ∃ C : Finset (ℤ × ℤ), x ∈ P →
      C ⊆ (T x).image (grid h) ∧ C.Nonempty ∧ (F : ℝ) ≤ 16 * C.card ∧
        ∀ v ∈ C, ∀ v' ∈ C, SameRes v v' := by
    intro x
    by_cases hx : x ∈ P
    · have hne : ((T x).image (grid h)).Nonempty := card_pos.mp (by rw [hTcount x hx]; exact hF)
      obtain ⟨C, hC, hCne, hCcard, hCres⟩ := exists_cell_residue_class _ hne
      exact ⟨C, fun _ => ⟨hC, hCne, by simpa only [hTcount x hx] using hCcard, hCres⟩⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  choose Cl hCl using hsel
  let repU := cellRep U h
  have hrepU : ∀ x ∈ P, ∀ v ∈ Cl x, repU v ∈ U ∧ grid h (repU v) = v := by
    intro x hx v hv
    obtain ⟨l, hl, hlv⟩ := mem_image.mp ((hCl x hx).1 hv)
    exact cellRep_spec ⟨l, mem_biUnion.mpr ⟨x, hx, hl⟩, hlv⟩
  let Tc : Plane → Finset Plane := fun x => (Cl x).image repU
  have hTccard : ∀ x ∈ P, (Tc x).card = (Cl x).card :=
    fun x hx => card_image_rep repU (fun v hv => (hrepU x hx v hv).2)
  let mc : ℕ := ⌈(F : ℝ) / 16⌉₊
  have hmc : 0 < mc := Nat.ceil_pos.mpr (by positivity)
  have hmcF : (F : ℝ) / 16 ≤ mc := Nat.le_ceil _
  have hmcTc : ∀ x ∈ Pc, mc ≤ (Tc x).card := by
    intro x hx
    apply Nat.ceil_le.mpr
    rw [hTccard x (hPcP hx)]
    have := (hCl x (hPcP hx)).2.2.1
    linarith
  have hprune : ∀ x : Plane, ∃ Q : Finset Plane, Q ⊆ Tc x ∧ (x ∈ Pc → Q.card = mc) := by
    intro x
    by_cases hx : x ∈ Pc
    · obtain ⟨Q, hQ, hQcard⟩ := exists_subset_card_eq (hmcTc x hx)
      exact ⟨Q, hQ, fun _ => hQcard⟩
    · exact ⟨∅, empty_subset _, fun h => (hx h).elim⟩
  choose Q hQ using hprune
  have hcfg : Cfg (3 * h) ηc s d Pc mc Q := by
    apply cfg_of_selected_cells hδ hδh hA hs hs2 hd hd2
      (show 8 * A * 16 ≤ (3 * h) ^ (-ηc) by convert hloss using 1; ring)
      P T hPbox hpP hpT hmc hPpop hPfrost Cp hCp hCpne hCpres repP hrepP hCpcard
      Cl (fun x hx => (hCl x (hPcP hx)).1)
      (fun x hx => (hCl x (hPcP hx)).2.2.2) repU
      (fun x hx v hv => ?_) (fun x hx => hTpop x (hPcP hx))
      (fun x hx => hTfrost x (hPcP hx)) (fun x hx => ?_)
      (fun x hx => hinc x (hPcP hx)) Q (fun x hx => ⟨(hQ x).1, (hQ x).2 hx⟩)
    · obtain ⟨y, hy, hl⟩ := mem_biUnion.mp (hrepU x (hPcP hx) v hv).1
      exact ⟨hTbox y hy _ hl, (hrepU x (hPcP hx) v hv).2⟩
    · rw [hTcount x (hPcP hx)]
      linarith
  have hunion : Pc.biUnion Q ⊆ (U.image (grid h)).image repU := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ((hQ x).1 hl)
    have hvU := (hrepU x (hPcP hx) v hv).1
    exact mem_image.mpr ⟨v, by
      have hcell := (hrepU x (hPcP hx) v hv).2
      exact mem_image.mpr ⟨repU v, hvU, hcell⟩, rfl⟩
  have hU : ((Pc.biUnion Q).card : ℝ) ≤ ((U.image (grid h)).card : ℝ) := by
    exact_mod_cast (card_le_card hunion).trans card_image_le
  exact (mul_le_mul_of_nonneg_left hmcF (by positivity : 0 ≤ c * (3 * h) ^ b)).trans
    ((hB Pc mc Q hcfg).trans hU)

/-- The coarse bound directly from the original frozen configuration and its
two exact population hypotheses at the working mesh. -/
theorem coarse_regular_cfg_bound {ρ h η s d ηc c b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρh : ρ ≤ h) (hη : 0 ≤ η)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hc : 0 ≤ c) (hloss : 128 * ρ ^ (-η) ≤ (3 * h) ^ (-ηc))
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
    {x₀ : Plane} (hx₀ : x₀ ∈ P) :
    c * (3 * h) ^ b * ((((T x₀).image (grid h)).card : ℝ) / 16) ≤
      (((P.biUnion T).image (grid h)).card : ℝ) := by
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
  have hbound := coarse_regular_bound hρ hρh (by positivity : 0 ≤ ρ ^ (-η)) hs hs2 hd hd2
    hc hloss hB P T hne hbox hpP hpT hF hPpop
    (count_frostman_all_radii P hA hd hPnc) hcount
    (fun x hx v hv => hpop v x (mem_filter.mpr ⟨hx, hv⟩))
    (fun x hx => (hT x hx).2.1)
    (fun x hx => count_frostman_all_radii (T x) hA hs (hT x hx).2.2.2.1)
    (fun x hx => (hT x hx).2.2.2.2)
  simpa only [hcount x₀ hx₀] using hbound

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
