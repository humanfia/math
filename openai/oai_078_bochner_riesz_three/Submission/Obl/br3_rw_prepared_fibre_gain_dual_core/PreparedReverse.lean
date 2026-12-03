/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/PreparedReverse.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, commit4a255645.
-- Existing source attributions are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.ReverseConfiguration
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.ReversePopulation
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.ReverseLayerBounds
import Submission.Lib.BR3AffineGain.SamplingCore.Packing
import Submission.Lib.BR3AffineGain.SamplingCore.Scales
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Numerics

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane Nonconcentrated residual)
open Submission.Lib.BR3PreparedDualGain
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning (grid)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Duality

/-- Under a small-union failure, actual sharp forward and reverse
populations produce a genuine balanced dual configuration. Its edge mass
and the separation of all used original points are retained explicitly
for subsequent dual regularization and primal transposition. -/
theorem exists_prepared_reverse_configuration {σ Δ t η : ℝ}
    (hσ : 0 ≤ σ) (hΔ : 0 ≤ Δ) (ht : 0 ≤ t) (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ e ≤ η / 32 ∧ ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 → ρ / 4 < mesh N (n - 1) →
      ∀ (P : Finset Plane) (m : ℕ) (T G : Plane → Finset Plane),
      P.Nonempty → 0 < m →
      (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
      (∀ x ∈ P, (T x).card = m) →
      (∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) →
      (∀ x ∈ P, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') →
      (∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ) →
      (∀ x ∈ P, G x ⊆ T x) →
      (P.card : ℝ) * m / 2 ≤ ∑ x ∈ P, ((G x).card : ℝ) →
      (∀ z r, ρ ≤ r → r ≤ 1 →
        (∑ x ∈ P, (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤
          ρ ^ (-e) * r ^ Δ * ((P.card : ℝ) * m)) →
      (∀ (c : ℤ × ℤ) (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
        ((P.filter (fun x => (∃ l ∈ G x, grid (mesh N n) l = c) ∧ dist x z ≤ r)).card : ℝ) ≤
          ρ ^ (-e) * r ^ σ * (ρ ^ t * P.card)) →
      ((P.biUnion T).card : ℝ) ≤ ρ ^ (-(t + e)) * m →
      ∃ (F : Plane → Finset Plane) (W : Finset Plane) (M : ℝ),
        (∀ x ∈ P, F x ⊆ terminalSubpencil (mesh N n) P T G x) ∧
        W ⊆ P.biUnion F ∧ W.Nonempty ∧ 0 < M ∧
        Submission.Lib.BR3Incidence.Configuration (2 * ρ) η σ Δ M
          (W.image dual) (Submission.Lib.BR3PreparedDualGain.dualFamily P F) ∧
        (2 * ρ) ^ e * ((P.card : ℝ) * m) ≤
          (4 * (16 * (2 : ℝ) ^ N) ^ 4) * M * W.card ∧
        ρ ^ (t + 4 * e) * P.card ≤ M ∧
        (∀ x ∈ P, ∀ y ∈ P, (F x).Nonempty → (F y).Nonempty →
          x ≠ y → 2 * ρ ≤ dist x y) ∧
        (∀ l ∈ P.biUnion F, ∀ l' ∈ P.biUnion F, l ≠ l' → 2 * ρ ≤ dist l l') := by
  classical
  let e := η / 32
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨Dl, hDl, _, hlayer⟩ := exists_reverse_degree_layer e he
  obtain ⟨Dn, hDn, hnorm⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (half_pos hη) (show 0 < (2 : ℝ) ^ η by positivity)
  obtain ⟨Dp, hDp, hpolyBudget⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (show 0 < (3 : ℝ) by norm_num) (show 0 < 4096 * (2 : ℝ) ^ (7 : ℝ) by positivity)
  refine ⟨e, he, le_rfl, ?_⟩
  intro N _hN
  let A := (16 * (2 : ℝ) ^ N) ^ 4
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨Dm, hDm, hmassBudget⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    he (show 0 < 4 * A by positivity)
  obtain ⟨Df, hDf, hforwardBudget⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (half_pos hη) (show 0 < (4 * A * (2 : ℝ) ^ Δ) * (2 : ℝ) ^ η by positivity)
  refine ⟨min (1 / 4) (min (Dl / 2) (min Dn (min Dp (min Dm Df)))), by positivity, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev P m T G hP hm hPb hPs hTcard hTb hTs hinc
    hGT hGmass hforward hreverse hUcap
  obtain ⟨hρquarter, hρDl, hρDn, hρDp, hρDm, hρDf⟩ :
      ρ < 1 / 4 ∧ ρ < Dl / 2 ∧ ρ < Dn ∧ ρ < Dp ∧ ρ < Dm ∧ ρ < Df := by
    simpa only [lt_min_iff] using hρD
  let δ := 2 * ρ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hPpos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hsmall : 2 * mesh N n ≤ ρ := by linarith
  obtain ⟨F, hF, hFmass, hFsep, _, hFsource⟩ :=
    exists_separated_terminal_graph_with_source_separation hρ hρ1 N n hscale hprev P T G hGT hPs hTs
  have hFT (x : Plane) (hx : x ∈ P) : F x ⊆ terminalPencil (mesh N n) P T x :=
    (hF x hx).trans (terminalSubpencil_subset P T G (hGT x hx))
  have hFU : P.biUnion F ⊆ P.biUnion T := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    exact terminalPencil_subset_original_union P T hx (hFT x hx hl)
  have hmass₀ : (P.card : ℝ) * m ≤ (2 * A) * ∑ x ∈ P, ((F x).card : ℝ) := by
    change (∑ x ∈ P, ((G x).card : ℝ)) ≤ A * ∑ x ∈ P, ((F x).card : ℝ) at hFmass
    linarith
  have hFpos : 0 < ∑ x ∈ P, ((F x).card : ℝ) := by nlinarith [mul_pos hPpos hmpos]
  have hFupper : (∑ x ∈ P, ((F x).card : ℝ)) ≤ (P.card : ℝ) * m := by
    calc
      _ ≤ ∑ _x ∈ P, (m : ℝ) := by
        apply sum_le_sum
        intro x hx
        have hh := terminalPencil_card (mesh_pos N n) hsmall P T hx (hTs x hx)
        rw [← hTcard x hx, ← hh]
        exact Nat.cast_le.mpr (card_le_card (hFT x hx))
      _ = _ := by simp
  have hpacking : (P.card : ℝ) * m ≤ 4096 * ρ ^ (-4 : ℝ) := by
    have hPb' : (P.card : ℝ) ≤ 64 * ρ ^ (-2 : ℝ) := by
      simpa [Real.rpow_neg hρ.le, Real.rpow_ofNat, div_eq_mul_inv] using
        Submission.Lib.BR3AffineGain.SamplingCore.plane_card_le hρ hρ1.le P hPb hPs
    obtain ⟨x, hx⟩ := hP
    have hmb : (m : ℝ) ≤ 64 * ρ ^ (-2 : ℝ) := by
      simpa [hTcard x hx, Real.rpow_neg hρ.le, Real.rpow_ofNat, div_eq_mul_inv] using
        Submission.Lib.BR3AffineGain.SamplingCore.plane_card_le hρ hρ1.le (T x) (hTb x hx) (hTs x hx)
    calc
      _ ≤ (64 * ρ ^ (-2 : ℝ)) * (64 * ρ ^ (-2 : ℝ)) := by gcongr
      _ = _ := by rw [mul_mul_mul_comm, ← Real.rpow_add hρ]; norm_num
  have hpoly : (∑ x ∈ P, ((F x).card : ℝ)) ≤ δ ^ (-7 : ℝ) := by
    apply hFupper.trans (hpacking.trans ?_)
    have hh := coefficient_rpow_le hρ hρ1.le
      (show 0 ≤ 4096 * (2 : ℝ) ^ (7 : ℝ) by positivity)
      (hpolyBudget ρ hρ hρDp) (x := -4) (y := -7) (by norm_num)
    have hmul : (2 : ℝ) ^ (7 : ℝ) * (4096 * ρ ^ (-4 : ℝ)) ≤
        (2 : ℝ) ^ (7 : ℝ) * δ ^ (-7 : ℝ) := by
      calc
        _ = (4096 * (2 : ℝ) ^ (7 : ℝ)) * ρ ^ (-4 : ℝ) := by ring
        _ ≤ ρ ^ (-7 : ℝ) := hh
        _ = _ := by
          dsimp [δ]
          rw [Real.mul_rpow (by norm_num) hρ.le, ← mul_assoc,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          norm_num
    exact le_of_mul_le_mul_left hmul (by positivity : 0 < (2 : ℝ) ^ (7 : ℝ))
  obtain ⟨W, M, hWF, hW, hM, hret, hdeg⟩ :=
    hlayer δ hδ (by dsimp [δ]; linarith) P F hFpos hpoly
  have hmass : δ ^ e * ((P.card : ℝ) * m) ≤ (4 * A) * M * W.card := by
    calc
      _ ≤ δ ^ e * ((2 * A) * ∑ x ∈ P, ((F x).card : ℝ)) := by gcongr
      _ = (2 * A) * (δ ^ e * ∑ x ∈ P, ((F x).card : ℝ)) := by ring
      _ ≤ (2 * A) * ∑ l ∈ W, ((reverseFibre P F l).card : ℝ) := by gcongr
      _ ≤ (2 * A) * ∑ _l ∈ W, 2 * M := by gcongr; exact (hdeg _ ‹_ ∈ W›).2
      _ = _ := by simp; ring
  have hWcap : (W.card : ℝ) ≤ ρ ^ (-(t + e)) * m :=
    (Nat.cast_le.mpr (card_le_card (hWF.trans hFU))).trans hUcap
  have hMstrong : ρ ^ (t + 4 * e) * P.card ≤ M := by
    apply reverse_layer_degree_lower hA hmpos (Real.rpow_pos_of_pos hρ (-(t + e)))
      (Nat.cast_nonneg _) hM.le hmass hWcap
    have hh := coefficient_rpow_le hρ hρ1.le (show 0 ≤ 4 * A by positivity)
      (hmassBudget ρ hρ hρDm) (x := 3 * e) (y := e) (by linarith)
    calc
      _ = (4 * A) * ρ ^ (3 * e) := by rw [mul_assoc, ← Real.rpow_add hρ]; congr 1; ring
      _ ≤ ρ ^ e := hh
      _ ≤ δ ^ e := by dsimp [δ]; exact Real.rpow_le_rpow hρ.le (by linarith) he.le
  have hmassRev : ((P.card : ℝ) * m) ≤ (4 * A * δ ^ (-e)) * M * W.card := by
    have hh := mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg hδ.le (-e))
    have hid : δ ^ (-e) * (δ ^ e * ((P.card : ℝ) * m)) = (P.card : ℝ) * m := by
      rw [← mul_assoc, ← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [hid] at hh
    convert hh using 1 <;> ring
  have hRratio : ρ ^ t * P.card ≤ ρ ^ (-(4 * e)) * M := by
    calc
      _ = ρ ^ (-(4 * e)) * (ρ ^ (t + 4 * e) * P.card) := by
        rw [← mul_assoc, ← Real.rpow_add hρ]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMstrong (by positivity)
  have hpoint : (ρ ^ (-e) * (2 : ℝ) ^ Δ) * (4 * A * δ ^ (-e)) ≤ δ ^ (-η) := by
    calc
      _ ≤ (ρ ^ (-e) * (2 : ℝ) ^ Δ) * (4 * A * ρ ^ (-e)) := by
        have hp : δ ^ (-e) ≤ ρ ^ (-e) :=
          Real.rpow_le_rpow_of_nonpos hρ (by dsimp [δ]; linarith) (neg_nonpos.mpr he.le)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4 * A)) (by positivity)
      _ = (4 * A * (2 : ℝ) ^ Δ) * ρ ^ (-(2 * e)) := by
        rw [show ρ ^ (-(2 * e)) = ρ ^ (-e) * ρ ^ (-e) by
          rw [← Real.rpow_add hρ]; congr 1; ring]
        ring
      _ ≤ _ := Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.doubling_tolerance
        hρ hρ1.le (by dsimp [e]; linarith) (by positivity) (hforwardBudget ρ hρ hρDf)
  have hline : ρ ^ (-e) * ρ ^ (-(4 * e)) ≤ δ ^ (-η) := by
    rw [← Real.rpow_add hρ, show -e + -(4 * e) = -(5 * e) by ring]
    have hh := Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.doubling_tolerance
      hρ hρ1.le (a := 5 * e) (b := η) (by dsimp [e]; linarith)
      (by norm_num : (0 : ℝ) ≤ 1) (by simpa only [one_mul] using hnorm ρ hρ hρDn)
    simpa only [one_mul] using hh
  have hGupper : (∑ x ∈ P, ((G x).card : ℝ)) ≤ (P.card : ℝ) * m := by
    calc
      _ ≤ ∑ x ∈ P, ((T x).card : ℝ) := sum_le_sum (fun x hx => Nat.cast_le.mpr (card_le_card (hGT x hx)))
      _ = _ := by
        have heq : (∑ x ∈ P, ((T x).card : ℝ)) = ∑ _x ∈ P, (m : ℝ) :=
          sum_congr rfl (fun x hx => by rw [hTcard x hx])
        exact heq.trans (by simp)
  have hC : 1 ≤ ρ ^ (-e) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith)
  have hforwardAll := forward_ball_bound_all hC hΔ (show 0 ≤ (P.card : ℝ) * m by positivity)
    P G hGupper hforward
  have hFball := terminal_forward_ball_le hρ (mesh_pos N n) hsmall
    (Real.rpow_nonneg hρ.le (-e)) hΔ (show 0 ≤ (P.card : ℝ) * m by positivity)
    P T G F hGT hF hforwardAll
  have hRball := terminal_reverse_ball_le N n P T G F hGT hF
    (fun _ r => ρ ^ (-e) * r ^ σ * (ρ ^ t * P.card)) hreverse
  refine ⟨F, W, M, hF, hWF, hW, hM, ?_, hmass, hMstrong, hFsource, hFsep⟩
  apply configuration_of_balanced_reverse hδ hM (by positivity) (Real.rpow_nonneg hρ.le (-e))
    (by positivity : 0 ≤ ρ ^ (-(4 * e))) P W F hW hPb hFsource
    (fun l hl => by
      obtain ⟨x, hx, hl⟩ := mem_biUnion.mp (hWF hl)
      obtain ⟨y, hy, hly⟩ := mem_biUnion.mp
        (terminalPencil_subset_original_union P T hx (hFT x hx hl))
      exact hTb y hy l hly)
    (fun l hl l' hl' hne => hFsep l (hWF hl) l' (hWF hl') hne)
    (fun x hx l hl => terminalPencil_incident (mesh_pos N n) hsmall P T hPb hinc hx (hFT x hx hl))
    hdeg hmassRev (by
      intro z r hδr hr1
      exact hFball z r (by dsimp [δ] at hδr; linarith))
    (by
      intro l _ z r hδr hr1
      exact hRball l z r (by dsimp [δ] at hδr; linarith) hr1)
    hRratio hpoint hline

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
