/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/PrimalRows.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, commit4a255645.
-- Existing source attributions are retained below.
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GraphPruning
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Frozen
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.GraphProjection

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane Nonconcentrated residual)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal (Configuration)

private theorem normalized_subset_of_fraction {δ d C θ η : ℝ} {A B : Finset Plane}
    (hδ : 0 < δ) (hθ : 0 < θ) (hC : 0 ≤ C)
    (hNC : Nonconcentrated δ d C A) (hBA : B ⊆ A)
    (hret : (θ / 2) * A.card ≤ (B.card : ℝ))
    (hbudget : 2 * C / θ ≤ δ ^ (-η)) : Nonconcentrated δ d (δ ^ (-η)) B := by
  apply (Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.nonconcentrated_subset_card
    hNC hδ hBA ?_).mono_constant hδ hbudget
  calc
    C * (A.card : ℝ) = (2 * C / θ) * ((θ / 2) * A.card) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hret (by positivity)

/-- Select heavy original primal rows and trim to one positive natural
degree. Both original populations retain the same explicit fraction.
No lower Frostman bound or regularity is assumed on the transposed graph. -/
theorem primal_configuration_of_dense_rows {δ η s d θ CP CT : ℝ}
    (hδ : 0 < δ) (hθ : 0 < θ) (hCP : 0 ≤ CP) (hCT : 0 ≤ CT)
    (P : Finset Plane) (m : ℕ) (A B : Plane → Finset Plane)
    (hP : P.Nonempty) (hm : 0 < m)
    (hPb : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPnc : Nonconcentrated δ d CP P)
    (hAcard : ∀ x ∈ P, (A x).card = m)
    (hAb : ∀ x ∈ P, ∀ l ∈ A x, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hAnc : ∀ x ∈ P, Nonconcentrated δ s CT (A x))
    (hBA : ∀ x ∈ P, B x ⊆ A x)
    (hPs : ∀ x ∈ P, ∀ y ∈ P, (B x).Nonempty → (B y).Nonempty →
      x ≠ y → δ ≤ dist x y)
    (hBs : ∀ l ∈ P.biUnion B, ∀ l' ∈ P.biUnion B, l ≠ l' → δ ≤ dist l l')
    (hBinc : ∀ x ∈ P, ∀ l ∈ B x, |residual x l| ≤ δ)
    (hmass : θ * (P.card : ℝ) * m ≤ ∑ x ∈ P, ((B x).card : ℝ))
    (hpoint : 2 * CP / θ ≤ δ ^ (-η)) (hline : 2 * CT / θ ≤ δ ^ (-η)) :
    ∃ (Q : Finset Plane) (m' : ℕ) (W : Plane → Finset Plane),
      Q ⊆ P ∧ Q.Nonempty ∧ (θ / 2) * P.card ≤ (Q.card : ℝ) ∧
      0 < m' ∧ (θ / 2) * m ≤ (m' : ℝ) ∧
      (∀ x ∈ Q, W x ⊆ B x) ∧ Configuration δ η s d m' Q W := by
  classical
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨Q, hQP, hQ, hQret, hlarge⟩ :=
    Submission.Obl.br3_rw_sharp_joint_reverse_pruning.exists_many_large_rows
      P (fun x => ((B x).card : ℝ)) hP hθ hmpos
      (fun x hx => by rw [← hAcard x hx]; exact Nat.cast_le.mpr (card_le_card (hBA x hx))) hmass
  let m' : ℕ := ⌈(θ / 2) * (m : ℝ)⌉₊
  have hmret : (θ / 2) * (m : ℝ) ≤ m' := Nat.le_ceil _
  have hm' : 0 < m' := Nat.cast_pos.mp ((by positivity : 0 < (θ / 2) * (m : ℝ)).trans_le hmret)
  have hchoose (x : Plane) : ∃ S : Finset Plane, x ∈ Q → S ⊆ B x ∧ S.card = m' := by
    by_cases hx : x ∈ Q
    · obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (Nat.ceil_le.mpr (hlarge x hx))
      exact ⟨S, fun _ => ⟨hS, hcard⟩⟩
    · exact ⟨∅, fun hh => (hx hh).elim⟩
  choose W hW using hchoose
  have hWnon (x : Plane) (hx : x ∈ Q) : (W x).Nonempty :=
    card_pos.mp (by rw [(hW x hx).2]; exact hm')
  have hBnon (x : Plane) (hx : x ∈ Q) : (B x).Nonempty := (hWnon x hx).mono (hW x hx).1
  refine ⟨Q, m', W, hQP, hQ, hQret, hm', hmret, (fun x hx => (hW x hx).1), ?_⟩
  apply Configuration.of_frozen hQ (fun x hx => hPb x (hQP hx))
    (fun x hx y hy hne => hPs x (hQP hx) y (hQP hy) (hBnon x hx) (hBnon y hy) hne)
    (normalized_subset_of_fraction hδ hθ hCP hPnc hQP hQret hpoint)
  intro x hx
  have hWA : W x ⊆ A x := (hW x hx).1.trans (hBA x (hQP hx))
  refine ⟨(hW x hx).2, (fun l hl => hAb x (hQP hx) l (hWA hl)), ?_, ?_,
    (fun l hl => hBinc x (hQP hx) l ((hW x hx).1 hl))⟩
  · intro l hl l' hl' hne
    exact hBs l (mem_biUnion.mpr ⟨x, hQP hx, (hW x hx).1 hl⟩)
      l' (mem_biUnion.mpr ⟨x, hQP hx, (hW x hx).1 hl'⟩) hne
  · apply normalized_subset_of_fraction hδ hθ hCT (hAnc x (hQP hx)) hWA ?_ hline
    simpa only [hAcard x (hQP hx), (hW x hx).2] using hmret

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
