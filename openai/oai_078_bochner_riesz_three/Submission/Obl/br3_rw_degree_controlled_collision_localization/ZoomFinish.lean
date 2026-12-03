import Submission.Obl.br3_rw_degree_controlled_collision_localization.CoverRegularization
import Submission.Obl.br3_rw_degree_controlled_collision_localization.TagSupport

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Submission.Obl.br3_rw_degree_controlled_collision_localization
open Submission.Lib.BR3TwoSided (Upper Lower cells)
open scoped BigOperators

/-- A separated zoomed incidence system before simultaneous tree selection. -/
structure ZoomSystem (h ε s d Γ : ℝ) (P : Finset Plane)
    (V : Plane → Finset Plane) : Prop where
  nonempty : P.Nonempty
  box : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1
  sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → h / 2 ≤ dist x y
  upper : Upper (h / 2) (20 * ε) d P
  card : (P.card : ℝ) ≤ (h / 2) ^ (-20 * ε) * (h / 2) ^ (-d)
  cover : ∀ r : ℝ, h / 2 ≤ r → r ≤ 1 →
    ((P.image (cells r)).card : ℝ) * r ^ d ≤ (h / 2) ^ (-20 * ε)
  row : ∀ x ∈ P, (V x).Nonempty ∧
    (∀ l ∈ V x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
    (∀ l ∈ V x, ∀ l' ∈ V x, l ≠ l' → h / 2 ≤ dist l l') ∧
    Upper (h / 2) (20 * ε) s (V x) ∧
    ((V x).card : ℝ) ≤ (h / 2) ^ (-20 * ε) * (h / 2) ^ (-s) ∧
    (∀ r : ℝ, h / 2 ≤ r → r ≤ 1 →
      (((V x).image (cells r)).card : ℝ) * r ^ s ≤ (h / 2) ^ (-20 * ε)) ∧
    (∀ l ∈ V x, |x 1 - l 0 * x 0 - l 1| ≤ h / 2)
  row_min : ∀ x ∈ P, h ^ (-s + 7 * ε) ≤ ((V x).card : ℝ)
  union_bound : h ^ (s + 10 * ε) * (P.biUnion V).card ≤ Γ
  support : (h / 2) ^ (s + 100 * ε) *
    (((P.biUnion V).image (slopeTag (h / 2))).card : ℝ) ≤ 1

/-- The final regularization uses source covers to restore both centered
lower bounds; total slope support survives the actual restrictions. -/
theorem finish_zoom_system {s d ε : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ h Γ : ℝ, 0 < h → h < D → h ≤ 1 →
      h ^ (21 * ε) ≤ (h / 2) ^ (20 * ε) →
      ∀ (P : Finset Plane) (V : Plane → Finset Plane), ZoomSystem h ε s d Γ P V →
      ∃ Q m T, ExactConfiguration (h / 2) (100 * ε) s d Q m T ∧
        LowerPopulation (h / 2) (100 * ε) d Q ∧
        (∀ x ∈ Q, LowerPopulation (h / 2) (100 * ε) s (T x)) ∧
        ((Q.biUnion T).card : ℝ) ≤ h ^ (-100 * ε) * Γ * m ∧
        (h / 2) ^ (s + 100 * ε) ≤ incidenceCollision Q m T (slopeTag (h / 2)) := by
  classical
  obtain ⟨D, hD, hreg⟩ := regularize_cover_system hs hs2 hd hd2
    (show 0 < 20 * ε by positivity)
  refine ⟨D, hD, ?_⟩
  intro h Γ hh hhD hh1 hret P V hS
  have hδ : 0 < h / 2 := by positivity
  have hδ1 : h / 2 ≤ 1 := by linarith
  obtain ⟨Q, m, T, hQP, hT, hQret, hmret, hC, hLP, hLT⟩ :=
    hreg (h / 2) hδ (by linarith) hδ1 P V hS.nonempty hS.box hS.sep
      hS.upper (by simpa only [neg_mul] using hS.card)
      (by simpa only [neg_mul] using hS.cover) (by simpa only [neg_mul] using hS.row)
  have hC' : ExactConfiguration (h / 2) (40 * ε) s d Q m T := by
    simpa only [show 2 * (20 * ε) = 40 * ε by ring] using hC
  have hLP' : LowerPopulation (h / 2) (40 * ε) d Q := by
    simpa only [show 2 * (20 * ε) = 40 * ε by ring] using hLP
  have hLT' : ∀ x ∈ Q, LowerPopulation (h / 2) (40 * ε) s (T x) := by
    simpa only [show 2 * (20 * ε) = 40 * ε by ring] using hLT
  have hsub : Q.biUnion T ⊆ P.biUnion V := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x, hQP hx, hT x hx hl⟩
  have hΓ : 0 ≤ Γ :=
    (show 0 ≤ h ^ (s + 10 * ε) * (P.biUnion V).card by positivity).trans hS.union_bound
  have hm : h ^ (-s + 28 * ε) ≤ (m : ℝ) := by
    obtain ⟨x, hx⟩ := hC'.1
    calc
      _ = h ^ (21 * ε) * h ^ (-s + 7 * ε) := by
        rw [← Real.rpow_add hh]
        congr 1
        ring
      _ ≤ (h / 2) ^ (20 * ε) * (V x).card :=
        mul_le_mul hret (hS.row_min x (hQP hx)) (by positivity) (by positivity)
      _ ≤ m := hmret x hx
  have hcost : ((Q.biUnion T).card : ℝ) ≤ h ^ (-100 * ε) * Γ * m := by
    have hp : 1 ≤ h ^ (s - 90 * ε) * m := by
      calc
        1 ≤ h ^ (-62 * ε) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1 (by linarith)
        _ = h ^ (s - 90 * ε) * h ^ (-s + 28 * ε) := by
          rw [← Real.rpow_add hh]
          congr 1
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hh (s + 10 * ε))).mp
    calc
      h ^ (s + 10 * ε) * ((Q.biUnion T).card : ℝ) ≤
          h ^ (s + 10 * ε) * (P.biUnion V).card :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
      _ ≤ Γ := hS.union_bound
      _ ≤ Γ * (h ^ (s - 90 * ε) * m) := le_mul_of_one_le_right hΓ hp
      _ = h ^ (s + 10 * ε) * (h ^ (-100 * ε) * Γ * m) := by
        have he : h ^ (s + 10 * ε) * h ^ (-100 * ε) = h ^ (s - 90 * ε) := by
          rw [← Real.rpow_add hh]
          congr 1
          ring
        rw [← he]
        ring
  have hsupport : (h / 2) ^ (s + 100 * ε) *
      (((Q.biUnion T).image (slopeTag (h / 2))).card : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hsub)))
      (by positivity)).trans hS.support
  refine ⟨Q, m, T,
    hC'.weaken hδ hδ1 (by linarith), hLP'.weaken hδ hδ1 (by linarith),
    fun x hx => (hLT' x hx).weaken hδ hδ1 (by linarith), hcost, ?_⟩
  exact collision_of_support Q m T (slopeTag (h / 2)) hC'.1 hC'.2.2.2.2.1
    (fun x hx => (hC'.2.2.2.2.2 x hx).1) (by positivity) hsupport


end Submission.Obl.br3_rw_degree_controlled_collision_localization
