/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/RegularB.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.Uniform
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.Pruning
import Submission.Obl.br3_rw_regularize

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- Point-prefix control on every binary level, independent of the block size
chosen by simultaneous regularization. -/
def BinaryPrefixes (ρ ψ d : ℝ) (P : Finset Plane) : Prop := by
  classical
  exact ∀ j : ℕ, ((P.image (blockGrid 1 j)).card : ℝ) ≤
    ρ ^ (-ψ) * ((2 : ℝ) ^ j) ^ d

/-- The intermediate B estimate applies without exact regularity if its point
prefix bound holds on every binary scale. The pruning cost is any prescribed
positive output loss. -/
theorem B.remove_regularity {s d b : ℝ} (h : B s d b)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ ψ η D c : ℝ, 0 < ψ ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T → (P.card : ℝ) ≤ ρ ^ (-d - η) →
        (m : ℝ) ≤ ρ ^ (-s - η) → BinaryPrefixes ρ ψ d P →
        c * ρ ^ (-b + ζ) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨ψ, ηB, hψ, hηB, hB⟩ := h
  let ε := min (ηB / 4) (ζ / 2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεη : ε ≤ ηB / 4 := min_le_left _ _
  have hεζ : ε ≤ ζ / 2 := min_le_right _ _
  obtain ⟨N, hN, Dreg, hDreg, hreg⟩ := Submission.br3_rw_regularize ε hε
  obtain ⟨DB, c, hDB, hc, hbound⟩ := hB N hN
  refine ⟨ψ, ηB / 2, min DB Dreg, c, hψ, by positivity,
    lt_min hDB hDreg, hc, ?_⟩
  intro ρ hρ hρD hρ1 P m T hcfg hPcard hmcard hprefix
  obtain ⟨n, hfine, hprev, hr⟩ := hreg ρ hρ (hρD.trans_le (min_le_right _ _))
  obtain ⟨Q, U, m', hQP, hQ, hQret, hm', hU, hQreg, hUreg⟩ :=
    hr (blockGrid N) (fun _ _ _ => rfl) P T hcfg.1 hcfg.2.1 hcfg.2.2.1 (by
      intro x hx
      obtain ⟨hcard, hbox, hsep, _⟩ := hcfg.2.2.2.2.2 x hx
      refine ⟨Finset.card_pos.mp (by rw [hcard]; exact hcfg.2.2.2.2.1), ?_, hbox, hsep⟩
      intro y hy
      rw [hcard, (hcfg.2.2.2.2.2 y hy).1]
      omega)
  have hcfg' : Cfg ρ ηB s d Q m' U :=
    (hcfg.prune hρ hQP hQ hQret hm' hU).shift_dimensions hρ
      (by linarith) (by linarith) (by linarith)
  have hm'm : m' ≤ m := by
    obtain ⟨x, hx⟩ := hQ
    have hh := Finset.card_le_card (hU x hx).1
    rwa [(hU x hx).2.1, (hcfg.2.2.2.2.2 x (hQP hx)).1] at hh
  have hmret : ρ ^ ε * (m : ℝ) ≤ m' := by
    obtain ⟨x, hx⟩ := hQ
    simpa only [(hcfg.2.2.2.2.2 x (hQP hx)).1] using (hU x hx).2.2
  have hi : ProfileInput ρ ψ ηB s d N n (blockGrid N) Q m' U := by
    refine ⟨hcfg', ?_, ?_, hQreg, hUreg, ?_⟩
    · exact (Nat.cast_le.mpr (Finset.card_le_card hQP)).trans
        (hPcard.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)))
    · exact (Nat.cast_le.mpr hm'm).trans
        (hmcard.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)))
    · intro k _
      have hq : blockGrid 1 (N * k) = blockGrid N k := by
        funext x i
        simp only [blockGrid, Nat.one_mul]
      have hp : ((P.image (blockGrid N k)).card : ℝ) ≤
          ρ ^ (-ψ) * ((2 : ℝ) ^ (N * k)) ^ d := by
        simpa only [hq] using hprefix (N * k)
      exact (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.image_subset_image (f := blockGrid N k) hQP))).trans hp
  have hgain := hbound ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1
    n hfine hprev (blockGrid N) (fun _ _ _ => rfl) Q m' U hi
  have hsub : Q.biUnion U ⊆ P.biUnion T := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x, hQP hx, (hU x hx).1 hl⟩
  calc
    c * ρ ^ (-b + ζ) * m ≤ c * ρ ^ (-b + ε) * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)) hc.le)
        (Nat.cast_nonneg _)
    _ = (c * ρ ^ (-b)) * (ρ ^ ε * m) := by rw [Real.rpow_add hρ]; ring
    _ ≤ c * ρ ^ (-b) * m' := mul_le_mul_of_nonneg_left hmret (by positivity)
    _ ≤ ((Q.biUnion U).card : ℝ) := hgain
    _ ≤ ((P.biUnion T).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
