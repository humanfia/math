import Submission.Lib.BR3AffineGain.Moments.Cells

-- Adapted from same-workspace o005, x0114 a69f754, Submission/Obl/br3_ren_wang/CoarseTubeMoments.lean.

namespace Submission.Lib.BR3AffineGain.Moments

open Finset
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement

/-- The actual cells assigned to coarse tubes have a dimension-free moment
bound when whole fine fibers have spatial spread and cell/tube fibers are
balanced. All population and quantization losses remain explicit. -/
theorem coarsened_cell_moment_power {A D ν : ℝ}
    (hA : 1 ≤ A) (hD : 0 < D) (hν : 0 < ν) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ {α L B : Type*} [DecidableEq α] [DecidableEq L] [DecidableEq B],
      ∀ δ r w R C K β e : ℝ,
        0 < δ → δ ≤ δ₀ → 0 < r → δ ≤ w → r ≤ w → w ≤ 1 / 2 → w ≤ A * r →
        0 < R → R ≤ 1 → 4 * w ≤ R → δ ^ (ν / 2) ≤ R →
        0 ≤ C → 0 ≤ K → 0 ≤ e → δ ≤ R →
      ∀ (S : Finset α) (fine : α → L) (coarse : L → E2 × E2)
        (point : α → E2) (cell : α → B) (rep : B → E2),
        (S.card : ℝ) ≤ δ ^ (-D) →
        (∀ a ∈ S, ∀ ρ : ℝ, δ ≤ ρ →
          (((S.filter (fun b => fine b = fine a)).filter
            (fun b => dist (point b) (point a) ≤ ρ)).card : ℝ) ≤
              C * ρ ^ β * (S.filter (fun b => fine b = fine a)).card) →
        Balanced S (fun a => (cell a, coarse (fine a))) K →
        (∀ a ∈ S, dist (point a) (rep (cell a)) ≤ e) →
        K * C * (2 * (R + e)) ^ β ≤ 1 / 2 →
        Set.InjOn rep (↑(S.image cell) : Set B) →
        (∀ b ∈ S.image cell, ‖rep b‖ ≤ 4) →
        (∀ j ∈ S.image (fun a => coarse (fine a)), ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1) →
        (↑(S.image (fun a => coarse (fine a))) : Set (E2 × E2)).Pairwise (StripSep r) →
        (∀ a ∈ S,
          |inner ℝ (point a - (coarse (fine a)).1) (coarse (fine a)).2| < w - e) →
      (∑ j ∈ S.image (fun a => coarse (fine a)),
        (((S.filter (fun a => coarse (fine a) = j)).image cell).card : ℝ) ^ 2) ≤
          δ ^ (-ν) * ((S.image cell).card : ℝ) ^ 2 := by
  obtain ⟨δ₀, hδ₀, hδ₀1, hmoment⟩ := twoended_wide_second_moment_power hA hD hν
  refine ⟨δ₀, hδ₀, hδ₀1, ?_⟩
  intro α L B _ _ _ δ r w R C K β e hδ hsmall hr hδw hrw hw2 hwA hR hR1 h4 hRδ
    hC hK he hδR S fine coarse point cell rep hScard hcount hbal hclose hsmallNC
    hrep hrep4 hJ hsep hinc
  classical
  let J := S.image (fun a => coarse (fine a))
  let V (j : E2 × E2) := (S.filter (fun a => coarse (fine a) = j)).image cell
  let Q (j : E2 × E2) := (V j).image rep
  let Y := (S.image cell).image rep
  have hVsub (j : E2 × E2) : V j ⊆ S.image cell := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact mem_image_of_mem cell (mem_filter.mp ha).1
  have hQsub (j : E2 × E2) (_hj : j ∈ J) : Q j ⊆ Y := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem rep (hVsub j hb)
  have hQcard (j : E2 × E2) : (Q j).card = (V j).card :=
    card_image_of_injOn (hrep.mono (hVsub j))
  have hYcard : Y.card = (S.image cell).card := card_image_of_injOn hrep
  have hYbound : (Y.card : ℝ) ≤ δ ^ (-D) := by
    rw [hYcard]
    exact (Nat.cast_le.mpr card_image_le).trans hScard
  have hY4 (y : E2) (hy : y ∈ Y) : ‖y‖ ≤ 4 := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact hrep4 b hb
  have hQinc (j : E2 × E2) (hj : j ∈ J) (y : E2) (hy : y ∈ Q j) :
      |inner ℝ (y - j.1) j.2| < w := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨a, ha, hab⟩ := mem_image.mp hb
    have haS := (mem_filter.mp ha).1
    have haj := (mem_filter.mp ha).2
    have h := hinc a haS
    rw [haj] at h
    rw [← hab]
    have herr : |inner ℝ (rep (cell a) - point a) j.2| ≤ e := by
      calc
        _ ≤ ‖rep (cell a) - point a‖ * ‖j.2‖ := abs_real_inner_le_norm _ _
        _ = dist (point a) (rep (cell a)) := by
          rw [(hJ j hj).2, mul_one, ← dist_eq_norm, dist_comm]
        _ ≤ e := hclose a haS
    have heq : rep (cell a) - j.1 = (rep (cell a) - point a) + (point a - j.1) := by abel
    rw [heq, inner_add_left]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hQends (j : E2 × E2) (hj : j ∈ J) (z : E2) (_hz : z ∈ Q j) :
      (((Q j).filter (fun y => dist y z ≤ R)).card : ℝ) ≤ (Q j).card / 2 := by
    obtain ⟨a, ha, haj⟩ := mem_image.mp hj
    have hU : (S.filter (fun a => coarse (fine a) = j)).Nonempty :=
      ⟨a, mem_filter.mpr ⟨ha, haj⟩⟩
    have hlabels := coarsened_cells_twoends S fine coarse point cell rep hδ hC hK he hδR
      hcount hbal hclose hsmallNC j hU z
    have heq : (Q j).filter (fun y => dist y z ≤ R) =
        ((V j).filter (fun b => dist (rep b) z ≤ R)).image rep := filter_image
    calc
      _ ≤ (((V j).filter (fun b => dist (rep b) z ≤ R)).card : ℝ) := by
        rw [heq]
        exact Nat.cast_le.mpr card_image_le
      _ ≤ (V j).card / 2 := hlabels
      _ = _ := by rw [hQcard]
  have hmom := hmoment δ r w R hδ hsmall hr hδw hrw hw2 hwA hR hR1 h4 hRδ
    Y hYbound hY4 J hJ hsep Q hQsub hQinc hQends
  simp_rw [hQcard] at hmom
  rw [hYcard] at hmom
  exact hmom

end Submission.Lib.BR3AffineGain.Moments
