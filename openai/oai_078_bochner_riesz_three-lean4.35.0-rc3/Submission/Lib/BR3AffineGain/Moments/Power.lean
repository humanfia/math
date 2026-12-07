import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part22

-- Adapted from same-workspace o005, x0114 a69f754, Submission/Obl/br3_ren_wang/GeneralTubeMoments.lean.

/-!
Coarse tube moments for point dimensions below one. The extra coarse-scale
factor is explicit rather than hidden in a fine-scale error exponent.
-/

namespace Submission.Lib.BR3AffineGain.Moments

open Finset
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale

/-- Balanced coarse cells of a `θ`-Frostman point set have the usual tube
second moment with the additional factor `Δ^(θ-1)`. -/
theorem balanced_tube_cells_power {A D ν : ℝ}
    (hA : 1 ≤ A) (hD : 0 < D) (hν : 0 < ν) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ Δ w C K θ : ℝ, 0 < δ → δ ≤ δ₀ → δ ≤ Δ → Δ ≤ w →
        w ≤ 1 / 2 → w ≤ A * Δ → 0 ≤ C → 0 ≤ K → θ ≤ 1 →
      ∀ {ι : Type*} [DecidableEq ι],
      ∀ (S J : Finset (E2 × E2)) (cls tube : E2 × E2 → E2 × E2)
        (P : Finset E2) (cell : E2 → ι),
        P.Nonempty → (P.card : ℝ) ≤ δ ^ (-D) →
        (∀ p ∈ P, ‖p‖ ≤ 4) → Balanced P cell K →
        (∀ p ∈ P, ∀ q ∈ P, cell p = cell q → dist p q ≤ 2 * Δ) →
        (∀ x ρ, Δ ≤ ρ →
          ((P.filter (fun p => dist p x ≤ ρ)).card : ℝ) ≤ C * ρ ^ θ * P.card) →
        (∀ t ∈ J.image tube, ‖t.1‖ ≤ 4 ∧ ‖t.2‖ = 1) →
        (J.image tube : Set (E2 × E2)).Pairwise
          (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.StripSep Δ) →
        (∀ j ∈ J, ∀ p ∈ pinsOf S cls j ∩ P,
          |inner ℝ (p - (tube j).1) (tube j).2| < w - 2 * Δ) →
        (∑ t ∈ J.image tube, ((tubeCells S cls P cell J tube t).card : ℝ) ^ 2) ≤
          (3 * K * C) * Δ ^ (θ - 1) * δ ^ (-ν) * ((P.image cell).card : ℝ) ^ 2 := by
  -- The representative and geometric estimates are imported from the existing
  -- WZ adaptation. The assembly below generalizes its dimension-one proof:
  -- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
  --   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.balanced_tube_cells_second_moment_power,
  --   obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/BalancedTubePower.lean:13-78,
  --   lib da2150fe199f. Original adaptation is in this workspace's Furstenberg/Part22.lean.
  obtain ⟨δ₀, hδ₀, hδ₀1, hcoeff⟩ := tube_second_moment_power_coefficient hA hD hν
  refine ⟨δ₀, hδ₀, hδ₀1, ?_⟩
  intro δ Δ w C K θ hδ hsmall hδΔ hΔw hw2 hwA hC hK hθ ι _
    S J cls tube P cell hP hPcard hP4 hbal hdiam hcount hT hsep hinc
  have hΔ : 0 < Δ := hδ.trans_le hδΔ
  have hC' : 0 ≤ C * Δ ^ (θ - 1) := by positivity
  have hlinear : ∀ x ρ, Δ ≤ ρ →
      ((P.filter (fun p => dist p x ≤ ρ)).card : ℝ) ≤
        (C * Δ ^ (θ - 1)) * ρ * P.card := by
    intro x ρ hρ
    have hρ0 : 0 < ρ := hΔ.trans_le hρ
    have hpow : ρ ^ θ ≤ Δ ^ (θ - 1) * ρ := by
      calc
        _ = ρ ^ (θ - 1) * ρ := by
          calc
            _ = ρ ^ ((θ - 1) + 1) := by congr 1; ring
            _ = _ := by rw [Real.rpow_add hρ0, Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hΔ hρ (by linarith)) hρ0.le
    calc
      _ ≤ C * ρ ^ θ * P.card := hcount x ρ hρ
      _ ≤ C * (Δ ^ (θ - 1) * ρ) * P.card := by gcongr
      _ = _ := by ring
  obtain ⟨point, hpoint, hinj, hclose, hFr, _⟩ :=
    balanced_cell_representatives P hP cell hΔ (le_refl Δ) hC' hK hbal hdiam hlinear
  have hcellcard : ((P.image cell).card : ℝ) ≤ δ ^ (-D) :=
    (Nat.cast_le.mpr card_image_le).trans hPcard
  obtain ⟨hL, hcoef⟩ := hcoeff δ Δ w hδ hsmall hΔ (hδΔ.trans hΔw) hw2 hwA
    (P.image cell).card hcellcard
  have hcellinc : ∀ t ∈ J.image tube, ∀ c ∈ tubeCells S cls P cell J tube t,
      |inner ℝ (point c - t.1) t.2| < w := by
    intro t ht c hc
    obtain ⟨j, hj, hcj⟩ := mem_biUnion.mp hc
    obtain ⟨hjJ, hjt⟩ := mem_filter.mp hj
    obtain ⟨p, hp, hpc⟩ := mem_image.mp hcj
    have hdist := hclose p (mem_inter.mp hp).2
    rw [hpc] at hdist
    have hgeom := hinc j hjJ p hp
    rw [hjt] at hgeom
    have herr : |inner ℝ (point c - p) t.2| ≤ 2 * Δ := by
      calc
        _ ≤ ‖point c - p‖ * ‖t.2‖ := abs_real_inner_le_norm _ _
        _ = dist p (point c) := by rw [(hT t ht).2, mul_one, ← dist_eq_norm, dist_comm]
        _ ≤ _ := hdist
    have heq : point c - t.1 = (point c - p) + (p - t.1) := by abel
    rw [heq, inner_add_left]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hmom := tube_cells_second_moment S J cls tube P cell point hP hinj hΔ hΔw hw2
    (show 0 ≤ 3 * K * (C * Δ ^ (θ - 1)) by positivity)
    (fun c hc => hP4 _ (hpoint c hc).1)
    (by simpa only [Metric.mem_closedBall] using hFr) hT hsep hcellinc
    (Nat.log 2 (P.image cell).card + 1) hL
  calc
    _ ≤ 64000 * (64 * w / Δ + 2) * (36 * w / Δ + 2) *
        (3 * K * (C * Δ ^ (θ - 1))) * (1 + Real.log (1 / w)) *
        (2 * ((Nat.log 2 (P.image cell).card + 1 : ℕ) : ℝ) + 1) *
        ((P.image cell).card : ℝ) ^ 2 := hmom
    _ = ((3 * K * C) * Δ ^ (θ - 1)) *
        (64000 * (64 * w / Δ + 2) * (36 * w / Δ + 2) *
        (1 + Real.log (1 / w)) *
        (2 * ((Nat.log 2 (P.image cell).card + 1 : ℕ) : ℝ) + 1)) *
        ((P.image cell).card : ℝ) ^ 2 := by ring
    _ ≤ _ := by gcongr

end Submission.Lib.BR3AffineGain.Moments
