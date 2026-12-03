/- Adapted from: here:o161

Own o161/x0586 proofs, commits 5e7d0c8, d3c7ceb, 04eebc0, fe805bc, 1d8e738;
promoted from `Submission/Obl/br3_rw_saturated_small_slope_normalization/CoverRepair.lean`.
-/

import Submission.Lib.BR3TwoSided.Repair

namespace Submission.Lib.BR3TwoSided

/-- Covering counts and exact block uniformity suffice to produce all-radius
centered lower populations. This version can be used after a spatial zoom,
without requiring a lower-population hypothesis for the zoomed source itself. -/
theorem lower_of_uniform_cover_counts {ρ η d C : ℝ} {N n : ℕ} {Q : Finset Plane}
    (hN : 0 < N) (hρ : 0 < ρ) (hd : 0 ≤ d) (hd2 : d ≤ 2) (hC : 0 ≤ C)
    (hcard : (Q.card : ℝ) ≤ C * ρ ^ (-d))
    (hscale : mesh N n ≤ ρ / 4)
    (hreg : ∀ k, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q,
      (Q.filter (fun z => grid N k z = grid N k x)).card =
        (Q.filter (fun z => grid N k z = grid N k y)).card)
    (hcover : ∀ k, k ≤ n → ρ ≤ mesh N k →
      ((Q.image (cells (mesh N k))).card : ℝ) * (mesh N k) ^ d ≤ C)
    (hsmall : C * (4 * (2 : ℝ) ^ N) ^ 2 * ρ ^ η ≤ 1) :
    Lower ρ η d Q := by
  classical
  intro x hx R hρR hR1
  have hR : 0 < R := hρ.trans_le hρR
  let A : ℝ := 4 * (2 : ℝ) ^ N
  have hA : 1 ≤ A := by
    dsimp [A]
    have : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    linarith
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hAd : A ^ d ≤ A ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hA hd2
  obtain ⟨k, hk, hklo, hkhi⟩ :=
    Submission.Lib.BR3TwoSided.Tree.exists_block_scale N hN R hR (by linarith)
  change mesh N k ≤ R / 4 at hklo
  change R / 4 < mesh N (k - 1) at hkhi
  have hkn : k ≤ n := by
    by_contra hn
    have hnk : n ≤ k - 1 := by omega
    have hh := Submission.Lib.BR3TwoSided.Finite.scale_antitone N hnk
    have hh' : mesh N (k - 1) ≤ ρ / 4 := hh.trans hscale
    linarith
  have hrel : (2 : ℝ) ^ N * mesh N k = mesh N (k - 1) := by
    simpa using Submission.Lib.BR3TwoSided.Finite.scale_pow N k 1 hk
  have hRmesh : R ≤ A * mesh N k := by
    dsimp [A]
    rw [← hrel] at hkhi
    linarith
  have hmesh : 0 < mesh N k :=
    Submission.Lib.BR3TwoSided.Finite.scale_pos N k
  have hone : (1 : ℝ) ≤ (Q.filter (fun y => dist y x ≤ R)).card := by
    exact_mod_cast Finset.card_pos.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hx, by simpa using hR.le⟩⟩
  change C * A ^ 2 * ρ ^ η ≤ 1 at hsmall
  by_cases hρmesh : ρ ≤ mesh N k
  · let M := (Q.filter (fun z => cells (mesh N k) z = cells (mesh N k) x)).card
    have hm : ∀ c ∈ Q.image (cells (mesh N k)),
        (Q.filter (fun z => cells (mesh N k) z = c)).card = M := by
      intro c hc
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
      dsimp [M]
      simpa only [cells_eq_iff_grid_eq] using hreg k hkn y hy x hx
    have hQcard := Submission.Lib.BR3TwoSided.Finite.image_card_mul
      Q (cells (mesh N k)) M hm
    have hQcard' : (Q.card : ℝ) =
        ((Q.image (cells (mesh N k))).card : ℝ) * M := by exact_mod_cast hQcard
    have hpop : (mesh N k) ^ d * Q.card ≤ C * M := by
      calc
        _ = (((Q.image (cells (mesh N k))).card : ℝ) * (mesh N k) ^ d) * M := by
          rw [hQcard']
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcover k hkn hρmesh) (Nat.cast_nonneg M)
    have hsub : Q.filter (fun z => cells (mesh N k) z = cells (mesh N k) x) ⊆
        Q.filter (fun y => dist y x ≤ R) := by
      intro y hy
      obtain ⟨hyQ, hycell⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨hyQ, ?_⟩
      have hh := Submission.Lib.BR3TwoSided.Cells.dist_lt_of_cell_eq
        hmesh hycell
      exact hh.le.trans (by linarith [hklo])
    have hpow : R ^ d ≤ A ^ 2 * (mesh N k) ^ d := by
      calc
        R ^ d ≤ (A * mesh N k) ^ d := Real.rpow_le_rpow hR.le hRmesh hd
        _ = A ^ d * (mesh N k) ^ d := Real.mul_rpow hA0.le hmesh.le
        _ ≤ _ := mul_le_mul_of_nonneg_right hAd (Real.rpow_nonneg hmesh.le _)
    calc
      ρ ^ η * R ^ d * Q.card ≤ ρ ^ η * (A ^ 2 * (mesh N k) ^ d) * Q.card := by
        gcongr
      _ = (A ^ 2 * ρ ^ η) * ((mesh N k) ^ d * Q.card) := by ring
      _ ≤ (A ^ 2 * ρ ^ η) * (C * M) :=
        mul_le_mul_of_nonneg_left hpop (by positivity)
      _ = (C * A ^ 2 * ρ ^ η) * M := by ring
      _ ≤ (M : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg M) hsmall
      _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hsub)
  · have hRρ : R ≤ A * ρ := hRmesh.trans
      (mul_le_mul_of_nonneg_left (le_of_not_ge hρmesh) hA0.le)
    have hpow : R ^ d ≤ A ^ 2 * ρ ^ d := by
      calc
        R ^ d ≤ (A * ρ) ^ d := Real.rpow_le_rpow hR.le hRρ hd
        _ = A ^ d * ρ ^ d := Real.mul_rpow hA0.le hρ.le
        _ ≤ _ := mul_le_mul_of_nonneg_right hAd (Real.rpow_nonneg hρ.le _)
    calc
      ρ ^ η * R ^ d * Q.card ≤ ρ ^ η * (A ^ 2 * ρ ^ d) * (C * ρ ^ (-d)) := by
        gcongr
      _ = C * A ^ 2 * ρ ^ η := by
        calc
          _ = C * A ^ 2 * ρ ^ η * (ρ ^ d * ρ ^ (-d)) := by ring
          _ = _ := by rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ 1 := hsmall
      _ ≤ _ := hone

end Submission.Lib.BR3TwoSided
