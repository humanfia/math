/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/LowerPairedCap.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PairedCap
import Submission.Obl.br3_bourgain_subset_projection.SumProduct00

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (cell mesh mesh_pos)

private theorem log_ratio_of_reverse_cap {ρ τ η s scale H₀ H₁ F₀ F₁ : ℝ}
    (hρ : 0 < ρ) (hscale : 0 < scale) (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (hF₀ : 0 < F₀) (hF₁ : 0 < F₁)
    (hcap : H₀ * F₁ ≤ ρ ^ (-τ) * H₁ * F₀)
    (hnc : 1 ≤ ρ ^ (-η) * (2 / scale) ^ s * F₁) (hroot : F₀ ≤ 9) :
    s * Real.log scale + Real.log H₀ ≤ Real.log H₁ +
      (τ + η) * Real.log (1 / ρ) + Real.log 9 + s * Real.log 2 := by
  have hc := Real.log_le_log (mul_pos hH₀ hF₁) hcap
  repeat rw [Real.log_mul (by positivity) (by positivity)] at hc
  rw [Real.log_rpow hρ] at hc
  have hn := Real.log_le_log zero_lt_one hnc
  repeat rw [Real.log_mul (by positivity) (by positivity)] at hn
  rw [Real.log_one, Real.log_rpow hρ, Real.log_rpow (div_pos (by norm_num) hscale),
    Real.log_div (by norm_num) hscale.ne'] at hn
  have hr := Real.log_le_log hF₀ hroot
  rw [one_div, Real.log_inv]
  linear_combination hc + hn + hr

/-- The second frozen paired-window cap gives an actual lower point slope
`s`, with every input loss and root population retained. -/
theorem reverse_paired_cap_chord_lower (N : ℕ) (hN : 0 < N)
    {ρ τ η s : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s)
    (P L : Finset Plane) (hP : P.Nonempty) (hL : L.Nonempty)
    (hbox : ∀ l ∈ L, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hnc : Nonconcentrated ρ s (ρ ^ (-η)) L) {a b : ℕ} (hab : a < b)
    (hρmesh : ρ ≤ mesh N (b - a))
    (hreg : ∀ l ∈ L, ∀ l' ∈ L,
      (cell L (blockGrid N (b - a)) l).card = (cell L (blockGrid N (b - a)) l').card)
    (hcap : ((P.image (blockGrid N a)).card : ℝ) * (L.image (blockGrid N (b - a))).card ≤
      ρ ^ (-τ) * (P.image (blockGrid N b)).card * (L.image (blockGrid N 0)).card) :
    (s - chordSlope (gridLogProfile N P) a b) * ((b : ℝ) - a) ≤
      ((τ + η) * Real.log (1 / ρ) + Real.log 9 + s * Real.log 2) / ((N : ℝ) * Real.log 2) := by
  classical
  have hA : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hC : 1 ≤ ρ ^ (-η) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_nonpos.mpr hη)
  obtain ⟨l, hl⟩ := hL
  have hpop := Submission.Obl.br3_rw_multiscale_of_expansion.grid_one_le_cells
    N (b - a) L hnc hC hs hl (fun l' hl' => hreg l' hl' l hl)
  have hmax : max ρ (2 * mesh N (b - a)) = 2 * mesh N (b - a) :=
    max_eq_right (by linarith only [hρmesh, mesh_pos N (b - a)])
  change 1 ≤ ρ ^ (-η) * (max ρ (2 * mesh N (b - a))) ^ s *
    (L.image (blockGrid N (b - a))).card at hpop
  rw [hmax] at hpop
  have hroot := Submission.Obl.br3_rw_regularize.blockGrid_roots N L hbox
  have hLne : L.Nonempty := ⟨l, hl⟩
  have hlog := log_ratio_of_reverse_cap (scale := (2 : ℝ) ^ (N * (b - a)))
    (η := η) (s := s) hρ (by positivity)
    (Nat.cast_pos.mpr (hP.image (blockGrid N a)).card_pos)
    (Nat.cast_pos.mpr (hP.image (blockGrid N b)).card_pos)
    (Nat.cast_pos.mpr (hLne.image (blockGrid N 0)).card_pos)
    (Nat.cast_pos.mpr (hLne.image (blockGrid N (b - a))).card_pos)
    hcap (by simpa only [mesh, div_eq_mul_inv, one_mul] using hpop) (Nat.cast_le.mpr hroot)
  have hchord : chordSlope (gridLogProfile N P) a b * ((b : ℝ) - a) =
      gridLogProfile N P b - gridLogProfile N P a := by
    have hlen : (b : ℝ) - a ≠ 0 := ne_of_gt (sub_pos.mpr (Nat.cast_lt.mpr hab))
    dsimp [chordSlope]
    field_simp
  have hdiff : (gridLogProfile N P b - gridLogProfile N P a) * ((N : ℝ) * Real.log 2) =
      Real.log ((P.image (blockGrid N b)).card : ℝ) - Real.log ((P.image (blockGrid N a)).card : ℝ) := by
    dsimp [gridLogProfile]
    field_simp
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_sub hab.le] at hlog
  apply (le_div_iff₀ hA).mpr
  linear_combination hlog - ((N : ℝ) * Real.log 2) * hchord - hdiff

/-- Both actual paired caps confine every point-window chord between `s`
and `2-s`, with the same complete additive error on the two sides. -/
theorem paired_cap_chord_bounds (N : ℕ) (hN : 0 < N)
    {ρ τ η s : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s)
    (P L : Finset Plane) (hP : P.Nonempty) (hL : L.Nonempty)
    (hbox : ∀ l ∈ L, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hnc : Nonconcentrated ρ s (ρ ^ (-η)) L) {a b : ℕ} (hab : a < b)
    (hρmesh : ρ ≤ mesh N (b - a))
    (hreg : ∀ l ∈ L, ∀ l' ∈ L,
      (cell L (blockGrid N (b - a)) l).card = (cell L (blockGrid N (b - a)) l').card)
    (hcap₁ : ((P.image (blockGrid N b)).card : ℝ) * (L.image (blockGrid N (b - a))).card ≤
      ρ ^ (-τ) * ((2 : ℝ) ^ (N * (b - a))) ^ (2 : ℕ) *
        (P.image (blockGrid N a)).card * (L.image (blockGrid N 0)).card)
    (hcap₂ : ((P.image (blockGrid N a)).card : ℝ) * (L.image (blockGrid N (b - a))).card ≤
      ρ ^ (-τ) * (P.image (blockGrid N b)).card * (L.image (blockGrid N 0)).card) :
    (s - chordSlope (gridLogProfile N P) a b) * ((b : ℝ) - a) ≤
        ((τ + η) * Real.log (1 / ρ) + Real.log 9 + s * Real.log 2) / ((N : ℝ) * Real.log 2) ∧
      (chordSlope (gridLogProfile N P) a b - (2 - s)) * ((b : ℝ) - a) ≤
        ((τ + η) * Real.log (1 / ρ) + Real.log 9 + s * Real.log 2) / ((N : ℝ) * Real.log 2) :=
  ⟨reverse_paired_cap_chord_lower N hN hρ hρ1 hη hs P L hP hL hbox hnc hab hρmesh hreg hcap₂,
    paired_cap_chord_upper N hN hρ hρ1 hη hs P L hP hL hbox hnc hab hρmesh hreg hcap₁⟩

/-- On every window of a fixed positive relative length, the paired-cap
error is at most epsilon times its length. Both input allowances and the
scale cutoff are chosen before the block size. -/
theorem exists_paired_cap_chord_budget {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) :
    ∃ t D : ℝ, 0 < t ∧ 0 < D ∧ ∀ N : ℕ, 0 < N →
      ∀ ρ τ η s : ℝ, 0 < ρ → ρ < D → ρ < 1 → τ ≤ t → η ≤ t → s ≤ 1 →
        ∀ a b : ℕ, a < b → mesh N (b - a) ≤ ρ ^ ℓ →
          ((τ + η) * Real.log (1 / ρ) + Real.log 9 + s * Real.log 2) /
            ((N : ℝ) * Real.log 2) ≤ ε * ((b : ℝ) - a) := by
  let t : ℝ := ℓ * ε / 4
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨D, hD, -, hbound⟩ :=
    Submission.Obl.br3_bourgain_subset_projection.Counting.exists_power_bound 18
      (show 0 < ℓ * ε / 2 by positivity)
  refine ⟨t, D, ht, hD, ?_⟩
  intro N hN ρ τ η s hρ hρD hρ1 hτ hη hs a b hab hwindow
  have hA : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hlogρ : 0 ≤ Real.log (1 / ρ) := by
    rw [one_div, Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos hρ.le hρ1.le)
  have hlog18 := Real.log_le_log (by norm_num : (0 : ℝ) < 18) (hbound ρ hρ hρD.le)
  rw [Real.log_rpow hρ] at hlog18
  have hlog92 : Real.log (18 : ℝ) = Real.log 9 + Real.log 2 := by
    rw [show (18 : ℝ) = 9 * 2 by norm_num,
      Real.log_mul (by norm_num : (9 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  have hconst : Real.log 9 + s * Real.log 2 ≤ (ℓ * ε / 2) * Real.log (1 / ρ) := by
    have hh := mul_le_mul_of_nonneg_right hs (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    rw [one_div, Real.log_inv]
    linarith only [hlog18, hlog92, hh]
  have hscale := Real.log_le_log (mesh_pos N (b - a)) hwindow
  rw [Submission.Obl.br3_rw_multiscale_of_expansion.log_mesh, Real.log_rpow hρ,
    Nat.cast_sub hab.le] at hscale
  have hlength : ℓ * Real.log (1 / ρ) ≤ ((N : ℝ) * Real.log 2) * ((b : ℝ) - a) := by
    rw [one_div, Real.log_inv]
    nlinarith only [hscale]
  have htol : τ + η ≤ ℓ * ε / 2 := by dsimp [t] at hτ hη; linarith only [hτ, hη]
  have hloss := mul_le_mul_of_nonneg_right htol hlogρ
  have hpay := mul_le_mul_of_nonneg_left hlength hε.le
  apply (div_le_iff₀ hA).mpr
  nlinarith only [hconst, hloss, hpay]

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
