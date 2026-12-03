/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/PairedCap.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileLinearWindows

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (cells cell mesh mesh_pos)
open scoped BigOperators

private theorem log_ratio_of_paired_cap {ρ τ η s scale H₀ H₁ F₀ F₁ : ℝ}
    (hρ : 0 < ρ) (hscale : 0 < scale) (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (hF₀ : 0 < F₀) (hF₁ : 0 < F₁)
    (hcap : H₁ * F₁ ≤ ρ ^ (-τ) * scale ^ (2 : ℕ) * H₀ * F₀)
    (hnc : 1 ≤ ρ ^ (-η) * (2 / scale) ^ s * F₁) (hroot : F₀ ≤ 9) :
    Real.log H₁ - Real.log H₀ ≤ (2 - s) * Real.log scale +
      (τ + η) * Real.log (1 / ρ) + Real.log 9 + s * Real.log 2 := by
  have hc := Real.log_le_log (mul_pos hH₁ hF₁) hcap
  repeat rw [Real.log_mul (by positivity) (by positivity)] at hc
  rw [Real.log_rpow hρ, Real.log_pow] at hc
  have hn := Real.log_le_log zero_lt_one hnc
  repeat rw [Real.log_mul (by positivity) (by positivity)] at hn
  rw [Real.log_one, Real.log_rpow hρ, Real.log_rpow (div_pos (by norm_num) hscale),
    Real.log_div (by norm_num) hscale.ne'] at hn
  have hr := Real.log_le_log hF₀ hroot
  rw [one_div, Real.log_inv]
  linear_combination hc + hn + hr

/-- The first paired-window cap and the actual pencil ball bound limit the
point window's slope to `2-s`, with the complete input losses displayed. -/
theorem paired_cap_chord_upper (N : ℕ) (hN : 0 < N)
    {ρ τ η s : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s)
    (P L : Finset Plane) (hP : P.Nonempty) (hL : L.Nonempty)
    (hbox : ∀ l ∈ L, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hnc : Nonconcentrated ρ s (ρ ^ (-η)) L) {a b : ℕ} (hab : a < b)
    (hρmesh : ρ ≤ mesh N (b - a))
    (hreg : ∀ l ∈ L, ∀ l' ∈ L,
      (cell L (blockGrid N (b - a)) l).card = (cell L (blockGrid N (b - a)) l').card)
    (hcap : ((P.image (blockGrid N b)).card : ℝ) * (L.image (blockGrid N (b - a))).card ≤
      ρ ^ (-τ) * ((2 : ℝ) ^ (N * (b - a))) ^ (2 : ℕ) *
        (P.image (blockGrid N a)).card * (L.image (blockGrid N 0)).card) :
    (chordSlope (gridLogProfile N P) a b - (2 - s)) * ((b : ℝ) - a) ≤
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
  have hlog := log_ratio_of_paired_cap hρ (by positivity)
    (Nat.cast_pos.mpr (hP.image (blockGrid N a)).card_pos)
    (Nat.cast_pos.mpr (hP.image (blockGrid N b)).card_pos)
    (Nat.cast_pos.mpr (hLne.image (blockGrid N 0)).card_pos)
    (Nat.cast_pos.mpr (hLne.image (blockGrid N (b - a))).card_pos)
    hcap (by simpa only [mesh, div_eq_mul_inv, one_mul] using hpop) (Nat.cast_le.mpr hroot)
  have hlen : 0 < (b : ℝ) - a := sub_pos.mpr (Nat.cast_lt.mpr hab)
  have hchord : chordSlope (gridLogProfile N P) a b * ((b : ℝ) - a) =
      gridLogProfile N P b - gridLogProfile N P a := by dsimp [chordSlope]; field_simp
  have hdiff : (gridLogProfile N P b - gridLogProfile N P a) * ((N : ℝ) * Real.log 2) =
      Real.log ((P.image (blockGrid N b)).card : ℝ) - Real.log ((P.image (blockGrid N a)).card : ℝ) := by
    dsimp [gridLogProfile]
    field_simp
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_sub hab.le] at hlog
  apply (le_div_iff₀ hA).mpr
  linear_combination hlog + ((N : ℝ) * Real.log 2) * hchord + hdiff

/-- Clamping a point dimension at the critical endpoint costs half the actual
paired-cap error for that window. -/
theorem clipped_exponent_cost {v s γ L E : ℝ} (hE : 0 ≤ E)
    (hcap : (v - (2 - s)) * L ≤ E) :
    ((v + s) / 2 - γ) * L ≤ ((min v (2 - s) + s) / 2 - γ) * L + E / 2 := by
  by_cases hv : v ≤ 2 - s
  · rw [min_eq_left hv]
    linarith only [hE]
  · rw [min_eq_right (le_of_not_ge hv)]
    linarith only [hcap]

/-- The bounded complement partition pays one cap error per piece while its
profile approximation still costs only epsilon times total length. -/
theorem SuperlinearPartition.clipped_incidence_sum_lower
    {f : ℕ → ℝ} {a b K : ℕ} {c ε E : ℝ}
    (h : SuperlinearPartition f a b K c ε) (s γ : ℝ) (hE : 0 ≤ E)
    (hcap : ∀ i : ℕ, i < K →
      ((c + ε * i) - (2 - s)) * ((h.cut (i + 1) : ℝ) - h.cut i) ≤ E) :
    (f b - f a + s * ((b : ℝ) - a)) / 2 - γ * ((b : ℝ) - a) -
        ε / 2 * ((b : ℝ) - a) - K * E / 2 ≤
      ∑ i ∈ range K, ((min (c + ε * i) (2 - s) + s) / 2 - γ) *
        ((h.cut (i + 1) : ℝ) - h.cut i) := by
  have hs := sum_le_sum (s := range K) (fun i hi =>
    clipped_exponent_cost (γ := γ) hE (hcap i (mem_range.mp hi)))
  rw [sum_add_distrib] at hs
  simp only [sum_const, card_range, nsmul_eq_mul] at hs
  linarith only [h.incidence_sum_lower s γ, hs]

/-- Scalar assembly for two complements after critical clamping. Every
geometric input remains an explicit hypothesis. -/
theorem two_clipped_partitions_one_gain {f : ℕ → ℝ} {o a b n K₁ K₂ : ℕ}
    {c ε s γ e E : ℝ} (hleft : SuperlinearPartition f o a K₁ c ε)
    (hright : SuperlinearPartition f b n K₂ c ε) (hE : 0 ≤ E)
    (hcapL : ∀ i : ℕ, i < K₁ →
      ((c + ε * i) - (2 - s)) * ((hleft.cut (i + 1) : ℝ) - hleft.cut i) ≤ E)
    (hcapR : ∀ i : ℕ, i < K₂ →
      ((c + ε * i) - (2 - s)) * ((hright.cut (i + 1) : ℝ) - hright.cut i) ≤ E) :
    (f n - f o + s * ((n : ℝ) - o)) / 2 - γ * ((n : ℝ) - o) +
        e * ((b : ℝ) - a) - ε / 2 * (((a : ℝ) - o) + ((n : ℝ) - b)) -
        (K₁ + K₂ : ℕ) * E / 2 ≤
      (∑ i ∈ range K₁, ((min (c + ε * i) (2 - s) + s) / 2 - γ) *
        ((hleft.cut (i + 1) : ℝ) - hleft.cut i)) +
      ((f b - f a + s * ((b : ℝ) - a)) / 2 - γ * ((b : ℝ) - a) + e * ((b : ℝ) - a)) +
      (∑ i ∈ range K₂, ((min (c + ε * i) (2 - s) + s) / 2 - γ) *
        ((hright.cut (i + 1) : ℝ) - hright.cut i)) := by
  push_cast
  linarith only [hleft.clipped_incidence_sum_lower s γ hE hcapL,
    hright.clipped_incidence_sum_lower s γ hE hcapR]

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
