import Submission.Obl.br3_rw_critical_endpoint.BootstrapParameters

namespace Submission.Obl.br3_rw_critical_endpoint.Boot

open Submission.Obl.br3_weighted_graph_separation (exists_small_power)

/-- All scalar hypotheses of `core` can be satisfied for a strict halving
improvement. The target coefficient is exactly `δ ^ (-1 + b)`. -/
theorem core_parameters {a b A ηa ρa ca : ℝ}
    (ha : 0 ≤ a) (hgap : a / 2 < b) (hA : 1 ≤ A)
    (hηa : 0 < ηa) (hρa : 0 < ρa) (hca : 0 < ca) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ D ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ < D →
      ∃ K τ : ℝ, ∃ N J : ℕ, 2 ≤ K ∧ 1 ≤ N ∧
        (∀ n : ℕ, K ^ n * δ ≤ 1 → n ≤ N) ∧
        1 ≤ J ∧ 36 / δ ^ 2 < (2 : ℝ) ^ J ∧ 0 < τ ∧ 3 * τ < ρa ∧
        128 * ((J : ℝ) * J) * (δ ^ (-η) * (4 * N)) ≤ (3 * τ) ^ (-ηa) ∧
        A ^ N * K * δ * δ ^ (-1 + b) ≤ 1 / 8 ∧
        A ^ (2 * N + 2) * K ^ 4 * (55296 * N * J / ca) * (δ ^ (-η)) ^ 2 *
          δ ^ (2 - a) * (δ ^ (-1 + b)) ^ 2 ≤ 1 / (64 * N ^ 2) ∧
        A ^ (2 * N + 2) * K ^ 4 * (288 * N) * (δ ^ (-η)) ^ 2 * δ ^ 2 * (1 / τ) *
          (δ ^ (-1 + b)) ^ 2 ≤ 1 / (64 * N ^ 2) := by
  let g := b - a / 2
  have hg : 0 < g := by dsimp [g]; linarith
  have hb : 0 < b := by linarith
  have hgb : g ≤ b := by dsimp [g]; linarith
  let κ := g / 16
  let ν := b / 2
  let η := min (g / 16) (ν * ηa / 4)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηg : η ≤ g / 16 := min_le_left _ _
  have hηold : η ≤ ν * ηa / 4 := min_le_right _ _
  have hreserve : 2 * η < ν * ηa := by nlinarith
  have ht₃ : 0 < b - κ := by dsimp [κ]; linarith
  have ht₄ : 0 < 2 * b - a - 4 * κ - 3 * η := by
    have hgdef : g = b - a / 2 := rfl
    dsimp [κ]
    linarith
  have ht₅ : 0 < 2 * b - 4 * κ - 2 * η - ν := by
    dsimp [κ, ν]
    linarith
  let N : ℕ := ⌈1 / κ⌉₊
  have hN : 1 ≤ N := Nat.ceil_pos.mpr (by positivity)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsteps : 1 ≤ κ * (N : ℝ) := by
    have hceil : 1 / κ ≤ (N : ℝ) := Nat.le_ceil _
    have hm := mul_le_mul_of_nonneg_left hceil hκ.le
    rw [mul_div_cancel₀ _ hκ.ne'] at hm
    exact hm
  obtain ⟨C, hC, hlayers⟩ := exists_packing_layers hη
  let F := A ^ (2 * N + 2) * (55296 * N * C / ca)
  let G := A ^ (2 * N + 2) * (288 * N)
  have hF : 0 < F := by dsimp [F]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  obtain ⟨D₁, hD₁, hsmallK⟩ := exists_small_power hκ (by norm_num : (0 : ℝ) < 2)
  obtain ⟨D₂, hD₂, hsmallwidth⟩ := exists_small_power hν (show 0 < 6 / ρa by positivity)
  obtain ⟨D₃, hD₃, hsmallterminal⟩ := exists_small_power ht₃
    (show 0 < 8 * A ^ N by positivity)
  obtain ⟨D₄, hD₄, hsmallfine⟩ := exists_small_power ht₄
    (show 0 < 64 * (N : ℝ) ^ 2 * F by positivity)
  obtain ⟨D₅, hD₅, hsmallcoarsehigh⟩ := exists_small_power ht₅
    (show 0 < 64 * (N : ℝ) ^ 2 * G by positivity)
  obtain ⟨D₆, hD₆, hsmallcoarseloss⟩ := exists_coarse_loss_budget
    (A := 128 * C * (4 * N)) (q := 2 * η) (by positivity) hν hηa hreserve
  let D := min (1 / 36) (min D₁ (min D₂ (min D₃ (min D₄ (min D₅ D₆)))))
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨η, D, hη, hD, (min_le_left _ _).trans (by norm_num), ?_⟩
  intro δ hδ hδD
  have hδ36 : δ < 1 / 36 := hδD.trans_le (min_le_left _ _)
  have hδ1 : δ < 1 := by linarith
  have hδD₁ : δ < D₁ := hδD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδD₂ : δ < D₂ := hδD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδD₃ : δ < D₃ := hδD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hδD₄ : δ < D₄ := hδD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hδD₅ : δ < D₅ := hδD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))))
  have hδD₆ : δ < D₆ := hδD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))))
  obtain ⟨J, hJ, hpack, hcost⟩ := hlayers δ hδ hδ36
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJlinear : (J : ℝ) ≤ C * δ ^ (-η) := by nlinarith
  have hK : 2 ≤ δ ^ (-κ) := by
    rw [Real.rpow_neg hδ.le, inv_eq_one_div,
      le_div_iff₀ (Real.rpow_pos_of_pos hδ _)]
    exact hsmallK δ hδ hδD₁
  have hτ : 0 < δ ^ ν := Real.rpow_pos_of_pos hδ _
  have hK4 : (δ ^ (-κ)) ^ 4 = δ ^ (-(4 * κ)) := by
    rw [← Real.rpow_mul_natCast hδ.le]
    congr 1
    norm_num
    ring
  have hL2 : (δ ^ (-η)) ^ 2 = δ ^ (-(2 * η)) := by
    rw [← Real.rpow_mul_natCast hδ.le]
    congr 1
    norm_num
    ring
  have hT2 : (δ ^ (-1 + b)) ^ 2 = δ ^ (-2 + 2 * b) := by
    rw [← Real.rpow_mul_natCast hδ.le]
    congr 1
    norm_num
    ring
  refine ⟨δ ^ (-κ), δ ^ ν, N, J, hK, hN, ?_, hJ, hpack, hτ, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    by_contra hbad
    have hNn : N < n := not_le.mp hbad
    have hKN : 1 ≤ (δ ^ (-κ)) ^ N * δ := by
      have hid : (δ ^ (-κ)) ^ N * δ = δ ^ (1 - κ * (N : ℝ)) := by
        calc
          _ = δ ^ (-κ * (N : ℝ)) * δ ^ (1 : ℝ) := by
            rw [Real.rpow_one, Real.rpow_mul_natCast hδ.le]
          _ = _ := by rw [← Real.rpow_add hδ]; congr 1; ring
      rw [hid]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1.le (by linarith)
    have hstrict := mul_lt_mul_of_pos_right
      (pow_lt_pow_right₀ (by linarith : 1 < δ ^ (-κ)) hNn) hδ
    linarith
  · have hw := hsmallwidth δ hδ hδD₂
    have hw' : 6 * δ ^ ν ≤ ρa := by
      apply (div_le_one hρa).mp
      convert hw using 1 <;> ring
    linarith
  · calc
      128 * ((J : ℝ) * J) * (δ ^ (-η) * (4 * N)) =
          128 * (J : ℝ) ^ 2 * δ ^ (-η) * (4 * N) := by ring
      _ ≤ 128 * (C * δ ^ (-η)) * δ ^ (-η) * (4 * N) := by gcongr
      _ = (128 * C * (4 * N)) * δ ^ (-(2 * η)) := by
        rw [show -(2 * η) = -η + -η by ring, Real.rpow_add hδ]
        ring
      _ ≤ _ := hsmallcoarseloss δ hδ hδD₆ (δ ^ ν) hτ le_rfl
  · have hid : A ^ N * δ ^ (-κ) * δ * δ ^ (-1 + b) = A ^ N * δ ^ (b - κ) := by
      calc
        _ = A ^ N * (δ ^ (-κ) * δ ^ (1 : ℝ) * δ ^ (-1 + b)) := by
          rw [Real.rpow_one]
          ring
        _ = _ := by rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 2; ring
    rw [hid]
    have hh := hsmallterminal δ hδ hδD₃
    linarith
  · have hfinebound : F * δ ^ (2 * b - a - 4 * κ - 3 * η) ≤ 1 / (64 * (N : ℝ) ^ 2) := by
      apply (le_div_iff₀ (by positivity : 0 < 64 * (N : ℝ) ^ 2)).mpr
      convert hsmallfine δ hδ hδD₄ using 1 <;> ring
    calc
      _ ≤ A ^ (2 * N + 2) * (δ ^ (-κ)) ^ 4 *
          (55296 * N * (C * δ ^ (-η)) / ca) * (δ ^ (-η)) ^ 2 *
          δ ^ (2 - a) * (δ ^ (-1 + b)) ^ 2 := by gcongr
      _ = F * δ ^ (2 * b - a - 4 * κ - 3 * η) := by
        rw [hK4, hL2, hT2]
        have hpow : δ ^ (-(4 * κ)) * δ ^ (-η) * δ ^ (-(2 * η)) *
            δ ^ (2 - a) * δ ^ (-2 + 2 * b) = δ ^ (2 * b - a - 4 * κ - 3 * η) := by
          rw [← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ,
            ← Real.rpow_add hδ]
          congr 1
          ring
        calc
          _ = F * (δ ^ (-(4 * κ)) * δ ^ (-η) * δ ^ (-(2 * η)) *
              δ ^ (2 - a) * δ ^ (-2 + 2 * b)) := by dsimp [F]; ring
          _ = _ := by rw [hpow]
      _ ≤ _ := hfinebound
  · have hcoarsebound : G * δ ^ (2 * b - 4 * κ - 2 * η - ν) ≤ 1 / (64 * (N : ℝ) ^ 2) := by
      apply (le_div_iff₀ (by positivity : 0 < 64 * (N : ℝ) ^ 2)).mpr
      convert hsmallcoarsehigh δ hδ hδD₅ using 1 <;> ring
    calc
      _ = G * δ ^ (2 * b - 4 * κ - 2 * η - ν) := by
        rw [hK4, hL2, hT2]
        have hpow : δ ^ (-(4 * κ)) * δ ^ (-(2 * η)) * δ ^ (2 : ℝ) *
            δ ^ (-ν) * δ ^ (-2 + 2 * b) = δ ^ (2 * b - 4 * κ - 2 * η - ν) := by
          rw [← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ,
            ← Real.rpow_add hδ]
          congr 1
          ring
        calc
          _ = G * (δ ^ (-(4 * κ)) * δ ^ (-(2 * η)) * δ ^ (2 : ℝ) *
              δ ^ (-ν) * δ ^ (-2 + 2 * b)) := by
            rw [Real.rpow_two, Real.rpow_neg hδ.le ν, inv_eq_one_div]
            dsimp [G]
            ring
          _ = _ := by rw [hpow]
      _ ≤ _ := hcoarsebound

end Submission.Obl.br3_rw_critical_endpoint.Boot
