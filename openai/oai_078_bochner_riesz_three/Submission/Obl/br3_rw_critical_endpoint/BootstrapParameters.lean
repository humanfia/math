import Mathlib
import Submission.Obl.br3_weighted_coefficients_of_unit_populations.CoefficientScales
import Submission.Obl.br3_weighted_graph_separation.Scales

namespace Submission.Obl.br3_rw_critical_endpoint.Boot

open Submission.Obl.br3_weighted_graph_separation (exists_small_power)

/-- The dyadic population partition has a square cost smaller than any
prescribed power of the reciprocal fine scale. -/
theorem exists_packing_layers {τ : ℝ} (hτ : 0 < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 36 →
      ∃ J : ℕ, 1 ≤ J ∧ 36 / δ ^ 2 < (2 : ℝ) ^ J ∧
        (J : ℝ) ^ 2 ≤ C * δ ^ (-τ) := by
  obtain ⟨C, hC, hlayers⟩ :=
    Submission.Obl.br3_weighted_coefficients_of_unit_populations.Coefficients.exists_dyadic_cutoff_constant
      3 τ (by norm_num) hτ
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδsmall
  have hδ1 : δ ≤ 1 := by linarith
  have hlarge : 2 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ]
    linarith
  obtain ⟨J, hJ, hcut, hcost⟩ := hlayers δ⁻¹ hlarge
  refine ⟨J, hJ, ?_, ?_⟩
  · have hcut' : ((2 : ℝ) ^ J)⁻¹ ≤ δ ^ (3 : ℕ) := by
      convert hcut using 1 <;> norm_num
    have h2J : 0 < (2 : ℝ) ^ J := by positivity
    have hbound : (δ ^ (3 : ℕ))⁻¹ ≤ (2 : ℝ) ^ J :=
      (inv_le_comm₀ h2J (by positivity)).mp hcut'
    have hpack : 36 / δ ^ 2 < (δ ^ (3 : ℕ))⁻¹ := by
      rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hδ]
    exact hpack.trans_le hbound
  · have hcost' : ((J : ℝ) + 1) ^ 2 ≤ C * δ ^ (-τ) := by
      simpa only [Real.rpow_neg_eq_inv_rpow] using hcost
    nlinarith [Nat.cast_nonneg (α := ℝ) J]

/-- A power enlargement confines every nonterminal width to a small power
of the original scale. -/
theorem nonterminal_width_le {δ κ R : ℝ} (hδ : 0 < δ)
    (h : δ ^ (-κ) * R ≤ 1) : R ≤ δ ^ κ := by
  have hpos : 0 < δ ^ (-κ) := Real.rpow_pos_of_pos hδ _
  have hmul : δ ^ (-κ) * δ ^ κ = 1 := by
    rw [← Real.rpow_add hδ]
    simp
  exact (mul_le_mul_iff_right₀ hpos).mp (h.trans_eq hmul.symm)

/-- A strict reserve between the old input exponent and the new losses
absorbs all fixed constants uniformly on the nonterminal widths. -/
theorem exists_coarse_loss_budget {A κ ηa q : ℝ}
    (hA : 0 < A) (_hκ : 0 < κ) (hηa : 0 < ηa) (hreserve : q < κ * ηa) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D →
      ∀ R : ℝ, 0 < R → R ≤ δ ^ κ →
        A * δ ^ (-q) ≤ (3 * R) ^ (-ηa) := by
  obtain ⟨D, hD, hsmall⟩ := exists_small_power
    (t := κ * ηa - q) (C := A * 3 ^ ηa) (by linarith) (by positivity)
  refine ⟨D, hD, ?_⟩
  intro δ hδ hδD R hR hRbound
  have hpow : (3 * R) ^ ηa ≤ 3 ^ ηa * δ ^ (κ * ηa) := by
    rw [Real.mul_rpow (by norm_num) hR.le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      R ^ ηa ≤ (δ ^ κ) ^ ηa := Real.rpow_le_rpow hR.le hRbound hηa.le
      _ = _ := (Real.rpow_mul hδ.le _ _).symm
  have hproduct : A * δ ^ (-q) * (3 * R) ^ ηa ≤ 1 := by
    calc
      _ ≤ A * δ ^ (-q) * (3 ^ ηa * δ ^ (κ * ηa)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (A * 3 ^ ηa) * δ ^ (κ * ηa - q) := by
        rw [show κ * ηa - q = -q + κ * ηa by ring, Real.rpow_add hδ]
        ring
      _ ≤ _ := hsmall δ hδ hδD
  rw [Real.rpow_neg (by positivity : 0 ≤ 3 * R), inv_eq_one_div]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr hproduct

/-- The low coefficient contracts after the scale enlargement is chosen as
a reciprocal power. -/
theorem power_contraction {A δ κ ε : ℝ} (hδ : 0 < δ)
    (hsmall : 2 * A * δ ^ (κ * ε) ≤ 1) :
    A / δ ^ (-κ) * (δ ^ (-κ)) ^ (1 - ε) ≤ 1 / 2 := by
  have hid : A / δ ^ (-κ) * (δ ^ (-κ)) ^ (1 - ε) = A * δ ^ (κ * ε) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hδ.le, neg_neg,
      ← Real.rpow_mul hδ.le, mul_assoc, ← Real.rpow_add hδ]
    congr 2
    ring
  rw [hid]
  linarith

/-- The scalar choices needed for one strict halving step. The number `N`
bounds the list of nonterminal widths, while `J` is the population partition
length at the current fine scale. -/
structure StepParameters (a b A ηa ρa ca : ℝ) where
  κ : ℝ
  ε : ℝ
  η : ℝ
  C : ℝ
  H : ℝ
  D : ℝ
  N : ℕ
  κpos : 0 < κ
  εpos : 0 < ε
  ηpos : 0 < η
  Cpos : 0 < C
  H_one : 1 ≤ H
  Npos : 1 ≤ N
  steps : 1 ≤ κ * N
  Dpos : 0 < D
  Dsmall : D ≤ 1 / 36
  threshold : 1152 * C * (4 * N) * 3 ^ (1 - a) / ca ≤ H
  at_scale : ∀ δ : ℝ, 0 < δ → δ < D →
    ∃ J : ℕ, 1 ≤ J ∧ 36 / δ ^ 2 < (2 : ℝ) ^ J ∧
      (J : ℝ) ^ 2 ≤ C * δ ^ (-η) ∧ 2 ≤ δ ^ (-κ) ∧
      A / δ ^ (-κ) * (δ ^ (-κ)) ^ (1 - ε) ≤ 1 / 2 ∧
      2 * A * (δ ^ (-κ)) ^ 2 * Real.sqrt (δ ^ (-η) * (H * δ ^ (-(2 * η)))) *
          δ ^ (1 - a / 2 - ε) * δ ^ (-1 + b) ≤ 1 / 4 ∧
      ∀ R : ℝ, 0 < R → δ ^ (-κ) * R ≤ 1 →
        3 * R < ρa ∧
          128 * ((J : ℝ) * J) * (δ ^ (-η) * (4 * N)) ≤ (3 * R) ^ (-ηa)

theorem exists_step_parameters {a b A ηa ρa ca : ℝ}
    (hgap : a / 2 < b) (hA : 1 ≤ A) (hηa : 0 < ηa)
    (hρa : 0 < ρa) (hca : 0 < ca) : Nonempty (StepParameters a b A ηa ρa ca) := by
  let g := b - a / 2
  have hg : 0 < g := by dsimp [g]; linarith
  let κ := g / 16
  let ε := g / 4
  let η := min (g / 16) (κ * ηa / 4)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηg : η ≤ g / 16 := min_le_left _ _
  have hηold : η ≤ κ * ηa / 4 := min_le_right _ _
  have hreserve : 2 * η < κ * ηa := by nlinarith
  have houtput : 0 < b - a / 2 - 2 * κ - ε - 3 * η / 2 := by
    change 0 < g - 2 * (g / 16) - g / 4 - 3 * η / 2
    linarith
  let N : ℕ := ⌈1 / κ⌉₊
  have hN : 1 ≤ N := Nat.ceil_pos.mpr (by positivity)
  have hsteps : 1 ≤ κ * (N : ℝ) := by
    have hceil : 1 / κ ≤ (N : ℝ) := Nat.le_ceil _
    have hm := mul_le_mul_of_nonneg_left hceil hκ.le
    rw [mul_div_cancel₀ _ hκ.ne'] at hm
    exact hm
  obtain ⟨C, hC, hlayers⟩ := exists_packing_layers hη
  let H := 1 + 1152 * C * (4 * N) * 3 ^ (1 - a) / ca
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hH : 1 ≤ H := by
    have ht : 0 ≤ 1152 * C * (4 * N) * 3 ^ (1 - a) / ca := by positivity
    dsimp [H]
    linarith
  have hthreshold : 1152 * C * (4 * N) * 3 ^ (1 - a) / ca ≤ H := by
    dsimp [H]
    linarith
  obtain ⟨D₁, hD₁, hsmallK⟩ := exists_small_power hκ (by norm_num : (0 : ℝ) < 2)
  obtain ⟨D₂, hD₂, hsmallcontract⟩ := exists_small_power
    (mul_pos hκ hε) (show 0 < 2 * A by linarith)
  obtain ⟨D₃, hD₃, hsmallwidth⟩ := exists_small_power hκ (show 0 < 6 / ρa by positivity)
  obtain ⟨D₄, hD₄, hsmalllight⟩ := exists_small_power houtput
    (show 0 < 8 * A * Real.sqrt H by positivity)
  obtain ⟨D₅, hD₅, hsmallcoarse⟩ := exists_coarse_loss_budget
    (A := 128 * C * (4 * N)) (q := 2 * η) (by positivity) hκ hηa hreserve
  let D := min (1 / 36) (min D₁ (min D₂ (min D₃ (min D₄ D₅))))
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨⟨κ, ε, η, C, H, D, N, hκ, hε, hη, hC, hH, hN, hsteps,
    hD, min_le_left _ _, hthreshold, ?_⟩⟩
  intro δ hδ hδD
  have hδ36 : δ < 1 / 36 := hδD.trans_le (min_le_left _ _)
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
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  obtain ⟨J, hJ, hpack, hcost⟩ := hlayers δ hδ hδ36
  have hK : 2 ≤ δ ^ (-κ) := by
    rw [Real.rpow_neg hδ.le, inv_eq_one_div,
      le_div_iff₀ (Real.rpow_pos_of_pos hδ _)]
    exact hsmallK δ hδ hδD₁
  refine ⟨J, hJ, hpack, hcost, hK,
    power_contraction hδ (hsmallcontract δ hδ hδD₂), ?_, ?_⟩
  · have hroot : Real.sqrt (δ ^ (-η) * (H * δ ^ (-(2 * η)))) =
        Real.sqrt H * δ ^ (-(3 * η / 2)) := by
      have hprod : δ ^ (-η) * (H * δ ^ (-(2 * η))) = H * δ ^ (-(3 * η)) := by
        rw [show -(3 * η) = -η + -(2 * η) by ring, Real.rpow_add hδ]
        ring
      rw [hprod, Real.sqrt_mul (by linarith : 0 ≤ H)]
      simp only [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul hδ.le]
      congr 2
      ring
    have hid : 2 * A * (δ ^ (-κ)) ^ 2 *
          Real.sqrt (δ ^ (-η) * (H * δ ^ (-(2 * η)))) *
          δ ^ (1 - a / 2 - ε) * δ ^ (-1 + b) =
        2 * A * Real.sqrt H * δ ^ (b - a / 2 - 2 * κ - ε - 3 * η / 2) := by
      rw [hroot, ← Real.rpow_mul_natCast hδ.le]
      have hpow : δ ^ (-κ * (2 : ℕ)) * δ ^ (-(3 * η / 2)) *
          δ ^ (1 - a / 2 - ε) * δ ^ (-1 + b) =
          δ ^ (b - a / 2 - 2 * κ - ε - 3 * η / 2) := by
        rw [← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
        congr 1
        push_cast
        ring
      calc
        _ = (2 * A * Real.sqrt H) * (δ ^ (-κ * (2 : ℕ)) * δ ^ (-(3 * η / 2)) *
            δ ^ (1 - a / 2 - ε) * δ ^ (-1 + b)) := by ring
        _ = _ := by rw [hpow]
    rw [hid]
    have hh := hsmalllight δ hδ hδD₄
    linarith
  · intro R hR hactive
    have hRbound := nonterminal_width_le hδ hactive
    constructor
    · have hw := hsmallwidth δ hδ hδD₃
      have hw' : 6 * δ ^ κ ≤ ρa := by
        apply (div_le_one hρa).mp
        convert hw using 1 <;> ring
      linarith
    · calc
        128 * ((J : ℝ) * J) * (δ ^ (-η) * (4 * N)) =
            128 * (J : ℝ) ^ 2 * δ ^ (-η) * (4 * N) := by ring
        _ ≤ 128 * (C * δ ^ (-η)) * δ ^ (-η) * (4 * N) := by
          gcongr
        _ = (128 * C * (4 * N)) * δ ^ (-(2 * η)) := by
          rw [show -(2 * η) = -η + -η by ring, Real.rpow_add hδ]
          ring
        _ ≤ _ := hsmallcoarse δ hδ hδD₅ R hR hRbound

end Submission.Obl.br3_rw_critical_endpoint.Boot
