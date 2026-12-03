import Submission.Obl.br3_heavy_bits_actual_slope_cover.RobustPrefix
import Submission.Obl.br3_heavy_bits_actual_slope_cover.BoundedCover

namespace Submission.Obl.br3_heavy_bits_actual_slope_cover

open scoped Pointwise
open Submission.Lib.BR3ABCEnergy

/-- A uniform finite cover from two prefix profiles, with all losses displayed. -/
theorem prefix_profiles_cover (hMann : SharpMann) {ρ ζ : ℝ}
    (hρ : 0 < ρ) (hζ : 0 < ζ) :
    ∃ K : ℕ, 0 < K ∧ ∀ r n : ℕ, 0 < n → ∀ H P : Finset ℕ,
      H ⊆ Finset.range (n / r) → P.Nonempty → (∀ p ∈ P, p ≤ n) →
      ∀ α γ E τ : ℝ, 0 < τ → τ < α → τ < γ →
      (∀ k : ℕ, k ≤ n → α * k - E ≤ ((positivePrefix (blockBits r H) k).card : ℝ)) →
      (∀ k : ℕ, k ≤ n → γ * k - E ≤ ((positivePrefix P k).card : ℝ)) →
      ∃ p : Fin K → ℕ, (∀ i, p i ∈ P) ∧
        (min 1 (α + γ) - 2 * τ) * n - 2 * (E + ρ * n) / τ -
            (3 * ρ + ζ) * n - 2 * K * (n / r : ℕ) - 3 ≤
          ((Finset.univ.biUnion (fun i : Fin K =>
            ((blockBits r H).image (fun k => k + p i)) ∩ Finset.range n)).card : ℝ) := by
  obtain ⟨K, hK, hcover⟩ := bounded_block_translate_cover hρ hζ
  refine ⟨K, hK, ?_⟩
  intro r n hn H P hH hP hPn α γ E τ hτ hα hγ hS hT
  let M := (min 1 (α + γ) - 2 * τ) * n - 2 * (E + ρ * n) / τ - 2
  have hstable : ∀ X ⊆ blockBits r H, ∀ Y ⊆ P,
      (X.card : ℝ) ≤ ρ * n → (Y.card : ℝ) ≤ ρ * n →
      M ≤ ((positivePrefix (((blockBits r H \ X) + (P \ Y)) + Finset.Icc 0 2) n).card : ℝ) := by
    intro X hX Y hY hXc hYc
    apply robust_prefix_mann hMann _ _ n α γ (E + ρ * n) τ hτ hα hγ
    · intro k hk
      have hc : ((positivePrefix (blockBits r H) k).card : ℝ) ≤
          (positivePrefix (blockBits r H \ X) k).card + (X.card : ℝ) := by
        exact_mod_cast positivePrefix_sdiff_card_le (blockBits r H) X k
      have hs := hS k hk
      linarith
    · intro k hk
      have hc : ((positivePrefix P k).card : ℝ) ≤
          (positivePrefix (P \ Y) k).card + (Y.card : ℝ) := by
        exact_mod_cast positivePrefix_sdiff_card_le P Y k
      have ht := hT k hk
      linarith
  obtain ⟨p, hp, hc⟩ := hcover r n hn H P hH hP hPn M hstable
  refine ⟨p, hp, ?_⟩
  dsimp only [M] at hc
  linarith

/-- Fixed exponents with a strict margin allow a fixed tolerance, tuple length, and block threshold. -/
theorem exists_prefix_profile_cover_constants (hMann : SharpMann)
    (a α γ : ℝ) (hα : 0 < α) (hγ : 0 < γ) (ha : a < min 1 (α + γ)) :
    ∃ ε e : ℝ, 0 < ε ∧ 0 < e ∧ ∃ K R N : ℕ,
      0 < K ∧ 0 < R ∧ 0 < N ∧
      ∀ r n : ℕ, R ≤ r → N ≤ n → ∀ H P : Finset ℕ,
        H ⊆ Finset.range (n / r) → P.Nonempty → (∀ p ∈ P, p ≤ n) →
        (∀ k : ℕ, k ≤ n → α * k - e * n ≤ ((positivePrefix (blockBits r H) k).card : ℝ)) →
        (∀ k : ℕ, k ≤ n → γ * k - e * n ≤ ((positivePrefix P k).card : ℝ)) →
        ∃ p : Fin K → ℕ, (∀ i, p i ∈ P) ∧
          (a + ε) * n < ((Finset.univ.biUnion (fun i : Fin K =>
            ((blockBits r H).image (fun k => k + p i)) ∩ Finset.range n)).card : ℝ) := by
  let d := min 1 (α + γ) - a
  have hd : 0 < d := sub_pos.mpr ha
  obtain ⟨τ, hτ, hτsmall⟩ := exists_between
    (show (0 : ℝ) < min α (min γ (d / 32)) by positivity)
  have hτα : τ < α := hτsmall.trans_le (min_le_left _ _)
  have hτγ : τ < γ := (hτsmall.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hτd : τ < d / 32 := (hτsmall.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  obtain ⟨ρ, hρ, hρsmall⟩ := exists_between
    (show (0 : ℝ) < min (d * τ / 64) (d / 48) by positivity)
  have hρτ : ρ < d * τ / 64 := hρsmall.trans_le (min_le_left _ _)
  have hρd : ρ < d / 48 := hρsmall.trans_le (min_le_right _ _)
  let ζ := d / 32
  let e := d * τ / 64
  obtain ⟨K, hK, hc⟩ := prefix_profiles_cover hMann hρ (show 0 < ζ by dsimp [ζ]; positivity)
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (8 * K / d : ℝ)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (12 / d : ℝ)
  refine ⟨d / 4, e, by positivity, by dsimp [e]; positivity,
    K, R₀ + 1, N₀ + 1, hK, by omega, by omega, ?_⟩
  intro r n hr hn H P hH hP hPn hS hT
  have hr0 : 0 < r := by omega
  have hn0 : 0 < n := by omega
  have hrR : (R₀ : ℝ) < r := by exact_mod_cast (by omega : R₀ < r)
  have hnN : (N₀ : ℝ) < n := by exact_mod_cast (by omega : N₀ < n)
  have hrbudget : 2 * (K : ℝ) ≤ d / 4 * r := by
    have h := (div_lt_iff₀ hd).mp (hR₀.trans hrR)
    nlinarith
  have hnbudget : (3 : ℝ) < d / 4 * n := by
    have h := (div_lt_iff₀ hd).mp (hN₀.trans hnN)
    nlinarith
  have hnr : (r : ℝ) * (n / r : ℕ) ≤ n := by exact_mod_cast Nat.mul_div_le n r
  have herosion : 2 * (K : ℝ) * (n / r : ℕ) ≤ d / 4 * n := by
    have h := mul_le_mul_of_nonneg_right hrbudget (Nat.cast_nonneg (n / r) : (0 : ℝ) ≤ (n / r : ℕ))
    nlinarith
  obtain ⟨p, hp, hcover⟩ := hc r n hn0 H P hH hP hPn α γ (e * n) τ hτ hτα hτγ hS hT
  refine ⟨p, hp, ?_⟩
  have heloss : 2 * e / τ = d / 32 := by dsimp only [e]; field_simp; ring
  have hρloss : 2 * ρ / τ ≤ d / 32 := by
    apply (div_le_iff₀ hτ).mpr
    nlinarith
  have hτloss : 2 * τ ≤ d / 16 := by linarith
  have hρloss' : 3 * ρ ≤ d / 16 := by linarith
  have heq : 2 * (e * n + ρ * n) / τ = (2 * e / τ + 2 * ρ / τ) * n := by ring
  rw [heq] at hcover
  have herror : (2 * e / τ + 2 * ρ / τ) * n ≤ d / 16 * n := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
    linarith
  have htauerror := mul_le_mul_of_nonneg_right hτloss (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hrhoerror := mul_le_mul_of_nonneg_right hρloss' (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  dsimp only [ζ] at hcover
  have hdrel : min 1 (α + γ) = a + d := by dsimp [d]; ring
  rw [hdrel] at hcover
  nlinarith

end Submission.Obl.br3_heavy_bits_actual_slope_cover
