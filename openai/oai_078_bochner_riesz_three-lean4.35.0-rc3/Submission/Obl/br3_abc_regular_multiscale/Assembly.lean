import Mathlib
import ChallengeDeps

namespace Submission.Obl.br3_abc_regular_multiscale

open Finset

theorem subset_frostman {δ h η H t : ℝ} {U V : Finset ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hVU : V ⊆ U)
    (hret : δ ^ η * U.card ≤ (V.card : ℝ)) (hbudget : h + η ≤ H)
    (hF : ∀ z r : ℝ, δ ≤ r → r ≤ 1 →
      ((U.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ t * U.card) :
    ∀ z r : ℝ, δ ≤ r → r ≤ 1 →
      ((V.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-H) * r ^ t * V.card := by
  intro z r hδr hr
  have hr0 : 0 ≤ r := hδ.le.trans hδr
  have hpow : δ ^ (-h) ≤ δ ^ (-H) * δ ^ η := by
    rw [← Real.rpow_add hδ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  calc
    ((V.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤
        (U.filter (fun y => |y-z| ≤ r)).card := by
      exact_mod_cast card_le_card (filter_subset_filter _ hVU)
    _ ≤ δ ^ (-h) * r ^ t * U.card := hF z r hδr hr
    _ ≤ (δ ^ (-H) * δ ^ η) * r ^ t * U.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow
        (Real.rpow_nonneg hr0 _)) (Nat.cast_nonneg _)
    _ = (δ ^ (-H) * r ^ t) * (δ ^ η * U.card) := by ring
    _ ≤ (δ ^ (-H) * r ^ t) * V.card :=
      mul_le_mul_of_nonneg_left hret (by positivity)

theorem exists_integer_scale {δ L : ℝ} {m l₀ : ℕ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 1 ≤ L) (hm : 0 < m)
    (hsmall : δ < 1 / (2 : ℝ) ^ (m*l₀)) :
    ∃ l : ℕ, l₀ ≤ l ∧ L ≤ δ * (2 : ℝ) ^ (m*l) ∧
      δ * (2 : ℝ) ^ (m*(l-1)) < L := by
  have hb : 1 < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
  have hex : ∃ l : ℕ, L ≤ δ * (2 : ℝ) ^ (m*l) := by
    obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (L/δ) hb
    refine ⟨l, ?_⟩
    rw [pow_mul]
    exact (div_le_iff₀ hδ).mp hl.le |>.trans_eq (mul_comm _ _)
  let l := Nat.find hex
  have hl : L ≤ δ * (2 : ℝ) ^ (m*l) := Nat.find_spec hex
  have hlpos : 0 < l := by
    by_contra hn
    have heq : l = 0 := by omega
    simp only [heq, mul_zero, pow_zero, mul_one] at hl
    linarith
  have hl₀ : l₀ ≤ l := by
    by_contra hn
    have hle : m*l ≤ m*l₀ := Nat.mul_le_mul_left _ (by omega)
    have hpow : (2 : ℝ) ^ (m*l) ≤ (2 : ℝ) ^ (m*l₀) :=
      pow_le_pow_right₀ (by norm_num) hle
    have hlt : δ * (2 : ℝ) ^ (m*l₀) < 1 :=
      (lt_div_iff₀ (by positivity)).mp hsmall
    have hcomp := mul_le_mul_of_nonneg_left hpow hδ.le
    linarith
  refine ⟨l, hl₀, hl, ?_⟩
  exact lt_of_not_ge (Nat.find_min hex (show l-1 < l by omega))

theorem inverse_threshold_le {δ L ε τ : ℝ} {m l : ℕ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (hτε : τ ≤ ε)
    (hL : 1 ≤ L) (hscale : L ≤ δ * (2 : ℝ) ^ (m*l)) :
    (2 : ℝ) ^ (-ε*(m*l)) ≤ δ ^ τ := by
  have hbase : (2 : ℝ) ^ (-((m*l : ℕ) : ℝ)) ≤ δ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hdiv : 1 / (2 : ℝ) ^ (m*l) ≤ δ :=
      (div_le_iff₀ (by positivity)).mpr (hL.trans hscale)
    simpa only [one_div] using hdiv
  calc
    (2 : ℝ) ^ (-ε*(m*l)) = ((2 : ℝ) ^ (-((m*l : ℕ) : ℝ))) ^ ε := by
      rw [← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    _ ≤ δ ^ ε := Real.rpow_le_rpow (by positivity) hbase hε
    _ ≤ δ ^ τ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hτε

end Submission.Obl.br3_abc_regular_multiscale
