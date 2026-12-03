import Submission.Obl.br3_affine_block_law_closure_rules.LocalStripCaps
import Submission.Obl.br3_affine_block_law_closure_rules.LocalFineCounts
import Submission.Obl.br3_affine_block_law_closure_rules.TwoPinCount
import Submission.Obl.br3_affine_block_law_closure_rules.OneSidedCore

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

namespace LocalPairChart

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ sep : ℝ}
    {D : GroupedBlockLaw r A s σ ρ κ} {q : Fin D.M → Fin D.M → ℝ} {b : ℕ}
    (L : LocalPairChart D q b sep)

include L in
/-- The elementary finite direction-profile test, with two independently
sampled pins. No PROJ hypothesis is needed for this initial half-rate bound. -/
theorem base_count (ht : r 1 = r 2) (hρ : 0 < ρ) (hs : 0 ≤ s)
    (hq : ∀ P k, 0 ≤ q P k) {C : ℝ} (hC : 0 < C)
    (hdom : ∀ P k, q P k ≤ C * D.parameterPair P k)
    (hsep : 0 < sep) (hsep1 : sep ≤ 1) {δ α B f₀ f₁ η : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1) (hδα : 4 * δ ≤ α)
    (hsmall : 2 * (1 / (2 : ℝ) ^ b) ≤ sep)
    (herror : 4 * (1 / (2 : ℝ) ^ b) / sep ≤ δ)
    (hmesh : 1 / (2 : ℝ) ^ b ≤ 1 / 2) (c N : ℕ) (hbc : b ≤ c)
    (hworking : ρ * 2 ^ (b + N) ≤ 1) (hcutoff : 1 / (2 : ℝ) ^ N ≤ δ)
    (hfine : 1 / (2 : ℝ) ^ c ≤ 2 * ((1 / (2 : ℝ) ^ b) * δ))
    (hbin₀ : ∀ P k, 0 < q P k → D.directionMass b k P ≤ ρ ^ (f₀ - η) * D.ν k)
    (hbin₁ : ∀ P k, 0 < q P k → ρ ^ (f₁ + η) * D.ν k ≤ D.directionMass c k P)
    (hB : 0 ≤ B) (hStrip : ∀ U : UnitParameterStrip, D.stripMass α U ≤ B)
    (hNearLoss : (16 * C * ρ ^ (-κ)) * B ≤ 1 / 2) :
    1 ≤ 64 * (4 * C * ρ ^ (-κ)) ^ 3 *
      (80 * (32 / sep + 4) * ρ ^ (-(f₁ - f₀ + 2 * η))) ^ 2 *
      ((9 * 2 ^ s * ρ ^ (-κ)) * (4 * δ / α) ^ s) := by
  classical
  let K₀ := 4 * C * ρ ^ (-κ)
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  let μ₀ := D.localLaw b L.anchor
  have hμ₀ : ∀ P, 0 ≤ μ₀ P := D.localLaw_nonneg b L.anchor
  have hμ₀1 : ∑ P, μ₀ P = 1 := D.localLaw_total b L.anchor L.original_pos
  obtain ⟨p, hp, hp1, hpdom, hpsupp, hppair⟩ := exists_row_core L.law (L.law_nonneg hq)
    L.law_total μ₀ hμ₀ hμ₀1 D.ν D.label_nonneg hK₀.le (L.law_product hρ hq hC.le hdom)
  let μ := fun P => ∑ k, p P k
  have hμ (P : Fin D.M) : 0 ≤ μ P := sum_nonneg (fun k _ => hp P k)
  have hpoint (P : Fin D.M) : μ P ≤ (2 * K₀) * μ₀ P := by
    calc
      _ ≤ ∑ k, 2 * (K₀ * μ₀ P * D.ν k) := sum_le_sum (fun k _ =>
        (hpdom P k).trans (mul_le_mul_of_nonneg_left (L.law_product hρ hq hC.le hdom P k) (by norm_num)))
      _ = _ := by simp only [mul_assoc, ← mul_sum, D.label_total, mul_one]
  have hzero (P k : Fin D.M) (hk : k ∉ L.pins) : p P k = 0 := by
    have h := hpdom P k
    rw [L.law_zero_of_pin_not_mem hk, mul_zero] at h
    exact le_antisymm h (hp P k)
  have hnear (P i : Fin D.M) :
      ∑ k ∈ univ.filter (fun k => |L.slope i - L.slope k| < α), p P k ≤
        ((4 * K₀) * B) * μ P := by
    let E := univ.filter (fun k => k ∈ L.pins ∧ |L.slope k - L.slope i| ≤ α)
    have hcap : ∑ k ∈ E, D.ν k ≤ B :=
      (L.slope_interval_le_strip hsep hsep1 hmesh (L.slope i)
        (L.slope_bound hsep hsep1 i) hα.le).trans (hStrip _)
    have hpt : ∑ k ∈ univ.filter (fun k => |L.slope i - L.slope k| < α), p P k ≤
        (4 * K₀) * μ P * ∑ k ∈ E, D.ν k := by
      simp only [sum_filter, mul_sum, E]
      apply sum_le_sum
      intro k _
      by_cases hclose : |L.slope i - L.slope k| < α
      · by_cases hk : k ∈ L.pins
        · have hc : |L.slope k - L.slope i| ≤ α := by rw [abs_sub_comm]; exact hclose.le
          simpa only [hclose, hk, hc, and_self, ite_true] using hppair P k
        · simp only [hclose, hk, false_and, ite_false, ite_true, hzero P k hk, mul_zero, le_refl]
      · simp only [ite_eq_right hclose]
        exact mul_nonneg (mul_nonneg (by positivity) (hμ P))
          (by split_ifs; exacts [D.label_nonneg k, le_rfl])
    apply hpt.trans
    have h := mul_le_mul_of_nonneg_left hcap
      (mul_nonneg (show 0 ≤ 4 * K₀ by positivity) (hμ P))
    simpa only [mul_assoc, mul_comm B (μ P), mul_left_comm B (μ P)] using h
  let R := (32 / sep + 4) * ρ ^ (-(f₁ - f₀ + 2 * η))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hcode (k : Fin D.M) :
      ((univ.filter (fun P => 0 < p P k)).image (D.directionCode c k)).card ≤ ⌊R⌋₊ :=
    Nat.le_floor (L.fine_count hρ hq hC.le hdom hsep hsep1 hsmall c hbc p hpsupp hbin₀ hbin₁ k)
  let G := L.geometry hq hsep hsep1 hδ1 hsmall herror hmesh c ⌊R⌋₊ hfine p hpsupp hcode
  have hbins (k : Fin D.M) :
      (((univ.filter (fun P => 0 < p P k)).image
        (fun P => ⌊(L.y P - L.slope k * L.x P) / δ⌋)).card : ℝ) ≤ 80 * R := by
    obtain ⟨T, hT, hcover⟩ := G.projection_cover hδ L.xy_bound (L.slope_bound hsep hsep1) k
    have hb := floor_bins_le_cover (univ.filter (fun P => 0 < p P k))
      (fun P => L.y P - L.slope k * L.x P) hδ T
      (fun P hP => hcover P (mem_filter.mp hP).2)
    have hT' : (T.card : ℝ) ≤ 20 * ⌊R⌋₊ := by exact_mod_cast hT
    exact hb.trans ((mul_le_mul_of_nonneg_left hT' (by norm_num)).trans
      (by nlinarith [Nat.floor_le hR]))
  have hrad0 : 0 < 4 * δ / α := by positivity
  have hrad : δ ≤ 4 * δ / α := (le_div_iff₀ hα).mpr (by nlinarith)
  have hrad1 : 4 * δ / α ≤ 1 := (div_le_one hα).mpr hδα
  have h := two_pin_count p μ μ₀ D.ν L.x L.y L.slope hp hμ₀ D.label_nonneg D.label_total hp1
    (fun _ => rfl) (show 0 ≤ 4 * K₀ by positivity) (show 0 ≤ 2 * K₀ by positivity)
    (mul_nonneg (by positivity) hB) (by convert hNearLoss using 1 <;> dsimp [K₀] <;> ring)
    (mul_nonneg (by norm_num) hR) (show 0 ≤ 9 * 2 ^ s * ρ ^ (-κ) by positivity)
    hδ hα hα1 (L.slope_bound hsep hsep1) hppair hpoint hnear hbins
    (fun z₀ z₁ => L.point_cap ht hρ hs N hworking z₀ z₁ _ (hcutoff.trans hrad) hrad1)
  convert h using 1 <;> dsimp [K₀, R] <;> ring

end LocalPairChart

end Submission.Obl.br3_affine_block_law_closure_rules
