import Submission.Obl.br3_affine_block_law_closure_rules.StripB
import Submission.Obl.br3_affine_block_law_closure_rules.StripDichotomy
import Submission.Obl.br3_affine_block_law_closure_rules.Coarsening
import Submission.Obl.br3_affine_block_law_closure_rules.MiddleTest

open scoped Submission.Obl.br3_affine_block_law_closure_rules.TiedBlockLaw

/-!
# The rate inequalities of the strip alternative

Written by session x0840 for o211 (Mathlib and this tree's own code only).

From x0838's `TiedStripFamily x q z s σ t` (heavy strips of width `ρ^t` at
arbitrarily small loss and precision): recentre the strip at a label, shorten
the block law to a precision of the order of the strip width (x0838's
`coarsen`), and run the finite strip tests (`stripB_test`, `stripC_test`) at
that precision.

* `exists_fine_strip_law`: block laws whose heavy strip has width at most the
  precision, with loss and strip exponent both arbitrarily small.
* `stripC_rate`, `stripB_rate`: `projExp (q-1+z) s ≤ z` and `projExp (x+z) s ≤ z`.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3RateModel

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

/-- A heavy strip in the normalization of `StripDichotomy` is contained in a
strip of twice the width centred at one of its labels, in the normalization of
`StripGeometry`. -/
theorem strip_recenter (w : ℝ) (L : UnitParameterStrip) (hpos : 0 < D.stripMass w L) :
    ∃ gc ec a₁ a₂ : ℝ, a₁ ^ 2 + a₂ ^ 2 = 1 ∧ |gc| ≤ 1 / 4 ∧ |ec| ≤ 1 / 4 ∧
      ∀ k, |L.v * D.g k - L.u * D.e k - L.c| ≤ w →
        |stripNormal gc ec a₁ a₂ (D.g k) (D.e k)| ≤ 2 * w := by
  classical
  obtain ⟨k₁, hk₁, -⟩ := exists_lt_of_sum_lt (s := univ.filter
    (fun k => |L.v * D.g k - L.u * D.e k - L.c| ≤ w)) (f := fun _ => (0 : ℝ)) (g := D.ν)
    (by simpa [GroupedBlockLaw.stripMass] using hpos)
  have hk₁w := (mem_filter.mp hk₁).2
  set N := Real.sqrt (L.u ^ 2 + L.v ^ 2) with hN
  have hN1 : 1 ≤ N := by
    rw [hN, Real.one_le_sqrt]
    rcases max_choice |L.u| |L.v| with h | h
    · have := L.normalized; rw [h] at this
      have : L.u ^ 2 = 1 := by rw [← sq_abs, this]; norm_num
      nlinarith [sq_nonneg L.v]
    · have := L.normalized; rw [h] at this
      have : L.v ^ 2 = 1 := by rw [← sq_abs, this]; norm_num
      nlinarith [sq_nonneg L.u]
  have hN0 : 0 < N := by linarith
  have hNsq : N ^ 2 = L.u ^ 2 + L.v ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨D.g k₁, D.e k₁, -L.u / N, -L.v / N, ?_, (D.parameter_bound k₁).1,
    (D.parameter_bound k₁).2, fun k hk => ?_⟩
  · field_simp
    linarith
  · unfold stripNormal
    have e : -(-L.v / N) * (D.g k - D.g k₁) + -L.u / N * (D.e k - D.e k₁) =
        ((L.v * D.g k - L.u * D.e k - L.c) - (L.v * D.g k₁ - L.u * D.e k₁ - L.c)) / N := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
    have := abs_sub (L.v * D.g k - L.u * D.e k - L.c) (L.v * D.g k₁ - L.u * D.e k₁ - L.c)
    nlinarith [abs_nonneg (L.v * D.g k - L.u * D.e k - L.c)]

end TiedBlockLaw

/-- Heavy strip families are monotone in the depth. -/
theorem StripFamily.mono {x q z s σ t t' : ℝ} (ht' : 0 ≤ t') (htt : t' ≤ t)
    (hfam : TiedStripFamily x q z s σ t) : TiedStripFamily x q z s σ t' := by
  intro κ hκ ρ₁ hρ₁
  obtain ⟨ρ, hρ, hρlt, D, L, hheavy⟩ := hfam κ hκ (min ρ₁ 1) (lt_min hρ₁ one_pos)
  refine ⟨ρ, hρ, hρlt.trans_le (min_le_left _ _), D, L, hheavy.trans ?_⟩
  have hρ1 : ρ ≤ 1 := hρlt.le.trans (min_le_right _ _)
  unfold GroupedBlockLaw.stripMass
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => D.label_nonneg k)
  intro k hk
  refine mem_filter.mpr ⟨mem_univ k, (mem_filter.mp hk).2.trans ?_⟩
  exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 htt

/-- Block laws whose heavy strip is no wider than the precision, with
arbitrarily small loss (also the strip exponent) and precision. -/
theorem exists_fine_strip_law {x q z s σ t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hfam : TiedStripFamily x q z s σ t) :
    ∀ κ₀ : ℝ, 0 < κ₀ → ∀ ρ₀ : ℝ, 0 < ρ₀ →
      ∃ ρ κ : ℝ, 0 < ρ ∧ ρ < ρ₀ ∧ ρ < 1 ∧ 0 < κ ∧ κ ≤ κ₀ ∧
        ∃ D : TiedBlockLaw x q z s σ ρ κ, ∃ gc ec a₁ a₂ : ℝ, a₁ ^ 2 + a₂ ^ 2 = 1 ∧
          |gc| ≤ 1 / 4 ∧ |ec| ≤ 1 / 4 ∧
          ρ ^ κ ≤ ∑ k ∈ univ.filter (D.InStrip gc ec a₁ a₂), D.ν k := by
  intro κ₀ hκ₀ ρ₀ hρ₀
  set m₀ := min ρ₀ (1 / 2) with hm₀
  have hm₀0 : 0 < m₀ := lt_min hρ₀ (by norm_num)
  set ρ₁ := min ((3 : ℝ) ^ (-(2 / t))) ((m₀ / 3) ^ (1 / t)) with hρ₁
  have hρ₁0 : 0 < ρ₁ := lt_min (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by positivity) _)
  set κ := κ₀ * t / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨ρ, hρ, hρlt, D, L, hheavy⟩ := hfam κ hκ0 ρ₁ hρ₁0
  have hρ3 : ρ ≤ (3 : ℝ) ^ (-(2 / t)) := hρlt.le.trans (min_le_left _ _)
  have hρm : ρ < (m₀ / 3) ^ (1 / t) := hρlt.trans_le (min_le_right _ _)
  have hρt : ρ ^ t < m₀ / 3 := rpow_lt_of_lt_root hρ (by positivity) ht hρm
  have hρ1 : ρ < 1 := by
    have : ρ ^ t < 1 := by
      have : m₀ ≤ 1 / 2 := min_le_right _ _
      linarith
    by_contra h
    push Not at h
    have := Real.one_le_rpow h ht.le
    linarith
  have hρρt : ρ ≤ ρ ^ t := by
    calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ ρ ^ t := Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le ht1
  have hρt0 : 0 < ρ ^ t := Real.rpow_pos_of_pos hρ t
  -- the coarse precision
  set Q : ℕ := ⌈2 * ρ ^ t / ρ⌉₊ with hQ
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (by
    rw [hQ]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
  set ρ' : ℝ := (Q : ℝ) * ρ with hρ'
  have hρ'low : 2 * ρ ^ t ≤ ρ' := by
    rw [hρ']
    have := Nat.le_ceil (2 * ρ ^ t / ρ)
    rw [← hQ] at this
    calc 2 * ρ ^ t = 2 * ρ ^ t / ρ * ρ := by field_simp
      _ ≤ (Q : ℝ) * ρ := mul_le_mul_of_nonneg_right this hρ.le
  have hρ'up : ρ' ≤ 3 * ρ ^ t := by
    rw [hρ']
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * ρ ^ t / ρ by positivity)
    rw [← hQ] at this
    calc (Q : ℝ) * ρ ≤ (2 * ρ ^ t / ρ + 1) * ρ := mul_le_mul_of_nonneg_right this.le hρ.le
      _ = 2 * ρ ^ t + ρ := by field_simp
      _ ≤ 3 * ρ ^ t := by linarith
  have hρ'0 : 0 < ρ' := by linarith
  have hρ'1 : ρ' < 1 := by
    have : m₀ ≤ 1 / 2 := min_le_right _ _
    linarith
  -- the coarse loss
  have h3ρ : (3 : ℝ) ^ (2 * κ / t) ≤ ρ ^ (-κ) := by
    have h1 : ρ ^ κ ≤ ((3 : ℝ) ^ (-(2 / t))) ^ κ := Real.rpow_le_rpow hρ.le hρ3 hκ0.le
    rw [← Real.rpow_mul (by norm_num)] at h1
    have e : -(2 / t) * κ = -(2 * κ / t) := by ring
    rw [e, Real.rpow_neg (by norm_num)] at h1
    rw [Real.rpow_neg hρ.le]
    have hp : 0 < ρ ^ κ := Real.rpow_pos_of_pos hρ κ
    have hp3 : 0 < (3 : ℝ) ^ (2 * κ / t) := Real.rpow_pos_of_pos (by norm_num) _
    rw [le_inv_comm₀ hp3 hp]
    exact h1
  have hloss : ρ ^ (-κ) ≤ ρ' ^ (-κ₀) := by
    have hκ₀e : κ₀ = 2 * κ / t := by rw [hκ]; field_simp
    calc ρ ^ (-κ) = ρ ^ (-κ) * 1 := (mul_one _).symm
      _ ≤ ρ ^ (-κ) * (ρ ^ (-κ) / (3 : ℝ) ^ (2 * κ / t)) := by
          gcongr
          rw [le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), one_mul]
          exact h3ρ
      _ = (3 * ρ ^ t) ^ (-κ₀) := by
          rw [Real.mul_rpow (by norm_num) hρt0.le, ← Real.rpow_mul hρ.le, hκ₀e,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
          have e : t * -(2 * κ / t) = -(2 * κ) := by field_simp
          rw [e, show -(2 * κ) = -κ + -κ by ring, Real.rpow_add hρ]
          field_simp
      _ ≤ ρ' ^ (-κ₀) := Real.rpow_le_rpow_of_nonpos hρ'0 hρ'up (by linarith)
  set D' := D.coarsen hρ Q hQ1 hloss with hD'
  -- the heavy strip of the coarse law
  have hmassρ : ρ' ^ κ₀ ≤ ρ ^ κ := by
    calc ρ' ^ κ₀ ≤ (3 * ρ ^ t) ^ κ₀ := Real.rpow_le_rpow hρ'0.le hρ'up hκ₀.le
      _ = (3 : ℝ) ^ κ₀ * ρ ^ (t * κ₀) := by
          rw [Real.mul_rpow (by norm_num) hρt0.le, ← Real.rpow_mul hρ.le]
      _ ≤ ρ ^ κ := by
          have hκ₀e : κ₀ = 2 * κ / t := by rw [hκ]; field_simp
          have e : t * κ₀ = 2 * κ := by rw [hκ₀e]; field_simp
          rw [e, show 2 * κ = κ + κ by ring, Real.rpow_add hρ]
          have h1 : (3 : ℝ) ^ κ₀ * ρ ^ κ ≤ 1 := by
            have h2 : (3 : ℝ) ^ κ₀ ≤ ρ ^ (-κ) := by rw [hκ₀e]; exact h3ρ
            have h3 : ρ ^ (-κ) * ρ ^ κ = 1 := by rw [← Real.rpow_add hρ]; simp
            nlinarith [Real.rpow_pos_of_pos hρ κ]
          nlinarith [Real.rpow_pos_of_pos hρ κ]
  have hpos : 0 < D.stripMass (ρ ^ t) L := (Real.rpow_pos_of_pos hρ κ).trans_le hheavy
  obtain ⟨gc, ec, a₁, a₂, ha, hgc, hec, hcont⟩ := TiedBlockLaw.strip_recenter D (ρ ^ t) L hpos
  refine ⟨ρ', κ₀, hρ'0, ?_, hρ'1, hκ₀, le_rfl, D', gc, ec, a₁, a₂, ha, hgc, hec, ?_⟩
  · have : m₀ ≤ ρ₀ := min_le_left _ _
    linarith
  · show ρ' ^ κ₀ ≤ ∑ k ∈ univ.filter (fun k : Fin D.M =>
      |stripNormal gc ec a₁ a₂ (D.g k) (D.e k)| ≤ ρ'), D.ν k
    refine hmassρ.trans (hheavy.trans ?_)
    unfold GroupedBlockLaw.stripMass
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => D.label_nonneg k)
    intro k hk
    refine mem_filter.mpr ⟨mem_univ k, ?_⟩
    exact (hcont k (mem_filter.mp hk).2).trans hρ'low

end Submission.Obl.br3_affine_block_law_closure_rules

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3RateModel

/-- A constant times a negative power is a larger negative power, if the
constant is paid by the difference of the exponents. -/
theorem const_mul_rpow_neg_le {ρ C a b : ℝ} (hρ : 0 < ρ) (h : C * ρ ^ (b - a) ≤ 1) :
    C * ρ ^ (-a) ≤ ρ ^ (-b) := by
  have e : ρ ^ (-a) = ρ ^ (b - a) * ρ ^ (-b) := by rw [← Real.rpow_add hρ]; ring_nf
  rw [e, ← mul_assoc]
  have := Real.rpow_pos_of_pos hρ (-b)
  nlinarith

/-- Larger exponents give smaller powers of a base below one. -/
theorem rpow_le_of_le_exp {ρ e₀ e b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (he : e₀ ≤ e)
    (h : ρ ^ e₀ ≤ b) : ρ ^ e ≤ b :=
  (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le he).trans h

/-- **Strip alternative of `z < 1 ⇒ q ≤ 2 - s`.** -/
theorem stripC_rate (H : ProjectionHypothesis) {x q z s σ t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hfam : TiedStripFamily x q z s σ t) (hq1 : 1 < q) (hq2 : q ≤ 2) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) :
    projExp (q - 1 + z) s ≤ z := by
  apply rate_of_finite_tests H (by linarith) (by linarith) hs hs1
  intro η hη hη1 ρ₁ hρ₁
  set ρ₀ := min ρ₁ ((1 / 720 : ℝ) ^ (1 / (η / 2))) with hρ₀
  have hρ₀0 : 0 < ρ₀ := lt_min hρ₁ (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨ρ, κ, hρ, hρlt, hρ1, hκ0, hκle, D, gc, ec, a₁, a₂, ha, hgc, hec, hheavy⟩ :=
    exists_fine_strip_law ht ht1 hfam (η / 8) (by positivity) ρ₀ hρ₀0
  refine ⟨ρ, hρ, hρlt.trans_le (min_le_left _ _), ?_⟩
  have hsmall : ρ ^ (η / 2) < 1 / 720 :=
    rpow_lt_of_lt_root hρ (by norm_num) (by positivity) (hρlt.trans_le (min_le_right _ _))
  have hp : ∀ e : ℝ, η / 2 ≤ e → ρ ^ e ≤ 1 / 720 := fun e he =>
    rpow_le_of_le_exp hρ hρ1 he hsmall.le
  refine D.stripC_test hρ hρ1 hκ0.le hq1.le hq2 hz0 hz1 hs.le hs1 (c := κ) ha hheavy ?_ ?_ ?_ ?_
  · apply const_mul_rpow_neg_le hρ
    have := hp (η - (3 * κ + κ)) (by linarith)
    linarith
  · apply const_mul_rpow_neg_le hρ
    have := hp (η - (κ + κ)) (by linarith)
    linarith
  · have h1 : ρ ^ η = ρ ^ (η - (κ + κ)) * ρ ^ (κ + κ) := by
      rw [← Real.rpow_add hρ]; ring_nf
    have h2 := hp (η - (κ + κ)) (by linarith)
    have h3 := Real.rpow_pos_of_pos hρ (κ + κ)
    rw [h1]
    nlinarith
  · apply const_mul_rpow_neg_le hρ
    have := hp (η - κ) (by linarith)
    linarith

set_option maxHeartbeats 800000 in
/-- **Strip alternative of `z ≥ x + s`.** -/
theorem stripB_rate (H : ProjectionHypothesis) {x q z s σ t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hfam : TiedStripFamily x q z s σ t) (hx : 0 < x) (hx1 : x ≤ 1) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    projExp (x + z) s ≤ z := by
  apply rate_of_finite_tests H (by linarith) (by linarith) hs hs1
  intro η hη hη1 ρ₁ hρ₁
  obtain ⟨m, hm⟩ : ∃ m, m = min s σ := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ lt_min hs hσ
  have hms : m ≤ s := hm ▸ min_le_left _ _
  have hmσ : m ≤ σ := hm ▸ min_le_right _ _
  have hm1 : m ≤ 1 := hms.trans hs1
  obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ = η * m / 32 := ⟨_, rfl⟩
  have he₀0 : 0 < e₀ := by rw [he₀]; positivity
  have hηm : η * m ≤ η := by
    have := mul_le_mul_of_nonneg_left hm1 hη.le; linarith
  have he₀η : e₀ ≤ η / 32 := by rw [he₀]; linarith
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀, ρ₀ = min ρ₁ ((1 / 100 : ℝ) ^ (1 / e₀)) := ⟨_, rfl⟩
  have hρ₀0 : 0 < ρ₀ := hρ₀ ▸ lt_min hρ₁ (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨ρ, κ, hρ, hρlt, hρ1, hκ0, hκle, D, gc, ec, a₁, a₂, ha, hgc, hec, hheavy⟩ :=
    exists_fine_strip_law ht ht1 hfam (η * m / 128) (by positivity) ρ₀ hρ₀0
  have hρρ₁ : ρ < ρ₁ := hρlt.trans_le (hρ₀ ▸ min_le_left _ _)
  refine ⟨ρ, hρ, hρρ₁, ?_⟩
  have hsmall : ρ ^ e₀ < 1 / 100 :=
    rpow_lt_of_lt_root hρ (by norm_num) he₀0 (hρlt.trans_le (hρ₀ ▸ min_le_right _ _))
  have hp : ∀ e : ℝ, e₀ ≤ e → ρ ^ e ≤ 1 / 100 := fun e he =>
    rpow_le_of_le_exp hρ hρ1 he hsmall.le
  have hκη : κ ≤ η / 128 := by linarith
  have hκm : κ ≤ η * m / 128 := hκle
  obtain ⟨β, hβdef⟩ : ∃ β, β = η / 16 := ⟨_, rfl⟩
  have hβ1 : β ≤ 1 := by rw [hβdef]; linarith
  have hρβ : ρ ≤ ρ ^ β := by
    calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ ρ ^ β := Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hβ1
  have hβ0 : 0 < ρ ^ β := Real.rpow_pos_of_pos hρ β
  have hpowc : ∀ C u : ℝ, 1 ≤ C → 0 ≤ u → u ≤ 1 → (C * ρ ^ β) ^ u ≤ C * ρ ^ (β * u) := by
    intro C u hC hu0 hu1
    rw [Real.mul_rpow (by linarith) hβ0.le, ← Real.rpow_mul hρ.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hρ.le _)
    calc C ^ u ≤ C ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC hu1
      _ = C := Real.rpow_one C
  -- the exponent identities
  have hsplit : ∀ a b : ℝ, ρ ^ a * ρ ^ b = ρ ^ (a + b) := fun a b => (Real.rpow_add hρ a b).symm
  have hcap : ∀ u : ℝ, m ≤ u → u ≤ 1 → ρ ^ (-κ) * (3 * ρ ^ β) ^ u < ρ ^ κ := by
    intro u hmu hu1
    have hu0 : 0 ≤ u := hm0.le.trans hmu
    have h1 := hpowc 3 u (by norm_num) hu0 hu1
    have hηu : η * m ≤ η * u := mul_le_mul_of_nonneg_left hmu hη.le
    have h3 := hp (β * u - 2 * κ) (by rw [hβdef]; nlinarith)
    have h2 : ρ ^ (-κ) * (3 * ρ ^ (β * u)) = 3 * ρ ^ (β * u - 2 * κ) * ρ ^ κ := by
      rw [mul_left_comm, hsplit, mul_assoc, hsplit]
      congr 2; ring
    have hκpos := Real.rpow_pos_of_pos hρ κ
    calc ρ ^ (-κ) * (3 * ρ ^ β) ^ u ≤ ρ ^ (-κ) * (3 * ρ ^ (β * u)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hρ.le _)
      _ = 3 * ρ ^ (β * u - 2 * κ) * ρ ^ κ := h2
      _ < ρ ^ κ := by nlinarith
  refine D.stripB_test hρ hρ1 hκ0.le hx.le hx1 hz0 hz1 hs.le hs1 hσ.le (c := κ) (β := β)
    (δ₀ := ρ ^ β) ha hgc hec hheavy hρβ ?_ (hcap s hms hs1) (hcap σ hmσ hσ1) hρβ
    (Real.rpow_le_one hρ.le hρ1.le (by rw [hβdef]; positivity)) ?_ ?_ ?_ ?_ ?_
  · have := hp β (by rw [hβdef]; linarith)
    linarith
  · -- the near-pin labels
    have h1 := hpowc 2 s (by norm_num) hs.le hs1
    have hηs : η * m ≤ η * s := mul_le_mul_of_nonneg_left hms hη.le
    have h2 := hp (β * s - 3 * κ) (by rw [hβdef]; nlinarith)
    have h3 : ρ ^ (-κ) * (2 * ρ ^ (β * s)) = 8 * ρ ^ (β * s - 3 * κ) * (ρ ^ (κ + κ) / 4) := by
      rw [mul_left_comm, hsplit]
      have : 8 * ρ ^ (β * s - 3 * κ) * (ρ ^ (κ + κ) / 4) = 2 * (ρ ^ (β * s - 3 * κ) * ρ ^ (κ + κ)) :=
        by ring
      rw [this, hsplit]
      congr 2; ring
    have hpos := Real.rpow_pos_of_pos hρ (κ + κ)
    calc ρ ^ (-κ) * (2 * ρ ^ β) ^ s ≤ ρ ^ (-κ) * (2 * ρ ^ (β * s)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hρ.le _)
      _ = 8 * ρ ^ (β * s - 3 * κ) * (ρ ^ (κ + κ) / 4) := h3
      _ ≤ ρ ^ (κ + κ) / 4 := by nlinarith
  · apply const_mul_rpow_neg_le hρ
    have := hp (η - (3 * κ + κ)) (by linarith)
    linarith
  · have e3 : ρ ^ β * ρ ^ β * ρ ^ β = ρ ^ (3 * β) := by
      rw [hsplit, hsplit]; congr 1; ring
    have e : 80 * ρ ^ (-(κ + κ)) / (ρ ^ β * ρ ^ β * ρ ^ β) = 80 * ρ ^ (-(κ + κ + 3 * β)) := by
      rw [e3, show -(κ + κ + 3 * β) = -(κ + κ) - 3 * β by ring, Real.rpow_sub hρ]
      ring
    rw [e]
    apply const_mul_rpow_neg_le hρ
    have := hp (η - (κ + κ + 3 * β)) (by rw [hβdef]; linarith)
    linarith
  · have h1 : ρ ^ η = ρ ^ (η - (κ + κ)) * ρ ^ (κ + κ) := by
      rw [hsplit]; congr 1; ring
    have h2 := hp (η - (κ + κ)) (by linarith)
    have h3 := Real.rpow_pos_of_pos hρ (κ + κ)
    rw [h1]
    nlinarith
  · apply const_mul_rpow_neg_le hρ
    have := hp (η - κ) (by linarith)
    linarith

end Submission.Obl.br3_affine_block_law_closure_rules

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Submission.Lib.BR3RateModel

/-- **Strip alternative, final form of (c):** a heavy strip family at some positive
depth gives `z < 1 ⇒ q ≤ 2 - s`. -/
theorem strip_zq (H : ProjectionHypothesis) {x q z s σ t : ℝ} (ht : 0 < t)
    (hfam : TiedStripFamily x q z s σ t) (hq2 : q ≤ 2) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hs : 0 < s) (hs1 : s ≤ 1) : z < 1 → q ≤ 2 - s := by
  intro hz
  by_contra hq
  push Not at hq
  have hfam' := StripFamily.mono (lt_min ht one_pos).le (min_le_left t 1) hfam
  have h := stripC_rate H (lt_min ht one_pos) (min_le_right t 1) hfam' (by linarith) hq2 hz0
    hz1 hs hs1
  unfold projExp at h
  have hlow : z < min 1 (min (q - 1 + z) ((q - 1 + z + s) / 2)) :=
    lt_min hz (lt_min (by linarith) (by linarith))
  linarith

/-- **Strip alternative, final form of (b):** a heavy strip family at some positive
depth gives `x > 0, z < 1 ⇒ x + s ≤ z`. -/
theorem strip_xz (H : ProjectionHypothesis) {x q z s σ t : ℝ} (ht : 0 < t)
    (hfam : TiedStripFamily x q z s σ t) (hx1 : x ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hs : 0 < s) (hs1 : s ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    0 < x → z < 1 → x + s ≤ z := by
  intro hx hz
  have hfam' := StripFamily.mono (lt_min ht one_pos).le (min_le_left t 1) hfam
  have h := stripB_rate H (lt_min ht one_pos) (min_le_right t 1) hfam' hx hx1 hz0 hz1 hs hs1
    hσ hσ1
  unfold projExp at h
  rcases min_le_iff.mp h with h1 | h1
  · linarith
  · rcases min_le_iff.mp h1 with h2 | h2
    · linarith
    · linarith

end Submission.Obl.br3_affine_block_law_closure_rules
