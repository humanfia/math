import Submission.Obl.br3_affine_block_law_closure_rules.StripC
import Submission.Obl.br3_affine_block_law_closure_rules.Strips

open scoped Submission.Obl.br3_affine_block_law_closure_rules.TiedBlockLaw

/-!
# The strip alternative of the test `x > 0, z < 1 ⇒ z ≥ x + s`

Written by session x0840 for o211 (Mathlib and this tree's own code only), for
the strip alternative of the supplied paper (Section 7, "Concentration in a
strip"). In a parameter strip of width `ρ` and direction `d₀ = (a₁, a₂)`, two
labels differ by `Δθ = Δτ d₀ + O(ρ)`, so `Δg Δe = a₁ a₂ Δτ² + O(ρ)`. Pin a label
`k₀` of the strip and a finest bin of its middle coordinates `U₀`: then
`Z_k = Z₀ + Δg Δe X + (translation) + O(ρ)`, a projection of the point
population `(X, Z₀)`, of dimension `x + z`, along the slope `-Δg Δe`. Away
from `Δτ = 0` the map `Δτ ↦ Δτ²` is bi-Lipschitz, and both coordinates of `d₀`
are bounded below by the time and normal caps, so these slopes have
dimension `s`.

This variant uses one pinned label instead of the paper's two fixed labels.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

/-- Two reals of the same sign, away from zero, whose squares are close, are close. -/
theorem sq_close {u v A R δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ u) (hv : δ ≤ v)
    (hu' : |u ^ 2 - A| ≤ R) (hv' : |v ^ 2 - A| ≤ R) : |u - v| ≤ R / δ := by
  have hsum : 2 * δ ≤ u + v := by linarith
  have hsq : |u ^ 2 - v ^ 2| ≤ 2 * R := by
    have := abs_sub (u ^ 2 - A) (v ^ 2 - A)
    have e : u ^ 2 - A - (v ^ 2 - A) = u ^ 2 - v ^ 2 := by ring
    rw [e] at this; linarith
  have e : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
  rw [e, abs_mul, abs_of_pos (by linarith : 0 < u + v)] at hsq
  rw [le_div_iff₀ hδ]
  have hR : 0 ≤ R := le_trans (abs_nonneg _) hu'
  nlinarith [abs_nonneg (u - v)]

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

/-- The window bound of the population `(X, Z₀)` inside one finest bin of `U₀`. -/
theorem stripB_window (hρ : 0 < ρ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) (k₀ : Fin D.M) (hk₀ : 0 < D.ν k₀) (t : ℤ × ℤ) (E : Finset (Fin D.N))
    (hEt : ∀ a ∈ E, (⌊D.o a k₀ 1 / ρ⌋, ⌊D.o a k₀ 2 / ρ⌋) = t)
    (z₀ z₁ r : ℝ) (hr : ρ ≤ r)
    (hEw : ∀ a ∈ E, |D.o a k₀ 0 - z₀| ≤ r ∧ |D.o a k₀ 3 - z₁| ≤ r) :
    ∑ a ∈ E, D.π a k₀ ≤ 4 * ρ ^ (-(3 * κ)) *
      (∑ a ∈ univ.filter (fun a => (⌊D.o a k₀ 1 / ρ⌋, ⌊D.o a k₀ 2 / ρ⌋) = t), D.π a k₀) *
        r ^ (x + z) := by
  classical
  set p : Fin D.N → ℝ := fun a => D.π a k₀ with hp
  have hp0 : ∀ a, 0 ≤ p a := fun a => D.nonneg a k₀
  let T : Fin 3 → Finset (Fin 4 → ℤ) := fun i => E.image (fun a => D.groupBins k₀ a i)
  have hmain := mass_le_product p hp0 (D.groupBins k₀) (pow_nonneg (D.label_nonneg k₀) _)
    (D.groupBins_product k₀ hk₀ hρ) T E (fun a ha _ i => mem_image_of_mem _ ha)
  rw [Fin.prod_univ_three] at hmain
  simp only [sum_fiberIn_eq] at hmain
  have hr0 : 0 < r := hρ.trans_le hr
  have hX : ∑ a ∈ univ.filter (fun a => D.groupBins k₀ a 0 ∈ T 0), p a ≤
      ρ ^ (-κ) * (r + ρ) ^ x * D.ν k₀ := by
    refine le_trans ?_ (D.x_cap k₀ hk₀ z₀ (r + ρ) (by linarith))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hp0 a)
    intro a ha
    obtain ⟨b, hb, hab⟩ := mem_image.mp (mem_filter.mp ha).2
    have hbin := (D.groupBins_zero_eq_iff k₀ b a).mp hab
    have hc := abs_sub_lt_of_floor_eq hρ hbin
    refine mem_filter.mpr ⟨mem_univ a, ?_⟩
    have hw := (hEw b hb).1
    calc |D.o a k₀ 0 - z₀| = |(D.o b k₀ 0 - z₀) - (D.o b k₀ 0 - D.o a k₀ 0)| := by ring_nf
      _ ≤ |D.o b k₀ 0 - z₀| + |D.o b k₀ 0 - D.o a k₀ 0| := abs_sub _ _
      _ ≤ r + ρ := by linarith
  have hU : ∑ a ∈ univ.filter (fun a => D.groupBins k₀ a 1 ∈ T 1), p a ≤
      ∑ a ∈ univ.filter (fun a => (⌊D.o a k₀ 1 / ρ⌋, ⌊D.o a k₀ 2 / ρ⌋) = t), p a := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hp0 a)
    intro a ha
    obtain ⟨b, hb, hab⟩ := mem_image.mp (mem_filter.mp ha).2
    obtain ⟨h1, h2⟩ := (D.groupBins_one_eq_iff k₀ b a).mp hab
    refine mem_filter.mpr ⟨mem_univ a, ?_⟩
    rw [← h1, ← h2]; exact hEt b hb
  have hZ : ∑ a ∈ univ.filter (fun a => D.groupBins k₀ a 2 ∈ T 2), p a ≤
      ρ ^ (-κ) * (r + ρ) ^ z * D.ν k₀ := by
    refine le_trans ?_ (D.z_cap k₀ hk₀ z₁ (r + ρ) (by linarith))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hp0 a)
    intro a ha
    obtain ⟨b, hb, hab⟩ := mem_image.mp (mem_filter.mp ha).2
    have hbin : ⌊D.o b k₀ 3 / ρ⌋ = ⌊D.o a k₀ 3 / ρ⌋ := (D.groupBins_eq_iff k₀ b a 2).mp hab 3 rfl
    have hc := abs_sub_lt_of_floor_eq hρ hbin
    refine mem_filter.mpr ⟨mem_univ a, ?_⟩
    have hw := (hEw b hb).2
    calc |D.o a k₀ 3 - z₁| = |(D.o b k₀ 3 - z₁) - (D.o b k₀ 3 - D.o a k₀ 3)| := by ring_nf
      _ ≤ |D.o b k₀ 3 - z₁| + |D.o b k₀ 3 - D.o a k₀ 3| := abs_sub _ _
      _ ≤ r + ρ := by linarith
  have hν := D.label_nonneg k₀
  have hK : 0 ≤ ρ ^ (-κ) := Real.rpow_nonneg hρ.le _
  have hpow : ∀ e : ℝ, 0 ≤ e → e ≤ 1 → (r + ρ) ^ e ≤ 2 * r ^ e := by
    intro e he0 he1
    calc (r + ρ) ^ e ≤ (2 * r) ^ e := Real.rpow_le_rpow (by positivity) (by linarith) he0
      _ = 2 ^ e * r ^ e := Real.mul_rpow (by norm_num) hr0.le
      _ ≤ 2 * r ^ e := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr0.le _)
          calc (2 : ℝ) ^ e ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
            _ = 2 := Real.rpow_one 2
  have hXnn : 0 ≤ ∑ a ∈ univ.filter (fun a => D.groupBins k₀ a 0 ∈ T 0), p a :=
    sum_nonneg fun a _ => hp0 a
  have hWnn : 0 ≤ ∑ a ∈ univ.filter (fun a => (⌊D.o a k₀ 1 / ρ⌋, ⌊D.o a k₀ 2 / ρ⌋) = t), p a :=
    sum_nonneg fun a _ => hp0 a
  have hstep : (∑ a ∈ E, p a) * D.ν k₀ ^ 2 ≤
      (4 * ρ ^ (-(3 * κ)) *
        (∑ a ∈ univ.filter (fun a => (⌊D.o a k₀ 1 / ρ⌋, ⌊D.o a k₀ 2 / ρ⌋) = t), p a) *
          r ^ (x + z)) * D.ν k₀ ^ 2 := by
    have h3 : (∑ a ∈ E, p a) * D.ν k₀ ^ 2 ≤ ρ ^ (-κ) *
        ((ρ ^ (-κ) * (2 * r ^ x) * D.ν k₀) *
          (∑ a ∈ univ.filter (fun a => (⌊D.o a k₀ 1 / ρ⌋, ⌊D.o a k₀ 2 / ρ⌋) = t), p a) *
          (ρ ^ (-κ) * (2 * r ^ z) * D.ν k₀)) := by
      calc (∑ a ∈ E, p a) * D.ν k₀ ^ 2 = (∑ a ∈ E, p a) * D.ν k₀ ^ (3 - 1) := by norm_num
        _ ≤ _ := hmain
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hK
          refine mul_le_mul (mul_le_mul (hX.trans ?_) hU
            (sum_nonneg fun a _ => hp0 a) (by positivity)) (hZ.trans ?_)
            (sum_nonneg fun a _ => hp0 a) (by positivity)
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow x hx0 hx1) hK) hν
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow z hz0 hz1) hK) hν
    refine h3.trans (le_of_eq ?_)
    have e3 : ρ ^ (-(3 * κ)) = ρ ^ (-κ) * ρ ^ (-κ) * ρ ^ (-κ) := by
      rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]; ring_nf
    rw [e3, Real.rpow_add hr0]
    ring
  exact le_of_mul_le_mul_right hstep (pow_pos hk₀ 2)

end TiedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

/-- Inside a strip, the product of the parameter differences is the square of the
position difference up to `4ρ`. -/
theorem strip_prod_approx (hρ1 : ρ ≤ 1) {gc ec a₁ a₂ : ℝ} (ha : a₁ ^ 2 + a₂ ^ 2 = 1)
    (k₀ k : Fin D.M) (hk₀ : D.InStrip gc ec a₁ a₂ k₀) (hk : D.InStrip gc ec a₁ a₂ k) :
    |(D.g k - D.g k₀) * (D.e k - D.e k₀) -
      a₁ * a₂ * (stripPos gc ec a₁ a₂ (D.g k) (D.e k) -
        stripPos gc ec a₁ a₂ (D.g k₀) (D.e k₀)) ^ 2| ≤ 4 * ρ ∧
    |stripPos gc ec a₁ a₂ (D.g k) (D.e k) - stripPos gc ec a₁ a₂ (D.g k₀) (D.e k₀)| ≤ 1 := by
  obtain ⟨ha1, ha2⟩ := abs_le_one_of_unit ha
  obtain ⟨h1, h2⟩ := stripPos_decomp (g₀ := gc) (e₀ := ec) (g := D.g k) (e := D.e k) ha
  obtain ⟨h3, h4⟩ := stripPos_decomp (g₀ := gc) (e₀ := ec) (g := D.g k₀) (e := D.e k₀) ha
  set dτ := stripPos gc ec a₁ a₂ (D.g k) (D.e k) - stripPos gc ec a₁ a₂ (D.g k₀) (D.e k₀)
  set dξ := stripNormal gc ec a₁ a₂ (D.g k) (D.e k) - stripNormal gc ec a₁ a₂ (D.g k₀) (D.e k₀)
  have hg : D.g k - D.g k₀ = a₁ * dτ - a₂ * dξ := by simp only [dτ, dξ]; linarith
  have he : D.e k - D.e k₀ = a₂ * dτ + a₁ * dξ := by simp only [dτ, dξ]; linarith
  have hdξ : |dξ| ≤ 2 * ρ := by
    have := abs_sub (stripNormal gc ec a₁ a₂ (D.g k) (D.e k))
      (stripNormal gc ec a₁ a₂ (D.g k₀) (D.e k₀))
    have hk' : |stripNormal gc ec a₁ a₂ (D.g k) (D.e k)| ≤ ρ := hk
    have hk₀' : |stripNormal gc ec a₁ a₂ (D.g k₀) (D.e k₀)| ≤ ρ := hk₀
    linarith
  have hdτ : |dτ| ≤ 1 := by
    simp only [dτ, stripPos]
    have e : a₁ * (D.g k - gc) + a₂ * (D.e k - ec) - (a₁ * (D.g k₀ - gc) + a₂ * (D.e k₀ - ec)) =
        a₁ * (D.g k - D.g k₀) + a₂ * (D.e k - D.e k₀) := by ring
    rw [e]
    have hb1 := D.parameter_bound k
    have hb2 := D.parameter_bound k₀
    have hdg : |D.g k - D.g k₀| ≤ 1 / 2 := by
      have := abs_sub (D.g k) (D.g k₀); linarith [hb1.1, hb2.1]
    have hde : |D.e k - D.e k₀| ≤ 1 / 2 := by
      have := abs_sub (D.e k) (D.e k₀); linarith [hb1.2, hb2.2]
    have t1 : |a₁ * (D.g k - D.g k₀)| ≤ 1 / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg a₁, abs_nonneg (D.g k - D.g k₀)]
    have t2 : |a₂ * (D.e k - D.e k₀)| ≤ 1 / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg a₂, abs_nonneg (D.e k - D.e k₀)]
    linarith [abs_add_le (a₁ * (D.g k - D.g k₀)) (a₂ * (D.e k - D.e k₀))]
  refine ⟨?_, hdτ⟩
  rw [hg, he]
  have e : (a₁ * dτ - a₂ * dξ) * (a₂ * dτ + a₁ * dξ) - a₁ * a₂ * dτ ^ 2 =
      (a₁ ^ 2 - a₂ ^ 2) * (dτ * dξ) - a₁ * a₂ * dξ ^ 2 := by ring
  rw [e]
  have hA : |a₁ ^ 2 - a₂ ^ 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg a₁, sq_nonneg a₂]
  have hB : |a₁ * a₂| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg a₁, abs_nonneg a₂]
  have t1 : |(a₁ ^ 2 - a₂ ^ 2) * (dτ * dξ)| ≤ 2 * ρ := by
    rw [abs_mul, abs_mul]
    have : |dτ| * |dξ| ≤ 2 * ρ := by nlinarith [abs_nonneg dτ, abs_nonneg dξ]
    nlinarith [abs_nonneg (a₁ ^ 2 - a₂ ^ 2), abs_nonneg dτ, abs_nonneg dξ,
      mul_nonneg (abs_nonneg dτ) (abs_nonneg dξ)]
  have t2 : |a₁ * a₂ * dξ ^ 2| ≤ 2 * ρ := by
    rw [abs_mul, abs_pow]
    have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg _) (show |stripNormal gc ec a₁ a₂ (D.g k) (D.e k)| ≤ ρ
      from hk)
    have hB' : |a₁ * a₂| ≤ 1 / 2 := by
      rw [abs_mul]
      have h0 : 2 * (|a₁| * |a₂|) ≤ |a₁| ^ 2 + |a₂| ^ 2 := by
        nlinarith [sq_nonneg (|a₁| - |a₂|)]
      rw [sq_abs, sq_abs] at h0
      linarith
    have h5 : |dξ| ^ 2 ≤ 4 * ρ := by
      have h6 : |dξ| ^ 2 ≤ (2 * ρ) ^ 2 := pow_le_pow_left₀ (abs_nonneg dξ) hdξ 2
      have h7 : (2 * ρ) ^ 2 ≤ 4 * ρ := by nlinarith
      linarith
    calc |a₁ * a₂| * |dξ| ^ 2 ≤ 1 / 2 * |dξ| ^ 2 :=
          mul_le_mul_of_nonneg_right hB' (sq_nonneg _)
      _ ≤ 1 / 2 * (4 * ρ) := by linarith
      _ = 2 * ρ := by ring
  have := abs_sub ((a₁ ^ 2 - a₂ ^ 2) * (dτ * dξ)) (a₁ * a₂ * dξ ^ 2)
  linarith

/-- The slopes `-(Δg Δe)` of the free labels of a strip, away from the pin,
have dimension `s`. -/
theorem stripB_slope_cap (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {gc ec a₁ a₂ δ₀ : ℝ}
    (ha : a₁ ^ 2 + a₂ ^ 2 = 1) (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1) (hA : 0 < |a₁ * a₂|)
    (k₀ : Fin D.M) (hk₀ : D.InStrip gc ec a₁ a₂ k₀) (t r : ℝ) (hr : ρ ≤ r) :
    ∑ k ∈ univ.filter (fun k => |-((D.g k - D.g k₀) * (D.e k - D.e k₀)) - t| ≤ r ∧
        D.InStrip gc ec a₁ a₂ k ∧
        δ₀ ≤ |stripPos gc ec a₁ a₂ (D.g k) (D.e k) - stripPos gc ec a₁ a₂ (D.g k₀) (D.e k₀)|),
      D.ν k ≤ 2 * (ρ ^ (-κ) * (2 * ((r + 4 * ρ) / |a₁ * a₂| / δ₀)) ^ s) := by
  classical
  set τ : Fin D.M → ℝ := fun k => stripPos gc ec a₁ a₂ (D.g k) (D.e k) with hτ
  set R₂ := (r + 4 * ρ) / |a₁ * a₂| with hR₂
  set A := -t / (a₁ * a₂) with hAdef
  have hab : a₁ * a₂ ≠ 0 := by
    intro h; rw [h, abs_zero] at hA; exact lt_irrefl _ hA
  set F := univ.filter (fun k => |-((D.g k - D.g k₀) * (D.e k - D.e k₀)) - t| ≤ r ∧
        D.InStrip gc ec a₁ a₂ k ∧ δ₀ ≤ |τ k - τ k₀|) with hF
  -- every slope condition is a condition on the square of the position difference
  have hsq : ∀ k ∈ F, |(τ k - τ k₀) ^ 2 - A| ≤ R₂ := by
    intro k hk
    obtain ⟨h1, h2, -⟩ := (mem_filter.mp hk).2
    obtain ⟨happ, -⟩ := D.strip_prod_approx hρ1 ha k₀ k hk₀ h2
    have e : (τ k - τ k₀) ^ 2 - A = (a₁ * a₂ * (τ k - τ k₀) ^ 2 + t) / (a₁ * a₂) := by
      rw [eq_div_iff hab, hAdef, sub_mul, neg_div, neg_mul, div_mul_cancel₀ _ hab]; ring
    rw [e, abs_div, div_le_div_iff_of_pos_right hA]
    have e2 : a₁ * a₂ * (τ k - τ k₀) ^ 2 + t =
        -(-((D.g k - D.g k₀) * (D.e k - D.e k₀)) - t) -
          ((D.g k - D.g k₀) * (D.e k - D.e k₀) - a₁ * a₂ * (τ k - τ k₀) ^ 2) := by ring
    rw [e2]
    have := abs_sub (-(-((D.g k - D.g k₀) * (D.e k - D.e k₀)) - t))
      ((D.g k - D.g k₀) * (D.e k - D.e k₀) - a₁ * a₂ * (τ k - τ k₀) ^ 2)
    rw [abs_neg] at this
    linarith
  -- the two signs
  have hR₂r : r ≤ R₂ := by
    rw [hR₂, le_div_iff₀ hA]
    have : |a₁ * a₂| ≤ 1 := by
      obtain ⟨ha1, ha2⟩ := abs_le_one_of_unit ha
      rw [abs_mul]; nlinarith [abs_nonneg a₁, abs_nonneg a₂]
    nlinarith
  have hRδ : ρ ≤ R₂ / δ₀ := by
    rw [le_div_iff₀ hδ₀]; nlinarith
  have hside : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      ∑ k ∈ F.filter (fun k => δ₀ ≤ ε * (τ k - τ k₀)), D.ν k ≤
        ρ ^ (-κ) * (2 * (R₂ / δ₀)) ^ s := by
    intro ε hε
    have hε2 : ε ^ 2 = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
    by_cases hne : (F.filter (fun k => δ₀ ≤ ε * (τ k - τ k₀))).Nonempty
    · obtain ⟨k₁, hk₁⟩ := hne
      obtain ⟨hk₁F, hk₁s⟩ := mem_filter.mp hk₁
      refine le_trans ?_ (D.strip_pos_cap hρ (g₀ := gc) (e₀ := ec) ha (τ k₁) (R₂ / δ₀) hRδ)
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => D.label_nonneg k)
      intro k hk
      obtain ⟨hkF, hks⟩ := mem_filter.mp hk
      refine mem_filter.mpr ⟨mem_univ k, ?_, (mem_filter.mp hkF).2.2.1⟩
      have hc := sq_close hδ₀ hks hk₁s
        (by simpa [mul_pow, hε2] using hsq k hkF)
        (by simpa [mul_pow, hε2] using hsq k₁ hk₁F)
      have e : ε * (τ k - τ k₀) - ε * (τ k₁ - τ k₀) = ε * (τ k - τ k₁) := by ring
      rw [e, abs_mul] at hc
      have hεabs : |ε| = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
      rw [hεabs, one_mul] at hc
      exact hc
    · rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, sum_empty]
      have hR0 : 0 ≤ R₂ / δ₀ := by linarith
      exact mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg (by linarith) _)
  have hsplit : F ⊆ F.filter (fun k => δ₀ ≤ 1 * (τ k - τ k₀)) ∪
      F.filter (fun k => δ₀ ≤ -1 * (τ k - τ k₀)) := by
    intro k hk
    have h3 := (mem_filter.mp hk).2.2.2
    rcases le_abs'.mp h3 with h | h
    · exact mem_union_right _ (mem_filter.mpr ⟨hk, by linarith⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hk, by linarith⟩)
  calc ∑ k ∈ F, D.ν k
      ≤ ∑ k ∈ F.filter (fun k => δ₀ ≤ 1 * (τ k - τ k₀)) ∪
          F.filter (fun k => δ₀ ≤ -1 * (τ k - τ k₀)), D.ν k :=
        sum_le_sum_of_subset_of_nonneg hsplit (fun k _ _ => D.label_nonneg k)
    _ ≤ ∑ k ∈ F.filter (fun k => δ₀ ≤ 1 * (τ k - τ k₀)), D.ν k +
          ∑ k ∈ F.filter (fun k => δ₀ ≤ -1 * (τ k - τ k₀)), D.ν k := by
          have := sum_union_inter (s₁ := F.filter (fun k => δ₀ ≤ 1 * (τ k - τ k₀)))
            (s₂ := F.filter (fun k => δ₀ ≤ -1 * (τ k - τ k₀))) (f := D.ν)
          have h0 : 0 ≤ ∑ k ∈ F.filter (fun k => δ₀ ≤ 1 * (τ k - τ k₀)) ∩
              F.filter (fun k => δ₀ ≤ -1 * (τ k - τ k₀)), D.ν k :=
            sum_nonneg fun k _ => D.label_nonneg k
          linarith
    _ ≤ ρ ^ (-κ) * (2 * (R₂ / δ₀)) ^ s + ρ ^ (-κ) * (2 * (R₂ / δ₀)) ^ s :=
        add_le_add (hside 1 (Or.inl rfl)) (hside (-1) (Or.inr rfl))
    _ = 2 * (ρ ^ (-κ) * (2 * ((r + 4 * ρ) / |a₁ * a₂| / δ₀)) ^ s) := by ring

end TiedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

theorem inStrip_iff_cap_form (gc ec a₁ a₂ : ℝ) (k : Fin D.M) :
    D.InStrip gc ec a₁ a₂ k ↔ |(-a₂) * (D.g k - gc) - (-a₁) * (D.e k - ec)| ≤ ρ := by
  unfold InStrip stripNormal
  rw [show (-a₂) * (D.g k - gc) - (-a₁) * (D.e k - ec) = -a₂ * (D.g k - gc) + a₁ * (D.e k - ec)
    by ring]

/-- A heavy strip is not close to vertical: the time cap. -/
theorem strip_dir_lower₁ (hρ : 0 < ρ) {gc ec a₁ a₂ c β : ℝ} (ha : a₁ ^ 2 + a₂ ^ 2 = 1)
    (hec : |ec| ≤ 1 / 4)
    (hheavy : ρ ^ c ≤ ∑ k ∈ univ.filter (D.InStrip gc ec a₁ a₂), D.ν k)
    (hβ : ρ ≤ ρ ^ β) (hβ2 : ρ ^ β ≤ 1 / 2) (hs0 : 0 ≤ s)
    (hsmall : ρ ^ (-κ) * (3 * ρ ^ β) ^ s < ρ ^ c) : ρ ^ β ≤ |a₁| := by
  classical
  by_contra h
  push Not at h
  have ha2 : 1 / 2 ≤ |-a₂| := by
    rw [abs_neg]
    have h1 : a₁ ^ 2 ≤ 1 / 4 := by
      have : |a₁| ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg a₁) (by linarith) 2
      rw [sq_abs] at this; linarith
    have h2 : (1 / 2) ^ 2 ≤ |a₂| ^ 2 := by rw [sq_abs]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) (abs_nonneg a₂) (by norm_num)).mp h2
  have hcap := D.strip_time_cap gc ec (-a₁) (-a₂) ρ hec ha2
    (by rw [abs_neg]; linarith [abs_nonneg a₁])
  have hfilt : univ.filter (D.InStrip gc ec a₁ a₂) =
      univ.filter (fun k => |(-a₂) * (D.g k - gc) - (-a₁) * (D.e k - ec)| ≤ ρ) := by
    ext k; simp only [mem_filter, mem_univ, true_and]; exact D.inStrip_iff_cap_form gc ec a₁ a₂ k
  rw [hfilt] at hheavy
  have hb : 2 * ρ + |-a₁| ≤ 3 * ρ ^ β := by rw [abs_neg]; linarith
  have hmono : (2 * ρ + |-a₁|) ^ s ≤ (3 * ρ ^ β) ^ s :=
    Real.rpow_le_rpow (by positivity) hb hs0
  have := hheavy.trans (hcap.trans (mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hρ.le _)))
  linarith

/-- A heavy strip is not close to horizontal: the normal cap. -/
theorem strip_dir_lower₂ (hρ : 0 < ρ) {gc ec a₁ a₂ c β : ℝ} (ha : a₁ ^ 2 + a₂ ^ 2 = 1)
    (hgc : |gc| ≤ 1 / 4)
    (hheavy : ρ ^ c ≤ ∑ k ∈ univ.filter (D.InStrip gc ec a₁ a₂), D.ν k)
    (hβ : ρ ≤ ρ ^ β) (hβ2 : ρ ^ β ≤ 1 / 2) (hσ0 : 0 ≤ σ)
    (hsmall : ρ ^ (-κ) * (3 * ρ ^ β) ^ σ < ρ ^ c) : ρ ^ β ≤ |a₂| := by
  classical
  by_contra h
  push Not at h
  have ha1 : 1 / 2 ≤ |-a₁| := by
    rw [abs_neg]
    have h1 : a₂ ^ 2 ≤ 1 / 4 := by
      have : |a₂| ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg a₂) (by linarith) 2
      rw [sq_abs] at this; linarith
    have h2 : (1 / 2) ^ 2 ≤ |a₁| ^ 2 := by rw [sq_abs]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) (abs_nonneg a₁) (by norm_num)).mp h2
  have hcap := D.strip_normal_cap gc ec (-a₁) (-a₂) ρ hgc ha1
    (by rw [abs_neg]; linarith [abs_nonneg a₂])
  have hfilt : univ.filter (D.InStrip gc ec a₁ a₂) =
      univ.filter (fun k => |(-a₂) * (D.g k - gc) - (-a₁) * (D.e k - ec)| ≤ ρ) := by
    ext k; simp only [mem_filter, mem_univ, true_and]; exact D.inStrip_iff_cap_form gc ec a₁ a₂ k
  rw [hfilt] at hheavy
  have hb : 2 * ρ + |-a₂| ≤ 3 * ρ ^ β := by rw [abs_neg]; linarith
  have hmono : (2 * ρ + |-a₂|) ^ σ ≤ (3 * ρ ^ β) ^ σ :=
    Real.rpow_le_rpow (by positivity) hb hσ0
  have := hheavy.trans (hcap.trans (mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hρ.le _)))
  linarith

/-- The covering of the projections of `(X, Z₀)` in a middle slice. -/
theorem stripB_cover (hρ : 0 < ρ) (hρ1 : ρ < 1) (k₀ k : Fin D.M) (hνk : 0 < D.ν k)
    (t : ℤ × ℤ) (pts : Finset (Fin D.N))
    (hpts : ∀ a ∈ pts, (⌊D.o a k₀ 1 / ρ⌋, ⌊D.o a k₀ 2 / ρ⌋) = t) :
    ∃ S : Finset ℝ, S.card ≤ 6 * ⌊ρ ^ (-κ) * ρ ^ (-z)⌋₊ ∧
      ∀ a, a ∈ pts → 0 < D.π a k → ∃ c ∈ S,
        |D.o a k₀ 3 - (-((D.g k - D.g k₀) * (D.e k - D.e k₀))) * D.o a k₀ 0 - c| ≤ ρ := by
  classical
  set Ks := (univ.filter (fun a => 0 < D.π a k)).image (fun a => ⌊D.o a k 3 / ρ⌋) with hKs
  have hKcard : (Ks.card : ℝ) ≤ ρ ^ (-κ) * ρ ^ (-z) :=
    D.z_support k hνk ρ le_rfl hρ1.le
  set T := ((D.g k - D.g k₀) * (t.2 : ℝ) + (D.e k - D.e k₀) * (t.1 : ℝ)) * ρ with hT
  set A : Set ℝ := {v | ∃ a ∈ pts, 0 < D.π a k ∧
      v = D.o a k₀ 3 - (-((D.g k - D.g k₀) * (D.e k - D.e k₀))) * D.o a k₀ 0} with hA
  have hAcov : ∀ v ∈ A, ∃ m ∈ Ks, |v - (m * ρ - T)| ≤ ((2 : ℕ) : ℝ) * ρ := by
    rintro v ⟨a, ha_pts, hpos, rfl⟩
    refine ⟨⌊D.o a k 3 / ρ⌋, mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ a, hpos⟩), ?_⟩
    have hch := (D.change_label a k₀ k).2.2.2
    have hZ1 := Int.floor_le (D.o a k 3 / ρ)
    have hZ2 := Int.lt_floor_add_one (D.o a k 3 / ρ)
    have hZ : |D.o a k 3 - ⌊D.o a k 3 / ρ⌋ * ρ| ≤ ρ := by
      have e1 : D.o a k 3 = D.o a k 3 / ρ * ρ := by field_simp
      rw [abs_le]; constructor <;> nlinarith
    have ht := hpts a ha_pts
    have hY1 : (t.1 : ℝ) ≤ D.o a k₀ 1 / ρ := by rw [← ht]; exact Int.floor_le _
    have hY2 : D.o a k₀ 1 / ρ < (t.1 : ℝ) + 1 := by rw [← ht]; exact Int.lt_floor_add_one _
    have hW1 : (t.2 : ℝ) ≤ D.o a k₀ 2 / ρ := by rw [← ht]; exact Int.floor_le _
    have hW2 : D.o a k₀ 2 / ρ < (t.2 : ℝ) + 1 := by rw [← ht]; exact Int.lt_floor_add_one _
    have hY : |D.o a k₀ 1 - t.1 * ρ| ≤ ρ := by
      have e1 : D.o a k₀ 1 = D.o a k₀ 1 / ρ * ρ := by field_simp
      rw [abs_le]; constructor <;> nlinarith
    have hW : |D.o a k₀ 2 - t.2 * ρ| ≤ ρ := by
      have e1 : D.o a k₀ 2 = D.o a k₀ 2 / ρ * ρ := by field_simp
      rw [abs_le]; constructor <;> nlinarith
    have hgk := D.parameter_bound k
    have hgk₀ := D.parameter_bound k₀
    have hdg : |D.g k - D.g k₀| ≤ 1 / 2 := by
      have := abs_sub (D.g k) (D.g k₀); linarith [hgk.1, hgk₀.1]
    have hde : |D.e k - D.e k₀| ≤ 1 / 2 := by
      have := abs_sub (D.e k) (D.e k₀); linarith [hgk.2, hgk₀.2]
    have t1 : |(D.g k - D.g k₀) * (D.o a k₀ 2 - t.2 * ρ)| ≤ ρ / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg (D.g k - D.g k₀), abs_nonneg (D.o a k₀ 2 - t.2 * ρ)]
    have t2 : |(D.e k - D.e k₀) * (D.o a k₀ 1 - t.1 * ρ)| ≤ ρ / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg (D.e k - D.e k₀), abs_nonneg (D.o a k₀ 1 - t.1 * ρ)]
    set P1 := D.o a k 3 - ⌊D.o a k 3 / ρ⌋ * ρ
    set P2 := (D.g k - D.g k₀) * (D.o a k₀ 2 - t.2 * ρ)
    set P3 := (D.e k - D.e k₀) * (D.o a k₀ 1 - t.1 * ρ)
    have e : D.o a k₀ 3 - (-((D.g k - D.g k₀) * (D.e k - D.e k₀))) * D.o a k₀ 0 -
        (⌊D.o a k 3 / ρ⌋ * ρ - T) = P1 - P2 - P3 := by
      simp only [P1, P2, P3, hT]; rw [hch]; ring
    rw [e]
    have s1 := abs_sub (P1 - P2) P3
    have s2 := abs_sub P1 P2
    push_cast
    linarith
  obtain ⟨S, hScard, hS⟩ := cover_of_bins hρ 2 Ks T A hAcov
  refine ⟨S, ?_, fun a ha_pts hpos => hS _ ⟨a, ha_pts, hpos, rfl⟩⟩
  refine hScard.trans ?_
  have : Ks.card ≤ ⌊ρ ^ (-κ) * ρ ^ (-z)⌋₊ := Nat.le_floor hKcard
  omega

end TiedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

set_option maxHeartbeats 1000000 in
/-- **The strip test for `z ≥ x + s`.** A tied block law with a heavy parameter
strip of width `ρ` gives a finite projection test of point dimension `x + z`
and projected exponent `z`. -/
theorem stripB_test (hρ : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 ≤ κ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hσ0 : 0 ≤ σ)
    {gc ec a₁ a₂ c η β δ₀ : ℝ} (ha : a₁ ^ 2 + a₂ ^ 2 = 1) (hgc : |gc| ≤ 1 / 4)
    (hec : |ec| ≤ 1 / 4)
    (hheavy : ρ ^ c ≤ ∑ k ∈ univ.filter (D.InStrip gc ec a₁ a₂), D.ν k)
    (hβ : ρ ≤ ρ ^ β) (hβ2 : ρ ^ β ≤ 1 / 2)
    (hβs : ρ ^ (-κ) * (3 * ρ ^ β) ^ s < ρ ^ c) (hβσ : ρ ^ (-κ) * (3 * ρ ^ β) ^ σ < ρ ^ c)
    (hδ₀ : ρ ≤ δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hδs : ρ ^ (-κ) * (2 * δ₀) ^ s ≤ ρ ^ (κ + c) / 4)
    (hη1 : 8 * ρ ^ (-(3 * κ + c)) ≤ ρ ^ (-η))
    (hη2 : 80 * ρ ^ (-(κ + c)) / (ρ ^ β * ρ ^ β * δ₀) ≤ ρ ^ (-η))
    (hη3 : ρ ^ η ≤ ρ ^ (κ + c) / 4)
    (hη4 : 6 * ρ ^ (-κ) ≤ ρ ^ (-η)) :
    FiniteTest ρ η (x + z) s z := by
  classical
  obtain ⟨ha1, ha2⟩ := abs_le_one_of_unit ha
  have hc0 : 0 < ρ ^ c := Real.rpow_pos_of_pos hρ c
  have hκc : ρ ^ (κ + c) ≤ ρ ^ c := by
    rw [Real.rpow_add hρ]
    exact mul_le_of_le_one_left hc0.le (Real.rpow_le_one hρ.le hρ1.le hκ)
  -- the directions
  have hA1 := D.strip_dir_lower₁ hρ ha hec hheavy hβ hβ2 hs0 hβs
  have hA2 := D.strip_dir_lower₂ hρ ha hgc hheavy hβ hβ2 hσ0 hβσ
  have hβ0 : 0 < ρ ^ β := hρ.trans_le hβ
  have hA : ρ ^ β * ρ ^ β ≤ |a₁ * a₂| := by
    rw [abs_mul]; exact mul_le_mul hA1 hA2 hβ0.le (abs_nonneg _)
  have hApos : 0 < |a₁ * a₂| := (mul_pos hβ0 hβ0).trans_le hA
  -- the class of strip incidences and the pin
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Finset (Fin D.N × Fin D.M),
      Ω = univ.filter (fun p => 0 < D.pm p ∧ D.InStrip gc ec a₁ a₂ p.2) := ⟨_, rfl⟩
  have hΩpos : ∀ p ∈ Ω, 0 < D.pm p := fun p hp => by rw [hΩ] at hp; exact (mem_filter.mp hp).2.1
  have hΩmass : ρ ^ c ≤ ∑ p ∈ Ω, D.pm p := by
    rw [hΩ, D.class_mass_of_labels]; exact hheavy
  obtain ⟨k₀, t, pts, hpts, hMpos, hMlow, hPstar⟩ := D.exists_sliced_pin
    (fun k a => (⌊D.o a k 1 / ρ⌋, ⌊D.o a k 2 / ρ⌋)) Ω hΩpos hc0 hΩmass
  have hptsΩ : ∀ a ∈ pts, 0 < D.π a k₀ ∧ D.InStrip gc ec a₁ a₂ k₀ := fun a ha => by
    have := (hpts a ha).1; rw [hΩ] at this; exact (mem_filter.mp this).2
  obtain ⟨a₀, ha₀⟩ : pts.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hMpos
    exact lt_irrefl _ hMpos
  have hk₀S : D.InStrip gc ec a₁ a₂ k₀ := (hptsΩ a₀ ha₀).2
  have hk₀ : 0 < D.ν k₀ := D.label_pos (hptsΩ a₀ ha₀).1
  obtain ⟨hμ0, hμ1, hμsupp, hμF⟩ := D.pin_law pts k₀ hMpos
  set Mp := ∑ a ∈ pts, D.π a k₀ with hMp
  -- the free labels: the strip away from the pin
  set τ : Fin D.M → ℝ := fun k => stripPos gc ec a₁ a₂ (D.g k) (D.e k) with hτ
  set S' := univ.filter (fun k => D.InStrip gc ec a₁ a₂ k ∧ δ₀ ≤ |τ k - τ k₀|) with hS'
  set νS' := ∑ k ∈ S', D.ν k with hνS'
  have hnear : ∑ k ∈ univ.filter (fun k => D.InStrip gc ec a₁ a₂ k ∧ |τ k - τ k₀| < δ₀),
      D.ν k ≤ ρ ^ (κ + c) / 4 := by
    refine le_trans ?_ (hδs)
    refine le_trans ?_ (D.strip_pos_cap hρ (g₀ := gc) (e₀ := ec) ha (τ k₀) δ₀ hδ₀)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => D.label_nonneg k)
    intro k hk
    obtain ⟨h1, h2⟩ := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ k, h2.le, h1⟩
  have hsplitS : ∑ k ∈ univ.filter (D.InStrip gc ec a₁ a₂), D.ν k ≤ νS' +
      ∑ k ∈ univ.filter (fun k => D.InStrip gc ec a₁ a₂ k ∧ |τ k - τ k₀| < δ₀), D.ν k := by
    rw [hνS', hS']
    have := sum_filter_add_sum_filter_not (univ.filter (D.InStrip gc ec a₁ a₂))
      (fun k => δ₀ ≤ |τ k - τ k₀|) D.ν
    rw [filter_filter, filter_filter] at this
    have e2 : univ.filter (fun k => D.InStrip gc ec a₁ a₂ k ∧ ¬ δ₀ ≤ |τ k - τ k₀|) =
        univ.filter (fun k => D.InStrip gc ec a₁ a₂ k ∧ |τ k - τ k₀| < δ₀) := by
      ext k; simp only [mem_filter, mem_univ, true_and, not_le]
    rw [e2] at this
    linarith
  have hνS'low : ρ ^ c / 2 ≤ νS' := by linarith
  have hνS'0 : 0 < νS' := lt_of_lt_of_le (by positivity) hνS'low
  have hνS'1 : νS' ≤ 1 := by
    rw [hνS', ← D.label_total]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => D.label_nonneg k)
  let lam : Fin D.M → ℝ := fun k => if k ∈ S' then D.ν k / νS' else 0
  have hlam0 : ∀ k, 0 ≤ lam k := fun k => by
    show 0 ≤ (if k ∈ S' then D.ν k / νS' else 0)
    split_ifs
    · exact div_nonneg (D.label_nonneg k) hνS'0.le
    · exact le_rfl
  have hlam1 : ∑ k, lam k = 1 := by
    show ∑ k, (if k ∈ S' then D.ν k / νS' else 0) = 1
    rw [← sum_filter, ← sum_div]
    have : univ.filter (fun k => k ∈ S') = S' := by ext k; simp
    rw [this, ← hνS', div_self hνS'0.ne']
  refine ⟨Fin D.N, Fin D.M, inferInstance, inferInstance, _,
    fun a => D.o a k₀ 0, fun a => D.o a k₀ 3, lam,
    fun k => -((D.g k - D.g k₀) * (D.e k - D.e k₀)), fun a k => a ∈ pts ∧ k ∈ S' ∧ 0 < D.π a k,
    inferInstance, 6 * ⌊ρ ^ (-κ) * ρ ^ (-z)⌋₊, hμ0, hμ1, ?_, hlam0, hlam1, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro a
    exact ⟨(D.abs_o_le_half a k₀ 0).trans (by norm_num),
      (D.abs_o_le_half a k₀ 3).trans (by norm_num)⟩
  · intro k
    have hk1 := D.parameter_bound k
    have hk2 := D.parameter_bound k₀
    have hdg : |D.g k - D.g k₀| ≤ 1 / 2 := by
      have := abs_sub (D.g k) (D.g k₀); linarith [hk1.1, hk2.1]
    have hde : |D.e k - D.e k₀| ≤ 1 / 2 := by
      have := abs_sub (D.e k) (D.e k₀); linarith [hk1.2, hk2.2]
    rw [abs_neg, abs_mul]
    nlinarith [abs_nonneg (D.g k - D.g k₀), abs_nonneg (D.e k - D.e k₀)]
  · -- Frostman bound of the points
    intro z₀ z₁ r hr hr1
    rw [hμF]
    set E := pts.filter (fun a => |D.o a k₀ 0 - z₀| ≤ r ∧ |D.o a k₀ 3 - z₁| ≤ r) with hE
    have hw := D.stripB_window hρ hx0 hx1 hz0 hz1 k₀ hk₀ t E
      (fun a ha => (hpts a (mem_filter.mp ha).1).2) z₀ z₁ r hr
      (fun a ha => (mem_filter.mp ha).2)
    set W := ∑ a ∈ univ.filter (fun a => (⌊D.o a k₀ 1 / ρ⌋, ⌊D.o a k₀ 2 / ρ⌋) = t), D.π a k₀
      with hW
    have hWM : ρ ^ c * W ≤ 2 * Mp := by linarith
    have hr0 : 0 < r := hρ.trans_le hr
    have hsplit : ρ ^ (-(3 * κ + c)) * ρ ^ c = ρ ^ (-(3 * κ)) := by
      rw [← Real.rpow_add hρ]; ring_nf
    have hrd : 0 ≤ r ^ (x + z) := Real.rpow_nonneg hr0.le _
    rw [div_le_iff₀ hMpos]
    calc ∑ a ∈ E, D.π a k₀ ≤ 4 * ρ ^ (-(3 * κ)) * W * r ^ (x + z) := hw
      _ = 4 * ρ ^ (-(3 * κ + c)) * (ρ ^ c * W) * r ^ (x + z) := by rw [← hsplit]; ring
      _ ≤ 4 * ρ ^ (-(3 * κ + c)) * (2 * Mp) * r ^ (x + z) := by gcongr
      _ = (8 * ρ ^ (-(3 * κ + c))) * r ^ (x + z) * Mp := by ring
      _ ≤ ρ ^ (-η) * r ^ (x + z) * Mp := by gcongr
  · -- Frostman bound of the slopes
    intro t' r hr hr1
    have hr0 : 0 < r := hρ.trans_le hr
    have hcap := D.stripB_slope_cap hρ hρ1.le (gc := gc) (ec := ec) ha (by linarith) hδ₀1
      hApos k₀ hk₀S t' r hr
    have hfilt : ∑ k ∈ univ.filter (fun k => |-((D.g k - D.g k₀) * (D.e k - D.e k₀)) - t'| ≤ r),
        lam k = (∑ k ∈ univ.filter (fun k =>
          |-((D.g k - D.g k₀) * (D.e k - D.e k₀)) - t'| ≤ r ∧ D.InStrip gc ec a₁ a₂ k ∧
          δ₀ ≤ |stripPos gc ec a₁ a₂ (D.g k) (D.e k) - stripPos gc ec a₁ a₂ (D.g k₀) (D.e k₀)|),
            D.ν k) / νS' := by
      show ∑ k ∈ univ.filter _, (if k ∈ S' then D.ν k / νS' else 0) = _
      rw [sum_div, ← sum_filter, filter_filter]
      congr 1
      ext k
      simp only [hS', hτ, mem_filter, mem_univ, true_and]
    rw [hfilt, div_le_iff₀ hνS'0]
    -- the base of the power
    set Cb := 10 / (|a₁ * a₂| * δ₀) with hCb
    have hδ0 : 0 < δ₀ := hρ.trans_le hδ₀
    have hCb1 : 1 ≤ Cb := by
      rw [hCb, le_div_iff₀ (by positivity)]
      have : |a₁ * a₂| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg a₁, abs_nonneg a₂]
      nlinarith
    have hbase : 2 * ((r + 4 * ρ) / |a₁ * a₂| / δ₀) ≤ Cb * r := by
      rw [hCb, div_div, ← mul_div_assoc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hpow : (2 * ((r + 4 * ρ) / |a₁ * a₂| / δ₀)) ^ s ≤ Cb * r ^ s := by
      calc (2 * ((r + 4 * ρ) / |a₁ * a₂| / δ₀)) ^ s ≤ (Cb * r) ^ s :=
            Real.rpow_le_rpow (by positivity) hbase hs0
        _ = Cb ^ s * r ^ s := Real.mul_rpow (by linarith) hr0.le
        _ ≤ Cb * r ^ s := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr0.le _)
            calc Cb ^ s ≤ Cb ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hCb1 hs1
              _ = Cb := Real.rpow_one Cb
    have hCb' : Cb ≤ 10 / (ρ ^ β * ρ ^ β * δ₀) := by
      rw [hCb]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right hA hδ0.le)
    have hsplit : ρ ^ (-(κ + c)) * ρ ^ c = ρ ^ (-κ) := by
      rw [← Real.rpow_add hρ]; ring_nf
    have hrs : 0 ≤ r ^ s := Real.rpow_nonneg hr0.le _
    calc ∑ k ∈ univ.filter (fun k =>
          |-((D.g k - D.g k₀) * (D.e k - D.e k₀)) - t'| ≤ r ∧ D.InStrip gc ec a₁ a₂ k ∧
          δ₀ ≤ |stripPos gc ec a₁ a₂ (D.g k) (D.e k) - stripPos gc ec a₁ a₂ (D.g k₀) (D.e k₀)|),
            D.ν k
        ≤ 2 * (ρ ^ (-κ) * (2 * ((r + 4 * ρ) / |a₁ * a₂| / δ₀)) ^ s) := hcap
      _ ≤ 2 * (ρ ^ (-κ) * (10 / (ρ ^ β * ρ ^ β * δ₀) * r ^ s)) := by
          gcongr
          exact hpow.trans (mul_le_mul_of_nonneg_right hCb' hrs)
      _ = (80 * ρ ^ (-(κ + c)) / (ρ ^ β * ρ ^ β * δ₀)) * r ^ s * (ρ ^ c / 4) := by
          rw [← hsplit]; field_simp; ring
      _ ≤ ρ ^ (-η) * r ^ s * νS' := by
          gcongr
          linarith
  · -- incidences
    have hinc := D.pts_incidence hρ Ω pts hc0.le
      (fun a ha => D.point_pos (hptsΩ a ha).1) hPstar _ hμ0 hμ1 hμsupp
    have hmem : ∀ P θ, (P, θ) ∈ Ω ↔ 0 < D.π P θ ∧ D.InStrip gc ec a₁ a₂ θ := by
      intro P θ; rw [hΩ, mem_filter]; simp only [mem_univ, true_and]; exact Iff.rfl
    have hS'mem : ∀ θ, θ ∈ S' ↔ D.InStrip gc ec a₁ a₂ θ ∧ δ₀ ≤ |τ θ - τ k₀| := by
      intro θ; rw [hS', mem_filter]; simp only [mem_univ, true_and]
    set near := ∑ k ∈ univ.filter (fun k => D.InStrip gc ec a₁ a₂ k ∧ |τ k - τ k₀| < δ₀),
      D.ν k with hnear_def
    have key : ∀ μ' : Fin D.N → ℝ, (∀ a, 0 ≤ μ' a) → ∑ a, μ' a = 1 →
        ∑ P, ∑ θ, (if P ∈ pts ∧ (P, θ) ∈ Ω then μ' P * D.ν θ else 0) ≤
          νS' * ∑ P, ∑ θ, (if P ∈ pts ∧ θ ∈ S' ∧ 0 < D.π P θ then μ' P * lam θ else 0) +
            near := by
      intro μ' hμ'0 hμ'1
      have hterm : ∀ P θ, (if P ∈ pts ∧ (P, θ) ∈ Ω then μ' P * D.ν θ else 0) ≤
          νS' * (if P ∈ pts ∧ θ ∈ S' ∧ 0 < D.π P θ then μ' P * lam θ else 0) +
          μ' P * (if D.InStrip gc ec a₁ a₂ θ ∧ |τ θ - τ k₀| < δ₀ then D.ν θ else 0) := by
        intro P θ
        have hn : 0 ≤ μ' P * (if D.InStrip gc ec a₁ a₂ θ ∧ |τ θ - τ k₀| < δ₀ then D.ν θ else 0) :=
          mul_nonneg (hμ'0 P) (by split_ifs <;> simp [D.label_nonneg])
        by_cases h1 : P ∈ pts ∧ (P, θ) ∈ Ω
        · rw [if_pos h1]
          obtain ⟨hP, hΩ'⟩ := h1
          obtain ⟨hpos, hin⟩ := (hmem P θ).mp hΩ'
          by_cases h2 : δ₀ ≤ |τ θ - τ k₀|
          · have hθS : θ ∈ S' := (hS'mem θ).mpr ⟨hin, h2⟩
            rw [if_pos ⟨hP, hθS, hpos⟩]
            have hlam : lam θ = D.ν θ / νS' := by
              show (if θ ∈ S' then D.ν θ / νS' else 0) = _
              rw [if_pos hθS]
            rw [hlam]
            have e : νS' * (μ' P * (D.ν θ / νS')) = μ' P * D.ν θ := by
              field_simp
            linarith
          · rw [if_neg (fun h => h2 ((hS'mem θ).mp h.2.1).2),
              if_pos ⟨hin, lt_of_not_ge h2⟩, mul_zero, zero_add]
        · rw [if_neg h1]
          have h0 : 0 ≤ νS' * (if P ∈ pts ∧ θ ∈ S' ∧ 0 < D.π P θ then μ' P * lam θ else 0) := by
            refine mul_nonneg hνS'0.le ?_
            split_ifs
            · exact mul_nonneg (hμ'0 P) (hlam0 θ)
            · exact le_rfl
          linarith
      calc ∑ P, ∑ θ, (if P ∈ pts ∧ (P, θ) ∈ Ω then μ' P * D.ν θ else 0)
          ≤ ∑ P, ∑ θ, (νS' * (if P ∈ pts ∧ θ ∈ S' ∧ 0 < D.π P θ then μ' P * lam θ else 0) +
            μ' P * (if D.InStrip gc ec a₁ a₂ θ ∧ |τ θ - τ k₀| < δ₀ then D.ν θ else 0)) :=
            sum_le_sum fun P _ => sum_le_sum fun θ _ => hterm P θ
        _ = νS' * ∑ P, ∑ θ, (if P ∈ pts ∧ θ ∈ S' ∧ 0 < D.π P θ then μ' P * lam θ else 0) +
            (∑ P, μ' P) * near := by
            simp only [sum_add_distrib, ← mul_sum, sum_mul]
            congr 1
            refine sum_congr rfl fun P _ => ?_
            rw [hnear_def, sum_filter]
        _ = νS' * ∑ P, ∑ θ, (if P ∈ pts ∧ θ ∈ S' ∧ 0 < D.π P θ then μ' P * lam θ else 0) +
            near := by rw [hμ'1, one_mul]
    have hk := key _ hμ0 hμ1
    have hκc' : ρ ^ κ * (ρ ^ c / 2) = ρ ^ (κ + c) / 2 := by rw [Real.rpow_add hρ]; ring
    rw [hκc'] at hinc
    have hnear' : near ≤ ρ ^ (κ + c) / 4 := hnear
    set Sum0 := ∑ P, ∑ θ, (if P ∈ pts ∧ θ ∈ S' ∧ 0 < D.π P θ then
      (if P ∈ pts then D.π P k₀ / Mp else 0) * lam θ else 0) with hSum0
    have hSum0low : ρ ^ (κ + c) / 4 ≤ νS' * Sum0 := by linarith
    have hSum0nn : 0 ≤ Sum0 := by
      refine sum_nonneg fun P _ => sum_nonneg fun θ _ => ?_
      by_cases h : P ∈ pts ∧ θ ∈ S' ∧ 0 < D.π P θ
      · rw [if_pos h]; exact mul_nonneg (hμ0 P) (hlam0 θ)
      · rw [if_neg h]
    calc ρ ^ η ≤ ρ ^ (κ + c) / 4 := hη3
      _ ≤ νS' * Sum0 := hSum0low
      _ ≤ 1 * Sum0 := mul_le_mul_of_nonneg_right hνS'1 hSum0nn
      _ = Sum0 := one_mul _
  · -- covering
    intro k
    by_cases hk : 0 < D.ν k
    · obtain ⟨S, hS, hcov⟩ := D.stripB_cover hρ hρ1 k₀ k hk t pts
        (fun a ha => (hpts a ha).2) (κ := κ) (z := z)
      exact ⟨S, hS, fun a hG => hcov a hG.1 hG.2.2⟩
    · refine ⟨∅, Nat.zero_le _, fun a hG => ?_⟩
      exact absurd (D.label_pos hG.2.2) hk
  · -- the count
    have hfl : ((6 * ⌊ρ ^ (-κ) * ρ ^ (-z)⌋₊ : ℕ) : ℝ) ≤ 6 * (ρ ^ (-κ) * ρ ^ (-z)) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
    refine hfl.trans ?_
    have hsplit : ρ ^ (-(z + η)) = ρ ^ (-η) * ρ ^ (-z) := by
      rw [← Real.rpow_add hρ]; ring_nf
    rw [hsplit]
    calc 6 * (ρ ^ (-κ) * ρ ^ (-z)) = (6 * ρ ^ (-κ)) * ρ ^ (-z) := by ring
      _ ≤ ρ ^ (-η) * ρ ^ (-z) := mul_le_mul_of_nonneg_right hη4 (Real.rpow_nonneg hρ.le _)

end TiedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
