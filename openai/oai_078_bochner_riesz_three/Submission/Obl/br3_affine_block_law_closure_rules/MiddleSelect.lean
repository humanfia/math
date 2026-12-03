import Mathlib

/-!
# Finite selections for the tied middle-rate test

Written by session x0840 for o211 (Mathlib only), for the scalar `Y` profile
test of the supplied paper (Section 7, "Replication and the first projection
tests", the tied part: `x > 0 ⇒ q ≥ s`).

* `exists_descent`: from any depth, descend to a depth whose profile ratio is
  almost minimal among all depths between a fixed fraction of it and itself.
  The number of steps is bounded by the ratio, so the final depth is bounded
  below. This replaces the infimum of the paper's limiting profile.
* `level`: the integer level of a mass in units `ε` of the exponent of `ρ`.
* `sum_light_le`, `card_image_le_of_heavy`: light fibers carry little mass, and
  heavy fibers are few.
* `exists_heavy_class`: some class of a finite classification carries a share
  `1 / card` of the mass.
* `card_floor_image_le`: an interval meets few bins.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

/-! ### Descent to an almost minimal profile ratio -/

/-- Descent on a finite set of depths. `f j` is a profile ratio at depth index
`j`. From `j₀` one reaches `j ≤ j₀`, not much smaller, with ratio at most that of
`j₀`, which is almost minimal among the allowed depths in `[c j, j]`. -/
theorem exists_descent (P : ℕ → Prop) (f : ℕ → ℝ) (hf : ∀ j, P j → 0 ≤ f j)
    {ε c : ℝ} (hε : 0 < ε) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ (n : ℕ) (j₀ : ℕ), P j₀ → f j₀ ≤ n * ε →
      ∃ j, P j ∧ j ≤ j₀ ∧ c ^ n * j₀ ≤ j ∧ f j ≤ f j₀ ∧
        ∀ i, P i → i ≤ j → c * j ≤ i → f j - ε ≤ f i := by
  intro n
  induction n with
  | zero =>
    intro j₀ hj₀ hf₀
    refine ⟨j₀, hj₀, le_rfl, by simp, le_rfl, fun i hi _ _ => ?_⟩
    have h0 : f j₀ ≤ 0 := by simpa using hf₀
    linarith [hf i hi]
  | succ n ih =>
    intro j₀ hj₀ hf₀
    by_cases hgood : ∀ i, P i → i ≤ j₀ → c * j₀ ≤ i → f j₀ - ε ≤ f i
    · refine ⟨j₀, hj₀, le_rfl, ?_, le_rfl, hgood⟩
      have hcn : c ^ (n + 1) ≤ 1 := pow_le_one₀ hc0 hc1
      have : (0 : ℝ) ≤ j₀ := Nat.cast_nonneg _
      nlinarith
    · push Not at hgood
      obtain ⟨i, hi, hij, hci, hfi⟩ := hgood
      have hfi' : f i ≤ n * ε := by push_cast at hf₀; linarith
      obtain ⟨j, hj, hji, hcj, hfj, hmin⟩ := ih i hi hfi'
      refine ⟨j, hj, hji.trans hij, ?_, hfj.trans (by linarith), hmin⟩
      calc c ^ (n + 1) * j₀ = c ^ n * (c * j₀) := by ring
        _ ≤ c ^ n * i := mul_le_mul_of_nonneg_left hci (pow_nonneg hc0 n)
        _ ≤ j := hcj

/-! ### Levels of masses -/

/-- The level of a mass `m ∈ (0,1]` in units `ε` of the exponent of `ρ`. -/
noncomputable def level (ρ ε m : ℝ) : ℕ := ⌊Real.log m / (ε * Real.log ρ)⌋₊

theorem level_spec {ρ ε m : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    (hm : 0 < m) (hm1 : m ≤ 1) :
    m ≤ ρ ^ ((level ρ ε m : ℝ) * ε) ∧ ρ ^ (((level ρ ε m : ℝ) + 1) * ε) < m := by
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ hρ1
  have hlogm : Real.log m ≤ 0 := Real.log_nonpos hm.le hm1
  have hden : ε * Real.log ρ < 0 := mul_neg_of_pos_of_neg hε hlogρ
  set t := Real.log m / (ε * Real.log ρ) with ht
  have ht0 : 0 ≤ t := div_nonneg_of_nonpos hlogm hden.le
  have hlog : Real.log m = t * (ε * Real.log ρ) := by
    rw [ht, div_mul_cancel₀ _ hden.ne]
  have hfl := Nat.floor_le ht0
  have hfl2 := Nat.lt_floor_add_one t
  have hm' : m = Real.exp (Real.log ρ * (t * ε)) := by
    rw [← Real.exp_log hm, hlog]; ring_nf
  unfold level
  rw [← ht]
  constructor
  · rw [Real.rpow_def_of_pos hρ, hm']
    apply Real.exp_le_exp.mpr
    have : (⌊t⌋₊ : ℝ) * ε ≤ t * ε := mul_le_mul_of_nonneg_right hfl hε.le
    nlinarith
  · rw [Real.rpow_def_of_pos hρ, hm']
    apply Real.exp_lt_exp.mpr
    have : t * ε < ((⌊t⌋₊ : ℝ) + 1) * ε := mul_lt_mul_of_pos_right hfl2 hε
    nlinarith

/-! ### Light and heavy fibers -/

section Fibers

variable {Ω β : Type*} [Fintype Ω] [DecidableEq β]

/-- The mass of the full fiber of `f` through the value `b`. -/
def fiberMass (p : Ω → ℝ) (f : Ω → β) (b : β) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => f ω = b), p ω

theorem fiberMass_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (f : Ω → β) (b : β) :
    0 ≤ fiberMass p f b := sum_nonneg fun ω _ => hp ω

/-- The points of `S` whose full fiber is light carry at most the number of
fibers met by `S` times the threshold. -/
theorem sum_light_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (f : Ω → β) (S : Finset Ω)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∑ ω ∈ S.filter (fun ω => fiberMass p f (f ω) ≤ θ), p ω ≤ (S.image f).card * θ := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := S.filter (fun ω => fiberMass p f (f ω) ≤ θ))
    (t := S.image f) (g := f) (fun ω hω => mem_image_of_mem f (mem_filter.mp hω).1)]
  rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun b _ => ?_
  by_cases hb : fiberMass p f b ≤ θ
  · calc ∑ ω ∈ (S.filter (fun ω => fiberMass p f (f ω) ≤ θ)).filter (fun ω => f ω = b), p ω
        ≤ fiberMass p f b := by
          unfold fiberMass
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => hp ω)
          intro ω hω
          simp only [mem_filter] at hω ⊢
          exact ⟨mem_univ ω, hω.2⟩
      _ ≤ θ := hb
      _ = ((1 : ℕ) : ℝ) * θ := by simp
  · have hempty : (S.filter (fun ω => fiberMass p f (f ω) ≤ θ)).filter
        (fun ω => f ω = b) = ∅ := by
      ext ω
      simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, hθ'⟩ hfb
      rw [hfb] at hθ'
      exact hb hθ'
    rw [hempty, sum_empty]
    simpa using hθ

/-- If every point of `S` lies in a fiber of mass above `θ > 0`, then `S` meets at
most `(total mass) / θ` fibers. -/
theorem card_image_mul_le_of_heavy {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (f : Ω → β)
    (S : Finset Ω) (θ : ℝ) (hheavy : ∀ ω ∈ S, θ ≤ fiberMass p f (f ω)) :
    (S.image f).card * θ ≤ ∑ ω, p ω := by
  classical
  calc (S.image f).card * θ = ∑ b ∈ S.image f, θ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ S.image f, fiberMass p f b := by
        refine sum_le_sum fun b hb => ?_
        obtain ⟨ω, hω, rfl⟩ := mem_image.mp hb
        exact hheavy ω hω
    _ ≤ ∑ b ∈ univ.image f, fiberMass p f b :=
        sum_le_sum_of_subset_of_nonneg (image_subset_image (subset_univ S))
          (fun b _ _ => fiberMass_nonneg hp f b)
    _ = ∑ ω, p ω := by
        unfold fiberMass
        exact sum_fiberwise_of_maps_to (fun ω _ => mem_image_of_mem f (mem_univ ω)) p

end Fibers

/-! ### A heavy class -/

/-- Some class of a classification into a finite type carries at least its
share of the total mass. -/
theorem exists_heavy_class {Ω τ : Type*} [Fintype Ω] [Fintype τ] [DecidableEq τ]
    [Nonempty τ] (p : Ω → ℝ) (cls : Ω → τ) :
    ∃ t : τ, (∑ ω, p ω) / Fintype.card τ ≤ ∑ ω ∈ univ.filter (fun ω => cls ω = t), p ω := by
  classical
  have hcard : (0 : ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ t : τ, (∑ ω, p ω) / Fintype.card τ ≤
      ∑ t : τ, ∑ ω ∈ univ.filter (fun ω => cls ω = t), p ω := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']
    exact le_of_eq (sum_fiberwise_of_maps_to (fun ω _ => mem_univ (cls ω)) p).symm
  obtain ⟨t, -, ht⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨t, ht⟩

/-! ### Bins met by an interval -/

/-- The bins `⌊w / ℓ⌋` of the values in `[lo, hi]` are at most `(hi-lo)/ℓ + 2`. -/
theorem card_floor_image_le {ι : Type*} (S : Finset ι) (w : ι → ℝ) {lo hi ℓ : ℝ}
    (hℓ : 0 < ℓ) (hS : ∀ i ∈ S, lo ≤ w i ∧ w i ≤ hi) (hlohi : lo ≤ hi) :
    ((S.image (fun i => ⌊w i / ℓ⌋)).card : ℝ) ≤ (hi - lo) / ℓ + 2 := by
  classical
  have hsub : S.image (fun i => ⌊w i / ℓ⌋) ⊆ Icc ⌊lo / ℓ⌋ ⌊hi / ℓ⌋ := by
    intro b hb
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hb
    obtain ⟨h1, h2⟩ := hS i hi'
    exact mem_Icc.mpr ⟨Int.floor_le_floor (div_le_div_of_nonneg_right h1 hℓ.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right h2 hℓ.le)⟩
  have hc := card_le_card hsub
  rw [Int.card_Icc] at hc
  have hfl : ⌊lo / ℓ⌋ ≤ ⌊hi / ℓ⌋ :=
    Int.floor_le_floor (div_le_div_of_nonneg_right hlohi hℓ.le)
  have hnn : (0 : ℤ) ≤ ⌊hi / ℓ⌋ + 1 - ⌊lo / ℓ⌋ := by omega
  have hcast : ((⌊hi / ℓ⌋ + 1 - ⌊lo / ℓ⌋).toNat : ℝ) = (⌊hi / ℓ⌋ : ℝ) + 1 - ⌊lo / ℓ⌋ := by
    have : (((⌊hi / ℓ⌋ + 1 - ⌊lo / ℓ⌋).toNat : ℤ) : ℝ) = ((⌊hi / ℓ⌋ + 1 - ⌊lo / ℓ⌋ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hnn]
    push_cast at this
    exact this
  have h1 := Int.floor_le (hi / ℓ)
  have h2 := Int.lt_floor_add_one (lo / ℓ)
  have hdiv : hi / ℓ - lo / ℓ = (hi - lo) / ℓ := by ring
  calc ((S.image (fun i => ⌊w i / ℓ⌋)).card : ℝ)
      ≤ ((⌊hi / ℓ⌋ + 1 - ⌊lo / ℓ⌋).toNat : ℝ) := by exact_mod_cast hc
    _ = (⌊hi / ℓ⌋ : ℝ) + 1 - ⌊lo / ℓ⌋ := hcast
    _ ≤ (hi - lo) / ℓ + 2 := by linarith

end Submission.Obl.br3_affine_block_law_closure_rules
