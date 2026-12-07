import Mathlib
import Submission.Lib.BR3IntegerEnergy.Popular

/-!
# Dyadic levels of `B + B` and the energy-doubling step

For finite `X, B ⊆ ℤ` with `E(X,B) ≥ |X||B|²/K`, Cauchy–Schwarz gives the sixfold energy
`E₂ = #{x₁+b₁+c₁ = x₂+b₂+c₂} ≥ E(X,B)²/|X|`; splitting `b + c` along the dyadic levels of
the representation function of `B + B` selects one level `B₁` with `E(X,B₁) ≥ |X||B₁|²/(4ℓ²K²)`
whose elements all have at least `ρ` representations, where `ρ|B₁| ≥ |B|²/(2ℓK)`.
-/

open Finset
open scoped Pointwise

namespace Submission.Obl.br3_asymmetric_energy_small_sum

/-- The number of pairs with equal images is the sum of squared fibre sizes. -/
theorem sum_sq_card_fiber {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (g : α → β) (U : Finset β) (hU : ∀ t ∈ T, g t ∈ U) :
    ∑ u ∈ U, (T.filter (fun t => g t = u)).card ^ 2 =
      ((T ×ˢ T).filter (fun p => g p.1 = g p.2)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun p => g p.1) (t := U)]
  · apply sum_congr rfl
    intro u _
    rw [sq, ← card_product]
    congr 1
    ext ⟨a, b⟩
    simp only [mem_product, mem_filter]
    constructor
    · rintro ⟨⟨ha, hga⟩, ⟨hb, hgb⟩⟩
      exact ⟨⟨⟨ha, hb⟩, by rw [hga, hgb]⟩, hga⟩
    · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hga⟩
      exact ⟨⟨ha, hga⟩, ⟨hb, hab ▸ hga⟩⟩
  · intro p hp
    exact hU _ (mem_product.mp (mem_filter.mp hp).1).1

/-- Additive energy as a sum over the second variable of `X` of the number of
representations `x₁ + b₁ - b₂`. -/
theorem addEnergy_eq_sum_diff (X B : Finset ℤ) :
    X.addEnergy B = ∑ y ∈ X,
      ((X ×ˢ B ×ˢ B).filter (fun t => t.1 + t.2.1 - t.2.2 = y)).card := by
  rw [addEnergy, card_eq_sum_card_fiberwise (f := fun q => q.1.2) (t := X)]
  · apply sum_congr rfl
    intro y hy
    refine card_nbij' (fun q => (q.1.1, q.2.1, q.2.2)) (fun t => ((t.1, y), (t.2.1, t.2.2)))
      ?_ ?_ ?_ ?_
    · intro q hq
      simp only [mem_coe, mem_filter, mem_product] at hq ⊢
      obtain ⟨⟨⟨⟨h1, _⟩, h3, h4⟩, he⟩, hy'⟩ := hq
      exact ⟨⟨h1, h3, h4⟩, by omega⟩
    · intro t ht
      simp only [mem_coe, mem_filter, mem_product] at ht ⊢
      obtain ⟨⟨h1, h3, h4⟩, he⟩ := ht
      exact ⟨⟨⟨⟨h1, hy⟩, h3, h4⟩, by omega⟩, trivial⟩
    · intro q hq
      simp only [mem_coe, mem_filter] at hq
      obtain ⟨_, hy'⟩ := hq
      ext <;> simp [hy']
    · intro t _
      rfl
  · intro q hq
    exact (mem_product.mp (mem_product.mp (mem_filter.mp hq).1).1).2


/-- The sixfold energy `#{x₁+b₁+c₁ = x₂+b₂+c₂}` of `X` against two copies of `B`. -/
def energy2 (X B : Finset ℤ) : ℕ :=
  (((X ×ˢ B ×ˢ B) ×ˢ (X ×ˢ B ×ˢ B)).filter
    (fun p => p.1.1 + p.1.2.1 + p.1.2.2 = p.2.1 + p.2.2.1 + p.2.2.2)).card

theorem diff_pairs_eq_energy2 (X B : Finset ℤ) :
    (((X ×ˢ B ×ˢ B) ×ˢ (X ×ˢ B ×ˢ B)).filter
      (fun p => p.1.1 + p.1.2.1 - p.1.2.2 = p.2.1 + p.2.2.1 - p.2.2.2)).card = energy2 X B := by
  unfold energy2
  refine card_nbij' (fun p => ((p.1.1, p.1.2.1, p.2.2.2), (p.2.1, p.2.2.1, p.1.2.2)))
    (fun p => ((p.1.1, p.1.2.1, p.2.2.2), (p.2.1, p.2.2.1, p.1.2.2))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product] at hp ⊢
    obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, he⟩ := hp
    exact ⟨⟨⟨h1, h2, h6⟩, h4, h5, h3⟩, by omega⟩
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product] at hp ⊢
    obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, he⟩ := hp
    exact ⟨⟨⟨h1, h2, h6⟩, h4, h5, h3⟩, by omega⟩
  · intro p _
    rfl
  · intro p _
    rfl

/-- Cauchy–Schwarz: `E(X,B)² ≤ |X| · E₂(X,B)`. -/
theorem addEnergy_sq_le_card_mul_energy2 (X B : Finset ℤ) :
    X.addEnergy B ^ 2 ≤ X.card * energy2 X B := by
  set T := X ×ˢ B ×ˢ B
  set f : ℤ × ℤ × ℤ → ℤ := fun t => t.1 + t.2.1 - t.2.2
  have h1 := addEnergy_eq_sum_diff X B
  have h2 : (∑ y ∈ X, (T.filter (fun t => f t = y)).card) ^ 2 ≤
      X.card * ∑ y ∈ X, (T.filter (fun t => f t = y)).card ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : ∑ y ∈ X, (T.filter (fun t => f t = y)).card ^ 2 ≤
      ∑ y ∈ X ∪ T.image f, (T.filter (fun t => f t = y)).card ^ 2 :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => Nat.zero_le _)
  have h4 := sum_sq_card_fiber T f (X ∪ T.image f)
    (fun t ht => mem_union_right _ (mem_image_of_mem f ht))
  have h5 := diff_pairs_eq_energy2 X B
  rw [h1]
  calc _ ≤ _ := h2
    _ ≤ X.card * ∑ y ∈ X ∪ T.image f, (T.filter (fun t => f t = y)).card ^ 2 :=
        Nat.mul_le_mul_left _ h3
    _ = X.card * energy2 X B := by rw [h4, ← h5]

/-- `E₂` as a sum of squared representation counts of `x + b + c`. -/
theorem energy2_eq_sum_sq (X B : Finset ℤ) :
    energy2 X B = ∑ u ∈ X + B + B,
      ((X ×ˢ B ×ˢ B).filter (fun t => t.1 + t.2.1 + t.2.2 = u)).card ^ 2 := by
  rw [sum_sq_card_fiber (X ×ˢ B ×ˢ B) (fun t => t.1 + t.2.1 + t.2.2) (X + B + B)]
  · rfl
  · intro t ht
    simp only [mem_product] at ht
    exact add_mem_add (add_mem_add ht.1 ht.2.1) ht.2.2


/-- The dyadic level `i` of the representation function of `B + B`. -/
def level (B : Finset ℤ) (i : ℕ) : Finset ℤ :=
  (B + B).filter (fun s => 2 ^ i ≤ B.addConvolution B s ∧ B.addConvolution B s < 2 ^ (i + 1))

theorem level_subset (B : Finset ℤ) (i : ℕ) : level B i ⊆ B + B := filter_subset _ _

theorem addConvolution_pos_of_mem {B : Finset ℤ} {b c : ℤ} (hb : b ∈ B) (hc : c ∈ B) :
    0 < B.addConvolution B (b + c) :=
  addConvolution_pos.mpr (add_mem_add hb hc)

/-- Splitting the representation count of `x + b + c` along the dyadic level of `b + c`. -/
theorem card_rep3_eq_sum_levels (X B : Finset ℤ) (ℓ : ℕ) (hℓ : B.card < 2 ^ ℓ) (u : ℤ) :
    ((X ×ˢ B ×ˢ B).filter (fun t => t.1 + t.2.1 + t.2.2 = u)).card =
      ∑ i ∈ range ℓ, ((X ×ˢ B ×ˢ B).filter
        (fun t => t.1 + t.2.1 + t.2.2 = u ∧ t.2.1 + t.2.2 ∈ level B i)).card := by
  rw [card_eq_sum_card_fiberwise
    (f := fun t => Nat.log 2 (B.addConvolution B (t.2.1 + t.2.2))) (t := range ℓ)]
  · apply sum_congr rfl
    intro i _
    congr 1
    ext t
    simp only [mem_filter, mem_product, level]
    constructor
    · rintro ⟨⟨⟨h1, h2, h3⟩, he⟩, hi⟩
      have hpos := addConvolution_pos_of_mem h2 h3
      have := (Nat.log_eq_iff (Or.inr ⟨by norm_num, hpos.ne'⟩)).mp hi
      exact ⟨⟨h1, h2, h3⟩, he, add_mem_add h2 h3, this⟩
    · rintro ⟨⟨h1, h2, h3⟩, he, _, hlev⟩
      have hpos := addConvolution_pos_of_mem h2 h3
      exact ⟨⟨⟨h1, h2, h3⟩, he⟩, (Nat.log_eq_iff (Or.inr ⟨by norm_num, hpos.ne'⟩)).mpr hlev⟩
  · intro t ht
    simp only [mem_coe, mem_filter, mem_product] at ht
    obtain ⟨⟨_, h2, h3⟩, _⟩ := ht
    have hpos := addConvolution_pos_of_mem h2 h3
    apply mem_range.mpr
    apply Nat.log_lt_of_lt_pow hpos.ne'
    exact lt_of_le_of_lt addConvolution_le_card_left hℓ

/-- On one dyadic level each sum `b + c` has fewer than `2^(i+1)` representations. -/
theorem card_rep3_level_le (X B : Finset ℤ) (i : ℕ) (u : ℤ) :
    ((X ×ˢ B ×ˢ B).filter
        (fun t => t.1 + t.2.1 + t.2.2 = u ∧ t.2.1 + t.2.2 ∈ level B i)).card ≤
      2 ^ (i + 1) * X.addConvolution (level B i) u := by
  have hmaps : ∀ t ∈ (X ×ˢ B ×ˢ B).filter
      (fun t => t.1 + t.2.1 + t.2.2 = u ∧ t.2.1 + t.2.2 ∈ level B i),
      (t.1, t.2.1 + t.2.2) ∈ (X ×ˢ level B i).filter (fun p => p.1 + p.2 = u) := by
    intro t ht
    simp only [mem_filter, mem_product] at ht ⊢
    obtain ⟨⟨h1, _, _⟩, he, hl⟩ := ht
    exact ⟨⟨h1, hl⟩, by rw [← he]; ring⟩
  have h := card_le_mul_card_image_of_maps_to hmaps (2 ^ (i + 1)) ?_
  · exact h
  · intro q hq
    simp only [mem_filter, mem_product] at hq
    obtain ⟨⟨_, hql⟩, _⟩ := hq
    have hlt : B.addConvolution B q.2 < 2 ^ (i + 1) := (mem_filter.mp hql).2.2
    refine le_trans ?_ hlt.le
    apply card_le_card_of_injOn (fun t => (t.2.1, t.2.2))
    · intro t ht
      simp only [mem_coe, mem_filter, mem_product] at ht ⊢
      obtain ⟨⟨⟨_, h2, h3⟩, _⟩, hq'⟩ := ht
      exact ⟨⟨h2, h3⟩, by rw [← hq']⟩
    · intro t ht t' ht' he
      simp only [mem_coe, mem_filter, mem_product] at ht ht'
      simp only [Prod.mk.injEq] at he
      have h1 : t.1 = t'.1 := by
        have := congrArg Prod.fst ht.2
        have := congrArg Prod.fst ht'.2
        simp_all
      ext
      · exact h1
      · exact he.1
      · exact he.2

/-- The sixfold energy is controlled by the energies of the dyadic levels. -/
theorem energy2_le_levels (X B : Finset ℤ) (ℓ : ℕ) (hℓ : B.card < 2 ^ ℓ) :
    energy2 X B ≤ 4 * ℓ * ∑ i ∈ range ℓ, 4 ^ i * X.addEnergy (level B i) := by
  rw [energy2_eq_sum_sq]
  set U := X + B + B
  set H : ℕ → ℤ → ℕ := fun i u => ((X ×ˢ B ×ˢ B).filter
    (fun t => t.1 + t.2.1 + t.2.2 = u ∧ t.2.1 + t.2.2 ∈ level B i)).card
  have hsum : ∀ u, ((X ×ˢ B ×ˢ B).filter (fun t => t.1 + t.2.1 + t.2.2 = u)).card =
      ∑ i ∈ range ℓ, H i u := fun u => card_rep3_eq_sum_levels X B ℓ hℓ u
  have hU : ∀ i, ∑ u ∈ U, X.addConvolution (level B i) u ^ 2 = X.addEnergy (level B i) := by
    intro i
    rw [addEnergy_eq_sum_sq']
    symm
    apply sum_subset
    · intro u hu
      obtain ⟨x, hx, s, hs, rfl⟩ := mem_add.mp hu
      obtain ⟨b, hb, c, hc, rfl⟩ := mem_add.mp (level_subset B i hs)
      rw [← add_assoc]
      exact add_mem_add (add_mem_add hx hb) hc
    · intro u _ hu
      have h0 : X.addConvolution (level B i) u = 0 := addConvolution_eq_zero.mpr hu
      change X.addConvolution (level B i) u ^ 2 = 0
      rw [h0]
      rfl
  calc ∑ u ∈ U, ((X ×ˢ B ×ˢ B).filter (fun t => t.1 + t.2.1 + t.2.2 = u)).card ^ 2
      = ∑ u ∈ U, (∑ i ∈ range ℓ, H i u) ^ 2 := by simp_rw [hsum]
    _ ≤ ∑ u ∈ U, ℓ * ∑ i ∈ range ℓ, H i u ^ 2 := by
        apply sum_le_sum
        intro u _
        have := sq_sum_le_card_mul_sum_sq (s := range ℓ) (f := fun i => H i u)
        simpa using this
    _ ≤ ∑ u ∈ U, ℓ * ∑ i ∈ range ℓ, 4 * (4 ^ i * X.addConvolution (level B i) u ^ 2) := by
        apply sum_le_sum
        intro u _
        apply Nat.mul_le_mul_left
        apply sum_le_sum
        intro i _
        have h := card_rep3_level_le X B i u
        calc H i u ^ 2 ≤ (2 ^ (i + 1) * X.addConvolution (level B i) u) ^ 2 :=
              Nat.pow_le_pow_left h 2
          _ = 4 * (4 ^ i * X.addConvolution (level B i) u ^ 2) := by
              rw [show (4 : ℕ) ^ i = 2 ^ (2 * i) by rw [pow_mul]; norm_num]
              ring
    _ = 4 * ℓ * ∑ i ∈ range ℓ, 4 ^ i * ∑ u ∈ U, X.addConvolution (level B i) u ^ 2 := by
        rw [← mul_sum, sum_comm]
        simp_rw [← mul_sum]
        rw [mul_sum, mul_sum, mul_sum]
        apply sum_congr rfl
        intro i _
        ring
    _ = 4 * ℓ * ∑ i ∈ range ℓ, 4 ^ i * X.addEnergy (level B i) := by simp_rw [hU]


/-- One dyadic level of `B + B` carries a proportional part of the energy against `X`. -/
theorem level_step (X B : Finset ℤ) (hX : X.Nonempty) (hB : B.Nonempty) {K : ℝ} (hK : 0 < K)
    (ℓ : ℕ) (hℓ : B.card < 2 ^ ℓ)
    (hE : (X.card : ℝ) * (B.card : ℝ) ^ 2 ≤ K * (X.addEnergy B : ℝ)) :
    ∃ (ρ : ℕ) (B₁ : Finset ℤ), B₁.Nonempty ∧ B₁ ⊆ B + B ∧ 0 < ρ ∧
      (∀ s ∈ B₁, ρ ≤ B.addConvolution B s) ∧
      (B.card : ℝ) ^ 2 ≤ 2 * ℓ * K * ρ * B₁.card ∧
      (X.card : ℝ) * (B₁.card : ℝ) ^ 2 ≤ 4 * ℓ ^ 2 * K ^ 2 * (X.addEnergy B₁ : ℝ) := by
  have hBpos : 0 < B.card := hB.card_pos
  have hXpos : 0 < X.card := hX.card_pos
  have hℓpos : 0 < ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · rw [h, pow_zero] at hℓ; omega
    · exact h
  have hne : (range ℓ).Nonempty := nonempty_range_iff.mpr hℓpos.ne'
  obtain ⟨i, hi, hmax⟩ := exists_max_image (range ℓ)
    (fun j => 4 ^ j * X.addEnergy (level B j)) hne
  have hsum : ∑ j ∈ range ℓ, 4 ^ j * X.addEnergy (level B j) ≤
      ℓ * (4 ^ i * X.addEnergy (level B i)) := by
    calc _ ≤ ∑ _j ∈ range ℓ, 4 ^ i * X.addEnergy (level B i) := sum_le_sum hmax
      _ = _ := by simp
  have hnat : X.addEnergy B ^ 2 ≤ X.card * (4 * ℓ * (ℓ * (4 ^ i * X.addEnergy (level B i)))) :=
    (addEnergy_sq_le_card_mul_energy2 X B).trans
      (Nat.mul_le_mul_left _ ((energy2_le_levels X B ℓ hℓ).trans (Nat.mul_le_mul_left _ hsum)))
  have hreal : (X.addEnergy B : ℝ) ^ 2 ≤ (X.card : ℝ) * (4 * ℓ * (ℓ * (4 ^ i *
      (X.addEnergy (level B i) : ℝ)))) := by exact_mod_cast hnat
  have hx : (0 : ℝ) < X.card := by exact_mod_cast hXpos
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hBpos
  have hEi_le : (X.addEnergy (level B i) : ℝ) ≤ (X.card : ℝ) * ((level B i).card : ℝ) ^ 2 := by
    exact_mod_cast Submission.Lib.BR3IntegerEnergy.addEnergy_le_card_mul_sq X (level B i)
  have hlow : ∀ s ∈ level B i, 2 ^ i ≤ B.addConvolution B s := fun s hs => (mem_filter.mp hs).2.1
  have hmass0 : ((2 ^ i : ℕ) : ℝ) * ((level B i).card : ℝ) ≤ (B.card : ℝ) ^ 2 := by
    have h1 : ((2 ^ i : ℕ) : ℝ) * ((level B i).card : ℝ) ≤
        ∑ s ∈ level B i, (B.addConvolution B s : ℝ) := by
      rw [show ((2 ^ i : ℕ) : ℝ) * ((level B i).card : ℝ) = ∑ _s ∈ level B i, ((2 ^ i : ℕ) : ℝ)
        by simp [mul_comm]]
      exact sum_le_sum (fun s hs => by exact_mod_cast hlow s hs)
    have h2 : ∑ s ∈ level B i, (B.addConvolution B s : ℝ) ≤
        ∑ s ∈ B + B, (B.addConvolution B s : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (level_subset B i) (fun _ _ _ => by positivity)
    have h3 := Submission.Lib.BR3IntegerEnergy.sum_addConvolution B B
    rw [h3] at h2
    nlinarith [h1, h2]
  generalize hE' : (X.addEnergy B : ℝ) = E at hE hreal
  generalize hEi : (X.addEnergy (level B i) : ℝ) = Ei at hreal hEi_le
  generalize hxdef : (X.card : ℝ) = x at hE hreal hx hEi_le
  generalize hbdef : (B.card : ℝ) = b at hE hb hmass0
  generalize hlvdef : ((level B i).card : ℝ) = lv at hEi_le hmass0
  have hρ4 : (((2 ^ i : ℕ) : ℝ)) ^ 2 = 4 ^ i := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  generalize hρdef : (((2 ^ i : ℕ) : ℝ)) = ρ at hmass0 hρ4
  have hρpos : (0 : ℝ) < ρ := by rw [← hρdef]; positivity
  have hEnn : 0 ≤ E := by rw [← hE']; positivity
  -- |X| |B|^4 ≤ 4 ℓ² K² 4^i E_i
  have hkey : x * b ^ 4 ≤ 4 * ℓ ^ 2 * K ^ 2 * (4 ^ i * Ei) := by
    have h1 : (x * b ^ 2) ^ 2 ≤ (K * E) ^ 2 := pow_le_pow_left₀ (by positivity) hE 2
    have h2 : (K * E) ^ 2 ≤ K ^ 2 * (x * (4 * ℓ * (ℓ * (4 ^ i * Ei)))) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hreal (by positivity)
    have h3 : x * (x * b ^ 4) ≤ x * (4 * ℓ ^ 2 * K ^ 2 * (4 ^ i * Ei)) := by
      nlinarith [h1, h2]
    exact le_of_mul_le_mul_left h3 hx
  have hlvnn : 0 ≤ lv := by rw [← hlvdef]; positivity
  have hsize : b ^ 2 ≤ 2 * ℓ * K * ρ * lv := by
    have h1 : x * b ^ 4 ≤ x * (2 * ℓ * K * ρ * lv) ^ 2 := by
      calc x * b ^ 4 ≤ 4 * ℓ ^ 2 * K ^ 2 * (4 ^ i * Ei) := hkey
        _ ≤ 4 * ℓ ^ 2 * K ^ 2 * (4 ^ i * (x * lv ^ 2)) := by gcongr
        _ = x * (2 * ℓ * K * ρ * lv) ^ 2 := by rw [← hρ4]; ring
    have h2 : (b ^ 2) ^ 2 ≤ (2 * ℓ * K * ρ * lv) ^ 2 := by
      have := le_of_mul_le_mul_left h1 hx
      nlinarith [this]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2
  have hlvpos : 0 < lv := by
    by_contra hcon
    have hle : lv ≤ 0 := not_lt.mp hcon
    have : 2 * ℓ * K * ρ * lv ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    nlinarith [sq_pos_of_pos hb]
  have hcardpos : 0 < (level B i).card := by
    have : (0 : ℝ) < ((level B i).card : ℝ) := by rw [hlvdef]; exact hlvpos
    exact_mod_cast this
  have hnonempty : (level B i).Nonempty := card_pos.mp hcardpos
  refine ⟨2 ^ i, level B i, hnonempty, level_subset B i, by positivity, hlow, ?_, ?_⟩
  · rw [hlvdef, hρdef]; exact hsize
  · -- energy of the level
    have h1 : x * lv ^ 2 * ρ ^ 2 ≤ x * b ^ 4 := by
      have : (ρ * lv) ^ 2 ≤ (b ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hmass0 2
      nlinarith [this]
    have h2 : x * lv ^ 2 * ρ ^ 2 ≤ 4 * ℓ ^ 2 * K ^ 2 * Ei * ρ ^ 2 := by
      calc _ ≤ x * b ^ 4 := h1
        _ ≤ 4 * ℓ ^ 2 * K ^ 2 * (4 ^ i * Ei) := hkey
        _ = 4 * ℓ ^ 2 * K ^ 2 * Ei * ρ ^ 2 := by rw [hρ4]; ring
    rw [hlvdef, hEi]
    exact le_of_mul_le_mul_right h2 (by positivity)

end Submission.Obl.br3_asymmetric_energy_small_sum
