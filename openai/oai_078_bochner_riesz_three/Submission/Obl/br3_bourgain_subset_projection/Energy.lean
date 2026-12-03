import Mathlib
import Submission.Obl.br3_bourgain_subset_projection.Defs

/-!
# Projection energy and strip bounds

For a nonconcentrated planar set `P` and a nonconcentrated slope set `S`, the average over
`θ ∈ S` of the number of pairs of `P` whose `θ`-projections are `ρ`-close is at most
`5 δ^(-h) ρ^(k/2) |P|^2` (split the pairs at distance `√ρ`; no logarithm).  Hence most slopes
have strip bounds at every width.
-/

namespace Submission.Obl.br3_bourgain_subset_projection

open Finset

/-- Number of ordered pairs of `P` whose `θ`-projections are within `ρ`. -/
noncomputable def energy (P : Finset E2) (θ ρ : ℝ) : ℕ :=
  ((P ×ˢ P).filter (fun p => |proj θ p.1 - proj θ p.2| ≤ ρ)).card

lemma sqrt_quarter : Real.sqrt (1 / 4) = 1 / 2 := by
  rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- For points at distance more than `√ρ`, few slopes of a nonconcentrated set make their
projections `ρ`-close. -/
lemma slope_count_le {δ h k ρ : ℝ} {S : Finset ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk0 : 0 < k)
    (hk1 : k ≤ 1) (hh : 0 ≤ h)
    (hS01 : ∀ θ ∈ S, θ ∈ Set.Icc (0 : ℝ) 1)
    (hSF : ∀ x r : ℝ, δ ≤ r → r ≤ 1 →
      ((S.filter (fun y => |y - x| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ k * S.card)
    {x y : E2} (hx : x 0 ∈ Set.Icc (0 : ℝ) 1) (hy : y 0 ∈ Set.Icc (0 : ℝ) 1)
    (hρ : δ ≤ ρ) (hρ1 : ρ ≤ 1) (hxy : Real.sqrt ρ < dist x y) :
    ((S.filter (fun θ => |proj θ x - proj θ y| ≤ ρ)).card : ℝ) ≤
      4 * δ ^ (-h) * ρ ^ (k / 2) * S.card := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le hδ hρ
  have hδh : 1 ≤ δ ^ (-h) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hN : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hcardle : ((S.filter (fun θ => |proj θ x - proj θ y| ≤ ρ)).card : ℝ) ≤ S.card := by
    exact_mod_cast card_filter_le _ _
  have hρk : Real.sqrt ρ ≤ ρ ^ (k / 2) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 (by linarith)
  have hsqrtpos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ0
  by_cases hbig : 1 / 4 < ρ
  · have h1 : (1 : ℝ) / 2 < Real.sqrt ρ := by
      rw [← sqrt_quarter]
      exact Real.sqrt_lt_sqrt (by norm_num) hbig
    have h2 : 1 ≤ 4 * δ ^ (-h) * ρ ^ (k / 2) := by nlinarith
    calc ((S.filter (fun θ => |proj θ x - proj θ y| ≤ ρ)).card : ℝ) ≤ S.card := hcardle
      _ = 1 * S.card := by ring
      _ ≤ 4 * δ ^ (-h) * ρ ^ (k / 2) * S.card := by gcongr
  · push Not at hbig
    set u := x 0 - y 0 with hu_def
    set v := x 1 - y 1 with hv_def
    have hdiff : ∀ θ, proj θ x - proj θ y = v - θ * u := fun θ => proj_sub θ x y
    rcases (S.filter (fun θ => |proj θ x - proj θ y| ≤ ρ)).eq_empty_or_nonempty with he | ⟨θ₀, hθ₀⟩
    · rw [he]; simp only [card_empty, Nat.cast_zero]; positivity
    rw [mem_filter] at hθ₀
    obtain ⟨hθ₀S, hθ₀ρ⟩ := hθ₀
    rw [hdiff] at hθ₀ρ
    have hθ₀01 := hS01 θ₀ hθ₀S
    have hu1 : |u| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hv : |v| ≤ ρ + |u| := by
      have h3 : |v| ≤ |v - θ₀ * u| + |θ₀ * u| := by
        calc |v| = |(v - θ₀ * u) + θ₀ * u| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      rw [abs_mul, abs_of_nonneg hθ₀01.1] at h3
      nlinarith [abs_nonneg u, hθ₀01.2]
    have hdist : dist x y ≤ |u| + |v| := dist_le_abs_add_abs x y
    have hsq : 2 * ρ ≤ Real.sqrt ρ := by
      have hs : Real.sqrt ρ ≤ 1 / 2 := by
        rw [← sqrt_quarter]; exact Real.sqrt_le_sqrt hbig
      have := Real.mul_self_sqrt hρ0.le
      nlinarith [Real.sqrt_nonneg ρ]
    have hu : Real.sqrt ρ / 4 < |u| := by linarith
    have hupos : 0 < |u| := by linarith
    have hu0 : u ≠ 0 := abs_pos.mp hupos
    set r := ρ / |u| with hr_def
    have hsub : S.filter (fun θ => |proj θ x - proj θ y| ≤ ρ) ⊆
        S.filter (fun θ => |θ - v / u| ≤ r) := by
      intro θ hθ
      rw [mem_filter] at hθ ⊢
      refine ⟨hθ.1, ?_⟩
      have h4 := hθ.2
      rw [hdiff] at h4
      have : θ - v / u = -(v - θ * u) / u := by field_simp; ring
      rw [this, abs_div, abs_neg]
      exact div_le_div_of_nonneg_right h4 (abs_nonneg u)
    have hr_lt : r < 4 * Real.sqrt ρ := by
      rw [hr_def, div_lt_iff₀ hupos]
      have hss := Real.mul_self_sqrt hρ0.le
      nlinarith [mul_lt_mul_of_pos_left hu hsqrtpos]
    have hr_ge : δ ≤ r := by
      rw [hr_def, le_div_iff₀ hupos]; nlinarith
    have h4k : (4 * Real.sqrt ρ) ^ k ≤ 4 * ρ ^ (k / 2) := by
      rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)]
      have h5 : Real.sqrt ρ ^ k = ρ ^ (k / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hρ0.le]; ring_nf
      rw [h5]
      have h6 : (4 : ℝ) ^ k ≤ 4 := by
        calc (4 : ℝ) ^ k ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk1
          _ = 4 := Real.rpow_one 4
      nlinarith [Real.rpow_nonneg hρ0.le (k / 2)]
    have hr0 : 0 ≤ r := by positivity
    have hrk : r ^ k ≤ 4 * ρ ^ (k / 2) :=
      (Real.rpow_le_rpow hr0 hr_lt.le hk0.le).trans h4k
    calc ((S.filter (fun θ => |proj θ x - proj θ y| ≤ ρ)).card : ℝ)
        ≤ ((S.filter (fun θ => |θ - v / u| ≤ r)).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ δ ^ (-h) * r ^ k * S.card := by
          by_cases hr1 : r ≤ 1
          · exact hSF (v / u) r hr_ge hr1
          · push Not at hr1
            have h7 : 1 ≤ r ^ k := Real.one_le_rpow hr1.le hk0.le
            have h8 : 1 ≤ δ ^ (-h) * r ^ k := by nlinarith
            calc ((S.filter (fun θ => |θ - v / u| ≤ r)).card : ℝ) ≤ S.card := by
                  exact_mod_cast card_filter_le _ _
              _ = 1 * S.card := by ring
              _ ≤ δ ^ (-h) * r ^ k * S.card := by gcongr
      _ ≤ δ ^ (-h) * (4 * ρ ^ (k / 2)) * S.card := by gcongr
      _ = 4 * δ ^ (-h) * ρ ^ (k / 2) * S.card := by ring

lemma sum_energy_eq (P : Finset E2) (S : Finset ℝ) (ρ : ℝ) :
    (∑ θ ∈ S, energy P θ ρ) =
      ∑ x ∈ P, ∑ y ∈ P, (S.filter (fun θ => |proj θ x - proj θ y| ≤ ρ)).card := by
  simp only [energy, card_filter]
  rw [Finset.sum_comm, Finset.sum_product]

/-- The energy bound, averaged over the slopes. -/
lemma sum_energy_le {δ h k ρ : ℝ} {P : Finset E2} {S : Finset ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hk0 : 0 < k) (hk1 : k ≤ 1) (hh : 0 ≤ h)
    (hP01 : ∀ x ∈ P, x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1)
    (hPF : ∀ (z : E2) (r : ℝ), δ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ k * P.card)
    (hS01 : ∀ θ ∈ S, θ ∈ Set.Icc (0 : ℝ) 1)
    (hSF : ∀ x r : ℝ, δ ≤ r → r ≤ 1 →
      ((S.filter (fun y => |y - x| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ k * S.card)
    (hρ : δ ≤ ρ) (hρ1 : ρ ≤ 1) :
    (∑ θ ∈ S, (energy P θ ρ : ℝ)) ≤ 5 * δ ^ (-h) * ρ ^ (k / 2) * (P.card : ℝ) ^ 2 * S.card := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le hδ hρ
  have hsum := sum_energy_eq P S ρ
  rw [← Nat.cast_sum, hsum]
  push_cast
  have hsρ : δ ≤ Real.sqrt ρ := by
    calc δ ≤ ρ := hρ
      _ ≤ Real.sqrt ρ := by
        rw [Real.sqrt_eq_rpow]
        calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
          _ ≤ ρ ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 (by norm_num)
  have hsρ1 : Real.sqrt ρ ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hρ1
  have hsqk : Real.sqrt ρ ^ k = ρ ^ (k / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hρ0.le]; ring_nf
  have hx : ∀ x ∈ P, (∑ y ∈ P, ((S.filter (fun θ => |proj θ x - proj θ y| ≤ ρ)).card : ℝ)) ≤
      5 * δ ^ (-h) * ρ ^ (k / 2) * P.card * S.card := by
    intro x hxP
    rw [← Finset.sum_filter_add_sum_filter_not P (fun y => dist y x ≤ Real.sqrt ρ)]
    have h1 : (∑ y ∈ P.filter (fun y => dist y x ≤ Real.sqrt ρ),
        ((S.filter (fun θ => |proj θ x - proj θ y| ≤ ρ)).card : ℝ)) ≤
        δ ^ (-h) * ρ ^ (k / 2) * P.card * S.card := by
      calc (∑ y ∈ P.filter (fun y => dist y x ≤ Real.sqrt ρ),
            ((S.filter (fun θ => |proj θ x - proj θ y| ≤ ρ)).card : ℝ))
          ≤ ∑ y ∈ P.filter (fun y => dist y x ≤ Real.sqrt ρ), (S.card : ℝ) := by
            apply sum_le_sum; intro y _; exact_mod_cast card_filter_le _ _
        _ = ((P.filter (fun y => dist y x ≤ Real.sqrt ρ)).card : ℝ) * S.card := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (δ ^ (-h) * Real.sqrt ρ ^ k * P.card) * S.card := by
            gcongr; exact hPF x (Real.sqrt ρ) hsρ hsρ1
        _ = δ ^ (-h) * ρ ^ (k / 2) * P.card * S.card := by rw [hsqk]
    have h2 : (∑ y ∈ P.filter (fun y => ¬ dist y x ≤ Real.sqrt ρ),
        ((S.filter (fun θ => |proj θ x - proj θ y| ≤ ρ)).card : ℝ)) ≤
        4 * δ ^ (-h) * ρ ^ (k / 2) * P.card * S.card := by
      calc (∑ y ∈ P.filter (fun y => ¬ dist y x ≤ Real.sqrt ρ),
            ((S.filter (fun θ => |proj θ x - proj θ y| ≤ ρ)).card : ℝ))
          ≤ ∑ y ∈ P.filter (fun y => ¬ dist y x ≤ Real.sqrt ρ),
              4 * δ ^ (-h) * ρ ^ (k / 2) * S.card := by
            apply sum_le_sum; intro y hy
            rw [mem_filter] at hy
            have hxy : Real.sqrt ρ < dist x y := by rw [dist_comm]; push Not at hy; exact hy.2
            exact slope_count_le hδ hδ1 hk0 hk1 hh hS01 hSF (hP01 x hxP).1 (hP01 y hy.1).1 hρ hρ1
              hxy
        _ = ((P.filter (fun y => ¬ dist y x ≤ Real.sqrt ρ)).card : ℝ) *
              (4 * δ ^ (-h) * ρ ^ (k / 2) * S.card) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (P.card : ℝ) * (4 * δ ^ (-h) * ρ ^ (k / 2) * S.card) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast card_filter_le _ _
        _ = 4 * δ ^ (-h) * ρ ^ (k / 2) * P.card * S.card := by ring
    linarith
  calc (∑ x ∈ P, ∑ y ∈ P, ((S.filter (fun θ => |proj θ x - proj θ y| ≤ ρ)).card : ℝ))
      ≤ ∑ x ∈ P, 5 * δ ^ (-h) * ρ ^ (k / 2) * P.card * S.card := sum_le_sum hx
    _ = 5 * δ ^ (-h) * ρ ^ (k / 2) * (P.card : ℝ) ^ 2 * S.card := by
        rw [sum_const, nsmul_eq_mul]; ring

/-- The pairs inside one strip are counted by the energy. -/
lemma strip_sq_le_energy (P : Finset E2) (θ c ℓ : ℝ) :
    ((P.filter (fun x => c ≤ proj θ x ∧ proj θ x ≤ c + ℓ)).card) ^ 2 ≤ energy P θ ℓ := by
  set F := P.filter (fun x => c ≤ proj θ x ∧ proj θ x ≤ c + ℓ) with hF
  rw [sq, ← card_product]
  apply card_le_card
  intro p hp
  rw [mem_product] at hp
  rw [mem_filter, mem_product]
  have h1 := (mem_filter.mp hp.1)
  have h2 := (mem_filter.mp hp.2)
  refine ⟨⟨h1.1, h2.1⟩, ?_⟩
  rw [abs_le]; constructor <;> linarith [h1.2.1, h1.2.2, h2.2.1, h2.2.2]

/-- A width in `[δ, 1]` lies between two consecutive scales `δ^(j/n)`. -/
lemma exists_scale {δ ℓ : ℝ} (n : ℕ) (hn : 0 < n) (hδ : 0 < δ) (hδ1 : δ < 1) (hℓ : δ ≤ ℓ)
    (hℓ1 : ℓ ≤ 1) :
    ∃ j ∈ range (n + 1), ℓ ≤ δ ^ ((j : ℝ) / n) ∧ δ ^ ((j : ℝ) / n) ≤ ℓ * δ ^ (-(1 : ℝ) / n) := by
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le hδ hℓ
  set s := Real.logb δ ℓ with hs
  have hs0 : 0 ≤ s := by
    rw [hs, ← Real.logb_one (b := δ)]
    exact (Real.logb_le_logb_of_base_lt_one hδ hδ1 (by norm_num) hℓ0).mpr hℓ1
  have hs1 : s ≤ 1 := by
    rw [hs, ← Real.logb_self_eq_one_iff.mpr ⟨hδ.ne', hδ1.ne, by linarith⟩]
    exact (Real.logb_le_logb_of_base_lt_one hδ hδ1 hℓ0 hδ).mpr hℓ
  have hδs : δ ^ s = ℓ := Real.rpow_logb hδ hδ1.ne hℓ0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨⌊(n : ℝ) * s⌋₊, ?_, ?_, ?_⟩
  · rw [mem_range, Nat.lt_succ_iff]
    have : ⌊(n : ℝ) * s⌋₊ ≤ ⌊(n : ℝ)⌋₊ := Nat.floor_le_floor (by nlinarith)
    simpa using this
  · rw [← hδs]
    apply Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le
    rw [div_le_iff₀ hn']
    have := Nat.floor_le (show 0 ≤ (n : ℝ) * s by positivity)
    linarith
  · rw [← hδs, ← Real.rpow_add hδ]
    apply Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le
    have h1 := Nat.lt_floor_add_one ((n : ℝ) * s)
    rw [neg_div, ← sub_eq_add_neg, sub_le_iff_le_add, ← add_div, le_div_iff₀ hn']
    linarith

lemma energy_mono (P : Finset E2) (θ : ℝ) {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    energy P θ ρ ≤ energy P θ ρ' := by
  apply card_le_card
  intro p hp
  rw [mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.trans h⟩

/-- Strips in the direction of `θ` are thin at every width in `[δ, 1]`. -/
def StripGood (P : Finset E2) (δ e k M θ : ℝ) : Prop :=
  ∀ c ℓ : ℝ, δ ≤ ℓ → ℓ ≤ 1 →
    ((P.filter (fun x => c ≤ proj θ x ∧ proj θ x ≤ c + ℓ)).card : ℝ) ≤
      3 * δ ^ (-(3 * e)) * ℓ ^ (k / 4) * M

lemma stripGood_of_energy {δ e k M θ : ℝ} {P : Finset E2} (n : ℕ) (hn : 0 < n)
    (hne : 1 / (n : ℝ) ≤ e) (hδ : 0 < δ) (hδ1 : δ < 1) (hk0 : 0 < k) (hk1 : k ≤ 1) (hM : 0 ≤ M)
    (hE : ∀ j ∈ range (n + 1), (energy P θ (δ ^ ((j : ℝ) / n)) : ℝ) ≤
      5 * δ ^ (-(5 * e)) * (δ ^ ((j : ℝ) / n)) ^ (k / 2) * M ^ 2) :
    StripGood P δ e k M θ := by
  intro c ℓ hℓ hℓ1
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le hδ hℓ
  obtain ⟨j, hj, hℓj, hjℓ⟩ := exists_scale n hn hδ hδ1 hℓ hℓ1
  set ρ := δ ^ ((j : ℝ) / n) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hδ.le _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he0 : 0 ≤ e := le_trans (by positivity) hne
  have h1 : (((P.filter (fun x => c ≤ proj θ x ∧ proj θ x ≤ c + ℓ)).card : ℝ)) ^ 2 ≤
      energy P θ ρ := by
    have := (strip_sq_le_energy P θ c ℓ).trans (energy_mono P θ hℓj)
    exact_mod_cast this
  have h2 : ρ ^ (k / 2) ≤ ℓ ^ (k / 2) * δ ^ (-(e / 2)) := by
    calc ρ ^ (k / 2) ≤ (ℓ * δ ^ (-(1 : ℝ) / n)) ^ (k / 2) :=
          Real.rpow_le_rpow hρ0 hjℓ (by linarith)
      _ = ℓ ^ (k / 2) * δ ^ (-(1 : ℝ) / n * (k / 2)) := by
          rw [Real.mul_rpow hℓ0.le (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le]
      _ ≤ ℓ ^ (k / 2) * δ ^ (-(e / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hℓ0.le _)
          apply Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le
          have h5 : (1 : ℝ) / n * (k / 2) ≤ e / 2 := by
            have h6 : (0 : ℝ) ≤ 1 / n := by positivity
            nlinarith
          have h7 : -(1 : ℝ) / n * (k / 2) = -((1 : ℝ) / n * (k / 2)) := by ring
          linarith
  have hsq1 : (δ ^ (-(3 * e))) ^ 2 = δ ^ (-(6 * e)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; congr 1; push_cast; ring
  have hsq2 : (ℓ ^ (k / 4)) ^ 2 = ℓ ^ (k / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]; congr 1; push_cast; ring
  have h3 : (energy P θ ρ : ℝ) ≤ (3 * δ ^ (-(3 * e)) * ℓ ^ (k / 4) * M) ^ 2 := by
    calc (energy P θ ρ : ℝ) ≤ 5 * δ ^ (-(5 * e)) * ρ ^ (k / 2) * M ^ 2 := hE j hj
      _ ≤ 5 * δ ^ (-(5 * e)) * (ℓ ^ (k / 2) * δ ^ (-(e / 2))) * M ^ 2 := by gcongr
      _ ≤ 9 * δ ^ (-(6 * e)) * ℓ ^ (k / 2) * M ^ 2 := by
          have h8 : δ ^ (-(5 * e)) * δ ^ (-(e / 2)) ≤ δ ^ (-(6 * e)) := by
            rw [← Real.rpow_add hδ]
            exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
          have hpos : 0 ≤ ℓ ^ (k / 2) * M ^ 2 := by positivity
          have h9 : 0 ≤ δ ^ (-(5 * e)) * δ ^ (-(e / 2)) := by positivity
          calc 5 * δ ^ (-(5 * e)) * (ℓ ^ (k / 2) * δ ^ (-(e / 2))) * M ^ 2
              = 5 * (δ ^ (-(5 * e)) * δ ^ (-(e / 2))) * (ℓ ^ (k / 2) * M ^ 2) := by ring
            _ ≤ 9 * δ ^ (-(6 * e)) * (ℓ ^ (k / 2) * M ^ 2) := by gcongr; norm_num
            _ = 9 * δ ^ (-(6 * e)) * ℓ ^ (k / 2) * M ^ 2 := by ring
      _ = (3 * δ ^ (-(3 * e)) * ℓ ^ (k / 4) * M) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, hsq1, hsq2]; ring
  have h4 := h1.trans h3
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h4

open Classical in
/-- Few slopes fail the strip bounds. -/
lemma card_not_stripGood_le {δ e k M : ℝ} {P : Finset E2} {S : Finset ℝ} (n : ℕ) (hn : 0 < n)
    (hne : 1 / (n : ℝ) ≤ e) (hδ : 0 < δ) (hδ1 : δ < 1) (hk0 : 0 < k) (hk1 : k ≤ 1) (hM : 0 < M)
    (hsum : ∀ ρ, δ ≤ ρ → ρ ≤ 1 →
      (∑ θ ∈ S, (energy P θ ρ : ℝ)) ≤ 5 * δ ^ (-e) * ρ ^ (k / 2) * M ^ 2 * S.card) :
    ((S.filter (fun θ => ¬ StripGood P δ e k M θ)).card : ℝ) ≤ (n + 1) * δ ^ (4 * e) * S.card := by
  set ρ : ℕ → ℝ := fun j => δ ^ ((j : ℝ) / n) with hρ
  set Bad : ℕ → Finset ℝ := fun j =>
    S.filter (fun θ => 5 * δ ^ (-(5 * e)) * (ρ j) ^ (k / 2) * M ^ 2 < energy P θ (ρ j)) with hBad_def
  have hsub : S.filter (fun θ => ¬ StripGood P δ e k M θ) ⊆ (range (n + 1)).biUnion Bad := by
    intro θ hθ
    rw [mem_filter] at hθ
    rw [mem_biUnion]
    by_contra hcon
    push Not at hcon
    apply hθ.2
    apply stripGood_of_energy n hn hne hδ hδ1 hk0 hk1 hM.le
    intro j hj
    have := hcon j hj
    simp only [Bad, mem_filter, not_and, not_lt] at this
    exact this hθ.1
  have hBad : ∀ j ∈ range (n + 1), ((Bad j).card : ℝ) ≤ δ ^ (4 * e) * S.card := by
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hρ1 : ρ j ≤ 1 := Real.rpow_le_one hδ.le hδ1.le (by positivity)
    have hρδ : δ ≤ ρ j := by
      calc δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
        _ ≤ δ ^ ((j : ℝ) / n) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le
            (by rw [div_le_one hn']; exact_mod_cast hj')
    have hρpos : 0 < ρ j := Real.rpow_pos_of_pos hδ _
    have hK : 0 < 5 * δ ^ (-(5 * e)) * (ρ j) ^ (k / 2) * M ^ 2 := by positivity
    have hmark : ((Bad j).card : ℝ) * (5 * δ ^ (-(5 * e)) * (ρ j) ^ (k / 2) * M ^ 2) ≤
        ∑ θ ∈ S, (energy P θ (ρ j) : ℝ) := by
      calc ((Bad j).card : ℝ) * (5 * δ ^ (-(5 * e)) * (ρ j) ^ (k / 2) * M ^ 2)
          = ∑ θ ∈ Bad j, (5 * δ ^ (-(5 * e)) * (ρ j) ^ (k / 2) * M ^ 2) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ θ ∈ Bad j, (energy P θ (ρ j) : ℝ) := by
            apply sum_le_sum; intro θ hθ; simp only [Bad, mem_filter] at hθ; exact hθ.2.le
        _ ≤ ∑ θ ∈ S, (energy P θ (ρ j) : ℝ) := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _); intros; positivity
    have h1 := hmark.trans (hsum (ρ j) hρδ hρ1)
    have hsplit : δ ^ (-e) = δ ^ (4 * e) * δ ^ (-(5 * e)) := by
      rw [← Real.rpow_add hδ]; ring_nf
    rw [hsplit] at h1
    have h2 : ((Bad j).card : ℝ) * (5 * δ ^ (-(5 * e)) * (ρ j) ^ (k / 2) * M ^ 2) ≤
        (δ ^ (4 * e) * S.card) * (5 * δ ^ (-(5 * e)) * (ρ j) ^ (k / 2) * M ^ 2) := by
      calc _ ≤ _ := h1
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 hK
  calc ((S.filter (fun θ => ¬ StripGood P δ e k M θ)).card : ℝ)
      ≤ (((range (n + 1)).biUnion Bad).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ j ∈ range (n + 1), ((Bad j).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ j ∈ range (n + 1), δ ^ (4 * e) * S.card := sum_le_sum hBad
    _ = (n + 1) * δ ^ (4 * e) * S.card := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

end Submission.Obl.br3_bourgain_subset_projection
