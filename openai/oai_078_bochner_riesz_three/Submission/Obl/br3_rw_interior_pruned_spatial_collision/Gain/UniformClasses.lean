import Mathlib
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/UniformClasses.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0620; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).

/-!
# Heaviest dyadic classes of uniform size

Own code (x0620). A purely finite selection used to turn the retained coarse-cell laws
into coarse fibres of one common size.

Each cell `c` carries positive integer weights `wt c τ` on a finite set `occ c` of labels
(for the spread-bush step: the retained incidences of the cell in each line cell).

* `exists_heavy_level`: some dyadic level `Nat.log 2 wt = i` carries at least `1 / L` of
  the total weight, when all weights are `< 2^L`.
* `exists_uniform_classes`: choosing that level in every cell and then the most populated
  dyadic size of these classes, one gets cells `sel` (carrying at least `1 / S` of the
  population) and subsets `K c` of the classes of ONE common size `μ`, such that for every
  set of labels `A`,
  `#(K c ∩ A) * total c ≤ 4 L μ * (weight of A)`.
  This transfers any upper bound for the weight of `A` (relative to the total weight of the
  cell) to the counting measure of `K c` (relative to `μ`).
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain

open Finset

/-- A dyadic level carrying a `1 / L` share of positive integer weights `< 2^L`. -/
theorem exists_heavy_level {T : Type*} (occ : Finset T) (w : T → ℕ) {L : ℕ} (hL0 : 0 < L)
    (hw : ∀ τ ∈ occ, 0 < w τ) (hL : ∀ τ ∈ occ, w τ < 2 ^ L) :
    ∃ i < L, (∑ τ ∈ occ, (w τ : ℝ)) ≤
      (L : ℝ) * ∑ τ ∈ occ.filter (fun τ => Nat.log 2 (w τ) = i), (w τ : ℝ) := by
  classical
  have hmaps : ∀ τ ∈ occ, Nat.log 2 (w τ) ∈ range L := by
    intro τ hτ
    exact mem_range.mpr (Nat.log_lt_of_lt_pow (hw τ hτ).ne' (hL τ hτ))
  have hsum : ∑ τ ∈ occ, (w τ : ℝ) =
      ∑ i ∈ range L, ∑ τ ∈ occ.filter (fun τ => Nat.log 2 (w τ) = i), (w τ : ℝ) :=
    (sum_fiberwise_of_maps_to hmaps _).symm
  obtain ⟨i, hi, hmax⟩ := exists_max_image (range L)
    (fun i => ∑ τ ∈ occ.filter (fun τ => Nat.log 2 (w τ) = i), (w τ : ℝ))
    ⟨0, mem_range.mpr hL0⟩
  refine ⟨i, mem_range.mp hi, ?_⟩
  rw [hsum]
  calc ∑ j ∈ range L, ∑ τ ∈ occ.filter (fun τ => Nat.log 2 (w τ) = j), (w τ : ℝ)
      ≤ ∑ _j ∈ range L, ∑ τ ∈ occ.filter (fun τ => Nat.log 2 (w τ) = i), (w τ : ℝ) :=
        sum_le_sum (fun j hj => hmax j hj)
    _ = (L : ℝ) * ∑ τ ∈ occ.filter (fun τ => Nat.log 2 (w τ) = i), (w τ : ℝ) := by
        rw [sum_const, card_range, nsmul_eq_mul]

/-- Counting a dyadic class against its weights (lower end of the level). -/
theorem class_card_mul_le {T : Type*} [DecidableEq T] (Cl A : Finset T) (w : T → ℕ) (i : ℕ)
    (hCl : ∀ τ ∈ Cl, Nat.log 2 (w τ) = i) (hpos : ∀ τ ∈ Cl, 0 < w τ) :
    ((Cl ∩ A).card : ℝ) * 2 ^ i ≤ ∑ τ ∈ Cl ∩ A, (w τ : ℝ) := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro τ hτ
  have hτCl := (mem_inter.mp hτ).1
  have h := Nat.pow_log_le_self 2 (hpos τ hτCl).ne'
  rw [hCl τ hτCl] at h
  exact_mod_cast h

/-- The mass of a dyadic class (upper end of the level). -/
theorem class_sum_le {T : Type*} (Cl : Finset T) (w : T → ℕ) (i : ℕ)
    (hCl : ∀ τ ∈ Cl, Nat.log 2 (w τ) = i) :
    ∑ τ ∈ Cl, (w τ : ℝ) ≤ (Cl.card : ℝ) * 2 ^ (i + 1) := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro τ hτ
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (w τ)
  rw [hCl τ hτ] at h
  exact_mod_cast h.le

/-- **Heaviest dyadic classes of one common size.** -/
theorem exists_uniform_classes {C T : Type*} [DecidableEq C] [DecidableEq T]
    (cells : Finset C) (pop : C → ℝ)
    (occ : C → Finset T) (wt : C → T → ℕ)
    {L S : ℕ} (hL : 0 < L) (hS0 : 0 < S)
    (hwt : ∀ c ∈ cells, ∀ τ ∈ occ c, 0 < wt c τ)
    (hwL : ∀ c ∈ cells, ∀ τ ∈ occ c, wt c τ < 2 ^ L)
    (hocc : ∀ c ∈ cells, (occ c).Nonempty)
    (hS : ∀ c ∈ cells, (occ c).card < 2 ^ S) :
    ∃ (sel : Finset C) (K : C → Finset T) (μ : ℕ),
      sel ⊆ cells ∧ 0 < μ ∧
      (∑ c ∈ cells, pop c) ≤ (S : ℝ) * ∑ c ∈ sel, pop c ∧
      ∀ c ∈ sel, K c ⊆ occ c ∧ (K c).card = μ ∧
        ∀ A : Finset T, ((K c ∩ A).card : ℝ) * ∑ τ ∈ occ c, (wt c τ : ℝ) ≤
          4 * L * μ * ∑ τ ∈ occ c ∩ A, (wt c τ : ℝ) := by
  classical
  -- the heaviest level in every cell
  have hlev : ∀ c ∈ cells, ∃ i < L, (∑ τ ∈ occ c, (wt c τ : ℝ)) ≤
      (L : ℝ) * ∑ τ ∈ (occ c).filter (fun τ => Nat.log 2 (wt c τ) = i), (wt c τ : ℝ) :=
    fun c hc => exists_heavy_level (occ c) (wt c) hL (hwt c hc) (hwL c hc)
  choose! lev _hlevL hlevmass using hlev
  set Cl : C → Finset T := fun c => (occ c).filter (fun τ => Nat.log 2 (wt c τ) = lev c)
    with hCl
  have hClocc : ∀ c, Cl c ⊆ occ c := fun c => filter_subset _ _
  have hCllev : ∀ c, ∀ τ ∈ Cl c, Nat.log 2 (wt c τ) = lev c :=
    fun c τ hτ => (mem_filter.mp hτ).2
  -- every class is nonempty: it carries a positive share of a positive total
  have hClne : ∀ c ∈ cells, (Cl c).Nonempty := by
    intro c hc
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have h1 := hlevmass c hc
    rw [show (occ c).filter (fun τ => Nat.log 2 (wt c τ) = lev c) = Cl c from rfl, hne,
      sum_empty, mul_zero] at h1
    obtain ⟨τ, hτ⟩ := hocc c hc
    have h2 : (0 : ℝ) < ∑ τ ∈ occ c, (wt c τ : ℝ) :=
      sum_pos (fun τ hτ => Nat.cast_pos.mpr (hwt c hc τ hτ)) ⟨τ, hτ⟩
    linarith
  -- the most populated dyadic size of the classes
  have hsizeS : ∀ c ∈ cells, Nat.log 2 (Cl c).card ∈ range S := by
    intro c hc
    apply mem_range.mpr
    apply Nat.log_lt_of_lt_pow (hClne c hc).card_pos.ne'
    exact lt_of_le_of_lt (card_le_card (hClocc c)) (hS c hc)
  obtain ⟨j, -, hjmax⟩ := exists_max_image (range S)
    (fun j => ∑ c ∈ cells.filter (fun c => Nat.log 2 (Cl c).card = j), pop c)
    ⟨0, mem_range.mpr hS0⟩
  set sel := cells.filter (fun c => Nat.log 2 (Cl c).card = j) with hsel
  have hpopsum : (∑ c ∈ cells, pop c) ≤ (S : ℝ) * ∑ c ∈ sel, pop c := by
    rw [← sum_fiberwise_of_maps_to hsizeS]
    calc ∑ i ∈ range S, ∑ c ∈ cells.filter (fun c => Nat.log 2 (Cl c).card = i), pop c
        ≤ ∑ _i ∈ range S, ∑ c ∈ sel, pop c := sum_le_sum (fun i hi => hjmax i hi)
      _ = (S : ℝ) * ∑ c ∈ sel, pop c := by rw [sum_const, card_range, nsmul_eq_mul]
  -- trim every selected class to exactly `2^j` labels
  have htrim : ∀ c ∈ sel, ∃ K ⊆ Cl c, K.card = 2 ^ j := by
    intro c hc
    obtain ⟨hcc, hcj⟩ := mem_filter.mp hc
    have hle : 2 ^ j ≤ (Cl c).card := by
      rw [← hcj]
      exact Nat.pow_log_le_self 2 (hClne c hcc).card_pos.ne'
    exact exists_subset_card_eq hle
  choose! K hKCl hKcard using htrim
  refine ⟨sel, K, 2 ^ j, filter_subset _ _, by positivity, hpopsum, ?_⟩
  intro c hc
  obtain ⟨hcc, hcj⟩ := mem_filter.mp hc
  refine ⟨(hKCl c hc).trans (hClocc c), hKcard c hc, ?_⟩
  intro A
  -- `total ≤ L * classMass ≤ L * |Cl| * 2^(lev+1) < L * 2^(j+1) * 2^(lev+1)`
  have htotal : (∑ τ ∈ occ c, (wt c τ : ℝ)) ≤ 4 * L * (2 ^ j : ℕ) * 2 ^ lev c := by
    have h1 := hlevmass c hcc
    have h2 := class_sum_le (Cl c) (wt c) (lev c) (hCllev c)
    have h3 : ((Cl c).card : ℝ) ≤ 2 * 2 ^ j := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Cl c).card
      rw [hcj] at this
      have : (Cl c).card ≤ 2 * 2 ^ j := by rw [pow_succ] at this; omega
      exact_mod_cast this
    have hLr : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hlv : (0 : ℝ) < 2 ^ lev c := by positivity
    calc (∑ τ ∈ occ c, (wt c τ : ℝ)) ≤ (L : ℝ) * ∑ τ ∈ Cl c, (wt c τ : ℝ) := h1
      _ ≤ (L : ℝ) * (((Cl c).card : ℝ) * 2 ^ (lev c + 1)) :=
          mul_le_mul_of_nonneg_left h2 hLr
      _ ≤ (L : ℝ) * ((2 * 2 ^ j) * 2 ^ (lev c + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hLr
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 4 * L * (2 ^ j : ℕ) * 2 ^ lev c := by push_cast; ring
  -- `|K ∩ A| * 2^lev ≤ weight of A`
  have hcount : ((K c ∩ A).card : ℝ) * 2 ^ lev c ≤ ∑ τ ∈ occ c ∩ A, (wt c τ : ℝ) := by
    calc ((K c ∩ A).card : ℝ) * 2 ^ lev c ≤ ∑ τ ∈ K c ∩ A, (wt c τ : ℝ) :=
          class_card_mul_le (K c) A (wt c) (lev c)
            (fun τ hτ => hCllev c τ (hKCl c hc hτ))
            (fun τ hτ => hwt c hcc τ ((hClocc c) (hKCl c hc hτ)))
      _ ≤ ∑ τ ∈ occ c ∩ A, (wt c τ : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro τ hτ
            obtain ⟨hτK, hτA⟩ := mem_inter.mp hτ
            exact mem_inter.mpr ⟨(hClocc c) (hKCl c hc hτK), hτA⟩
          · intro τ _ _; exact Nat.cast_nonneg _
  have hKA : (0 : ℝ) ≤ ((K c ∩ A).card : ℝ) := Nat.cast_nonneg _
  calc ((K c ∩ A).card : ℝ) * ∑ τ ∈ occ c, (wt c τ : ℝ)
      ≤ ((K c ∩ A).card : ℝ) * (4 * L * (2 ^ j : ℕ) * 2 ^ lev c) :=
        mul_le_mul_of_nonneg_left htotal hKA
    _ = 4 * L * (2 ^ j : ℕ) * (((K c ∩ A).card : ℝ) * 2 ^ lev c) := by ring
    _ ≤ 4 * L * (2 ^ j : ℕ) * ∑ τ ∈ occ c ∩ A, (wt c τ : ℝ) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain
