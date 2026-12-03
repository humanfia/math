/-
Written by session x0839 for o210, from the supplied paper (Section 7, "One finite
affine-block law": interval caps and support counts at every scale from a finite mesh
of tested depths, and the dyadic parameter children) and Mathlib.

Elementary bin geometry used by the frozen finite block law: grouped bin vectors,
the bins met by a box, the bins of a coarser scale met by one finer bin, the finer
mesh cover of a scale, and nested dyadic squares.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteScaleMenus

namespace Submission.Obl.br3_selected_profile_affine_block_laws.FrozenBlocks

open Finset
open Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

/-- The frozen canonical sheared coordinates of a pre-label point `y` at a label
with time and normal increments `g, e`. -/
def frozenShear (y : Fin 4 → ℝ) (g e : ℝ) : Fin 4 → ℝ :=
  ![y 0, y 1 + g * y 0, y 2 + e * y 0, y 3 + g * y 2 + e * y 1 + g * e * y 0]

/-- The bin vector of group `i` at scale `ℓ`, set to zero off the group. -/
noncomputable def groupBins {n : ℕ} (r : Fin 4 → Fin n) (i : Fin n) (ℓ : ℝ)
    (x : Fin 4 → ℝ) : Fin 4 → ℤ :=
  fun j => if r j = i then ⌊x j / ℓ⌋ else 0

/-- The dyadic square of level `b` containing the label pair `(g, e)`. -/
noncomputable def dyadicSquare (b : ℕ) (g e : ℝ) : ℤ × ℤ :=
  (⌊g * 2 ^ b⌋, ⌊e * 2 ^ b⌋)

/-- The dyadic level attached to the mesh depth `k / N` at precision `ρ`. -/
noncomputable def meshLevel (ρ : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℕ :=
  ⌊blockPrefixDepth N k * Real.logb 2 (1 / ρ)⌋₊

/-! ### Floors at two scales -/

/-- A point within `ℓ ≤ R` of `t` lies in one of the three `R`-bins around `t`. -/
theorem floor_near {R ℓ x t : ℝ} (hR : 0 < R) (hℓR : ℓ ≤ R) (hx : |x - t| ≤ ℓ) :
    ⌊t / R⌋ - 1 ≤ ⌊x / R⌋ ∧ ⌊x / R⌋ ≤ ⌊t / R⌋ + 1 := by
  have hxt := abs_le.mp hx
  have hlo : t / R - 1 ≤ x / R := by
    rw [sub_le_iff_le_add, div_add_one hR.ne', div_le_div_iff_of_pos_right hR]
    linarith only [hxt.1, hℓR]
  have hhi : x / R ≤ t / R + 1 := by
    rw [div_add_one hR.ne', div_le_div_iff_of_pos_right hR]
    linarith only [hxt.2, hℓR]
  constructor
  · have h1 : ⌊t / R - 1⌋ ≤ ⌊x / R⌋ := Int.floor_mono hlo
    rwa [Int.floor_sub_one] at h1
  · have h1 : ⌊x / R⌋ ≤ ⌊t / R + 1⌋ := Int.floor_mono hhi
    rwa [Int.floor_add_one] at h1

/-- At a coarser scale `ℓ ≥ R`, the bin of `x` is one of two bins determined by its
`R`-bin. -/
theorem floor_coarse {R ℓ x : ℝ} (hR : 0 < R) (hRℓ : R ≤ ℓ) :
    ⌊(⌊x / R⌋ : ℝ) * R / ℓ⌋ ≤ ⌊x / ℓ⌋ ∧ ⌊x / ℓ⌋ ≤ ⌊(⌊x / R⌋ : ℝ) * R / ℓ⌋ + 1 := by
  have hℓ : 0 < ℓ := hR.trans_le hRℓ
  have h1 : (⌊x / R⌋ : ℝ) * R ≤ x := by
    have := Int.floor_le (x / R)
    calc (⌊x / R⌋ : ℝ) * R ≤ x / R * R := mul_le_mul_of_nonneg_right this hR.le
      _ = x := by field_simp
  have h2 : x < (⌊x / R⌋ : ℝ) * R + R := by
    have := Int.lt_floor_add_one (x / R)
    calc x = x / R * R := by field_simp
      _ < ((⌊x / R⌋ : ℝ) + 1) * R := mul_lt_mul_of_pos_right this hR
      _ = _ := by ring
  constructor
  · exact Int.floor_mono (div_le_div_of_nonneg_right h1 hℓ.le)
  · have h3 : x / ℓ ≤ (⌊x / R⌋ : ℝ) * R / ℓ + 1 := by
      rw [div_add_one hℓ.ne', div_le_div_iff_of_pos_right hℓ]
      linarith only [h2, hRℓ]
    have h4 := Int.floor_mono h3
    rwa [Int.floor_add_one] at h4

/-- Mass of a set of points is at most the mass of the fibers of an observation over
any finite set of values containing the observed values of the set. -/
theorem sum_le_sum_fibers {α β : Type*} [DecidableEq β] (S U : Finset α) (hSU : S ⊆ U)
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (G : α → β) (T : Finset β)
    (hT : ∀ a ∈ S, G a ∈ T) :
    ∑ a ∈ S, w a ≤ ∑ b ∈ T, ∑ a ∈ U.filter (fun a => G a = b), w a := by
  rw [← sum_fiberwise_of_maps_to hT]
  apply sum_le_sum
  intro b _
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨haS, hab⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hSU haS, hab⟩
  · intro a _ _
    exact hw a

/-- The bin vectors of group `i` at scale `R` met by the `ℓ`-box around `t`. -/
noncomputable def boxBins {n : ℕ} (r : Fin 4 → Fin n) (i : Fin n) (R : ℝ) (t : Fin 4 → ℝ) :
    Finset (Fin 4 → ℤ) :=
  (univ : Finset (Fin 4 → Fin 3)).image
    (fun c j => if r j = i then ⌊t j / R⌋ + ((c j : ℕ) : ℤ) - 1 else 0)

theorem card_boxBins_le {n : ℕ} (r : Fin 4 → Fin n) (i : Fin n) (R : ℝ) (t : Fin 4 → ℝ) :
    (boxBins r i R t).card ≤ 81 := by
  unfold boxBins
  refine card_image_le.trans ?_
  simp

theorem groupBins_mem_boxBins {n : ℕ} (r : Fin 4 → Fin n) (i : Fin n) {R ℓ : ℝ}
    (hR : 0 < R) (hℓR : ℓ ≤ R) (t x : Fin 4 → ℝ) (hx : ∀ j, r j = i → |x j - t j| ≤ ℓ) :
    groupBins r i R x ∈ boxBins r i R t := by
  classical
  unfold boxBins groupBins
  rw [mem_image]
  have hc (j : Fin 4) : ∃ c : Fin 3, r j = i →
      ⌊x j / R⌋ = ⌊t j / R⌋ + ((c : ℕ) : ℤ) - 1 := by
    by_cases hj : r j = i
    · obtain ⟨hlo, hhi⟩ := floor_near hR hℓR (hx j hj)
      refine ⟨⟨(⌊x j / R⌋ - ⌊t j / R⌋ + 1).toNat, ?_⟩, fun _ => ?_⟩
      · omega
      · simp only
        omega
    · exact ⟨0, fun h => absurd h hj⟩
  choose c hc using hc
  refine ⟨c, mem_univ _, ?_⟩
  funext j
  by_cases hj : r j = i
  · simp only [hj, ite_true]
    exact (hc j hj).symm
  · simp only [hj, ite_false]

/-- The bin vectors of group `i` at a coarser scale `ℓ` met by one `R`-bin vector. -/
noncomputable def coarseBins {n : ℕ} (r : Fin 4 → Fin n) (i : Fin n) (R ℓ : ℝ)
    (b : Fin 4 → ℤ) : Finset (Fin 4 → ℤ) :=
  (univ : Finset (Fin 4 → Fin 2)).image
    (fun c j => if r j = i then ⌊(b j : ℝ) * R / ℓ⌋ + ((c j : ℕ) : ℤ) else 0)

theorem card_coarseBins_le {n : ℕ} (r : Fin 4 → Fin n) (i : Fin n) (R ℓ : ℝ)
    (b : Fin 4 → ℤ) : (coarseBins r i R ℓ b).card ≤ 16 := by
  unfold coarseBins
  refine card_image_le.trans ?_
  simp

theorem groupBins_mem_coarseBins {n : ℕ} (r : Fin 4 → Fin n) (i : Fin n) {R ℓ : ℝ}
    (hR : 0 < R) (hRℓ : R ≤ ℓ) (x : Fin 4 → ℝ) :
    groupBins r i ℓ x ∈ coarseBins r i R ℓ (groupBins r i R x) := by
  classical
  unfold coarseBins groupBins
  rw [mem_image]
  have hc (j : Fin 4) : ∃ c : Fin 2, r j = i →
      ⌊x j / ℓ⌋ = ⌊(⌊x j / R⌋ : ℝ) * R / ℓ⌋ + ((c : ℕ) : ℤ) := by
    by_cases hj : r j = i
    · obtain ⟨hlo, hhi⟩ := floor_coarse (x := x j) hR hRℓ
      refine ⟨⟨(⌊x j / ℓ⌋ - ⌊(⌊x j / R⌋ : ℝ) * R / ℓ⌋).toNat, ?_⟩, fun _ => ?_⟩
      · omega
      · simp only
        omega
    · exact ⟨0, fun h => absurd h hj⟩
  choose c hc using hc
  refine ⟨c, mem_univ _, ?_⟩
  funext j
  by_cases hj : r j = i
  · simp only [hj, ite_true]
    exact (hc j hj).symm
  · simp only [hj, ite_false]

/-- The labels within `ℓ ≤ R` of `t` lie in the three `R`-bins around `t`. -/
noncomputable def lineBins (R t : ℝ) : Finset ℤ :=
  (univ : Finset (Fin 3)).image (fun c : Fin 3 => ⌊t / R⌋ + ((c : ℕ) : ℤ) - 1)

theorem card_lineBins_le (R t : ℝ) : (lineBins R t).card ≤ 3 := by
  unfold lineBins
  refine card_image_le.trans ?_
  simp

theorem floor_mem_lineBins {R ℓ x t : ℝ} (hR : 0 < R) (hℓR : ℓ ≤ R) (hx : |x - t| ≤ ℓ) :
    ⌊x / R⌋ ∈ lineBins R t := by
  obtain ⟨hlo, hhi⟩ := floor_near hR hℓR hx
  unfold lineBins
  rw [mem_image]
  refine ⟨⟨(⌊x / R⌋ - ⌊t / R⌋ + 1).toNat, ?_⟩, mem_univ _, ?_⟩
  · omega
  · simp only
    omega

/-! ### The mesh of tested depths -/

theorem blockPrefixRadius_last {ρ : ℝ} {N : ℕ} (hN : 0 < N) :
    blockPrefixRadius ρ N (Fin.last N) = ρ := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [blockPrefixRadius, blockPrefixDepth, hNr]

theorem blockPrefixRadius_pos {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (k : Fin (N + 1)) :
    0 < blockPrefixRadius ρ N k :=
  Real.rpow_pos_of_pos hρ _

/-- Every scale `ρ ≤ ℓ ≤ 1` has a tested radius below it, within the mesh loss. -/
theorem blockPrefixRadius_cover_below {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    {N : ℕ} (hN : 0 < N) {ℓ : ℝ} (hρℓ : ρ ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    ∃ k : Fin (N + 1), blockPrefixRadius ρ N k ≤ ℓ ∧
      ℓ ≤ ρ ^ (-(1 / (N : ℝ))) * blockPrefixRadius ρ N k := by
  have hpos : 0 < ρ ^ (1 / (N : ℝ)) := Real.rpow_pos_of_pos hρ _
  have hinv : ρ ^ (-(1 / (N : ℝ))) * ρ ^ (1 / (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero]
  by_cases hcase : ρ ≤ ρ ^ (1 / (N : ℝ)) * ℓ
  · have hle1 : ρ ^ (1 / (N : ℝ)) * ℓ ≤ 1 := by
      have : ρ ^ (1 / (N : ℝ)) ≤ 1 :=
        Real.rpow_le_one hρ.le hρ1.le (by positivity)
      nlinarith only [this, hℓ1, hpos, hρ.le.trans hρℓ]
    obtain ⟨k, hk1, hk2⟩ := blockPrefixRadius_cover hρ hρ1 hN hcase hle1
    refine ⟨k, ?_, ?_⟩
    · calc blockPrefixRadius ρ N k ≤ ρ ^ (-(1 / (N : ℝ))) * (ρ ^ (1 / (N : ℝ)) * ℓ) := hk2
        _ = ℓ := by rw [← mul_assoc, hinv, one_mul]
    · calc ℓ = ρ ^ (-(1 / (N : ℝ))) * (ρ ^ (1 / (N : ℝ)) * ℓ) := by
            rw [← mul_assoc, hinv, one_mul]
        _ ≤ ρ ^ (-(1 / (N : ℝ))) * blockPrefixRadius ρ N k :=
            mul_le_mul_of_nonneg_left hk1 (Real.rpow_nonneg hρ.le _)
  · refine ⟨Fin.last N, ?_, ?_⟩
    · rw [blockPrefixRadius_last hN]
      exact hρℓ
    · rw [blockPrefixRadius_last hN]
      have h := (not_le.mp hcase).le
      calc ℓ = ρ ^ (-(1 / (N : ℝ))) * (ρ ^ (1 / (N : ℝ)) * ℓ) := by
            rw [← mul_assoc, hinv, one_mul]
        _ ≤ ρ ^ (-(1 / (N : ℝ))) * ρ :=
            mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hρ.le _)

/-! ### Nested dyadic squares -/

theorem floor_mul_two_pow_nested (x : ℝ) {b₀ b₁ : ℕ} (h : b₀ ≤ b₁) :
    ⌊x * 2 ^ b₀⌋ = ⌊x * 2 ^ b₁⌋ / ((2 ^ (b₁ - b₀) : ℕ) : ℤ) := by
  rw [← Int.floor_div_natCast]
  congr 1
  have hpow : (2 : ℝ) ^ b₁ = 2 ^ b₀ * 2 ^ (b₁ - b₀) := by
    rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hpow]
  push_cast
  field_simp

/-- The square of a coarser level is a function of the square of a finer level. -/
noncomputable def squareParent (d : ℕ) (q : ℤ × ℤ) : ℤ × ℤ :=
  (q.1 / ((2 ^ d : ℕ) : ℤ), q.2 / ((2 ^ d : ℕ) : ℤ))

theorem dyadicSquare_nested (g e : ℝ) {b₀ b₁ : ℕ} (h : b₀ ≤ b₁) :
    dyadicSquare b₀ g e = squareParent (b₁ - b₀) (dyadicSquare b₁ g e) := by
  unfold dyadicSquare squareParent
  rw [floor_mul_two_pow_nested g h, floor_mul_two_pow_nested e h]

theorem dyadicSquare_eq_of_eq {g e g' e' : ℝ} {b₀ b₁ : ℕ} (h : b₀ ≤ b₁)
    (heq : dyadicSquare b₁ g' e' = dyadicSquare b₁ g e) :
    dyadicSquare b₀ g' e' = dyadicSquare b₀ g e := by
  rw [dyadicSquare_nested g' e' h, dyadicSquare_nested g e h, heq]

theorem dyadicSquare_eq_iff (b : ℕ) (g e g' e' : ℝ) :
    dyadicSquare b g' e' = dyadicSquare b g e ↔
      ⌊g' * 2 ^ b⌋ = ⌊g * 2 ^ b⌋ ∧ ⌊e' * 2 ^ b⌋ = ⌊e * 2 ^ b⌋ := by
  unfold dyadicSquare
  exact Prod.mk.injEq _ _ _ _ ▸ Iff.rfl

/-! ### Mesh levels -/

theorem logb_inv_pos {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) : 0 < Real.logb 2 (1 / ρ) :=
  Real.logb_pos (by norm_num) ((one_lt_div hρ).mpr hρ1)

theorem two_rpow_logb_inv {ρ : ℝ} (hρ : 0 < ρ) : (2 : ℝ) ^ Real.logb 2 (1 / ρ) = 1 / ρ :=
  Real.rpow_logb (by norm_num) (by norm_num) (by positivity)

theorem meshLevel_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {N : ℕ} (hN : 0 < N)
    (k : Fin (N + 1)) :
    (meshLevel ρ N k : ℝ) ≤ blockPrefixDepth N k * Real.logb 2 (1 / ρ) :=
  Nat.floor_le (mul_nonneg (blockPrefixDepth_bounds hN k).1 (logb_inv_pos hρ hρ1).le)

theorem lt_meshLevel_add_one {ρ : ℝ} {N : ℕ} (k : Fin (N + 1)) :
    blockPrefixDepth N k * Real.logb 2 (1 / ρ) < meshLevel ρ N k + 1 :=
  Nat.lt_floor_add_one _

theorem meshLevel_mono {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {N : ℕ}
    {k k' : Fin (N + 1)} (h : k ≤ k') : meshLevel ρ N k ≤ meshLevel ρ N k' := by
  unfold meshLevel
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_right _ (logb_inv_pos hρ hρ1).le
  unfold blockPrefixDepth
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast h

theorem meshLevel_zero {ρ : ℝ} {N : ℕ} : meshLevel ρ N 0 = 0 := by
  simp [meshLevel, blockPrefixDepth]

theorem meshLevel_last {ρ : ℝ} {N : ℕ} (hN : 0 < N) :
    meshLevel ρ N (Fin.last N) = ⌊Real.logb 2 (1 / ρ)⌋₊ := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [meshLevel, blockPrefixDepth, hNr]

end Submission.Obl.br3_selected_profile_affine_block_laws.FrozenBlocks
