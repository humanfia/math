import Mathlib

/-!
Packing for arbitrary separated phase-space sites. The proof quantizes all
four coordinates into cells of side 1/4. This replaces the lattice hypothesis
in Lemma 9.2 of the supplied paper by the separation hypothesis of o043.
-/

namespace Submission.Obl.br3_restricted_root_packet_bounds

open Finset
open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Two points in one coordinate cell have distance strictly below one. -/
theorem norm_sub_lt_one_of_floor_eq {x y : Plane}
    (h : ∀ j : Fin 2, ⌊4 * x j⌋ = ⌊4 * y j⌋) : ‖x - y‖ < 1 := by
  have hc (j : Fin 2) : |x j - y j| < 1 / 4 := by
    have hx := Int.floor_le (4 * x j)
    have hy := Int.floor_le (4 * y j)
    have hx' := Int.lt_floor_add_one (4 * x j)
    have hy' := Int.lt_floor_add_one (4 * y j)
    rw [h j] at hx hx'
    apply abs_lt.mpr
    constructor <;> linarith
  have hn : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0 := sq_lt_sq₀ (abs_nonneg (x 0 - y 0)) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have h1 := sq_lt_sq₀ (abs_nonneg (x 1 - y 1)) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [sq_abs] at h0 h1
  have h0' := h0.mpr (hc 0)
  have h1' := h1.mpr (hc 1)
  nlinarith [norm_nonneg (x - y)]

-- Adapted from session x0134, o016, LatticeDecay.lean, branch x0134.
/-- The integer interval bound includes the two rounding endpoints. -/
theorem card_int_interval_le {a b : ℝ} (hab : a ≤ b) :
    ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
  by_cases h : ⌈a⌉ ≤ ⌊b⌋
  · have hc : ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) = (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by
      exact_mod_cast Int.card_Icc_of_le ⌈a⌉ ⌊b⌋ (by omega)
    rw [hc]
    linarith [Int.floor_le b, Int.le_ceil a]
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge h)]
    simp only [card_empty, Nat.cast_zero]
    linarith

/-- A quarter-unit cell tag for a planar point. -/
noncomputable def planeCell (x : Plane) : ℤ × ℤ := (⌊4 * x 0⌋, ⌊4 * x 1⌋)

/-- Separation in either coordinate block makes the four-dimensional
cell tag injective. -/
theorem phase_cell_injective {ι : Type*} (s : Finset ι) (V X : ι → Plane)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      1 ≤ ‖V i - V j‖ ∨ 1 ≤ ‖X i - X j‖) :
    Set.InjOn (fun i => (planeCell (V i), planeCell (X i))) (s : Set ι) := by
  intro i hi j hj heq
  by_contra hij
  have hV : ‖V i - V j‖ < 1 := by
    apply norm_sub_lt_one_of_floor_eq
    intro k
    fin_cases k
    · exact congrArg (fun z => z.1.1) heq
    · exact congrArg (fun z => z.1.2) heq
  have hX : ‖X i - X j‖ < 1 := by
    apply norm_sub_lt_one_of_floor_eq
    intro k
    fin_cases k
    · exact congrArg (fun z => z.2.1) heq
    · exact congrArg (fun z => z.2.2) heq
  rcases hsep i hi j hj hij with h | h <;> linarith

/-- Coordinate cells meeting a radius-`r` ball fit in an explicit
integer rectangle. -/
noncomputable def planeCells (c : Plane) (r : ℝ) : Finset (ℤ × ℤ) :=
    Icc ⌈4 * c 0 - 4 * r - 1⌉ ⌊4 * c 0 + 4 * r⌋ ×ˢ
      Icc ⌈4 * c 1 - 4 * r - 1⌉ ⌊4 * c 1 + 4 * r⌋

theorem planeCell_mem {x c : Plane} {r : ℝ} (h : ‖x - c‖ ≤ r) :
    planeCell x ∈ planeCells c r := by
  have hc (j : Fin 2) : |x j - c j| ≤ r := by
    apply le_trans _ h
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (p := (2 : ENNReal)) (x - c) j
  have hf (j : Fin 2) : ⌊4 * x j⌋ ∈
      Icc ⌈4 * c j - 4 * r - 1⌉ ⌊4 * c j + 4 * r⌋ := by
    have hj := abs_le.mp (hc j)
    apply mem_Icc.mpr
    constructor
    · apply Int.ceil_le.mpr
      linarith [Int.lt_floor_add_one (4 * x j)]
    · apply Int.le_floor.mpr
      linarith [Int.floor_le (4 * x j)]
  exact mem_product.mpr ⟨hf 0, hf 1⟩

theorem card_planeCells_le (c : Plane) {r : ℝ} (hr : 0 ≤ r) :
    ((planeCells c r).card : ℝ) ≤ (8 * r + 2) ^ 2 := by
  have h (j : Fin 2) :
      ((Icc ⌈4 * c j - 4 * r - 1⌉ ⌊4 * c j + 4 * r⌋).card : ℝ) ≤ 8 * r + 2 := by
    apply (card_int_interval_le (by linarith)).trans
    ring_nf
    rfl
  simp only [planeCells, card_product, Nat.cast_mul]
  calc
    _ ≤ (8 * r + 2) * (8 * r + 2) := by
      exact mul_le_mul (h 0) (h 1) (by positivity) (by linarith)
    _ = _ := (pow_two _).symm

/-- A bounded velocity region and a spatial radius give a quadratic
count, uniformly for arbitrary separated phase-space sites. -/
theorem phase_space_count_le {ι : Type*} (s : Finset ι) (V X : ι → Plane)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      1 ≤ ‖V i - V j‖ ∨ 1 ≤ ‖X i - X j‖)
    (v x : Plane) {K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hV : ∀ i ∈ s, ‖V i - v‖ ≤ K) (hX : ∀ i ∈ s, ‖X i - x‖ ≤ r) :
    (s.card : ℝ) ≤ (8 * K + 2) ^ 2 * (8 * r + 2) ^ 2 := by
  have hc : s.card ≤ ((planeCells v K) ×ˢ (planeCells x r)).card := by
    apply card_le_card_of_injOn (fun i => (planeCell (V i), planeCell (X i)))
    · intro i hi
      exact mem_product.mpr ⟨planeCell_mem (hV i hi), planeCell_mem (hX i hi)⟩
    · exact phase_cell_injective s V X hsep
  calc
    _ ≤ ((planeCells v K).card : ℝ) * (planeCells x r).card := by
      exact_mod_cast (by simpa only [card_product] using hc)
    _ ≤ _ := mul_le_mul (card_planeCells_le v hK) (card_planeCells_le x hr)
      (by positivity) (by positivity)

/-- Quadratic spatial counts for an arbitrary separated phase-space family
whose velocity coordinates lie in a fixed ball. -/
theorem quadratic_count_of_phase_space_separation {ι : Type*}
    (s : Finset ι) (V X : ι → Plane)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      1 ≤ ‖V i - V j‖ ∨ 1 ≤ ‖X i - X j‖)
    (v x : Plane) {K : ℝ} (hK : 0 ≤ K)
    (hV : ∀ i ∈ s, ‖V i - v‖ ≤ K) :
    ∀ r : ℝ, 1 ≤ r →
      ((s.filter (fun i => ‖X i - x‖ ≤ r)).card : ℝ) ≤
        (100 * (8 * K + 2) ^ 2) * r ^ 2 := by
  classical
  intro r hr
  have hc := phase_space_count_le (s.filter (fun i => ‖X i - x‖ ≤ r)) V X
    (fun i hi j hj hij => hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij)
    v x hK (by linarith : 0 ≤ r)
    (fun i hi => hV i (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2)
  apply hc.trans
  have hp : (8 * r + 2) ^ 2 ≤ 100 * r ^ 2 := by nlinarith
  nlinarith [sq_nonneg (8 * K + 2)]

/-- The same count in physical units of an arbitrary positive scale. -/
theorem quadratic_count_of_scaled_phase_space_separation {ι : Type*}
    (s : Finset ι) (V X : ι → Plane) {ρ K : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖)
    (v x : Plane) (hV : ∀ i ∈ s, ‖V i - v‖ ≤ K * ρ) :
    ∀ r : ℝ, 1 ≤ r →
      ((s.filter (fun i => ‖X i - x‖ / ρ ≤ r)).card : ℝ) ≤
        (100 * (8 * K + 2) ^ 2) * r ^ 2 := by
  have hn (p q : Plane) : ‖ρ⁻¹ • p - ρ⁻¹ • q‖ = ‖p - q‖ / ρ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
    ring
  have hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      1 ≤ ‖ρ⁻¹ • V i - ρ⁻¹ • V j‖ ∨ 1 ≤ ‖ρ⁻¹ • X i - ρ⁻¹ • X j‖ := by
    intro i hi j hj hij
    simp only [hn]
    rcases hsep i hi j hj hij with h | h
    · exact Or.inl ((one_le_div hρ).mpr h)
    · exact Or.inr ((one_le_div hρ).mpr h)
  have hv : ∀ i ∈ s, ‖ρ⁻¹ • V i - ρ⁻¹ • v‖ ≤ K := by
    intro i hi
    rw [hn]
    exact (div_le_iff₀ hρ).mpr (hV i hi)
  have hc := quadratic_count_of_phase_space_separation s
    (fun i => ρ⁻¹ • V i) (fun i => ρ⁻¹ • X i) hs
    (ρ⁻¹ • v) (ρ⁻¹ • x) hK hv
  simpa only [hn] using hc

end Submission.Obl.br3_restricted_root_packet_bounds
