import Submission.Obl.br3_rw_regularize.Grid
import Submission.Lib.BR3Incidence

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Exact populations in a regular grid tree

The hypotheses of the multiscale implication give equal populations at every
occupied level, rather than a power-of-two branching profile. These lemmas
extract the resulting exact counting identities without further pruning.
-/

namespace Submission.Obl.br3_rw_multiscale_of_expansion

open Finset
open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

section FinitePartitions

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- The occupied labels at a level of a finite partition. -/
def cells (P : Finset X) (q : X → Y) : Finset Y := P.image q

/-- The population in the cell of `x`. -/
def cell (P : Finset X) (q : X → Y) (x : X) : Finset X :=
  P.filter (fun z => q z = q x)

theorem mem_cell {P : Finset X} {q : X → Y} {x z : X} :
    z ∈ cell P q x ↔ z ∈ P ∧ q z = q x := mem_filter

theorem cell_subset (P : Finset X) (q : X → Y) (x : X) : cell P q x ⊆ P :=
  filter_subset _ _

theorem cell_nonempty {P : Finset X} {q : X → Y} {x : X} (hx : x ∈ P) :
    (cell P q x).Nonempty := ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩

/-- Equal occupied-cell populations factor the total cardinality exactly. -/
theorem card_eq_cells_mul_population (P : Finset X) (q : X → Y) (x : X)
    (hx : x ∈ P)
    (hreg : ∀ y ∈ P, (cell P q y).card = (cell P q x).card) :
    P.card = (cells P q).card * (cell P q x).card := by
  rw [card_eq_sum_card_image q P]
  calc
    _ = ∑ _y ∈ P.image q, (cell P q x).card := by
      apply sum_congr rfl
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      exact hreg z hz
    _ = _ := by simp [cells]

/-- A finer cell stays in every coarser cell which it meets. -/
theorem cell_of_refinement {P : Finset X} {f g : X → Y}
    (href : ∀ x ∈ P, ∀ y ∈ P, g x = g y → f x = f y)
    {x y : X} (hx : x ∈ P) (hy : y ∈ cell P f x) :
    cell (cell P f x) g y = cell P g y := by
  ext z
  simp only [cell, mem_filter]
  constructor
  · tauto
  · rintro ⟨hz, hzy⟩
    exact ⟨⟨hz, (href z hz y (mem_cell.mp hy).1 hzy).trans
      (mem_cell.mp hy).2⟩, hzy⟩

/-- The ratio of two regular populations is the exact number of intervening cells. -/
theorem population_eq_children_mul (P : Finset X) (f g : X → Y) (x : X)
    (hx : x ∈ P)
    (href : ∀ x ∈ P, ∀ y ∈ P, g x = g y → f x = f y)
    (hreg : ∀ y ∈ P, (cell P g y).card = (cell P g x).card) :
    (cell P f x).card = (cells (cell P f x) g).card * (cell P g x).card := by
  have hxx : x ∈ cell P f x := mem_cell.mpr ⟨hx, rfl⟩
  have h := card_eq_cells_mul_population (cell P f x) g x hxx (by
    intro y hy
    rw [cell_of_refinement href hx hy, cell_of_refinement href hx hxx]
    exact hreg y (mem_cell.mp hy).1)
  rw [cell_of_refinement href hx hxx] at h
  exact h

theorem population_dvd_of_refinement (P : Finset X) (f g : X → Y) (x : X)
    (hx : x ∈ P)
    (href : ∀ x ∈ P, ∀ y ∈ P, g x = g y → f x = f y)
    (hreg : ∀ y ∈ P, (cell P g y).card = (cell P g x).card) :
    (cell P g x).card ∣ (cell P f x).card := by
  rw [population_eq_children_mul P f g x hx href hreg]
  exact dvd_mul_left _ _

/-- Refinement and the two population equalities force equal branching. -/
theorem children_card_eq (P : Finset X) (f g : X → Y)
    (href : ∀ x ∈ P, ∀ y ∈ P, g x = g y → f x = f y)
    (hf : ∀ x ∈ P, ∀ y ∈ P, (cell P f x).card = (cell P f y).card)
    (hg : ∀ x ∈ P, ∀ y ∈ P, (cell P g x).card = (cell P g y).card)
    {x y : X} (hx : x ∈ P) (hy : y ∈ P) :
    (cells (cell P f x) g).card = (cells (cell P f y) g).card := by
  have hpos := card_pos.mpr (cell_nonempty (q := g) hx)
  have h1 := population_eq_children_mul P f g x hx href (fun z hz => hg z hz x hx)
  have h2 := population_eq_children_mul P f g y hy href (fun z hz => hg z hz y hy)
  rw [hg y hy x hx, ← hf x hx y hy] at h2
  exact Nat.eq_of_mul_eq_mul_right hpos (h1.symm.trans h2)

/-- A regular population sequence factors through its successive child counts. -/
theorem population_product (p b : ℕ → ℕ) (n : ℕ) (hp : p n = 1)
    (hstep : ∀ k, k < n → p k = b k * p (k + 1)) :
    ∀ k, k ≤ n → p k = ∏ j ∈ Ico k n, b j := by
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => simp [hp]
  | of_succ k hk ih =>
      rw [hstep k hk, ih]
      rw [← Finset.insert_Ico_add_one_left_eq_Ico hk]
      rw [prod_insert (by simp)]

/-- A regular population determines both the total and all intermediate branching. -/
structure ExactProfile (n B R : ℕ) (P : Finset X) (q : ℕ → X → Y) where
  population : ℕ → ℕ
  branching : ℕ → ℕ
  roots : ℕ
  roots_pos : 0 < roots
  roots_le : roots ≤ R
  population_pos : ∀ k, k ≤ n → 0 < population k
  branching_pos : ∀ k, k < n → 0 < branching k
  branching_le : ∀ k, k < n → branching k ≤ B
  terminal : population n = 1
  step : ∀ k, k < n → population k = branching k * population (k + 1)
  total : P.card = roots * population 0
  cell_card : ∀ k, k ≤ n → ∀ x ∈ P, (cell P (q k) x).card = population k

theorem ExactProfile.population_eq_prod {n B R : ℕ} {P : Finset X}
    {q : ℕ → X → Y} (h : ExactProfile n B R P q) {k : ℕ} (hk : k ≤ n) :
    h.population k = ∏ j ∈ Ico k n, h.branching j :=
  population_product h.population h.branching n h.terminal h.step k hk

theorem ExactProfile.prefix_mul_population {n B R : ℕ} {P : Finset X}
    {q : ℕ → X → Y} (h : ExactProfile n B R P q) {k : ℕ} (hk : k ≤ n) :
    (∏ j ∈ range k, h.branching j) * h.population k = h.population 0 := by
  rw [h.population_eq_prod hk, h.population_eq_prod (Nat.zero_le n)]
  rw [← range_eq_Ico]
  exact prod_range_mul_prod_Ico h.branching hk

/-- Occupied-cell counts are the product of the exact initial branchings. -/
theorem ExactProfile.cells_card {n B R : ℕ} {P : Finset X}
    {q : ℕ → X → Y} (h : ExactProfile n B R P q) (hne : P.Nonempty)
    {k : ℕ} (hk : k ≤ n) :
    (cells P (q k)).card = h.roots * ∏ j ∈ range k, h.branching j := by
  obtain ⟨x, hx⟩ := hne
  have heq := card_eq_cells_mul_population P (q k) x hx
    (fun y hy => (h.cell_card k hk y hy).trans (h.cell_card k hk x hx).symm)
  rw [h.cell_card k hk x hx, h.total] at heq
  apply Nat.eq_of_mul_eq_mul_right (h.population_pos k hk)
  calc
    (cells P (q k)).card * h.population k = h.roots * h.population 0 := heq.symm
    _ = (h.roots * ∏ j ∈ range k, h.branching j) * h.population k := by
      rw [mul_assoc, h.prefix_mul_population hk]

/-- Common occupied-cell populations give a common branching sequence. -/
theorem ExactProfile.branching_eq {n B R : ℕ} {P Q : Finset X}
    {q : ℕ → X → Y} (hP : ExactProfile n B R P q) (hQ : ExactProfile n B R Q q)
    (heq : ∀ k, k ≤ n → hP.population k = hQ.population k)
    {k : ℕ} (hk : k < n) : hP.branching k = hQ.branching k := by
  apply Nat.eq_of_mul_eq_mul_right (hP.population_pos (k + 1) (by omega))
  rw [← hP.step k hk, heq k (by omega), hQ.step k hk, heq (k + 1) (by omega)]

theorem ExactProfile.roots_eq {n B R : ℕ} {P Q : Finset X}
    {q : ℕ → X → Y} (hP : ExactProfile n B R P q) (hQ : ExactProfile n B R Q q)
    (hcard : P.card = Q.card) (heq : hP.population 0 = hQ.population 0) :
    hP.roots = hQ.roots := by
  apply Nat.eq_of_mul_eq_mul_right (hP.population_pos 0 (Nat.zero_le n))
  rw [← hP.total, heq, ← hQ.total]
  exact hcard

/-- Extract an exact profile from regularity, with no cardinality loss. -/
theorem exists_exactProfile {n B R : ℕ} (P : Finset X) (q : ℕ → X → Y)
    (hne : P.Nonempty)
    (hnest : ∀ k l, k ≤ l → ∀ x ∈ P, ∀ y ∈ P, q l x = q l y → q k x = q k y)
    (hroot : (cells P (q 0)).card ≤ R)
    (hbranch : ∀ k, k < n → ∀ x ∈ P, (cells (cell P (q k) x) (q (k + 1))).card ≤ B)
    (hterminal : ∀ x ∈ P, (cell P (q n) x).card = 1)
    (hreg : ∀ k, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
      (cell P (q k) x).card = (cell P (q k) y).card) :
    Nonempty (ExactProfile n B R P q) := by
  classical
  obtain ⟨x, hx⟩ := hne
  let p : ℕ → ℕ := fun k => (cell P (q k) x).card
  let b : ℕ → ℕ := fun k => (cells (cell P (q k) x) (q (k + 1))).card
  refine ⟨⟨p, b, (cells P (q 0)).card, ?_, hroot, ?_, ?_, ?_,
    hterminal x hx, ?_, ?_, ?_⟩⟩
  · exact card_pos.mpr ⟨q 0 x, mem_image_of_mem (q 0) hx⟩
  · intro k _
    exact card_pos.mpr (cell_nonempty hx)
  · intro k _
    exact card_pos.mpr ((cell_nonempty hx).image (q (k + 1)))
  · intro k hk
    exact hbranch k hk x hx
  · intro k hk
    exact population_eq_children_mul P (q k) (q (k + 1)) x hx
      (hnest k (k + 1) (by omega))
      (fun y hy => hreg (k + 1) (by omega) y hy x hx)
  · exact card_eq_cells_mul_population P (q 0) x hx
      (fun y hy => hreg 0 (Nat.zero_le _) y hy x hx)
  · intro k hk y hy
    exact hreg k hk y hy x hx

end FinitePartitions

section Grid

open Submission.Obl.br3_rw_regularize (blockGrid)

theorem grid_population_terminal (N n : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hscale : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (P : Finset Plane)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    {x : Plane} (hx : x ∈ P) :
    (cell P (blockGrid N n) x).card = 1 := by
  classical
  have hinj := Submission.Obl.br3_rw_regularize.blockGrid_injective N n ρ hρ hscale P hsep
  have hcell : cell P (blockGrid N n) x = {x} := by
    ext y
    constructor
    · intro hy
      exact mem_singleton.mpr (hinj (mem_cell.mp hy).1 hx (mem_cell.mp hy).2)
    · intro hy
      have : y = x := mem_singleton.mp hy
      subst y
      exact mem_cell.mpr ⟨hx, rfl⟩
  rw [hcell, card_singleton]

theorem grid_population_eq_children_mul (N k l : ℕ) (hkl : k ≤ l)
    (P : Finset Plane) {x : Plane} (hx : x ∈ P)
    (hreg : ∀ y ∈ P,
      (cell P (blockGrid N l) y).card = (cell P (blockGrid N l) x).card) :
    (cell P (blockGrid N k) x).card =
      (cells (cell P (blockGrid N k) x) (blockGrid N l)).card *
        (cell P (blockGrid N l) x).card := by
  classical
  exact population_eq_children_mul P _ _ x hx
    (fun x _ y _ h => Submission.Obl.br3_rw_regularize.blockGrid_nesting N k l hkl x y h)
    hreg

/-- Any two points in a level-`k` cell are within twice its side length. -/
theorem grid_cell_dist_lt (N k : ℕ) {x y : Plane}
    (hq : blockGrid N k x = blockGrid N k y) :
    dist x y < 2 * (1 / (2 : ℝ) ^ (N * k)) := by
  have hr : 0 < 1 / (2 : ℝ) ^ (N * k) := by positivity
  have h0 := Submission.Obl.br3_rw_regularize.blockGrid_coordinate_close N k x y hq 0
  have h1 := Submission.Obl.br3_rw_regularize.blockGrid_coordinate_close N k x y hq 1
  have hsq : dist x y ^ 2 = |x 0 - y 0| ^ 2 + |x 1 - y 1| ^ 2 := by
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]
  have h0sq : |x 0 - y 0| ^ 2 < (1 / (2 : ℝ) ^ (N * k)) ^ 2 := by
    nlinarith [abs_nonneg (x 0 - y 0)]
  have h1sq : |x 1 - y 1| ^ 2 < (1 / (2 : ℝ) ^ (N * k)) ^ 2 := by
    nlinarith [abs_nonneg (x 1 - y 1)]
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- The global ball bound controls the population of each grid cell. -/
theorem grid_population_le (N k : ℕ) {ρ d C : ℝ} (P : Finset Plane)
    (hnc : Submission.Lib.BR3Incidence.Nonconcentrated ρ d C P)
    (hC : 1 ≤ C) (hd : 0 ≤ d) (x : Plane) :
    ((cell P (blockGrid N k) x).card : ℝ) ≤
      C * (max ρ (2 * (1 / (2 : ℝ) ^ (N * k)))) ^ d * P.card := by
  classical
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (hnc.count_le hC hd x (max ρ (2 * (1 / (2 : ℝ) ^ (N * k)))) (le_max_left _ _))
  intro y hy
  obtain ⟨hyP, hq⟩ := mem_cell.mp hy
  exact mem_filter.mpr ⟨hyP, (grid_cell_dist_lt N k hq).le.trans (le_max_right _ _)⟩

/-- Regular populations turn the ball bound into a lower bound on occupied cells. -/
theorem grid_one_le_cells (N k : ℕ) {ρ d C : ℝ} (P : Finset Plane)
    (hnc : Submission.Lib.BR3Incidence.Nonconcentrated ρ d C P)
    (hC : 1 ≤ C) (hd : 0 ≤ d) {x : Plane} (hx : x ∈ P)
    (hreg : ∀ y ∈ P,
      (cell P (blockGrid N k) y).card = (cell P (blockGrid N k) x).card) :
    1 ≤ C * (max ρ (2 * (1 / (2 : ℝ) ^ (N * k)))) ^ d *
      (cells P (blockGrid N k)).card := by
  have hpop := grid_population_le N k P hnc hC hd x
  have hcount := card_eq_cells_mul_population P (blockGrid N k) x hx hreg
  have hp : (0 : ℝ) < (cell P (blockGrid N k) x).card :=
    Nat.cast_pos.mpr (card_pos.mpr (cell_nonempty hx))
  rw [hcount, Nat.cast_mul] at hpop
  have hh : (1 : ℝ) * (cell P (blockGrid N k) x).card ≤
      (C * (max ρ (2 * (1 / (2 : ℝ) ^ (N * k)))) ^ d *
        (cells P (blockGrid N k)).card) * (cell P (blockGrid N k) x).card := by
    simpa only [one_mul, mul_assoc] using hpop
  exact (mul_le_mul_iff_left₀ hp).mp (by simpa only [mul_comm] using hh)

/-- All regular point sets in the frozen statement have an exact bounded profile. -/
theorem exists_grid_exactProfile (N n : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hscale : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (P : Finset Plane) (hne : P.Nonempty)
    (hbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hreg : ∀ k, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
      (cell P (blockGrid N k) x).card = (cell P (blockGrid N k) y).card) :
    Nonempty (ExactProfile n (2 ^ (2 * N)) 9 P (blockGrid N)) := by
  classical
  exact exists_exactProfile P (blockGrid N) hne
    (fun k l hkl x _ y _ h =>
      Submission.Obl.br3_rw_regularize.blockGrid_nesting N k l hkl x y h)
    (Submission.Obl.br3_rw_regularize.blockGrid_roots N P hbox)
    (fun k _ x _ => Submission.Obl.br3_rw_regularize.blockGrid_branching N k P x)
    (fun _ hx => grid_population_terminal N n hρ hscale P hsep hx) hreg

end Grid

end Submission.Obl.br3_rw_multiscale_of_expansion
