import Submission.Obl.br3_rw_regularize.Grid
import Submission.Lib.BR3Incidence

namespace Submission.Obl.br3_critical_sparse_of_kt

open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable abbrev cell := Submission.Obl.br3_rw_regularize.blockGrid

noncomputable def scale (N k : ℕ) : ℝ := 1 / (2 : ℝ) ^ (N * k)

theorem scale_pos (N k : ℕ) : 0 < scale N k := by
  unfold scale
  positivity

theorem scale_le_one (N k : ℕ) : scale N k ≤ 1 := by
  unfold scale
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))

theorem scale_antitone (N : ℕ) {k l : ℕ} (hkl : k ≤ l) : scale N l ≤ scale N k := by
  unfold scale
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left N hkl))

theorem scale_pow (N n j : ℕ) (hj : j ≤ n) :
    (2 : ℝ) ^ (N * j) * scale N n = scale N (n - j) := by
  have he : N * (n - j) + N * j = N * n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hj]
  unfold scale
  rw [← he, pow_add]
  field_simp

theorem scale_gap {N n k : ℕ} (hN : 0 < N) (hk : k < n) :
    2 * scale N n ≤ scale N k := by
  have he : N * k + 1 ≤ N * n := by
    have hh : N * (k + 1) ≤ N * n := Nat.mul_le_mul_left N hk
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  have hp : (2 : ℝ) ^ (N * k + 1) ≤ (2 : ℝ) ^ (N * n) :=
    pow_le_pow_right₀ (by norm_num) he
  unfold scale
  have hh : (2 : ℝ) / (2 : ℝ) ^ (N * n) ≤ 1 / (2 : ℝ) ^ (N * k) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [pow_succ] at hp
    nlinarith
  convert hh using 1 <;> ring

noncomputable def roundPoint (N k : ℕ) (x : Plane) : Plane :=
  WithLp.toLp 2 (fun i => scale N k * (cell N k x i : ℝ))

@[simp] theorem roundPoint_apply (N k : ℕ) (x : Plane) (i : Fin 2) :
    roundPoint N k x i = scale N k * (cell N k x i : ℝ) := rfl

theorem roundPoint_cell (N k : ℕ) (x : Plane) :
    cell N k (roundPoint N k x) = cell N k x := by
  funext i
  simp only [cell, Submission.Obl.br3_rw_regularize.blockGrid, roundPoint_apply, scale]
  have hp : (2 : ℝ) ^ (N * k) ≠ 0 := by positivity
  rw [← mul_assoc, mul_one_div_cancel hp, one_mul, Int.floor_intCast]

theorem roundPoint_eq_iff (N k : ℕ) (x y : Plane) :
    roundPoint N k x = roundPoint N k y ↔ cell N k x = cell N k y := by
  constructor
  · intro h
    simpa only [roundPoint_cell] using congrArg (cell N k) h
  · intro h
    apply PiLp.ext
    intro i
    simp only [roundPoint_apply, congrFun h i]

theorem cell_roundPoint (N k l : ℕ) (hkl : k ≤ l) (x : Plane) :
    cell N k (roundPoint N l x) = cell N k x :=
  Submission.Obl.br3_rw_regularize.blockGrid_nesting N k l hkl _ _
    (roundPoint_cell N l x)

theorem roundPoint_roundPoint (N k l : ℕ) (hkl : k ≤ l) (x : Plane) :
    roundPoint N k (roundPoint N l x) = roundPoint N k x := by
  exact (roundPoint_eq_iff N k _ _).mpr (cell_roundPoint N k l hkl x)

theorem roundPoint_coordinate (N k : ℕ) (x : Plane) (i : Fin 2) :
    0 ≤ x i - roundPoint N k x i ∧ x i - roundPoint N k x i < scale N k := by
  have hp : 0 < (2 : ℝ) ^ (N * k) := by positivity
  have hlo := Int.floor_le ((2 : ℝ) ^ (N * k) * x i)
  have hhi := Int.lt_floor_add_one ((2 : ℝ) ^ (N * k) * x i)
  change 0 ≤ x i - (1 / (2 : ℝ) ^ (N * k)) *
      (⌊(2 : ℝ) ^ (N * k) * x i⌋ : ℝ) ∧
    x i - (1 / (2 : ℝ) ^ (N * k)) *
      (⌊(2 : ℝ) ^ (N * k) * x i⌋ : ℝ) < 1 / (2 : ℝ) ^ (N * k)
  constructor
  · apply (mul_nonneg_iff_of_pos_left hp).mp
    field_simp
    linarith
  · apply (mul_lt_mul_iff_right₀ hp).mp
    field_simp
    linarith

theorem roundPoint_dist (N k : ℕ) (x : Plane) :
    dist x (roundPoint N k x) ≤ 2 * scale N k := by
  have h0 := roundPoint_coordinate N k x 0
  have h1 := roundPoint_coordinate N k x 1
  have hd := Submission.Lib.BR3Incidence.plane_dist_le x (roundPoint N k x)
  rw [abs_of_nonneg h0.1, abs_of_nonneg h1.1] at hd
  linarith

def InBox (S : Finset Plane) : Prop :=
  ∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1

theorem roundPoint_inBox {N k : ℕ} {x : Plane}
    (hx : |x 0| ≤ 1 ∧ |x 1| ≤ 1) :
    |roundPoint N k x 0| ≤ 1 ∧ |roundPoint N k x 1| ≤ 1 := by
  have hcoord (i : Fin 2) (hi : |x i| ≤ 1) : |roundPoint N k x i| ≤ 1 := by
    have hp : 0 < (2 : ℝ) ^ (N * k) := by positivity
    have ht : ((-(2 : ℝ) ^ (N * k))) ≤ (cell N k x i : ℝ) := by
      have : (-(2 : ℤ) ^ (N * k)) ≤ cell N k x i := by
        apply Int.le_floor.mpr
        push_cast
        nlinarith [(abs_le.mp hi).1]
      exact_mod_cast this
    have hb := (roundPoint_coordinate N k x i).1
    apply abs_le.mpr
    constructor
    · simp only [roundPoint_apply, scale]
      apply (mul_le_mul_iff_right₀ hp).mp
      field_simp
      linarith
    · linarith [(abs_le.mp hi).2]
  exact ⟨hcoord 0 hx.1, hcoord 1 hx.2⟩

def Counts (δ t H : ℝ) (S : Finset Plane) : Prop := by
  classical
  exact ∀ (z : Plane) (r : ℝ), δ ≤ r →
    ((S.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ H * r ^ t * S.card

theorem counts_of_nonconcentrated {δ t H : ℝ} {S : Finset Plane}
    (hH : 1 ≤ H) (ht : 0 ≤ t)
    (h : Submission.Lib.BR3Incidence.Nonconcentrated δ t H S) :
    Counts δ t H S := h.count_le hH ht

theorem Counts.one_le {δ t H : ℝ} {S : Finset Plane}
    (h : Counts δ t H S) (hδ : 0 ≤ δ) (hS : S.Nonempty) :
    1 ≤ H * δ ^ t * S.card := by
  classical
  obtain ⟨x, hx⟩ := hS
  have hself : x ∈ S.filter (fun y => dist y x ≤ δ) := by simp [hx, hδ]
  have hcard : (1 : ℝ) ≤ (S.filter (fun y => dist y x ≤ δ)).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, hself⟩
  exact hcard.trans (h x δ le_rfl)

def Uniform (N n : ℕ) (S : Finset Plane) : Prop := by
  classical
  exact ∀ k : ℕ, k ≤ n → ∀ x ∈ S, ∀ y ∈ S,
    (S.filter (fun z => cell N k z = cell N k x)).card =
      (S.filter (fun z => cell N k z = cell N k y)).card

def Fine (N n : ℕ) (S : Finset Plane) : Prop :=
  Set.InjOn (cell N n) (S : Set Plane)

theorem fine_round_image (N k : ℕ) (S : Finset Plane) :
    Fine N k (S.image (roundPoint N k)) := by
  classical
  intro x hx y hy hxy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy
  apply (roundPoint_eq_iff N k x y).mpr
  simpa only [roundPoint_cell] using hxy

end Submission.Obl.br3_critical_sparse_of_kt
