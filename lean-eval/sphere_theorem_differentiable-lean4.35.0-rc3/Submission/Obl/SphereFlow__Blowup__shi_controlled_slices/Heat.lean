import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.ShiBound

open Finset

namespace Submission.Obl.SphereFlow__Blowup__shi_controlled_slices

open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Shi

universe u

section DifferentialRing

variable {Rg : Type u} [CommRing Rg] [Algebra ℝ Rg] {n : ℕ}

/-- The norm evolution estimate retaining the dissipative gradient term. -/
theorem norm_heat_le (D : RFData Rg n) (ev : Rg →ₐ[ℝ] ℝ) {k : ℕ}
    (S : Ten Rg n k) (BS BH BD : ℝ) (hBS : 0 ≤ BS) (hBD : 0 ≤ BD)
    (hP : ∀ a b, |ev (D.P a b)| ≤ 1)
    (hS : ∀ J, |ev (S J)| ≤ BS)
    (hH : ∀ J, |ev (D.heat S J)| ≤ BH)
    (hDP : ∀ a b, |ev (D.dt (D.P a b))| ≤ BD) :
    ev (D.dt (inner D.P S S)) - ev (D.lap0 (inner D.P S S)) ≤
      -2 * ev (inner D.P (D.cv S) (D.cv S)) +
        2 * ((n : ℝ) ^ k * (n : ℝ) ^ k * (BS * BH)) +
        (n : ℝ) ^ k * (n : ℝ) ^ k * ((k * BD) * BS * BS) := by
  have hheat : |ev (inner D.P S (D.heat S))| ≤
      (n : ℝ) ^ k * (n : ℝ) ^ k * (BS * BH) := by
    rw [sb_ev_inner]
    simpa only [one_pow, one_mul] using
      sb_abs_inner_le _ _ _ 1 BS BH zero_le_one hBS hP hS hH
  have htime : |ev (∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
        D.dt (∏ l, D.P (J l) (L l)) * S J * S L)| ≤
      (n : ℝ) ^ k * (n : ℝ) ^ k * ((k * BD) * BS * BS) := by
    simp only [map_sum, map_mul]
    have hh := sb_abs_sum2_le
      (fun J L : Fin k → Fin n => ev (D.dt (∏ l, D.P (J l) (L l))) * ev (S J) * ev (S L))
      ((k * BD) * BS * BS) (fun J L => by
        have hd := (sb_deriv_prod ev D.dt univ (fun l => D.P (J l) (L l)) 1 BD
          le_rfl hBD (fun l => hP _ _) (fun l => hDP _ _)).2
        simp only [card_univ, Fintype.card_fin, one_pow, mul_one] at hd
        rw [abs_mul, abs_mul]
        exact mul_le_mul
          (mul_le_mul hd (hS J) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hBD))
          (hS L) (abs_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hBD) hBS))
    simpa only [sb_card_tuples] using hh
  have he := congrArg ev (D.inner_evolution S)
  simp only [map_sub, map_add, map_mul, map_ofNat] at he
  have hh := (le_abs_self _).trans hheat
  have hd := (le_abs_self _).trans htime
  linarith

/-- A dimension-dependent heat inequality for a covariant curvature derivative.
The inverse metric entries are assumed bounded by one, as in an orthonormal frame. -/
theorem curvature_heat_bound (n m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Rg : Type u) [CommRing Rg] [Algebra ℝ Rg]
      (D : RFData Rg n) (ev : Rg →ₐ[ℝ] ℝ) (s : ℕ → ℝ),
      (∀ a b, |ev (D.P a b)| ≤ 1) → (∀ j, 0 ≤ s j) →
      (∀ j ≤ m, ∀ J, |ev (D.N j J)| ≤ s j) →
      ev (D.dt (inner D.P (D.N m) (D.N m))) -
          ev (D.lap0 (inner D.P (D.N m) (D.N m))) ≤
        -2 * ev (inner D.P (D.N (m + 1)) (D.N (m + 1))) +
          C * (s m * (∑ j ∈ range (m + 1), s j * s (m - j)) + s 0 * (s m) ^ 2) := by
  obtain ⟨Cf, hCf⟩ := heat_N_bound.{u} n m
  let A : ℝ := 2 * (n : ℝ) ^ (m + 4) * (n : ℝ) ^ (m + 4) * |Cf 1|
  let B : ℝ := 2 * (n : ℝ) ^ (m + 4) * (n : ℝ) ^ (m + 4) * (m + 4) * (n : ℝ) ^ 4
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  intro Rg _ _ D ev s hP hs hN
  let Z : ℝ := ∑ j ∈ range (m + 1), s j * s (m - j)
  have hZ : 0 ≤ Z := sum_nonneg fun j _ => mul_nonneg (hs j) (hs (m - j))
  have hheat : ∀ J, |ev (D.heat (D.N m) J)| ≤ |Cf 1| * Z := by
    intro J
    exact (hCf Rg D ev 1 s zero_le_one hP hs hN J).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hZ)
  have hDP : ∀ a b, |ev (D.dt (D.P a b))| ≤ 2 * (n : ℝ) ^ 4 * s 0 := by
    intro a b
    have hh := D.sb_abs_dtP ev 1 (s 0) zero_le_one hP (hN 0 (Nat.zero_le m)) a b
    convert hh using 1 <;> ring
  have hh := norm_heat_le D ev (D.N m) (s m) (|Cf 1| * Z) (2 * (n : ℝ) ^ 4 * s 0)
    (hs m) (mul_nonneg (by positivity) (hs 0)) hP (hN m le_rfl) hheat hDP
  have hnext : D.cv (D.N m) = D.N (m + 1) := rfl
  rw [hnext] at hh
  have hform : 2 * ((n : ℝ) ^ (m + 4) * (n : ℝ) ^ (m + 4) * (s m * (|Cf 1| * Z))) +
        (n : ℝ) ^ (m + 4) * (n : ℝ) ^ (m + 4) *
          (((m + 4 : ℕ) : ℝ) * (2 * (n : ℝ) ^ 4 * s 0) * s m * s m) =
      A * (s m * Z) + B * (s 0 * (s m) ^ 2) := by
    dsimp [A, B]
    push_cast
    ring
  have hx : 0 ≤ s m * Z := mul_nonneg (hs m) hZ
  have hy : 0 ≤ s 0 * (s m) ^ 2 := mul_nonneg (hs 0) (sq_nonneg _)
  calc ev (D.dt (inner D.P (D.N m) (D.N m))) - ev (D.lap0 (inner D.P (D.N m) (D.N m)))
      ≤ -2 * ev (inner D.P (D.N (m + 1)) (D.N (m + 1))) +
          (A * (s m * Z) + B * (s 0 * (s m) ^ 2)) := by
            rw [← hform]
            linarith [hh]
    _ ≤ -2 * ev (inner D.P (D.N (m + 1)) (D.N (m + 1))) +
          (A + B) * (s m * Z + s 0 * (s m) ^ 2) := by
            nlinarith [mul_nonneg hA hy, mul_nonneg hB hx]


/-- Linearity of the scalar Laplacian. -/
theorem lap0_add (D : RFData Rg n) (f g : Rg) :
    D.lap0 (f + g) = D.lap0 f + D.lap0 g := by
  simp only [RFData.lap0,
    Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.lap,
    RFData.D', map_add, mul_add, sum_add_distrib, add_sub_add_comm]

theorem lap0_smul (D : RFData Rg n) (a : ℝ) (f : Rg) :
    D.lap0 (a • f) = a • D.lap0 f := by
  simp only [RFData.lap0,
    Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.lap,
    RFData.D', Derivation.map_smul, mul_smul_comm, ← smul_sum, ← smul_sub]

/-- The three low-order norm inequalities needed for the Bernstein argument. -/
theorem curvature_three_estimates (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Rg : Type u) [CommRing Rg] [Algebra ℝ Rg]
      (D : RFData Rg n) (ev : Rg →ₐ[ℝ] ℝ) (s : ℕ → ℝ),
      (∀ a b, |ev (D.P a b)| ≤ 1) → (∀ j, 0 ≤ s j) →
      (∀ j J, |ev (D.N j J)| ≤ s j) →
      (∀ j, ev (inner D.P (D.N j) (D.N j)) = (s j) ^ 2) →
      (ev (D.dt (inner D.P (D.N 0) (D.N 0))) - ev (D.lap0 (inner D.P (D.N 0) (D.N 0))) ≤
        -2 * (s 1) ^ 2 + C * (s 0) ^ 3) ∧
      (ev (D.dt (inner D.P (D.N 1) (D.N 1))) - ev (D.lap0 (inner D.P (D.N 1) (D.N 1))) ≤
        -2 * (s 2) ^ 2 + C * s 0 * (s 1) ^ 2) ∧
      (ev (D.dt (inner D.P (D.N 2) (D.N 2))) - ev (D.lap0 (inner D.P (D.N 2) (D.N 2))) ≤
        C * s 0 * (s 2) ^ 2 + C * (s 1) ^ 2 * s 2) := by
  obtain ⟨C₀, hC₀, h₀⟩ := curvature_heat_bound.{u} n 0
  obtain ⟨C₁, hC₁, h₁⟩ := curvature_heat_bound.{u} n 1
  obtain ⟨C₂, hC₂, h₂⟩ := curvature_heat_bound.{u} n 2
  let C : ℝ := 3 * (C₀ + C₁ + C₂ + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC0 : 0 ≤ C - 2 * C₀ := by dsimp [C]; linarith
  have hC1 : 0 ≤ C - 3 * C₁ := by dsimp [C]; linarith
  have hC2 : 0 ≤ C - 3 * C₂ := by dsimp [C]; linarith
  have hC2' : 0 ≤ C - C₂ := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro Rg _ _ D ev s hP hs hN hnorm
  have e0 := h₀ Rg D ev s hP hs (fun j _ => hN j)
  have e1 := h₁ Rg D ev s hP hs (fun j _ => hN j)
  have e2 := h₂ Rg D ev s hP hs (fun j _ => hN j)
  norm_num only [sum_range_succ, sum_range_zero, Nat.reduceAdd, Nat.sub_self,
    Nat.sub_zero, Nat.reduceSub, zero_add, hnorm] at e0 e1 e2
  refine ⟨?_, ?_, ?_⟩
  · have hp := mul_nonneg hC0 (pow_nonneg (hs 0) 3)
    nlinarith
  · have hp := mul_nonneg hC1 (mul_nonneg (hs 0) (sq_nonneg (s 1)))
    nlinarith
  · have hp := mul_nonneg hC2 (mul_nonneg (hs 0) (sq_nonneg (s 2)))
    have hq := mul_nonneg hC2' (mul_nonneg (sq_nonneg (s 1)) (hs 2))
    nlinarith [sq_nonneg (s 3)]

end DifferentialRing

end Submission.Obl.SphereFlow__Blowup__shi_controlled_slices
