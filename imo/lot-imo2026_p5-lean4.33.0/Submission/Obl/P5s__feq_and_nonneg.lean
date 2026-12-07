import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.P5s.feq_and_nonneg`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.P5s__feq_and_nonneg`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/P5s__feq_and_nonneg/`
belong to this obligation.

## Proof sketch

Write `F x = (f x).1` for `x > 0` and `d x = F x - x` (the *shift*). Admissibility, after
squaring both (positive) sides of the squeezed inequality, gives for all `x, y > 0`:

- **(L)** `4 x (F y) ≤ (F x + y)²`   (from `(F x + y)/2 ≥ sqrt(x·F y)`),
- **(U)** `(F x + y)² ≤ 2 x² + 2 (F y)²`  (from `sqrt((x² + (F y)²)/2) ≥ (F x + y)/2`).

**Functional equation.** Apply (L) and (U) at the pair `(x, y) = (F y, y)` (both `> 0`):
(U) gives `(F(F y) + y)² ≤ 2 (F y)² + 2 (F y)² = 4 (F y)²` and (L) gives
`(F(F y) + y)² ≥ 4 (F y)·(F y) = 4 (F y)²`, hence `(F(F y) + y)² = 4 (F y)²`. Both
`F(F y) + y` and `2 (F y)` are positive, so `F(F y) + y = 2 (F y)`, i.e. `F(F y) = 2 F y − y`.

**Shift nonnegativity.** From the FE, `d (F x) = F(F x) − F x = (2 F x − x) − F x = d x`;
inductively the forward orbit satisfies `F^[k] y = y + k·d y` with `F^[k] y > 0` for all `k`.
If `d y < 0` then `F^[k] y = y + k·d y → −∞`, so for large `k` we have `F^[k] y < 0`,
contradicting `F^[k] y > 0`. Hence `d y ≥ 0`.
-/

theorem Submission.P5s.feq_and_nonneg : ∀ (f : IMO2026P5.PositiveReal → IMO2026P5.PositiveReal), IMO2026P5.IsAdmissible f → (∀ (x : IMO2026P5.PositiveReal), (f (f x)).1 = 2 * (f x).1 - x.1) ∧ (∀ (x : IMO2026P5.PositiveReal), 0 ≤ (f x).1 - x.1) := by
  intro f hadm
  let d := fun (w : IMO2026P5.PositiveReal) => (f w).1 - w.1

  -- Functional equation: (f (f y)).1 = 2 * (f y).1 - y.1 for every y.
  have hFE : ∀ (y : IMO2026P5.PositiveReal), (f (f y)).1 = 2 * (f y).1 - y.1 := by
    intro y
    have ha : 0 < (f y : ℝ) := (f y).2
    have hffy : 0 < (f (f y) : ℝ) := (f (f y)).2
    have hy : 0 < (y : ℝ) := y.2
    let S := (f (f y) : ℝ) + (y : ℝ)
    let a := (f y : ℝ)
    have hSnn : 0 ≤ S := by linarith
    have ha2 : 0 ≤ 2 * a := by linarith
    -- (U) at (f y, y): S² ≤ 2 a² + 2 a² = (2 a)².
    have hU : S ^ 2 ≤ (2 * a) ^ 2 := by
      have h : Real.sqrt (((f y : ℝ) ^ 2 + (f y : ℝ) ^ 2) / 2) ≥ S / 2 := (hadm (f y) y).1
      have hsq : Real.sqrt (((f y : ℝ) ^ 2 + (f y : ℝ) ^ 2) / 2) = a := by
        have : ((f y : ℝ) ^ 2 + (f y : ℝ) ^ 2) / 2 = a ^ 2 := by ring
        rw [this]
        exact Real.sqrt_sq (le_of_lt ha)
      rw [hsq] at h
      have hlin : S ≤ 2 * a := by linarith
      nlinarith [hlin, hSnn, ha2]
    -- (L) at (f y, y): S² ≥ 4 a·a = (2 a)².
    have hL : (2 * a) ^ 2 ≤ S ^ 2 := by
      have h : S / 2 ≥ Real.sqrt ((f y : ℝ) * (f y : ℝ)) := (hadm (f y) y).2
      have hsq : Real.sqrt ((f y : ℝ) * (f y : ℝ)) = a := by
        have : (f y : ℝ) * (f y : ℝ) = a ^ 2 := by ring
        rw [this]
        exact Real.sqrt_sq (le_of_lt ha)
      rw [hsq] at h
      have hlin : 2 * a ≤ S := by linarith
      nlinarith [hlin, hSnn, ha2]
    -- Squeeze: S² = (2 a)²; with S ≥ 0 and 2 a ≥ 0, take positive square roots.
    have heq : S ^ 2 = (2 * a) ^ 2 := le_antisymm hU hL
    have hsum : (f (f y) : ℝ) + (y : ℝ) = 2 * (f y : ℝ) := by
      have hS2 : S * S = (2 * a) * (2 * a) := by
        rw [← pow_two, ← pow_two]
        exact heq
      simpa [S, a] using (mul_self_inj hSnn ha2).mp hS2
    linarith

  -- d is preserved by one step of the orbit: d (f w) = d w.
  have hdf : ∀ (w : IMO2026P5.PositiveReal), d (f w) = d w := by
    intro w
    simp only [d]
    rw [hFE w]
    ring

  constructor
  · exact hFE
  · -- Shift nonnegativity: 0 ≤ (f y).1 - y.1 for every y.
    intro y
    by_contra hneg
    have hneg' : d y < 0 := by simpa [d] using not_le.mp hneg
    -- d is constant on the whole forward orbit: d (f^[k] y) = d y.
    have hdconst : ∀ (k : ℕ), d (f^[k] y) = d y := by
      intro k
      induction k with
      | zero => simp [d]
      | succ k ih =>
        have this : f^[k.succ] y = f (f^[k] y) := Function.iterate_succ_apply' f k y
        rw [this]
        rw [hdf]
        exact ih
    -- Orbit formula: (f^[k] y : ℝ) = (y : ℝ) + (k : ℝ) * d y.
    have horbit : ∀ (k : ℕ), (f^[k] y : ℝ) = (y : ℝ) + (k : ℝ) * d y := by
      intro k
      induction k with
      | zero => simp [d]
      | succ k ih =>
        have this : f^[k.succ] y = f (f^[k] y) := Function.iterate_succ_apply' f k y
        rw [this]
        have hstep : (f (f^[k] y) : ℝ) = (f^[k] y : ℝ) + d (f^[k] y) := by
          dsimp only [d]
          ring
        rw [hstep]
        rw [ih]
        rw [hdconst k]
        rw [Nat.cast_add, Nat.cast_one]
        ring
    -- Since d y < 0, the orbit value (y : ℝ) + (k : ℝ) * d y is negative for large k.
    have hc : 0 < -d y := by linarith
    rcases exists_nat_gt ((y : ℝ) / -d y) with ⟨k, hk⟩
    have h1 : (k : ℝ) * (-d y) > (y : ℝ) := by
      calc (k : ℝ) * (-d y) > ((y : ℝ) / -d y) * (-d y) := by gcongr
           _ = (y : ℝ) := div_mul_cancel₀ (y : ℝ) hc.ne'
    have hneg2 : (y : ℝ) + (k : ℝ) * d y < 0 := by
      have hrel : (k : ℝ) * (-d y) = -((k : ℝ) * d y) := by ring
      linarith [h1, hrel]
    -- But f^[k] y is a positive real, while it equals that negative number: contradiction.
    have hpos : 0 < (f^[k] y : ℝ) := (f^[k] y).2
    have heq : (f^[k] y : ℝ) = (y : ℝ) + (k : ℝ) * d y := horbit k
    linarith
