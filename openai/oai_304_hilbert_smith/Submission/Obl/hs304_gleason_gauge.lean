import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_gleason_gauge.ChainLength
import Submission.Obl.hs304_escape_products
import Submission.Obl.hs304_escape_commutators
set_option linter.unusedVariables false

/-!
# `Submission.hs304_gleason_gauge`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_gleason_gauge`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_gleason_gauge/`
belong to this obligation.
-/

theorem Submission.hs304_gleason_gauge : ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G], (∃ U ∈ nhds (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥) → (∃ (l : G → ℝ) (r C : ℝ), (∀ x, 0 ≤ l x) ∧ (∀ x, l x = 0 ↔ x = 1) ∧ (∀ x, l x⁻¹ = l x) ∧ (∀ x y, l (x * y) ≤ l x + l y) ∧ Continuous l ∧ (∀ U : Set G, U ∈ nhds (1 : G) → ∃ ε : ℝ, 0 < ε ∧ {x : G | l x < ε} ⊆ U) ∧ 0 < r ∧ 1 ≤ C ∧ (∀ (x : G) (n : ℕ), (∀ i : ℕ, i ≤ n → l (x ^ i) < r) → (n : ℝ) * l x ≤ C * l (x ^ n)) ∧ (∀ x y : G, l x < r → l y < r → l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)) := by
  intro G _ _ _ _ _ _ hNSS
  obtain ⟨K, q, A, s, P, hKc, hKn, hKinv, hKnss, hq, hzero, hinv,
    hwindow, h0, hbasis, hA, hs, hP, hprod, hpower⟩ :=
    Submission.hs304_escape_products hNSS
  obtain ⟨t, D, ht, hD, hcomm⟩ :=
    Submission.hs304_escape_commutators K q hKc hKn hKinv hKnss hq hwindow
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hP0 : 0 ≤ P := le_trans zero_le_one hP
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  let l := Submission.Obl.hs304_gleason_gauge.chainNorm q hq hzero hinv A hA0 hprod
  let r : ℝ := min s t / A
  let C : ℝ := max 1 (max (P * A) (D * A * A))
  have hl0 (x : G) : 0 ≤ l x := apply_nonneg l x
  have hlq (x : G) : l x ≤ q x :=
    Submission.Obl.hs304_gleason_gauge.chainLength_le q hq x
  have hql (x : G) : q x ≤ A * l x :=
    Submission.Obl.hs304_gleason_gauge.cost_le_chainLength q A hA0 hprod x
  have hsmall (x : G) (hx : l x < r) : q x < min s t := by
    apply lt_of_le_of_lt (hql x)
    simpa only [mul_comm] using (lt_div_iff₀ hA0).mp hx
  have hPC : P * A ≤ C :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hDC : D * A * A ≤ C :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨l, r, C, hl0, ?_, ?_, ?_, ?_, ?_, ?_, le_max_left _ _, ?_, ?_⟩
  · exact Submission.Obl.hs304_gleason_gauge.chainLength_eq_zero q hq hzero A hA0 hprod
  · exact Submission.Obl.hs304_gleason_gauge.chainLength_inv q hq hinv
  · exact Submission.Obl.hs304_gleason_gauge.chainLength_mul q hq
  · exact Submission.Obl.hs304_gleason_gauge.chainNorm_continuous
      q hq hzero hinv A hA0 hprod h0
  · exact Submission.Obl.hs304_gleason_gauge.chainLength_basis q A hA0 hprod hbasis
  · exact div_pos (lt_min hs ht) hA0
  · intro x n hx
    have hp := hpower x n (fun i hi =>
      lt_of_lt_of_le (hsmall (x ^ i) (hx i hi)) (min_le_left _ _))
    calc
      (n : ℝ) * l x ≤ (n : ℝ) * q x :=
        mul_le_mul_of_nonneg_left (hlq x) (Nat.cast_nonneg n)
      _ ≤ P * q (x ^ n) := hp
      _ ≤ P * (A * l (x ^ n)) := mul_le_mul_of_nonneg_left (hql (x ^ n)) hP0
      _ = (P * A) * l (x ^ n) := by ring
      _ ≤ C * l (x ^ n) := mul_le_mul_of_nonneg_right hPC (hl0 _)
  · intro x y hx hy
    have hc := hcomm x y
      (lt_of_lt_of_le (hsmall x hx) (min_le_right _ _))
      (lt_of_lt_of_le (hsmall y hy) (min_le_right _ _))
    calc
      l (x * y * x⁻¹ * y⁻¹) ≤ q (x * y * x⁻¹ * y⁻¹) := hlq _
      _ ≤ D * q x * q y := hc
      _ ≤ D * (A * l x) * (A * l y) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (hql x) hD0
        · exact hql y
        · exact hq y
        · positivity
      _ = (D * A * A) * l x * l y := by ring
      _ ≤ C * l x * l y := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hDC (hl0 x)) (hl0 y)
