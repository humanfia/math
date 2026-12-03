-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Scalar/FinShapes.lean; prior attribution follows.
-- Fine S1 cost weakened to its raw central branch by o005/x0093, 2026-10-21.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Scalar/FinShapes.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Scalar.CutStability
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Terminal
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Compare

/-!
# Finite versions of the two shapes, their scaling and their stability

Own code of session x0827 (o209). `finS1Cost` and `finS2Cost` are the S1/S2 costs on block
arrays, with natural cuts and horizon `n`. They are `n` times the continuum costs of any function
interpolating `h / n` (`finS1Cost_eq_scaled`, `finS2Cost_eq_scaled`). The continuum costs are
stable (`s1Cost_ge_of_close`, `s2Cost_ge_of_close`).
-/

namespace Submission.Obl.br3_ren_wang.Narrow.Scalar

open Submission.Lib.BR3ChartChainCuts (cutCost)

/-- The finite full inherited floor. -/
noncomputable def innerFullNat (h : ℕ → ℝ) (α γ : ℝ) (a c u p q : ℕ) : ℝ :=
  h (a + u) - h a + cutCost α γ ((q : ℝ) - p) (h (a + p) - h (a + u)) (h (a + q) - h (a + u))
    ((u : ℝ) + c - q)

/-- The finite S1 cost. -/
noncomputable def finS1Cost (n : ℕ) (h : ℕ → ℝ) (s γ α β : ℝ) (a c oP oQ u v p q r z : ℕ) : ℝ :=
  windowCostNat h (s / 2 - γ) 0 a oP oQ +
    tubeOuterCost β γ ((v : ℝ) - u) (innerFullNat h α γ a c u p q) (innerFullNat h α γ a c v r z)
      ((n : ℝ) - a - c - v)

/-- The finite S2 cut ranges. -/
def FinCuts2In (n a₁ a₂ oP oQ p q u v : ℕ) : Prop :=
  oP ≤ oQ ∧ oQ ≤ a₁ ∧ a₁ ≤ p ∧ p ≤ q ∧ q ≤ a₂ ∧ a₂ ≤ u ∧ u ≤ v ∧ v ≤ n

/-- The finite S2 cost. -/
noncomputable def finS2Cost (n : ℕ) (h : ℕ → ℝ) (s γ α : ℝ) (a₁ a₂ oP oQ p q u v : ℕ) : ℝ :=
  windowCostNat h (s / 2 - γ) 0 a₁ oP oQ +
    cutCost α γ ((q : ℝ) - p) (h p - h a₁) (h q - h a₁) ((a₂ : ℝ) - q) +
    windowCostNat h (s / 2 - γ) a₂ n u v

theorem windowCostNat_scaled {n : ℕ} (hn : 0 < n) (h : ℕ → ℝ) (H : ℝ → ℝ) (k : ℝ)
    {x y u v : ℕ} (hx : H ((x : ℝ) / n) = h x / n) (hu : H ((u : ℝ) / n) = h u / n)
    (hv : H ((v : ℝ) / n) = h v / n) :
    windowCostNat h k x y u v =
      n * windowCost H k ((x : ℝ) / n) ((y : ℝ) / n) ((u : ℝ) / n) ((v : ℝ) / n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold windowCostNat windowCost
  rw [hx, hu, hv]
  field_simp

theorem innerFullNat_scaled {n : ℕ} (hn : 0 < n) (h : ℕ → ℝ) (H : ℝ → ℝ) (α γ : ℝ)
    {a c u p q : ℕ} (hH : ∀ j : ℕ, j ≤ n → H ((j : ℝ) / n) = h j / n)
    (hle : a + u ≤ n ∧ a + p ≤ n ∧ a + q ≤ n ∧ a ≤ n) :
    innerFullNat h α γ a c u p q =
      n * innerFull H α γ ((a : ℝ) / n) ((c : ℝ) / n) ((u : ℝ) / n) ((p : ℝ) / n)
        ((q : ℝ) / n) := by
  obtain ⟨h1, h2, h3, h4⟩ := hle
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn' : (n : ℝ) ≠ 0 := hnpos.ne'
  have hadd : ∀ x y : ℕ, (x : ℝ) / n + (y : ℝ) / n = ((x + y : ℕ) : ℝ) / n := by
    intro x y; push_cast; ring
  unfold innerFullNat innerFull
  rw [hadd a u, hadd a p, hadd a q, hH _ h1, hH _ h2, hH _ h3, hH _ h4]
  have eA : h (a + p) / n - h (a + u) / n = (h (a + p) - h (a + u)) / n := by ring
  have eB : h (a + q) / n - h (a + u) / n = (h (a + q) - h (a + u)) / n := by ring
  have eL : (q : ℝ) / n - (p : ℝ) / n = ((q : ℝ) - p) / n := by ring
  have eT : (u : ℝ) / n + (c : ℝ) / n - (q : ℝ) / n = ((u : ℝ) + c - q) / n := by ring
  rw [eA, eB, eL, eT]
  have hsm := cutCost_smul (p := α) (γ := γ) (l := ((q : ℝ) - p) / n)
    (A := (h (a + p) - h (a + u)) / n) (B := (h (a + q) - h (a + u)) / n)
    (t := ((u : ℝ) + c - q) / n) hnpos
  have e1 : (n : ℝ) * (((q : ℝ) - p) / n) = (q : ℝ) - p := by field_simp
  have e2 : (n : ℝ) * ((h (a + p) - h (a + u)) / n) = h (a + p) - h (a + u) := by field_simp
  have e3 : (n : ℝ) * ((h (a + q) - h (a + u)) / n) = h (a + q) - h (a + u) := by field_simp
  have e4 : (n : ℝ) * (((u : ℝ) + c - q) / n) = (u : ℝ) + c - q := by field_simp
  rw [e1, e2, e3, e4] at hsm
  rw [hsm]
  field_simp

theorem finS1Cost_eq_scaled {n : ℕ} (hn : 0 < n) (h : ℕ → ℝ) (H : ℝ → ℝ)
    (hH : ∀ j : ℕ, j ≤ n → H ((j : ℝ) / n) = h j / n) (s γ α β : ℝ)
    {a c oP oQ u v p q r z : ℕ} (hcut : FinCutsIn n a c oP oQ u v p q r z) :
    finS1Cost n h s γ α β a c oP oQ u v p q r z =
      n * s1Cost H s γ α β ((a : ℝ) / n) ((c : ℝ) / n) ((oP : ℝ) / n) ((oQ : ℝ) / n)
        ((u : ℝ) / n) ((v : ℝ) / n) ((p : ℝ) / n) ((q : ℝ) / n) ((r : ℝ) / n) ((z : ℝ) / n) := by
  obtain ⟨hPQ, hQa, huv, hv, hup, hpq, hq, hvr, hrz, hz⟩ := hcut
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn' : (n : ℝ) ≠ 0 := hnpos.ne'
  have h0 : H 0 = h 0 / n := by simpa using hH 0 (Nat.zero_le n)
  have hw := windowCostNat_scaled hn h H (s / 2 - γ) (x := 0) (y := a) (u := oP) (v := oQ)
    (by simpa using h0) (hH _ (by omega)) (hH _ (by omega))
  have hiu := innerFullNat_scaled hn h H α γ (c := c) hH
    (show a + u ≤ n ∧ a + p ≤ n ∧ a + q ≤ n ∧ a ≤ n by omega)
  have hiv := innerFullNat_scaled hn h H α γ (c := c) hH
    (show a + v ≤ n ∧ a + r ≤ n ∧ a + z ≤ n ∧ a ≤ n by omega)
  unfold finS1Cost s1Cost
  rw [hw, hiu, hiv]
  have eL : (v : ℝ) - u = n * ((v : ℝ) / n - (u : ℝ) / n) := by field_simp
  have eT : (n : ℝ) - a - c - v = n * (1 - (a : ℝ) / n - (c : ℝ) / n - (v : ℝ) / n) := by
    field_simp
  rw [eL, eT, tubeOuterCost_smul hnpos]
  simp only [Nat.cast_zero, zero_div]
  ring

theorem finS2Cost_eq_scaled {n : ℕ} (hn : 0 < n) (h : ℕ → ℝ) (H : ℝ → ℝ)
    (hH : ∀ j : ℕ, j ≤ n → H ((j : ℝ) / n) = h j / n) (s γ α : ℝ)
    {a₁ a₂ oP oQ p q u v : ℕ} (hcut : FinCuts2In n a₁ a₂ oP oQ p q u v) :
    finS2Cost n h s γ α a₁ a₂ oP oQ p q u v =
      n * s2Cost H s γ α ((a₁ : ℝ) / n) ((a₂ : ℝ) / n) ((oP : ℝ) / n) ((oQ : ℝ) / n)
        ((p : ℝ) / n) ((q : ℝ) / n) ((u : ℝ) / n) ((v : ℝ) / n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcut
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn' : (n : ℝ) ≠ 0 := hnpos.ne'
  have h0 : H 0 = h 0 / n := by simpa using hH 0 (Nat.zero_le n)
  have hw1 := windowCostNat_scaled hn h H (s / 2 - γ) (x := 0) (y := a₁) (u := oP) (v := oQ)
    (by simpa using h0) (hH _ (by omega)) (hH _ (by omega))
  have hw3 := windowCostNat_scaled hn h H (s / 2 - γ) (x := a₂) (y := n) (u := u) (v := v)
    (hH _ (by omega)) (hH _ (by omega)) (hH _ h8)
  unfold finS2Cost s2Cost
  rw [hw1, hw3, hH p (by omega), hH q (by omega), hH a₁ (by omega)]
  have eL : (q : ℝ) - p = n * ((q : ℝ) / n - (p : ℝ) / n) := by field_simp
  have eA : h p - h a₁ = n * (h p / n - h a₁ / n) := by field_simp
  have eB : h q - h a₁ = n * (h q / n - h a₁ / n) := by field_simp
  have eT : (a₂ : ℝ) - q = n * ((a₂ : ℝ) / n - (q : ℝ) / n) := by field_simp
  rw [eL, eA, eB, eT, cutCost_smul hnpos]
  have e1 : ((n : ℕ) : ℝ) / n = 1 := div_self hn'
  simp only [Nat.cast_zero, zero_div, e1]
  ring

/-- Two-sided stability of `cutCost` with lengths in `[0, 1]`. -/
theorem abs_cutCost_sub_le {p₁ p₂ γ L₁ L₂ A₁ A₂ B₁ B₂ t₁ t₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₁1 : p₁ ≤ 1) (hp₂ : 0 < p₂) (hp₂1 : p₂ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hL₁ : 0 ≤ L₁) (hL₁1 : L₁ ≤ 1) (hL₂ : 0 ≤ L₂) (hL₂1 : L₂ ≤ 1) :
    |cutCost p₂ γ L₂ A₂ B₂ t₂ - cutCost p₁ γ L₁ A₁ B₁ t₁| ≤
      |A₂ - A₁| + |B₂ - B₁| + |t₂ - t₁| + 2 * |L₂ - L₁| + |p₂ - p₁| := by
  have h1 := cutCost_sub_le (p₁ := p₁) (p₂ := p₂) (γ := γ) (L₁ := L₁) (L₂ := L₂) (A₁ := A₁)
    (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) (t₁ := t₁) (t₂ := t₂) hp₁ hp₂ hp₂1 hγ0 hγ1 hL₁
  have h2 := cutCost_sub_le (p₁ := p₂) (p₂ := p₁) (γ := γ) (L₁ := L₂) (L₂ := L₁) (A₁ := A₂)
    (A₂ := A₁) (B₁ := B₂) (B₂ := B₁) (t₁ := t₂) (t₂ := t₁) hp₂ hp₁ hp₁1 hγ0 hγ1 hL₂
  have hp := abs_nonneg (p₂ - p₁)
  have e1 : L₁ * |p₂ - p₁| ≤ |p₂ - p₁| := by nlinarith
  have e2 : L₂ * |p₁ - p₂| ≤ |p₂ - p₁| := by rw [abs_sub_comm]; nlinarith
  rw [abs_sub_comm A₁, abs_sub_comm B₁, abs_sub_comm t₁, abs_sub_comm L₁] at h2
  rw [abs_le]
  constructor <;> linarith

/-- Stability of the S1 cost. -/
theorem s1Cost_ge_of_close (H₁ H₂ : ℝ → ℝ) {s γ α₁ α₂ β₁ β₂ : ℝ}
    {a₁ c₁ oP₁ oQ₁ u₁ v₁ p₁ q₁ r₁ z₁ a₂ c₂ oP₂ oQ₂ u₂ v₂ p₂ q₂ r₂ z₂ κ ρ μ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hα₁ : 0 < α₁) (hα₁1 : α₁ ≤ 1) (hα₂ : 0 < α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ ≤ 1)
    (dα : |α₂ - α₁| ≤ μ) (dβ : |β₂ - β₁| ≤ μ)
    (e1 : |H₁ oP₁ - H₂ oP₂| ≤ κ) (e2 : |H₁ oQ₁ - H₂ oQ₂| ≤ κ) (e3 : |H₁ 0 - H₂ 0| ≤ κ)
    (e4 : |H₁ (a₁ + u₁) - H₂ (a₂ + u₂)| ≤ κ) (e5 : |H₁ (a₁ + v₁) - H₂ (a₂ + v₂)| ≤ κ)
    (e6 : |H₁ (a₁ + p₁) - H₂ (a₂ + p₂)| ≤ κ) (e7 : |H₁ (a₁ + q₁) - H₂ (a₂ + q₂)| ≤ κ)
    (e8 : |H₁ (a₁ + r₁) - H₂ (a₂ + r₂)| ≤ κ) (e9 : |H₁ (a₁ + z₁) - H₂ (a₂ + z₂)| ≤ κ)
    (e10 : |H₁ a₁ - H₂ a₂| ≤ κ)
    (da : |a₁ - a₂| ≤ ρ) (dc : |c₁ - c₂| ≤ ρ) (doP : |oP₁ - oP₂| ≤ ρ) (doQ : |oQ₁ - oQ₂| ≤ ρ)
    (du : |u₁ - u₂| ≤ ρ) (dv : |v₁ - v₂| ≤ ρ) (dp : |p₁ - p₂| ≤ ρ) (dq : |q₁ - q₂| ≤ ρ)
    (dr : |r₁ - r₂| ≤ ρ) (dz : |z₁ - z₂| ≤ ρ)
    (l1 : 0 ≤ q₁ - p₁) (l1' : q₁ - p₁ ≤ 1) (l2 : 0 ≤ q₂ - p₂) (l2' : q₂ - p₂ ≤ 1)
    (l3 : 0 ≤ z₁ - r₁) (l3' : z₁ - r₁ ≤ 1) (l4 : 0 ≤ z₂ - r₂) (l4' : z₂ - r₂ ≤ 1)
    (l5 : 0 ≤ v₁ - u₁) (l5' : v₁ - u₁ ≤ 1) :
    s1Cost H₂ s γ α₂ β₂ a₂ c₂ oP₂ oQ₂ u₂ v₂ p₂ q₂ r₂ z₂ - (14 * κ + 26 * ρ + 3 * μ) ≤
      s1Cost H₁ s γ α₁ β₁ a₁ c₁ oP₁ oQ₁ u₁ v₁ p₁ q₁ r₁ z₁ := by
  have hk : |s / 2 - γ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  -- the head
  have tO := mul_sub_mul_le_abs (x := oQ₂ - oP₂) (y := oQ₁ - oP₁) hk
  have aO : |oQ₂ - oP₂ - (oQ₁ - oP₁)| ≤ 2 * ρ := by
    rw [abs_le] at doP doQ ⊢; constructor <;> linarith
  have hhead : windowCost H₂ (s / 2 - γ) 0 a₂ oP₂ oQ₂ - (2 * κ + 4 * ρ) ≤
      windowCost H₁ (s / 2 - γ) 0 a₁ oP₁ oQ₁ := by
    unfold windowCost
    have e1' := e1; have e2' := e2; have e3' := e3; have da' := da; have doQ' := doQ
    rw [abs_le] at e1' e2' e3' da' doQ'
    have := tO.trans aO
    linarith
  -- the inner floors
  have inner : ∀ {x₁ x₂ y₁ y₂ w₁ w₂ : ℝ},
      |H₁ (a₁ + x₁) - H₂ (a₂ + x₂)| ≤ κ → |H₁ (a₁ + y₁) - H₂ (a₂ + y₂)| ≤ κ →
      |H₁ (a₁ + w₁) - H₂ (a₂ + w₂)| ≤ κ → |x₁ - x₂| ≤ ρ → |y₁ - y₂| ≤ ρ → |w₁ - w₂| ≤ ρ →
      0 ≤ w₁ - y₁ → w₁ - y₁ ≤ 1 → 0 ≤ w₂ - y₂ → w₂ - y₂ ≤ 1 →
      |innerFull H₂ α₂ γ a₂ c₂ x₂ y₂ w₂ - innerFull H₁ α₁ γ a₁ c₁ x₁ y₁ w₁| ≤
        6 * κ + 7 * ρ + μ := by
    intro x₁ x₂ y₁ y₂ w₁ w₂ hx hy hw dx dy dw m1 m1' m2 m2'
    have hc := abs_cutCost_sub_le (p₁ := α₁) (p₂ := α₂) (γ := γ) (L₁ := w₁ - y₁)
      (L₂ := w₂ - y₂) (A₁ := H₁ (a₁ + y₁) - H₁ (a₁ + x₁)) (A₂ := H₂ (a₂ + y₂) - H₂ (a₂ + x₂))
      (B₁ := H₁ (a₁ + w₁) - H₁ (a₁ + x₁)) (B₂ := H₂ (a₂ + w₂) - H₂ (a₂ + x₂))
      (t₁ := x₁ + c₁ - w₁) (t₂ := x₂ + c₂ - w₂) hα₁ hα₁1 hα₂ hα₂1 hγ0 hγ1 m1 m1' m2 m2'
    have bA : |H₂ (a₂ + y₂) - H₂ (a₂ + x₂) - (H₁ (a₁ + y₁) - H₁ (a₁ + x₁))| ≤ 2 * κ := by
      rw [abs_le] at hx hy ⊢; constructor <;> linarith
    have bB : |H₂ (a₂ + w₂) - H₂ (a₂ + x₂) - (H₁ (a₁ + w₁) - H₁ (a₁ + x₁))| ≤ 2 * κ := by
      rw [abs_le] at hx hw ⊢; constructor <;> linarith
    have bT : |x₂ + c₂ - w₂ - (x₁ + c₁ - w₁)| ≤ 3 * ρ := by
      rw [abs_le] at dx dc dw ⊢; constructor <;> linarith
    have bL : |w₂ - y₂ - (w₁ - y₁)| ≤ 2 * ρ := by
      rw [abs_le] at dy dw ⊢; constructor <;> linarith
    unfold innerFull
    have hx' := hx; have e10' := e10
    rw [abs_le] at hx' e10' hc ⊢
    constructor <;> linarith
  have Xu := inner e4 e6 e7 du dp dq l1 l1' l2 l2'
  have Xv := inner e5 e8 e9 dv dr dz l3 l3' l4 l4'
  -- the chart
  have hch := tubeOuterCost_sub_le (p₁ := β₁) (p₂ := β₂) (γ := γ) (L₁ := v₁ - u₁) (L₂ := v₂ - u₂)
    (A₁ := innerFull H₁ α₁ γ a₁ c₁ u₁ p₁ q₁) (A₂ := innerFull H₂ α₂ γ a₂ c₂ u₂ p₂ q₂)
    (B₁ := innerFull H₁ α₁ γ a₁ c₁ v₁ r₁ z₁) (B₂ := innerFull H₂ α₂ γ a₂ c₂ v₂ r₂ z₂)
    (t₁ := 1 - a₁ - c₁ - v₁) (t₂ := 1 - a₂ - c₂ - v₂) hβ₁ hβ₂ hβ₂1 hγ0 hγ1 l5
  have bT : |1 - a₂ - c₂ - v₂ - (1 - a₁ - c₁ - v₁)| ≤ 3 * ρ := by
    rw [abs_le] at da dc dv ⊢; constructor <;> linarith
  have bL : |v₂ - u₂ - (v₁ - u₁)| ≤ 2 * ρ := by
    rw [abs_le] at du dv ⊢; constructor <;> linarith
  have bβ : (v₁ - u₁) * |β₂ - β₁| ≤ μ := by
    have := abs_nonneg (β₂ - β₁)
    nlinarith
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans da
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans e10
  have hμ0 : 0 ≤ μ := (abs_nonneg _).trans dα
  unfold s1Cost
  linarith

/-- Stability of the S2 cost. -/
theorem s2Cost_ge_of_close (H₁ H₂ : ℝ → ℝ) {s γ α₁ α₂ : ℝ}
    {a₁ b₁ oP₁ oQ₁ p₁ q₁ u₁ v₁ a₂ b₂ oP₂ oQ₂ p₂ q₂ u₂ v₂ κ ρ μ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hα₁ : 0 < α₁) (hα₁1 : α₁ ≤ 1) (hα₂ : 0 < α₂) (hα₂1 : α₂ ≤ 1) (dα : |α₂ - α₁| ≤ μ)
    (e1 : |H₁ oP₁ - H₂ oP₂| ≤ κ) (e2 : |H₁ oQ₁ - H₂ oQ₂| ≤ κ) (e3 : |H₁ 0 - H₂ 0| ≤ κ)
    (e4 : |H₁ a₁ - H₂ a₂| ≤ κ) (e5 : |H₁ p₁ - H₂ p₂| ≤ κ) (e6 : |H₁ q₁ - H₂ q₂| ≤ κ)
    (e7 : |H₁ b₁ - H₂ b₂| ≤ κ) (e8 : |H₁ u₁ - H₂ u₂| ≤ κ) (e9 : |H₁ v₁ - H₂ v₂| ≤ κ)
    (da : |a₁ - a₂| ≤ ρ) (db : |b₁ - b₂| ≤ ρ) (doP : |oP₁ - oP₂| ≤ ρ) (doQ : |oQ₁ - oQ₂| ≤ ρ)
    (dp : |p₁ - p₂| ≤ ρ) (dq : |q₁ - q₂| ≤ ρ) (du : |u₁ - u₂| ≤ ρ) (dv : |v₁ - v₂| ≤ ρ)
    (l1 : 0 ≤ q₁ - p₁) (l1' : q₁ - p₁ ≤ 1) (l2 : 0 ≤ q₂ - p₂) (l2' : q₂ - p₂ ≤ 1) :
    s2Cost H₂ s γ α₂ a₂ b₂ oP₂ oQ₂ p₂ q₂ u₂ v₂ - (10 * κ + 14 * ρ + μ) ≤
      s2Cost H₁ s γ α₁ a₁ b₁ oP₁ oQ₁ p₁ q₁ u₁ v₁ := by
  have hk : |s / 2 - γ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have tO := mul_sub_mul_le_abs (x := oQ₂ - oP₂) (y := oQ₁ - oP₁) hk
  have aO : |oQ₂ - oP₂ - (oQ₁ - oP₁)| ≤ 2 * ρ := by
    rw [abs_le] at doP doQ ⊢; constructor <;> linarith
  have tU := mul_sub_mul_le_abs (x := v₂ - u₂) (y := v₁ - u₁) hk
  have aU : |v₂ - u₂ - (v₁ - u₁)| ≤ 2 * ρ := by
    rw [abs_le] at du dv ⊢; constructor <;> linarith
  have hc := abs_cutCost_sub_le (p₁ := α₁) (p₂ := α₂) (γ := γ) (L₁ := q₁ - p₁) (L₂ := q₂ - p₂)
    (A₁ := H₁ p₁ - H₁ a₁) (A₂ := H₂ p₂ - H₂ a₂) (B₁ := H₁ q₁ - H₁ a₁) (B₂ := H₂ q₂ - H₂ a₂)
    (t₁ := b₁ - q₁) (t₂ := b₂ - q₂) hα₁ hα₁1 hα₂ hα₂1 hγ0 hγ1 l1 l1' l2 l2'
  have bA : |H₂ p₂ - H₂ a₂ - (H₁ p₁ - H₁ a₁)| ≤ 2 * κ := by
    rw [abs_le] at e4 e5 ⊢; constructor <;> linarith
  have bB : |H₂ q₂ - H₂ a₂ - (H₁ q₁ - H₁ a₁)| ≤ 2 * κ := by
    rw [abs_le] at e4 e6 ⊢; constructor <;> linarith
  have bT : |b₂ - q₂ - (b₁ - q₁)| ≤ 2 * ρ := by
    rw [abs_le] at db dq ⊢; constructor <;> linarith
  have bL : |q₂ - p₂ - (q₁ - p₁)| ≤ 2 * ρ := by
    rw [abs_le] at dp dq ⊢; constructor <;> linarith
  unfold s2Cost windowCost
  rw [abs_le] at e1 e2 e3 e7 e8 e9 da db doQ dv hc
  have := tO.trans aO
  have := tU.trans aU
  linarith

end Submission.Obl.br3_ren_wang.Narrow.Scalar
