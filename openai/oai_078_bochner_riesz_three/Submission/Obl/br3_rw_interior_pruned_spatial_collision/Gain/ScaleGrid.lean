import Mathlib
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/ScaleGrid.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0620; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).

/-!
# Dyadic scale grids for the frozen collision statistic

Own code (x0620). Finite real-variable facts used to pass from collision bounds of the
frozen statistic `W (ρ^b) (ρ^(1-b))` at a dyadic family of exponents `b` to
nonconcentration of retained slope laws at every scale.

* `exists_level_exponent`: for `Δ * Δ = ρ` and an integer `n ≥ 1` with `n Δ ≤ ρ^β`
  there is `b ∈ [β, 1/2]` with `ρ^b = n Δ` and `ρ^(1-b) = Δ / n`. With `n = 2^j` the
  spatial meshes `Δ / 2^j` refine the `Δ`-grid and the slope meshes `2^j Δ` are unions of
  `Δ`-bins.
* `geom_budget_le`: the removal budget `∑_{j ≤ J} (2^j Δ)^q` is at most
  `(2^(J+1) Δ)^q / (2^q - 1)`.
* `weight_le_of_dyadic_caps`: caps on the bins `⌊θ / (2^j Δ)⌋` for `j ≤ J` and a global
  power cap at large radii give a power cap with the better exponent at all radii in
  `[Δ, 1]`.
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain

open Finset

/-- An interval of length `2 r ≤ h` meets at most two bins `⌊· / h⌋`. -/
theorem floor_div_mem_two {h r z θ : ℝ} (hh : 0 < h) (hrh : 2 * r ≤ h)
    (hθ : |θ - z| ≤ r) :
    ⌊θ / h⌋ = ⌊(z - r) / h⌋ ∨ ⌊θ / h⌋ = ⌊(z - r) / h⌋ + 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hθ
  have hlo : (z - r) / h ≤ θ / h := div_le_div_of_nonneg_right (by linarith) hh.le
  have hhi : θ / h - (z - r) / h ≤ 1 := by
    rw [← sub_div, div_le_one hh]
    linarith
  have ha := Int.floor_mono hlo
  have hb : θ / h < ((⌊(z - r) / h⌋ + 2 : ℤ) : ℝ) := by
    push_cast
    linarith [Int.lt_floor_add_one ((z - r) / h)]
  have := Int.floor_lt.mpr hb
  omega

/-- The weight of an interval of length `2 r ≤ h` is at most twice a cap on the
`h`-bins. -/
theorem interval_weight_le_two_bins {α : Type*} (D : Finset α) (θ w : α → ℝ)
    (hw : ∀ a ∈ D, 0 ≤ w a) {h r z c : ℝ} (hh : 0 < h) (hrh : 2 * r ≤ h)
    (hcap : ∀ k : ℤ, ∑ a ∈ D.filter (fun a => ⌊θ a / h⌋ = k), w a ≤ c) :
    ∑ a ∈ D.filter (fun a => |θ a - z| ≤ r), w a ≤ 2 * c := by
  classical
  set k0 := ⌊(z - r) / h⌋
  have hsub : D.filter (fun a => |θ a - z| ≤ r) ⊆
      D.filter (fun a => ⌊θ a / h⌋ = k0) ∪ D.filter (fun a => ⌊θ a / h⌋ = k0 + 1) := by
    intro a ha
    obtain ⟨haD, hat⟩ := mem_filter.mp ha
    rcases floor_div_mem_two hh hrh hat with h0 | h1
    · exact mem_union_left _ (mem_filter.mpr ⟨haD, h0⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨haD, h1⟩)
  have hnn : ∀ a ∈ D.filter (fun a => ⌊θ a / h⌋ = k0) ∪
      D.filter (fun a => ⌊θ a / h⌋ = k0 + 1), 0 ≤ w a := by
    intro a ha
    rcases mem_union.mp ha with h' | h'
    · exact hw a (mem_filter.mp h').1
    · exact hw a (mem_filter.mp h').1
  calc ∑ a ∈ D.filter (fun a => |θ a - z| ≤ r), w a
      ≤ ∑ a ∈ D.filter (fun a => ⌊θ a / h⌋ = k0) ∪
          D.filter (fun a => ⌊θ a / h⌋ = k0 + 1), w a :=
        sum_le_sum_of_subset_of_nonneg hsub (fun a ha _ => hnn a ha)
    _ ≤ ∑ a ∈ D.filter (fun a => ⌊θ a / h⌋ = k0), w a +
          ∑ a ∈ D.filter (fun a => ⌊θ a / h⌋ = k0 + 1), w a := by
        have hui := sum_union_inter (s₁ := D.filter (fun a => ⌊θ a / h⌋ = k0))
          (s₂ := D.filter (fun a => ⌊θ a / h⌋ = k0 + 1)) (f := w)
        have h0 : 0 ≤ ∑ a ∈ D.filter (fun a => ⌊θ a / h⌋ = k0) ∩
            D.filter (fun a => ⌊θ a / h⌋ = k0 + 1), w a :=
          sum_nonneg (fun a ha => hw a (mem_filter.mp (mem_inter.mp ha).1).1)
        linarith
    _ ≤ c + c := add_le_add (hcap k0) (hcap (k0 + 1))
    _ = 2 * c := by ring

/-- Dyadic level caps plus a large-radius power cap give a power cap with the improved
exponent `s'` at every radius in `[Δ, 1]`.

The levels are the bins `⌊θ / (2^j Δ)⌋`, `j ≤ J`; each bin carries at most
`c (2^j Δ)^s'`. At radii `r ≥ R₀` the weight of `[z - r, z + r]` is at most `A r^s`;
the top level must reach `2^(J-1) Δ ≥ R₀`. -/
theorem weight_le_of_dyadic_caps {α : Type*} (D : Finset α) (θ w : α → ℝ)
    (hw : ∀ a ∈ D, 0 ≤ w a) {Δ s s' c A R₀ : ℝ} {J : ℕ}
    (hΔ : 0 < Δ) (hss' : s ≤ s') (hs' : 0 ≤ s') (hc : 0 ≤ c) (hA : 0 ≤ A) (hR₀ : 0 < R₀)
    (hJ : R₀ ≤ 2 ^ J * Δ / 2)
    (hcap : ∀ j ≤ J, ∀ k : ℤ,
      ∑ a ∈ D.filter (fun a => ⌊θ a / (2 ^ j * Δ)⌋ = k), w a ≤ c * (2 ^ j * Δ) ^ s')
    (hglob : ∀ z r : ℝ, R₀ ≤ r → r ≤ 1 →
      ∑ a ∈ D.filter (fun a => |θ a - z| ≤ r), w a ≤ A * r ^ s) :
    ∀ z r : ℝ, Δ ≤ r → r ≤ 1 →
      ∑ a ∈ D.filter (fun a => |θ a - z| ≤ r), w a ≤
        max (2 * c * 4 ^ s') (A * R₀ ^ (s - s')) * r ^ s' := by
  intro z r hΔr hr1
  have hr0 : 0 < r := hΔ.trans_le hΔr
  have hrs' : 0 ≤ r ^ s' := (Real.rpow_pos_of_pos hr0 s').le
  by_cases hbig : R₀ ≤ r
  · -- large radii: the global cap, paying `R₀^(s - s')`
    calc ∑ a ∈ D.filter (fun a => |θ a - z| ≤ r), w a ≤ A * r ^ s := hglob z r hbig hr1
      _ = A * r ^ (s - s') * r ^ s' := by
          rw [mul_assoc, ← Real.rpow_add hr0]; ring_nf
      _ ≤ A * R₀ ^ (s - s') * r ^ s' := by
          apply mul_le_mul_of_nonneg_right _ hrs'
          apply mul_le_mul_of_nonneg_left _ hA
          exact Real.rpow_le_rpow_of_nonpos hR₀ hbig (by linarith)
      _ ≤ max (2 * c * 4 ^ s') (A * R₀ ^ (s - s')) * r ^ s' :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hrs'
  · -- small radii: the least dyadic level of mesh at least `2 r`
    push Not at hbig
    have hex : ∃ j : ℕ, 2 * r ≤ 2 ^ j * Δ := ⟨J, by linarith⟩
    obtain ⟨j, hj, hjmin⟩ : ∃ j : ℕ, 2 * r ≤ 2 ^ j * Δ ∧ ∀ i < j, ¬ (2 * r ≤ 2 ^ i * Δ) := by
      classical
      exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
    have hjJ : j ≤ J := by
      by_contra hlt
      push Not at hlt
      exact hjmin J hlt (by linarith)
    have hj0 : j ≠ 0 := by
      rintro rfl
      simp at hj
      linarith
    have hprev : 2 ^ (j - 1) * Δ < 2 * r := by
      have := hjmin (j - 1) (by omega)
      push Not at this
      exact this
    have hmesh : 2 ^ j * Δ ≤ 4 * r := by
      have hpow : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow]; nlinarith
    have hmesh0 : 0 < 2 ^ j * Δ := by positivity
    have h2 := interval_weight_le_two_bins D θ w hw (z := z) hmesh0 hj (hcap j hjJ)
    calc ∑ a ∈ D.filter (fun a => |θ a - z| ≤ r), w a ≤ 2 * (c * (2 ^ j * Δ) ^ s') := h2
      _ ≤ 2 * (c * (4 * r) ^ s') := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_left _ hc
          exact Real.rpow_le_rpow hmesh0.le hmesh hs'
      _ = 2 * c * 4 ^ s' * r ^ s' := by
          rw [Real.mul_rpow (by norm_num) hr0.le]; ring
      _ ≤ max (2 * c * 4 ^ s') (A * R₀ ^ (s - s')) * r ^ s' :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hrs'

/-- Every dyadic level `n Δ ≤ ρ^β` (`n ≥ 1`) is realized by an exponent `b ∈ [β, 1/2]`
of the frozen statistic: `ρ^b = n Δ` and `ρ^(1-b) = Δ / n`. -/
theorem exists_level_exponent {ρ Δ β : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hΔ : 0 < Δ)
    (hΔρ : Δ * Δ = ρ) {n : ℕ} (hn : 1 ≤ n) (hnβ : (n : ℝ) * Δ ≤ ρ ^ β) :
    ∃ b : ℝ, β ≤ b ∧ b ≤ 1 / 2 ∧ ρ ^ b = n * Δ ∧ ρ ^ (1 - b) = Δ / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnΔ : 0 < (n : ℝ) * Δ := mul_pos hn0 hΔ
  have hΔsqrt : Δ = ρ ^ (1 / 2 : ℝ) := by
    rw [← hΔρ, ← Real.sqrt_eq_rpow, Real.sqrt_mul_self hΔ.le]
  refine ⟨Real.logb ρ (n * Δ), ?_, ?_, Real.rpow_logb hρ hρ1.ne hnΔ, ?_⟩
  · -- `n Δ ≤ ρ^β` and `ρ < 1`
    rw [← Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ1, Real.rpow_logb hρ hρ1.ne hnΔ]
    exact hnβ
  · rw [← Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ1, Real.rpow_logb hρ hρ1.ne hnΔ,
      ← hΔsqrt]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  · rw [Real.rpow_sub hρ, Real.rpow_one, Real.rpow_logb hρ hρ1.ne hnΔ, ← hΔρ]
    field_simp

/-- The removal budget over dyadic levels is a geometric sum. -/
theorem geom_budget_le {Δ q : ℝ} (hΔ : 0 < Δ) (hq : 0 < q) (J : ℕ) :
    ∑ j ∈ range (J + 1), ((2 : ℝ) ^ j * Δ) ^ q ≤
      ((2 : ℝ) ^ (J + 1) * Δ) ^ q / ((2 : ℝ) ^ q - 1) := by
  have hg : (1 : ℝ) < 2 ^ q := Real.one_lt_rpow (by norm_num) hq
  have hg1 : 0 < (2 : ℝ) ^ q - 1 := by linarith
  have hterm : ∀ j : ℕ, ((2 : ℝ) ^ j * Δ) ^ q = ((2 : ℝ) ^ q) ^ j * Δ ^ q := by
    intro j
    rw [Real.mul_rpow (by positivity) hΔ.le, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ) q]
  rw [sum_congr rfl (fun j _ => hterm j), ← sum_mul, hterm (J + 1), le_div_iff₀ hg1]
  have hgeom := geom_sum_mul ((2 : ℝ) ^ q) (J + 1)
  have hΔq : 0 ≤ Δ ^ q := (Real.rpow_pos_of_pos hΔ q).le
  have hpow : 0 ≤ ((2 : ℝ) ^ q) ^ (J + 1) := by positivity
  calc (∑ i ∈ range (J + 1), ((2 : ℝ) ^ q) ^ i) * Δ ^ q * ((2 : ℝ) ^ q - 1)
      = (((2 : ℝ) ^ q) ^ (J + 1) - 1) * Δ ^ q := by rw [← hgeom]; ring
    _ ≤ ((2 : ℝ) ^ q) ^ (J + 1) * Δ ^ q := by nlinarith

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain
