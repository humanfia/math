-- Mesh schedules and price of the multiscale row regularity (session x1078, o204).
import Mathlib

/-!
# Mesh schedules for the multiscale row regularity

The row regularity of o294's root preparation (`physical_row_regularity_with_null_cells`,
`OriginalRootScales`) runs on dyadic meshes `s i = 2^(-n i)`, `i < L`, of ratio `Ar = 2^n`.
It returns rows that are `Lp`-Lipschitz up to `ρ ≥ s (L-1)`, with `Lp ≥ 6 (Ar + 3 B)`.
It needs `error / s i ≤ A` for `i < L`, and its price is
`∏_{i<L} 4^4 (7^4 ⌊10^10 A^27 (P^3+1)⌋)`.
The lists of the row packet need `Lp ρ < θ` and `Lp h_b / h_a ≤ 1/2`.

* `schedule`: for a clock ratio `h_a / h_b = 2^D` (`D ≥ 7`), take `n = D - 7`, `L = j + 2` with
  `96/θ ≤ 2^(n j)` and `3 B ≤ 2^n`. It gives all the schedule facts and
  `Lp ρ ≤ θ/8`, `Lp 2^(-D) ≤ 1/8`, `ρ ≥ 2^(-D (L-1))`, and `error / s i ≤ A` for `i < L`
  whenever `error ≤ A ρ`. So the graph error has to be below `A ρ`, a fixed power
  `(h_b/h_a)^(L-1)` of the clock ratio: strictly below `θ`, not just `≤ θ`.
* `regularity_fields`: the same, as every regularity field of `OriginalRootScales`
  (`regLevel i = (D-7) i`, `regSteps i = nb - (D-7) i` for a graph mesh `b = 2^(-nb)`), from
  the single error premise `error ≤ A 2^(-D (j+1))`.
* `steps_of_exponents`: `j = ⌈Θ/c⌉₊ + 1` gives `96/θ ≤ 2^(n j)` once `96/θ ≤ N^Θ` and
  `N^c ≤ 2^n`.
* `factor_le` and `factor_le_rpow`: the price, for `P = 1`, is at most
  `(2·4^4·7^4·10^10)^L A^(27 L)`, and at most `N^(e + 27 a L)` when `A ≤ N^a` and the
  constant is at most `N^e`.
-/

namespace Submission.Lib.K4RegularityScales

/-- **The dyadic regularity schedule.** For a clock ratio `2^D` (`D ≥ 7`), `n = D - 7`,
`L = j + 2`, `Ar = 2^n`, meshes `s i = (2^(n i))⁻¹`, `ρ = s (L-1)` and `Lp = 6 (Ar + 3 B)`. -/
theorem schedule {θ B : ℝ} {D j : ℕ} (hθ : 0 < θ) (hD : 7 ≤ D)
    (hB3 : 3 * B ≤ (2:ℝ) ^ (D - 7)) (hsteps : 96 / θ ≤ (2:ℝ) ^ ((D - 7) * j)) :
    1 ≤ (2:ℝ) ^ (D - 7) ∧
    ((2:ℝ) ^ ((D - 7) * 0))⁻¹ = 1 ∧
    (∀ i : ℕ, ((2:ℝ) ^ ((D - 7) * i))⁻¹ ≤
      (2:ℝ) ^ (D - 7) * ((2:ℝ) ^ ((D - 7) * (i + 1)))⁻¹) ∧
    (∀ i : ℕ, i < j + 2 →
      ((2:ℝ) ^ ((D - 7) * (j + 1)))⁻¹ ≤ ((2:ℝ) ^ ((D - 7) * i))⁻¹) ∧
    6 * ((2:ℝ) ^ (D - 7) + 3 * B) * ((2:ℝ) ^ ((D - 7) * (j + 1)))⁻¹ ≤ θ / 8 ∧
    6 * ((2:ℝ) ^ (D - 7) + 3 * B) * ((2:ℝ) ^ D)⁻¹ ≤ 1 / 8 ∧
    ((2:ℝ) ^ (D * (j + 1)))⁻¹ ≤ ((2:ℝ) ^ ((D - 7) * (j + 1)))⁻¹ ∧
    (∀ error A : ℝ, 0 ≤ error → error ≤ A * ((2:ℝ) ^ ((D - 7) * (j + 1)))⁻¹ →
      ∀ i : ℕ, i < j + 2 → error / ((2:ℝ) ^ ((D - 7) * i))⁻¹ ≤ A) := by
  set n := D - 7 with hn
  have h2n : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hpow_pos : ∀ k : ℕ, (0:ℝ) < 2 ^ k := fun k => by positivity
  -- the finest mesh is below every mesh of the schedule
  have hfinest : ∀ i : ℕ, i < j + 2 → ((2:ℝ) ^ (n * (j + 1)))⁻¹ ≤ ((2:ℝ) ^ (n * i))⁻¹ := by
    intro i hi
    apply inv_anti₀ (hpow_pos _)
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left n (by omega))
  -- `Lp ≤ 12 · 2^n`
  have hLp : 6 * ((2:ℝ) ^ n + 3 * B) ≤ 12 * 2 ^ n := by linarith
  refine ⟨h2n, by simp, ?_, hfinest, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [show n * (i + 1) = n * i + n by ring, pow_add, mul_inv, ← mul_assoc,
      mul_comm ((2:ℝ) ^ n), mul_assoc, mul_inv_cancel₀ (hpow_pos n).ne', mul_one]
  · -- `Lp ρ ≤ 12 · 2^n / 2^(n (j+1)) = 12 / 2^(n j) ≤ θ/8`
    have hsplit : (2:ℝ) ^ (n * (j + 1)) = 2 ^ n * 2 ^ (n * j) := by
      rw [← pow_add]; ring_nf
    have hθ' : 12 * ((2:ℝ) ^ (n * j))⁻¹ ≤ θ / 8 := by
      have h96 : 0 < 96 / θ := by positivity
      have hinv : ((2:ℝ) ^ (n * j))⁻¹ ≤ (96 / θ)⁻¹ := inv_anti₀ h96 hsteps
      rw [inv_div] at hinv
      linarith
    calc 6 * ((2:ℝ) ^ n + 3 * B) * ((2:ℝ) ^ (n * (j + 1)))⁻¹
        ≤ 12 * 2 ^ n * ((2:ℝ) ^ (n * (j + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_right hLp (inv_nonneg.mpr (hpow_pos _).le)
      _ = 12 * ((2:ℝ) ^ (n * j))⁻¹ := by
          rw [hsplit, mul_inv, ← mul_assoc, mul_assoc 12, mul_inv_cancel₀ (hpow_pos n).ne',
            mul_one]
      _ ≤ θ / 8 := hθ'
  · -- `Lp / 2^D ≤ 12 · 2^(D-7) / 2^D = 12/128`
    have hsplit : (2:ℝ) ^ D = 2 ^ n * 2 ^ 7 := by rw [← pow_add, hn, Nat.sub_add_cancel hD]
    calc 6 * ((2:ℝ) ^ n + 3 * B) * ((2:ℝ) ^ D)⁻¹ ≤ 12 * 2 ^ n * ((2:ℝ) ^ D)⁻¹ :=
          mul_le_mul_of_nonneg_right hLp (inv_nonneg.mpr (hpow_pos _).le)
      _ = 12 / 128 := by
          rw [hsplit, mul_inv, ← mul_assoc, mul_assoc 12, mul_inv_cancel₀ (hpow_pos n).ne']
          norm_num
      _ ≤ 1 / 8 := by norm_num
  · apply inv_anti₀ (hpow_pos _)
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  · intro error A herr hle i hi
    have hρpos : (0:ℝ) < ((2:ℝ) ^ (n * (j + 1)))⁻¹ := inv_pos.mpr (hpow_pos _)
    have hA : 0 ≤ A := by
      by_contra hneg
      have : A * ((2:ℝ) ^ (n * (j + 1)))⁻¹ < 0 := mul_neg_of_neg_of_pos (by linarith) hρpos
      linarith
    rw [div_le_iff₀ (inv_pos.mpr (hpow_pos _))]
    exact hle.trans (mul_le_mul_of_nonneg_left (hfinest i hi) hA)

/-- Dyadic widths split exactly: `2^(-k) = 2^(-K) 2^(K-k)` for `k ≤ K`. -/
theorem dyadic_split {k K : ℕ} (h : k ≤ K) :
    ((2:ℝ) ^ k)⁻¹ = ((2:ℝ) ^ K)⁻¹ * (2:ℝ) ^ (K - k) := by
  have hK : (2:ℝ) ^ K = 2 ^ k * 2 ^ (K - k) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hK, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

/-- **All regularity fields of a root input.** For a clock ratio `2^D`, `j` steps with
`96/θ ≤ 2^((D-7) j)`, a graph mesh `b = 2^(-nb)` below the finest mesh, and a graph error
`error ≤ A 2^(-D (j+1))`: the schedule `regLevel i = (D-7) i`, `regSteps i = nb - (D-7) i`,
`regLength = j + 2`, `Ar = 2^(D-7)`, `ρ = 2^(-(D-7)(j+1))`, `Lp = 6 (Ar + 3B)` has every field of
`OriginalRootScales` about the regularity, and the two list bounds `Lp ρ ≤ θ/8`,
`Lp 2^(-D) ≤ 1/8`. -/
theorem regularity_fields {θ B A error : ℝ} {D j nb : ℕ} (hθ : 0 < θ) (hD : 7 ≤ D)
    (hB3 : 3 * B ≤ (2:ℝ) ^ (D - 7)) (hsteps : 96 / θ ≤ (2:ℝ) ^ ((D - 7) * j))
    (hnb : (D - 7) * (j + 1) ≤ nb) (herr0 : 0 ≤ error)
    (herr : error ≤ A * ((2:ℝ) ^ (D * (j + 1)))⁻¹) :
    ∃ (regLength : ℕ) (regLevel regSteps : ℕ → ℕ) (Ar ρ Lp : ℝ),
      regLength = j + 2 ∧ Ar = (2:ℝ) ^ (D - 7) ∧ ρ = ((2:ℝ) ^ ((D - 7) * (j + 1)))⁻¹ ∧
      Lp = 6 * (Ar + 3 * B) ∧
      1 ≤ regLength ∧ regLevel 0 = 0 ∧
      (∀ i < regLength, ((2:ℝ) ^ regLevel i)⁻¹ = ((2:ℝ) ^ nb)⁻¹ * (2:ℝ) ^ regSteps i) ∧
      (∀ i < regLength, ((2:ℝ) ^ nb)⁻¹ ≤ ((2:ℝ) ^ regLevel i)⁻¹) ∧
      1 ≤ Ar ∧
      (∀ i, i + 1 < regLength → ((2:ℝ) ^ regLevel i)⁻¹ ≤ Ar * ((2:ℝ) ^ regLevel (i + 1))⁻¹) ∧
      ((2:ℝ) ^ regLevel (regLength - 1))⁻¹ ≤ ρ ∧
      ((2:ℝ) ^ nb)⁻¹ ≤ ρ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      (∀ i < regLength, error / ((2:ℝ) ^ regLevel i)⁻¹ ≤ A) ∧
      6 * (Ar + 3 * B) ≤ Lp ∧
      Lp * ρ ≤ θ / 8 ∧ Lp * ((2:ℝ) ^ D)⁻¹ ≤ 1 / 8 := by
  obtain ⟨hAr, -, hratio, hfinest, hLpρ, hLpD, hρD, herrA⟩ := schedule (B := B) hθ hD hB3 hsteps
  have hlev : ∀ i < j + 2, (D - 7) * i ≤ nb := fun i hi =>
    (Nat.mul_le_mul_left _ (by omega)).trans hnb
  refine ⟨j + 2, fun i => (D - 7) * i, fun i => nb - (D - 7) * i, (2:ℝ) ^ (D - 7),
    ((2:ℝ) ^ ((D - 7) * (j + 1)))⁻¹, 6 * ((2:ℝ) ^ (D - 7) + 3 * B), rfl, rfl, rfl, rfl,
    by omega, by simp, fun i hi => dyadic_split (hlev i hi), fun i hi => ?_, hAr,
    fun i _ => hratio i, by simp, ?_, by positivity, ?_,
    herrA error A herr0 (herr.trans ?_), le_rfl, hLpρ, hLpD⟩
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hlev i hi))
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hnb)
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  · have hA : 0 ≤ A := by
      by_contra hneg
      have : A * ((2:ℝ) ^ (D * (j + 1)))⁻¹ < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (inv_pos.mpr (by positivity))
      linarith
    exact mul_le_mul_of_nonneg_left hρD hA

/-- **The number of steps from exponents.** If `96/θ ≤ N^Θ` and `N^c ≤ 2^n` (`c > 0`), then
`j = ⌈Θ/c⌉₊ + 1` steps of ratio `2^n` reach `96/θ`. -/
theorem steps_of_exponents {θ N Θ c : ℝ} {n : ℕ} (hN : 1 ≤ N) (hc : 0 < c)
    (hθ : 96 / θ ≤ N ^ Θ) (hn : N ^ c ≤ (2:ℝ) ^ n) :
    96 / θ ≤ (2:ℝ) ^ (n * (⌈Θ / c⌉₊ + 1)) := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hceil : Θ ≤ c * ((⌈Θ / c⌉₊ + 1 : ℕ) : ℝ) := by
    have h1 : Θ / c ≤ (⌈Θ / c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : Θ / c ≤ ((⌈Θ / c⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
    rwa [div_le_iff₀ hc, mul_comm] at h2
  calc 96 / θ ≤ N ^ Θ := hθ
    _ ≤ N ^ (c * ((⌈Θ / c⌉₊ + 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN hceil
    _ = (N ^ c) ^ (⌈Θ / c⌉₊ + 1) := by rw [Real.rpow_mul hN0, Real.rpow_natCast]
    _ ≤ ((2:ℝ) ^ n) ^ (⌈Θ / c⌉₊ + 1) :=
        pow_le_pow_left₀ (Real.rpow_nonneg hN0 _) hn _
    _ = (2:ℝ) ^ (n * (⌈Θ / c⌉₊ + 1)) := by rw [← pow_mul]

/-- The constant of one level of the price. -/
def levelConstant : ℝ := 2 * 4 ^ 4 * 7 ^ 4 * 10 ^ 10

/-- **The price of the regularity** (palette mass `P = 1`), as in
`OriginalRootScales.regularityFactor`. -/
theorem factor_le {A : ℝ} (hA : 0 ≤ A) (L : ℕ) :
    (∏ _i ∈ Finset.range L, ((4:ENNReal) ^ 4 * ((7:ℕ) ^ 4 * ⌊10 ^ 10 * A ^ 27 * ((1:ℝ) ^ 3 + 1)⌋₊)))
      ≤ ENNReal.ofReal (levelConstant ^ L * A ^ (27 * L)) := by
  set x : ℝ := 10 ^ 10 * A ^ 27 * ((1:ℝ) ^ 3 + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have hlevel : (4:ENNReal) ^ 4 * ((7:ℕ) ^ 4 * ⌊x⌋₊) ≤ ENNReal.ofReal (levelConstant * A ^ 27) := by
    have hfloor : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0
    have hreal : (4:ℝ) ^ 4 * (7 ^ 4 * (⌊x⌋₊ : ℝ)) ≤ levelConstant * A ^ 27 := by
      unfold levelConstant
      have : (4:ℝ) ^ 4 * (7 ^ 4 * x) = 2 * 4 ^ 4 * 7 ^ 4 * 10 ^ 10 * A ^ 27 := by
        rw [hx]; ring
      nlinarith
    calc (4:ENNReal) ^ 4 * ((7:ℕ) ^ 4 * ⌊x⌋₊)
        = ENNReal.ofReal ((4:ℝ) ^ 4 * (7 ^ 4 * (⌊x⌋₊ : ℝ))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_natCast]
          norm_num
      _ ≤ ENNReal.ofReal (levelConstant * A ^ 27) := ENNReal.ofReal_le_ofReal hreal
  calc (∏ _i ∈ Finset.range L, ((4:ENNReal) ^ 4 * ((7:ℕ) ^ 4 * ⌊10 ^ 10 * A ^ 27 * ((1:ℝ) ^ 3 + 1)⌋₊)))
      ≤ ∏ _i ∈ Finset.range L, ENNReal.ofReal (levelConstant * A ^ 27) :=
        Finset.prod_le_prod fun _ _ => hlevel
    _ = ENNReal.ofReal (levelConstant * A ^ 27) ^ L := by rw [Finset.prod_const, Finset.card_range]
    _ = ENNReal.ofReal (levelConstant ^ L * A ^ (27 * L)) := by
        rw [← ENNReal.ofReal_pow (by unfold levelConstant; positivity), mul_pow, ← pow_mul,
          mul_comm 27 L]

/-- **The price against a power of `N`.** If `A ≤ N^a` and `levelConstant^L ≤ N^e`, the price
is at most `N^(e + 27 a L)`. -/
theorem factor_le_rpow {A N a e : ℝ} (hA : 0 ≤ A) (hN : 1 ≤ N) (hAN : A ≤ N ^ a) (L : ℕ)
    (hconst : levelConstant ^ L ≤ N ^ e) :
    (∏ _i ∈ Finset.range L, ((4:ENNReal) ^ 4 * ((7:ℕ) ^ 4 * ⌊10 ^ 10 * A ^ 27 * ((1:ℝ) ^ 3 + 1)⌋₊)))
      ≤ ENNReal.ofReal (N ^ (e + 27 * a * L)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  refine (factor_le hA L).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : A ^ (27 * L) ≤ N ^ (27 * a * L) := by
    calc A ^ (27 * L) ≤ (N ^ a) ^ (27 * L) := pow_le_pow_left₀ hA hAN _
      _ = N ^ (27 * a * L) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
          congr 1
          push_cast
          ring
  rw [Real.rpow_add hN0]
  exact mul_le_mul hconst hpow (by positivity) (Real.rpow_nonneg hN0.le _)

end Submission.Lib.K4RegularityScales
