import Mathlib

/-!
# A linear speed bound for one-parameter families

For a family `γ v` of one-parameter subgroups of `G`, jointly continuous in `(v, t)` and
compatible with scaling (`γ (s • v) t = γ v (s * t)`), the escape bound for the length `l`
gives constants `r, M > 0` with

    l (γ v t) < R   and   l (γ v t) ≤ M * |t| * ‖v‖   whenever |t| * ‖v‖ ≤ r.

Proof: by continuity, `l (γ u 1) < R` for `‖u‖ < ρ`; put `r = ρ / 2`, `M = 2 C R / r`.
For `0 < ‖u‖ ≤ r` write `u = s • u₀` with `‖u₀‖ = r`, `s = ‖u‖ / r ∈ (0, 1]`, and apply the
escape bound to `x = γ u₀ s` and `n = ⌊s⁻¹⌋₊`: all powers `x ^ i = γ u₀ (i * s)`, `i ≤ n`, have
length `< R`, so `n * l x ≤ C * R`, and `2 * n * s > 1` gives `l x ≤ 2 C R s = M ‖u‖`.
-/

namespace Submission.Obl.hs304_exponential_trotter_defect

/-- Natural powers along a one-parameter subgroup. -/
theorem pow_eq_of_add {G V : Type*} [Group G] (γ : V → ℝ → G)
    (hadd : ∀ v s t, γ v (s + t) = γ v s * γ v t) (v : V) (t : ℝ) :
    ∀ n : ℕ, γ v t ^ n = γ v (n * t)
  | 0 => by
    have h := hadd v 0 0
    rw [add_zero] at h
    simpa using (left_eq_mul.mp h).symm
  | n + 1 => by
    rw [pow_succ, pow_eq_of_add γ hadd v t n, ← hadd]
    congr 1
    push_cast
    ring

/-- The linear speed bound for a jointly continuous family of one-parameter subgroups,
from the escape bound of the length `l`. -/
theorem speed_bound {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : GroupNorm G) (R C : ℝ) (γ : V → ℝ → G)
    (hl : Continuous l) (hR : 0 < R) (hC : 1 ≤ C)
    (hesc : ∀ (x : G) (n : ℕ), (∀ i : ℕ, i ≤ n → l (x ^ i) < R) →
      (n : ℝ) * l x ≤ C * l (x ^ n))
    (hcont : Continuous (fun p : V × ℝ => γ p.1 p.2))
    (hadd : ∀ v s t, γ v (s + t) = γ v s * γ v t)
    (hzero : ∀ t, γ 0 t = 1)
    (hsmul : ∀ (v : V) (s t : ℝ), γ (s • v) t = γ v (s * t)) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ (v : V) (t : ℝ), |t| * ‖v‖ ≤ r →
      l (γ v t) < R ∧ l (γ v t) ≤ M * |t| * ‖v‖ := by
  have hc1 : Continuous (fun u : V => l (γ u 1)) :=
    hl.comp (hcont.comp (continuous_id.prodMk continuous_const))
  have h0 : l (γ 0 1) = 0 := by rw [hzero]; exact map_one_eq_zero l
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp hc1.continuousAt R hR
  have hsmall : ∀ u : V, ‖u‖ < ρ → l (γ u 1) < R := by
    intro u hu
    have := hball (show dist u 0 < ρ by rwa [dist_zero_right])
    rw [h0, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  set r := ρ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrρ : r < ρ := by linarith
  have hCpos : 0 < C := by linarith
  set M := 2 * C * R / r with hM
  have hM0 : 0 < M := by positivity
  have key : ∀ u : V, ‖u‖ ≤ r → l (γ u 1) ≤ M * ‖u‖ := by
    intro u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [hzero, map_one_eq_zero]; simp
    have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    set s := ‖u‖ / r with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 := by rw [hs, div_le_one hr0]; exact hu
    set u₀ := s⁻¹ • u with hu₀
    have hnu₀ : ‖u₀‖ = r := by
      rw [hu₀, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, hs]
      field_simp
    have hγu : γ u 1 = γ u₀ s := by
      have hu' : u = s • u₀ := by rw [hu₀, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
      calc γ u 1 = γ (s • u₀) 1 := by rw [← hu']
        _ = γ u₀ s := by rw [hsmul, mul_one]
    set n := ⌊s⁻¹⌋₊ with hn
    have hn1 : (1 : ℝ) ≤ n := by
      have : 1 ≤ n := (Nat.one_le_floor_iff _).mpr (one_le_inv₀ hs0 |>.mpr hs1)
      exact_mod_cast this
    have hns : (n : ℝ) * s ≤ 1 := by
      have := Nat.floor_le (inv_nonneg.mpr hs0.le)
      calc (n : ℝ) * s ≤ s⁻¹ * s := by gcongr
        _ = 1 := inv_mul_cancel₀ hs0.ne'
    have hn2 : 1 < 2 * (n : ℝ) * s := by
      have h1 := Nat.lt_floor_add_one s⁻¹
      have : s⁻¹ < 2 * n := by linarith
      calc (1 : ℝ) = s⁻¹ * s := (inv_mul_cancel₀ hs0.ne').symm
        _ < 2 * n * s := by gcongr
    have hpow : ∀ i : ℕ, i ≤ n → l (γ u₀ s ^ i) < R := by
      intro i hi
      rw [pow_eq_of_add γ hadd, ← mul_one ((i : ℝ) * s), ← hsmul]
      apply hsmall
      rw [norm_smul, hnu₀, Real.norm_of_nonneg (by positivity)]
      have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
      calc (i : ℝ) * s * r ≤ n * s * r := by gcongr
        _ ≤ 1 * r := by gcongr
        _ < ρ := by linarith
    have hesc' := hesc (γ u₀ s) n hpow
    have hlt : l (γ u₀ s ^ n) < R := hpow n le_rfl
    have hnx : (n : ℝ) * l (γ u₀ s) ≤ C * R :=
      hesc'.trans (mul_le_mul_of_nonneg_left hlt.le hCpos.le)
    have hx0 := apply_nonneg l (γ u₀ s)
    have hMu : M * ‖u‖ = 2 * C * R * s := by
      rw [hM, hs]; field_simp
    rw [hγu, hMu]
    nlinarith
  refine ⟨r, M, hr0, hM0, fun v t hvt => ?_⟩
  have heq : γ v t = γ (t • v) 1 := by rw [hsmul, mul_one]
  have hn : ‖t • v‖ = |t| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
  rw [heq]
  refine ⟨hsmall _ (by rw [hn]; linarith), ?_⟩
  rw [mul_assoc, ← hn]
  exact key _ (by rw [hn]; exact hvt)

end Submission.Obl.hs304_exponential_trotter_defect
