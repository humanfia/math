import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.InverseTransit

/-!
# The transit map is a near-translation on a whole incoming rectangle

From the forward transit property (`ForwardTransit`, the `∀ᶠ` form of `gate_transit_translation`):
for open-gate `a` near `c` there is ONE transit time `n` such that for every `w ∈ U` with `Φ w` in
the rectangle `[xin - W, xin + W] × [-H, H]`, `F_a^n w = Ψ ξ'` with `‖ξ' - (Φ w + n + τ a)‖ < ε`
(`transit_chart`). So in the coordinates `Φ` and `Ψ`, `F_a^n` is a near-translation by `n + τ a`.

Proof: the time `n` of the reference point `Φ⁻¹ (xin + 1/2)`; every other point of the rectangle
transits (by a finite grid of transit instances) in time `n` or `n - 1`, and in the second case one
more step by the near-conjugacy `F_a ∘ Ψ ≈ Ψ ∘ (· + 1)` (`repelling_near_conjugacy`).
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

theorem transit_chart {c : ℂ} {gate : ℝ → ℂ → Prop} {Φ Ψ : ℂ → ℂ} {U : Set ℂ} {R : ℝ}
    {τ : ℂ → ℂ} {M : ℝ} (hUo : IsOpen U) (hΦd : DifferentiableOn ℂ Φ U) (hΦi : InjOn Φ U)
    (hcover : ∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ)
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨf : ∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hTT : ForwardTransit c gate Φ Ψ U τ M) (W : ℕ) :
    ∀ ρ H ε : ℝ, 0 < ρ → 0 < H → 0 < ε → ∃ X : ℝ, ∀ xin xout : ℝ, X ≤ xin → xout ≤ -X →
      ∀ᶠ a in 𝓝 c, gate ρ a → |(τ a).im| ≤ M ∧ ∃ n : ℕ,
        xout - 1 ≤ xin + n + (τ a).re ∧ xin + n + (τ a).re ≤ xout + 2 ∧
        ∀ u : ℂ, xin - W ≤ u.re → u.re ≤ xin + W → |u.im| ≤ H →
          (∃ w ∈ U, Φ w = u) ∧ ∀ w ∈ U, Φ w = u → ∃ ξ' : ℂ, ξ'.re < -R ∧
            (Tantibar a)^[10 * n] w = Ψ ξ' ∧ ‖ξ' - (u + n + τ a)‖ < ε := by
  intro ρ H ε hρ hH hε
  obtain ⟨R₀, hR₀⟩ := hcover
  have hhalf : ∀ u : ℂ, R₀ < u.re → ∃ w ∈ U, Φ w = u := fun u hu => hR₀ u hu
  -- constants
  set ε₁ : ℝ := min (ε / 2) (1 / 64) with hε₁
  have hε₁pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁le : ε₁ ≤ 1 / 64 := min_le_right _ _
  have hε₁ε : ε₁ ≤ ε / 2 := min_le_left _ _
  obtain ⟨X₁, hX₁⟩ := hTT ρ H ε₁ hρ hH hε₁pos
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  refine ⟨max (max X₁ R₀) (R + 20) + W + 10, fun xin xout hxin hxout => ?_⟩
  have hm1 := le_max_left X₁ R₀
  have hm2 := le_max_right X₁ R₀
  have hm3 := le_max_left (max X₁ R₀) (R + 20)
  have hm4 := le_max_right (max X₁ R₀) (R + 20)
  -- the finitely many transit instances
  have hgrid : ∀ᶠ a in 𝓝 c, gate ρ a → ∀ i : Fin (4 * W + 1), ∀ j : Fin (8 * W + 13),
      |(τ a).im| ≤ M ∧ ∀ w ∈ U, xin - W + (i : ℝ) / 2 ≤ (Φ w).re →
        (Φ w).re ≤ xin - W + (i : ℝ) / 2 + 1 → |(Φ w).im| ≤ H →
        ∃ (n₀ : ℕ) (ξ₀ : ℂ), xout - W - 3 + (j : ℝ) / 4 ≤ ξ₀.re ∧
          ξ₀.re < xout - W - 3 + (j : ℝ) / 4 + 2 ∧
          (Tantibar a)^[10 * n₀] w = Ψ ξ₀ ∧ ‖ξ₀ - (Φ w + (n₀ : ℂ) + τ a)‖ < ε₁ := by
    have h : ∀ i : Fin (4 * W + 1), ∀ j : Fin (8 * W + 13), ∀ᶠ a in 𝓝 c, gate ρ a →
        |(τ a).im| ≤ M ∧ ∀ w ∈ U, xin - W + (i : ℝ) / 2 ≤ (Φ w).re →
          (Φ w).re ≤ xin - W + (i : ℝ) / 2 + 1 → |(Φ w).im| ≤ H →
          ∃ (n₀ : ℕ) (ξ₀ : ℂ), xout - W - 3 + (j : ℝ) / 4 ≤ ξ₀.re ∧
            ξ₀.re < xout - W - 3 + (j : ℝ) / 4 + 2 ∧
            (Tantibar a)^[10 * n₀] w = Ψ ξ₀ ∧ ‖ξ₀ - (Φ w + (n₀ : ℂ) + τ a)‖ < ε₁ := by
      intro i j
      have hi : (0 : ℝ) ≤ (i : ℝ) / 2 := by positivity
      have hj1 : ((j : ℕ) : ℝ) ≤ 8 * W + 12 := by
        have := Nat.lt_succ_iff.mp j.isLt
        exact_mod_cast this
      exact hX₁ _ _ (by linarith) (by linarith)
    have h' : ∀ᶠ a in 𝓝 c, ∀ i : Fin (4 * W + 1), ∀ j : Fin (8 * W + 13), gate ρ a →
        |(τ a).im| ≤ M ∧ ∀ w ∈ U, xin - W + (i : ℝ) / 2 ≤ (Φ w).re →
          (Φ w).re ≤ xin - W + (i : ℝ) / 2 + 1 → |(Φ w).im| ≤ H →
          ∃ (n₀ : ℕ) (ξ₀ : ℂ), xout - W - 3 + (j : ℝ) / 4 ≤ ξ₀.re ∧
            ξ₀.re < xout - W - 3 + (j : ℝ) / 4 + 2 ∧
            (Tantibar a)^[10 * n₀] w = Ψ ξ₀ ∧ ‖ξ₀ - (Φ w + (n₀ : ℂ) + τ a)‖ < ε₁ := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      exact h i
    filter_upwards [h'] with a ha hg i j
    exact ha i j hg
  have href := hX₁ xin xout (by linarith) (by linarith)
  -- the near-conjugacy on the outgoing windows
  set K : Set ℂ := {ξ : ℂ | xout - W - 4 ≤ ξ.re ∧ ξ.re ≤ xout + W + 4 ∧
    |ξ.im| ≤ H + |M| + 3} with hK
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · apply IsClosed.and (isClosed_le continuous_const Complex.continuous_re)
      apply IsClosed.and (isClosed_le Complex.continuous_re continuous_const)
      exact isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨|xout| + W + 4 + (H + |M| + 3), fun ξ hξ => ?_⟩
      rw [mem_closedBall, dist_zero_right]
      obtain ⟨h1, h2, h3⟩ := hξ
      have hre : |ξ.re| ≤ |xout| + W + 4 := by
        rw [abs_le]
        constructor
        · linarith [neg_abs_le xout]
        · linarith [le_abs_self xout]
      calc ‖ξ‖ ≤ |ξ.re| + |ξ.im| := Complex.norm_le_abs_re_add_abs_im ξ
        _ ≤ _ := by linarith
  have hKR : ∀ ξ ∈ K, ξ.re < -R - 3 := fun ξ hξ => by linarith [hξ.2.1]
  have hnc := repelling_near_conjugacy hΨd hΨi hΨf hKc hKR hε₁pos
  filter_upwards [hgrid, href, hnc] with a hga hra hna
  intro hg
  obtain ⟨hτM, href'⟩ := hra hg
  refine ⟨hτM, ?_⟩
  -- the reference point and its transit time
  obtain ⟨w₀, hw₀U, hΦw₀⟩ := hhalf ((xin + 1 / 2 : ℝ) : ℂ) (by simp; linarith)
  obtain ⟨nstar, ξ₀, hξ₀1, hξ₀2, -, hξ₀4⟩ := href' w₀ hw₀U
    (by rw [hΦw₀]; norm_num) (by rw [hΦw₀]; norm_num) (by rw [hΦw₀]; simp; positivity)
  rw [hΦw₀] at hξ₀4
  have h1 := (Complex.abs_re_le_norm _).trans hξ₀4.le
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.natCast_re] at h1
  rw [abs_le] at h1
  have hpos1 : xout - 1 ≤ xin + nstar + (τ a).re := by linarith [h1.2]
  have hpos2 : xin + nstar + (τ a).re ≤ xout + 2 := by linarith [h1.1]
  refine ⟨nstar, hpos1, hpos2, fun u hu1 hu2 hu3 => ⟨hhalf u (by linarith), ?_⟩⟩
  intro w hwU hΦw
  -- the incoming window
  set i : ℕ := min (⌊2 * (u.re - (xin - W))⌋₊) (4 * W) with hi
  have hi6 : i < 4 * W + 1 := by omega
  have hfl := Nat.floor_le (show 0 ≤ 2 * (u.re - (xin - W)) by linarith)
  have hfl2 := Nat.lt_floor_add_one (2 * (u.re - (xin - W)))
  have hiwin1 : xin - W + (i : ℝ) / 2 ≤ u.re := by
    have : (i : ℝ) ≤ ⌊2 * (u.re - (xin - W))⌋₊ := by exact_mod_cast min_le_left _ _
    linarith
  have hiwin2 : u.re ≤ xin - W + (i : ℝ) / 2 + 1 := by
    rcases le_total (⌊2 * (u.re - (xin - W))⌋₊) (4 * W) with h | h
    · have : (i : ℝ) = ⌊2 * (u.re - (xin - W))⌋₊ := by rw [hi, min_eq_left h]
      rw [this]
      linarith
    · have : (i : ℝ) = 4 * W := by rw [hi, min_eq_right h]; push_cast; ring
      rw [this]
      linarith
  -- the outgoing window
  set xs : ℝ := (u + (nstar : ℂ) + τ a).re with hxs
  have hxs_eq : xs = u.re + nstar + (τ a).re := by
    simp only [hxs, Complex.add_re, Complex.natCast_re]
  set j : ℕ := ⌊4 * (xs - 3 / 2 - (xout - W - 3))⌋₊ with hj
  have hjfl := Nat.floor_le (show 0 ≤ 4 * (xs - 3 / 2 - (xout - W - 3)) by
    rw [hxs_eq]; linarith)
  have hjfl2 := Nat.lt_floor_add_one (4 * (xs - 3 / 2 - (xout - W - 3)))
  have hj9 : j < 8 * W + 13 := by
    have h1 : (j : ℝ) ≤ 4 * (xs - 3 / 2 - (xout - W - 3)) := hjfl
    have : (j : ℝ) < 8 * W + 13 := by linarith [hxs_eq]
    exact_mod_cast this
  have hjwin1 : xout - W - 3 + (j : ℝ) / 4 ≤ xs - 3 / 2 := by
    have h1 : (j : ℝ) ≤ 4 * (xs - 3 / 2 - (xout - W - 3)) := hjfl
    linarith
  have hjwin2 : xs - 3 / 2 < xout - W - 3 + (j : ℝ) / 4 + 1 / 4 := by
    have h1 : 4 * (xs - 3 / 2 - (xout - W - 3)) < (j : ℝ) + 1 := hjfl2
    linarith
  obtain ⟨-, htr⟩ := hga hg ⟨i, hi6⟩ ⟨j, hj9⟩
  have him1 : |(Φ w).im| ≤ H := by rw [hΦw]; exact hu3
  obtain ⟨n₁, ξ₁, hξ₁1, hξ₁2, hξ₁3, hξ₁4⟩ := htr w hwU (by rw [hΦw]; exact hiwin1)
    (by rw [hΦw]; exact hiwin2) him1
  rw [hΦw] at hξ₁4
  have hξ₁1' : xout - W - 3 + (j : ℝ) / 4 ≤ ξ₁.re := hξ₁1
  have hξ₁2' : ξ₁.re < xout - W - 3 + (j : ℝ) / 4 + 2 := hξ₁2
  -- `n₁ ∈ {n* - 1, n*}`
  have hre1 : |ξ₁.re - (u + (n₁ : ℂ) + τ a).re| ≤ ε₁ :=
    ((Complex.abs_re_le_norm _).trans hξ₁4.le).trans_eq' (by simp [Complex.sub_re])
  rw [abs_le] at hre1
  have hn₁re : (u + (n₁ : ℂ) + τ a).re = xs + (n₁ : ℝ) - nstar := by
    simp only [hxs, Complex.add_re, Complex.natCast_re]
    ring
  rw [hn₁re] at hre1
  have hn₁a : (n₁ : ℝ) - nstar < 1 := by linarith [hre1.1]
  have hn₁b : -2 < (n₁ : ℝ) - nstar := by linarith [hre1.2]
  have hn₁ : n₁ = nstar ∨ n₁ + 1 = nstar := by
    have h1 : (n₁ : ℤ) - nstar < 1 := by exact_mod_cast hn₁a
    have h2 : -2 < (n₁ : ℤ) - nstar := by exact_mod_cast hn₁b
    omega
  have hj8 : (j : ℝ) ≤ 8 * W + 12 := by
    have : j ≤ 8 * W + 12 := by omega
    exact_mod_cast this
  rcases hn₁ with hn | hn
  · refine ⟨ξ₁, by linarith, by rw [← hn]; exact hξ₁3, ?_⟩
    rw [← hn]; linarith [hξ₁4]
  · -- one more step by the near-conjugacy
    have hξ₁K : ξ₁ ∈ K := by
      refine ⟨by linarith, by linarith, ?_⟩
      have him2 : |ξ₁.im - (u + (n₁ : ℂ) + τ a).im| ≤ ε₁ :=
        ((Complex.abs_im_le_norm _).trans hξ₁4.le).trans_eq' (by simp [Complex.sub_im])
      have him3 : (u + (n₁ : ℂ) + τ a).im = u.im + (τ a).im := by
        simp [Complex.add_im]
      rw [him3, abs_le] at him2
      have hu1 := abs_le.mp hu3
      rw [abs_le]
      have hτ1 := abs_le.mp (hτM.trans (le_abs_self M))
      constructor <;> linarith [hu1.1, hu1.2, hτ1.1, hτ1.2, him2.1, him2.2]
    obtain ⟨ξ₂, hξ₂D, hξ₂1, hξ₂2⟩ := hna ξ₁ hξ₁K
    refine ⟨ξ₂, hξ₂D, ?_, ?_⟩
    · rw [← hn, show 10 * (n₁ + 1) = 10 + 10 * n₁ by ring, Function.iterate_add_apply,
        hξ₁3, hξ₂1]
    · rw [← hn]
      calc ‖ξ₂ - (u + ((n₁ + 1 : ℕ) : ℂ) + τ a)‖
          = ‖(ξ₂ - (ξ₁ + 1)) + (ξ₁ - (u + (n₁ : ℂ) + τ a))‖ := by push_cast; ring_nf
        _ ≤ ‖ξ₂ - (ξ₁ + 1)‖ + ‖ξ₁ - (u + (n₁ : ℂ) + τ a)‖ := norm_add_le _ _
        _ < ε := by linarith

end Submission.Obl.attachment_periodic_access_height
