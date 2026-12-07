import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.JetEvolution

/-! Differential inequalities for the coordinate jet energies. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.B1

/-- A scaled form of the elementary square inequality. -/
theorem young_product (A x y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    A * x * y ≤ ε * y ^ 2 + (A ^ 2 / (4 * ε)) * x ^ 2 := by
  apply (mul_le_mul_iff_of_pos_left (show 0 < 4 * ε by positivity)).mp
  calc
    (4 * ε) * (A * x * y) ≤ (4 * ε) * (ε * y ^ 2) + A ^ 2 * x ^ 2 := by
      nlinarith [sq_nonneg (2 * ε * y - A * x)]
    _ = (4 * ε) * (ε * y ^ 2 + A ^ 2 / (4 * ε) * x ^ 2) := by
      field_simp

/-- Absorbing the highest jet leaves a linear bound in the squared current jet. -/
theorem jet_product_absorption (n : ℕ) {C D c : ℝ} (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y q r : ℝ,
      0 ≤ q → 0 ≤ r → x ^ 2 ≤ 2 ^ n * q → y ^ 2 ≤ 2 ^ (n + 1) * r →
      2 * 2 ^ n * C * x * (D + x + y) ≤ B * (1 + q) + c * r := by
  let A := 2 * 2 ^ n * C
  let ε := c / 2 ^ (n + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let B := A * D + A + A ^ 2 / (4 * ε)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B * (1 + 2 ^ n), by positivity, ?_⟩
  intro x y q r hq hr hx hy
  have hxy := young_product A x y hε
  have hx1 : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  have hDx := mul_le_mul_of_nonneg_left hx1 (mul_nonneg hA hD)
  have haux : A * x * (D + x + y) ≤ B * (1 + x ^ 2) + ε * y ^ 2 := by
    have he0 : 0 ≤ A ^ 2 / (4 * ε) := by positivity
    dsimp [B]
    nlinarith
  have hy' : ε * y ^ 2 ≤ c * r := by
    calc
      ε * y ^ 2 ≤ ε * (2 ^ (n + 1) * r) := mul_le_mul_of_nonneg_left hy hε.le
      _ = c * r := by dsimp [ε]; field_simp
  have hx' : B * (1 + x ^ 2) ≤ B * (1 + 2 ^ n) * (1 + q) := by
    have hn : 0 ≤ (2 : ℝ) ^ n := by positivity
    have hb := mul_le_mul_of_nonneg_left hx hB
    nlinarith [mul_nonneg hB hq]
  exact haux.trans (by dsimp [A] at *; linarith)

/-- A remainder bound of one order below the leading diffusion implies
coercive decay of the next squared jet. -/
theorem hs2_damping_of_remainder (n : ℕ) {C D e₀ c : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (he₀ : 0 < e₀) (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (J : Set ℝ) (Ω : Set R2), IsOpen J → IsOpen Ω →
      ∀ u : ℝ → R2 → ℝ,
      ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) (J ×ˢ Ω) →
      ∀ t ∈ J, ∀ z ∈ Ω, ∀ (a : Fin 2 → Fin 2 → R2 → ℝ) (e : ℝ), e₀ ≤ e →
      (∀ v : Fin 2 → ℝ, c * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, a i j z * v i * v j) →
      (∀ wd : Fin n → Fin 2,
        |dw wd (fun y => deriv (fun s => u s y) t) z - e * principalL a (dw wd (u t)) z| ≤
          C * (D + nD n (u t) z + nD (n + 1) (u t) z)) →
      deriv (fun s => hs2 n (u s) z) t - e * principalL a (hs2 n (u t)) z ≤
        B * (1 + hs2 n (u t) z) - e₀ * c * hs2 (n + 1) (u t) z := by
  obtain ⟨B, hB, hb⟩ := jet_product_absorption n hC hD (mul_pos he₀ hc)
  refine ⟨B, hB, ?_⟩
  intro J Ω hJ hΩ u hu t ht z hz a e he ha hR
  have hepos : 0 ≤ e := he₀.le.trans he
  have hs : ContDiffOn ℝ ∞ (u t) Ω := by
    have h := hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => show (t, y) ∈ J ×ˢ Ω from ⟨ht, hy⟩)
    exact h
  have hsum : 2 * (∑ wd : Fin n → Fin 2, dw wd (u t) z *
      (dw wd (fun y => deriv (fun s => u s y) t) z - e * principalL a (dw wd (u t)) z)) ≤
      2 * 2 ^ n * C * nD n (u t) z * (D + nD n (u t) z + nD (n + 1) (u t) z) := by
    have hnonneg : 0 ≤ C * (D + nD n (u t) z + nD (n + 1) (u t) z) := by
      have := nD_nonneg n (u t) z
      have := nD_nonneg (n + 1) (u t) z
      positivity
    calc
      _ ≤ 2 * ∑ _wd : Fin n → Fin 2,
          nD n (u t) z * (C * (D + nD n (u t) z + nD (n + 1) (u t) z)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro wd _
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul (abs_dw_le_nD wd _ _) (hR wd) (abs_nonneg _) (nD_nonneg _ _ _))
      _ = _ := by simp [card_words]; ring
  have hnq := norm_sq_le_hs2 n (u t) z
  have hnr := norm_sq_le_hs2 (n + 1) (u t) z
  have hprod := hb (nD n (u t) z) (nD (n + 1) (u t) z)
    (hs2 n (u t) z) (hs2 (n + 1) (u t) z)
    (hs2_nonneg _ _ _) (hs2_nonneg _ _ _) hnq hnr
  have hg := principalG_hs2_lower hΩ hs hz n a ha
  have hdiff := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2 * e by positivity)
  have hlow := mul_le_mul_of_nonneg_right he
    (mul_nonneg hc.le (hs2_nonneg (n + 1) (u t) z))
  rw [hs2_evolution hJ hΩ hu ht hz n a e]
  nlinarith

theorem Sd_succ (n : ℕ) (f : R2 → ℝ) (z : R2) :
    Sd (n + 1) f z = Sd n f z + nD (n + 1) f z := by
  simp only [Sd, Finset.sum_range_succ]

theorem Sd_two_top {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 ≤ L)
    (f : R2 → ℝ) (z : R2) (hlow : ∀ j ≤ n - 1, nD j f z ≤ L) :
    Sd (n + 1) f z ≤ (n + 1) * L + nD n f z + nD (n + 1) f z := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Sd_succ (m + 1), Sd_succ m]
    have hb := Sd_le_of_low (s := m) le_rfl f z (by simpa using hlow)
    push_cast
    push_cast at hb
    linarith

/-- The accepted tame commutator estimate becomes linear in the two highest
jet norms once all lower derivatives are bounded. -/
theorem higher_remainder_bound (n : ℕ) (hn : 3 ≤ n) {L B : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (k : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set R2), IsOpen Ω → ∀ a b K,
      CoefOK Ω a b K → ∀ f, ContDiffOn ℝ ∞ f Ω → ∀ z ∈ Ω,
      CoefBd a b K z n B → (∀ j ≤ n - 1, nD j f z ≤ L) →
      ∀ wd : Fin n → Fin 2,
      |dw wd (Ff k a b K f) z - Real.exp (-2 * f z) * principalL a (dw wd f) z| ≤
        C * (1 + (n + 1) * L + nD n f z + nD (n + 1) f z) := by
  obtain ⟨C, hC, hc⟩ := R_bound (n - 1) hL hB k n (by omega)
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ a b K hcoef f hf z hz hbd hlow wd
  exact (hc Ω hΩ a b K hcoef f hf z hz hbd hlow wd).trans
    (mul_le_mul_of_nonneg_left (by linarith [Sd_two_top (by omega : 1 ≤ n) hL f z hlow]) hC)

/-- Uniform differential inequality for every jet of order at least three.
The constants only use the lower-jet and coefficient bounds and ellipticity. -/
theorem higher_jet_damping (n : ℕ) (hn : 3 ≤ n) {L B μ : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hμ : 0 < μ) (k : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Set ℝ) (Ω : Set R2), IsOpen J → IsOpen Ω →
      ∀ a b K, CoefOK Ω a b K → ∀ u : ℝ → R2 → ℝ,
      ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) (J ×ˢ Ω) →
      ∀ t ∈ J, (∀ y ∈ Ω, deriv (fun s => u s y) t = Ff k a b K (u t) y) →
      ∀ z ∈ Ω, CoefBd a b K z n B → (∀ j ≤ n - 1, nD j (u t) z ≤ L) →
      (∀ v : Fin 2 → ℝ, μ * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, a i j z * v i * v j) →
      deriv (fun s => hs2 n (u s) z) t -
          Real.exp (-2 * u t z) * principalL a (hs2 n (u t)) z ≤
        C * (1 + hs2 n (u t) z) - Real.exp (-2 * L) * μ * hs2 (n + 1) (u t) z := by
  obtain ⟨R, hR, hr⟩ := higher_remainder_bound n hn hL hB k
  obtain ⟨C, hC, hc⟩ := hs2_damping_of_remainder n hR
    (show 0 ≤ 1 + (n + 1) * L by positivity) (Real.exp_pos (-2 * L)) hμ
  refine ⟨C, hC, ?_⟩
  intro J Ω hJ hΩ a b K hcoef u hu t ht hflow z hz hbd hlow hell
  have hs : ContDiffOn ℝ ∞ (u t) Ω := by
    have h := hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => show (t, y) ∈ J ×ˢ Ω from ⟨ht, hy⟩)
    exact h
  have hexp : Real.exp (-2 * L) ≤ Real.exp (-2 * u t z) := by
    apply Real.exp_le_exp.mpr
    have h := hlow 0 (Nat.zero_le _)
    rw [nD_zero] at h
    linarith [le_abs_self (u t z)]
  apply hc J Ω hJ hΩ u hu t ht z hz a (Real.exp (-2 * u t z)) hexp hell
  intro wd
  have he : (fun y => deriv (fun s => u s y) t) =ᶠ[𝓝 z] Ff k a b K (u t) := by
    filter_upwards [hΩ.mem_nhds hz] with y hy using hflow y hy
  have hed : dw wd (fun y => deriv (fun s => u s y) t) z = dw wd (Ff k a b K (u t)) z := by
    unfold dw
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  rw [hed]
  exact hr Ω hΩ a b K hcoef (u t) hs z hz hbd hlow wd

/-- Once the current jet is bounded, its evolution controls the following
jet with a constant source term. This includes the gradient/Hessian pair. -/
theorem bounded_jet_damping (n : ℕ) (hn : 1 ≤ n) {L B μ : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hμ : 0 < μ) (k : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Set ℝ) (Ω : Set R2), IsOpen J → IsOpen Ω →
      ∀ a b K, CoefOK Ω a b K → ∀ u : ℝ → R2 → ℝ,
      ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) (J ×ˢ Ω) →
      ∀ t ∈ J, (∀ y ∈ Ω, deriv (fun s => u s y) t = Ff k a b K (u t) y) →
      ∀ z ∈ Ω, CoefBd a b K z n B → (∀ j ≤ n, nD j (u t) z ≤ L) →
      (∀ v : Fin 2 → ℝ, μ * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, a i j z * v i * v j) →
      deriv (fun s => hs2 n (u s) z) t -
          Real.exp (-2 * u t z) * principalL a (hs2 n (u t)) z ≤
        C - Real.exp (-2 * L) * μ * hs2 (n + 1) (u t) z := by
  obtain ⟨R, hR, hr⟩ := R_bound n hL hB k n (by omega)
  obtain ⟨C, hC, hc⟩ := hs2_damping_of_remainder n hR
    (show 0 ≤ 1 + (n + 1) * L by positivity) (Real.exp_pos (-2 * L)) hμ
  refine ⟨C * (1 + 2 ^ n * L ^ 2), by positivity, ?_⟩
  intro J Ω hJ hΩ a b K hcoef u hu t ht hflow z hz hbd hlow hell
  have hs : ContDiffOn ℝ ∞ (u t) Ω := by
    have h := hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => show (t, y) ∈ J ×ˢ Ω from ⟨ht, hy⟩)
    exact h
  have hexp : Real.exp (-2 * L) ≤ Real.exp (-2 * u t z) := by
    apply Real.exp_le_exp.mpr
    have h := hlow 0 (Nat.zero_le _)
    rw [nD_zero] at h
    linarith [le_abs_self (u t z)]
  have hdiff := hc J Ω hJ hΩ u hu t ht z hz a (Real.exp (-2 * u t z)) hexp hell (fun wd => ?_)
  · have hj := hs2_le_norm n (u t) z
    have hnorm := pow_le_pow_left₀ (nD_nonneg n (u t) z) (hlow n le_rfl) 2
    have hj' : hs2 n (u t) z ≤ 2 ^ n * L ^ 2 :=
      hj.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
    have hcj := mul_le_mul_of_nonneg_left (add_le_add_left hj' 1) hC
    linarith
  · have he : (fun y => deriv (fun s => u s y) t) =ᶠ[𝓝 z] Ff k a b K (u t) := by
      filter_upwards [hΩ.mem_nhds hz] with y hy using hflow y hy
    have hed : dw wd (fun y => deriv (fun s => u s y) t) z = dw wd (Ff k a b K (u t)) z := by
      unfold dw
      rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
    rw [hed]
    have hsd := Sd_le_of_low (s := n) le_rfl (u t) z hlow
    have hsd' : 1 + Sd (n + 1) (u t) z ≤
        1 + (n + 1) * L + nD n (u t) z + nD (n + 1) (u t) z := by
      rw [Sd_succ]
      linarith [nD_nonneg n (u t) z]
    exact (hr Ω hΩ a b K hcoef (u t) hs z hz hbd hlow wd).trans
      (mul_le_mul_of_nonneg_left hsd' hR)

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
