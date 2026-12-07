import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.JetProduct

/-! A scalar quadratic-damping inequality for every higher jet. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.B1

/-- One common inequality covers the Hessian and all higher derivatives. -/
theorem jet_damping (n : ℕ) (hn : 2 ≤ n) {L B μ : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hμ : 0 < μ) (k : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Set ℝ) (Ω : Set R2), IsOpen J → IsOpen Ω →
      ∀ a b K, CoefOK Ω a b K → ∀ u : ℝ → R2 → ℝ,
      ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) (J ×ˢ Ω) →
      ∀ t ∈ J, (∀ y ∈ Ω, deriv (fun s => u s y) t = Ff k a b K (u t) y) →
      ∀ z ∈ Ω, CoefBd a b K z n B → (∀ j ≤ n - 1, nD j (u t) z ≤ L) →
      (∀ v : Fin 2 → ℝ, μ * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, a i j z * v i * v j) →
      deriv (fun s => hs2 n (u s) z) t -
          Real.exp (-2 * u t z) * principalL a (hs2 n (u t)) z ≤
        C * (1 + hs2 n (u t) z * Real.sqrt (hs2 n (u t) z)) -
          Real.exp (-2 * L) * μ * hs2 (n + 1) (u t) z := by
  by_cases h2 : n = 2
  · subst n
    exact hessian_jet_damping hL hB hμ k
  obtain ⟨C, hC, hc⟩ := higher_jet_damping n (by omega) hL hB hμ k
  refine ⟨2 * C, by positivity, ?_⟩
  intro J Ω hJ hΩ a b K hcoef u hu t ht hflow z hz hbd hlow hell
  have h := hc J Ω hJ hΩ a b K hcoef u hu t ht hflow z hz hbd hlow hell
  let q := hs2 n (u t) z
  have hq : 0 ≤ q := hs2_nonneg _ _ _
  have hqs := Real.sq_sqrt hq
  have hcube : Real.sqrt q ^ 3 = q * Real.sqrt q := by rw [pow_succ, hqs]
  have hlowq := (powers_le_one_add_cube (Real.sqrt_nonneg q)).2
  rw [hcube, hqs] at hlowq
  have hsource : C * (1 + q) ≤ 2 * C * (1 + q * Real.sqrt q) := by
    have hmul := mul_le_mul_of_nonneg_left hlowq hC
    have hpos : 0 ≤ C * q * Real.sqrt q := by positivity
    nlinarith only [hmul, hpos]
  exact h.trans (by dsimp [q] at hsource; linarith)

/-- The Bernstein quantity for the pair of orders `n` and `n+1`. -/
noncomputable def jetProduct (A : ℝ) (n : ℕ) (u : ℝ → R2 → ℝ) (t : ℝ) (z : R2) : ℝ :=
  (A + hs2 n (u t) z) * hs2 (n + 1) (u t) z

theorem jetProduct_evolution {J : Set ℝ} {Ω : Set R2} (hJ : IsOpen J) (hΩ : IsOpen Ω)
    {u : ℝ → R2 → ℝ} (hu : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) (J ×ˢ Ω))
    {t : ℝ} (ht : t ∈ J) {z : R2} (hz : z ∈ Ω) (n : ℕ) (A e : ℝ)
    (a : Fin 2 → Fin 2 → R2 → ℝ) :
    deriv (fun s => jetProduct A n u s z) t - e * principalL a (jetProduct A n u t) z =
      (A + hs2 n (u t) z) *
        (deriv (fun s => hs2 (n + 1) (u s) z) t - e * principalL a (hs2 (n + 1) (u t)) z) +
      hs2 (n + 1) (u t) z *
        (deriv (fun s => hs2 n (u s) z) t - e * principalL a (hs2 n (u t)) z) -
      e * (principalG a (hs2 n (u t)) (hs2 (n + 1) (u t)) z +
        principalG a (hs2 (n + 1) (u t)) (hs2 n (u t)) z) := by
  have hs : ContDiffOn ℝ ∞ (u t) Ω := by
    have h := hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => show (t, y) ∈ J ×ˢ Ω from ⟨ht, hy⟩)
    exact h
  have hp := (hasDerivAt_hs2 (hJ.prod hΩ) hu (p := (t, z)) ⟨ht, hz⟩ n).differentiableAt.hasDerivAt
  have hq := (hasDerivAt_hs2 (hJ.prod hΩ) hu (p := (t, z)) ⟨ht, hz⟩ (n + 1)).differentiableAt.hasDerivAt
  have hd := ((hp.const_add A).fun_mul hq).deriv
  change deriv (fun s => (A + hs2 n (u s) z) * hs2 (n + 1) (u s) z) t -
    e * principalL a (fun y => (A + hs2 n (u t) y) * hs2 (n + 1) (u t) y) z = _
  rw [hd, principalL_mul hΩ (contDiffOn_const.add (contDiffOn_hs2 hΩ hs n))
    (contDiffOn_hs2 hΩ hs (n + 1)) hz a]
  have hpc (v : R2) : pd v (fun y => A + hs2 n (u t) y) = pd v (hs2 n (u t)) := by
    funext y
    simp only [pd, fderiv_const_add]
  simp only [principalL, principalG, hpc]
  ring

/-- Every pair of consecutive jets yields a scalar subsolution with uniform
negative quadratic reaction. Only the lower jet is assumed bounded. -/
theorem jetProduct_damping (n : ℕ) (hn : 1 ≤ n) {L B μ : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hμ : 0 < μ) (k : ℝ) :
    ∃ A C d : ℝ, 0 < A ∧ 0 ≤ C ∧ 0 < d ∧
      ∀ (J : Set ℝ) (Ω : Set R2), IsOpen J → IsOpen Ω →
      ∀ a b K, CoefOK Ω a b K → ∀ u : ℝ → R2 → ℝ,
      ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) (J ×ˢ Ω) →
      ∀ t ∈ J, (∀ y ∈ Ω, deriv (fun s => u s y) t = Ff k a b K (u t) y) →
      ∀ z ∈ Ω, CoefBd a b K z (n + 1) B → (∀ j ≤ n, nD j (u t) z ≤ L) →
      (∀ v : Fin 2 → ℝ, μ * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, a i j z * v i * v j) →
      deriv (fun s => jetProduct A n u s z) t -
          Real.exp (-2 * u t z) * principalL a (jetProduct A n u t) z ≤
        C - d * jetProduct A n u t z ^ 2 := by
  obtain ⟨C₁, hC₁, hc₁⟩ := bounded_jet_damping n hn hL hB hμ k
  obtain ⟨C₂, hC₂, hc₂⟩ := jet_damping (n + 1) (by omega) hL hB hμ k
  let M := 2 ^ n * L ^ 2
  let Ce := 32 * Real.exp (2 * L) * B * Real.sqrt M
  let C₀ := C₁ + C₂ + Ce
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hCe : 0 ≤ Ce := by dsimp [Ce]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC₁₀ : C₁ ≤ C₀ := by dsimp [C₀]; linarith
  have hC₂₀ : C₂ ≤ C₀ := by dsimp [C₀]; linarith
  have hCe₀ : Ce ≤ C₀ := by dsimp [C₀]; linarith
  obtain ⟨A, C, d, hA, hC, hd, halg⟩ :=
    bernstein_product_damping hC₀ hM (mul_pos (Real.exp_pos (-2 * L)) hμ)
  refine ⟨A, C, d, hA, hC, hd, ?_⟩
  intro J Ω hJ hΩ a b K hcoef u hu t ht hflow z hz hbd hlow hell
  have hlowP := hc₁ J Ω hJ hΩ a b K hcoef u hu t ht hflow z hz
    (fun j hj => hbd j (by omega)) hlow hell
  have hhighQ := hc₂ J Ω hJ hΩ a b K hcoef u hu t ht hflow z hz hbd
    (by simpa only [Nat.add_sub_cancel] using hlow) hell
  have hs : ContDiffOn ℝ ∞ (u t) Ω := by
    have h := hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => show (t, y) ∈ J ×ˢ Ω from ⟨ht, hy⟩)
    exact h
  have hpM : hs2 n (u t) z ≤ M := by
    exact (hs2_le_norm n (u t) z).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nD_nonneg _ _ _) (hlow n le_rfl) 2) (by positivity))
  have hg := principalG_adjacent_jets hΩ hs hz n a hB
    (fun i j => by simpa only [nD_zero] using (hbd 0 (by omega)).1 i j) hpM
  have hexp : Real.exp (-2 * u t z) ≤ Real.exp (2 * L) := by
    apply Real.exp_le_exp.mpr
    have h := hlow 0 (by omega)
    rw [nD_zero] at h
    linarith [neg_abs_le (u t z)]
  have hcross : -(Real.exp (-2 * u t z) *
      (principalG a (hs2 n (u t)) (hs2 (n + 1) (u t)) z +
        principalG a (hs2 (n + 1) (u t)) (hs2 n (u t)) z)) ≤
      C₀ * hs2 (n + 1) (u t) z * Real.sqrt (hs2 (n + 2) (u t) z) := by
    have hneg : -(principalG a (hs2 n (u t)) (hs2 (n + 1) (u t)) z +
        principalG a (hs2 (n + 1) (u t)) (hs2 n (u t)) z) ≤
        |principalG a (hs2 n (u t)) (hs2 (n + 1) (u t)) z| +
        |principalG a (hs2 (n + 1) (u t)) (hs2 n (u t)) z| := by
      linarith [neg_abs_le (principalG a (hs2 n (u t)) (hs2 (n + 1) (u t)) z),
        neg_abs_le (principalG a (hs2 (n + 1) (u t)) (hs2 n (u t)) z)]
    have hmul := mul_le_mul_of_nonneg_left (hneg.trans hg) (Real.exp_pos (-2 * u t z)).le
    have hmul' := mul_le_mul_of_nonneg_right hexp
      (show 0 ≤ 32 * B * Real.sqrt M * hs2 (n + 1) (u t) z *
        Real.sqrt (hs2 (n + 2) (u t) z) by have := hs2_nonneg (n + 1) (u t) z; positivity)
    have hCmul := mul_le_mul_of_nonneg_right hCe₀
      (show 0 ≤ hs2 (n + 1) (u t) z * Real.sqrt (hs2 (n + 2) (u t) z) by
        have := hs2_nonneg (n + 1) (u t) z; positivity)
    dsimp [Ce] at hCmul
    nlinarith only [hmul, hmul', hCmul]
  rw [jetProduct_evolution hJ hΩ hu ht hz n A (Real.exp (-2 * u t z)) a]
  apply halg (hs2 n (u t) z) (hs2 (n + 1) (u t) z) (hs2 (n + 2) (u t) z)
    _ _ _ (hs2_nonneg _ _ _) hpM (hs2_nonneg _ _ _) (hs2_nonneg _ _ _) _ _ hcross
  · linarith only [hlowP, hC₁₀]
  · have hsource := mul_le_mul_of_nonneg_right hC₂₀
      (show 0 ≤ 1 + hs2 (n + 1) (u t) z * Real.sqrt (hs2 (n + 1) (u t) z) by
        have := hs2_nonneg (n + 1) (u t) z; positivity)
    linarith only [hhighQ, hsource]

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
