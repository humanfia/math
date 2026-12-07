import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.RawCertificates

namespace Submission.Obl.br3_finite_synthesis_moment_of_positive_transport

open MeasureTheory Finset
open scoped BigOperators ContDiff ComplexConjugate
open br3_restricted_root_packet_bounds

-- Adapted from o044, session x0216, RootEnvelope.lean on split/s025.
/-- Reindex an arbitrary finite subfamily by a finite interval. -/
theorem finset_sum_le_of_fin_subfamilies
    {n : ℕ} (mass : Fin n → ℝ) (cap : Finset (Fin n)) {bound : ℝ}
    (h : ∀ k : ℕ, ∀ e : Fin k → Fin n,
      Function.Injective e → (∀ j, e j ∈ cap) → (∑ j, mass (e j)) ≤ bound) :
    (∑ i ∈ cap, mass i) ≤ bound := by
  classical
  let e : Fin (Fintype.card {i // i ∈ cap}) ≃ {i // i ∈ cap} :=
    (Fintype.equivFin {i // i ∈ cap}).symm
  have hi : Function.Injective (fun j => (e j).val) :=
    Subtype.val_injective.comp e.injective
  have hb := h _ (fun j => (e j).val) hi (fun j => (e j).property)
  have hs : (∑ j, mass (e j).val) = ∑ i ∈ cap, mass i := by
    exact (e.sum_comp (fun i => mass i.val)).trans (Finset.sum_coe_sort cap mass)
  rwa [hs] at hb

/-- A uniform bound for each monochromatic subfamily can be summed. -/
theorem colored_sum_le {n J : ℕ} (mass : Fin n → ℝ) (col : Fin n → Fin J)
    (F : Finset (Fin n)) (K : ℝ)
    (h : ∀ k : ℕ, ∀ e : Fin k → Fin n, Function.Injective e →
      (∀ j, e j ∈ F) → (∀ i j, col (e i) = col (e j)) →
      (∑ j, mass (e j)) ≤ K) :
    (∑ i ∈ F, mass i) ≤ J * K := by
  classical
  have hf (a : Fin J) : (∑ i ∈ F.filter (fun i => col i = a), mass i) ≤ K := by
    apply finset_sum_le_of_fin_subfamilies
    intro k e he hem
    exact h k e he (fun i => (mem_filter.mp (hem i)).1)
      (fun i j => (mem_filter.mp (hem i)).2.trans (mem_filter.mp (hem j)).2.symm)
  have hs : (∑ a : Fin J, ∑ i ∈ F.filter (fun i => col i = a), mass i) =
      ∑ i ∈ F, mass i := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    simp
  calc
    _ = ∑ a : Fin J, ∑ i ∈ F.filter (fun i => col i = a), mass i := hs.symm
    _ ≤ ∑ _a : Fin J, K := sum_le_sum (fun a _ => hf a)
    _ = J * K := by simp

/-- Canonical analysis coefficients have the same total and cap certificates,
up to their fixed scalar normalization and separation colouring. -/
theorem analysis_coefficients_bound
    {lam ρ C B s : ℝ} (hρ : 0 < ρ) (hC : 0 < C)
    (Φ : ℝ → Plane → Plane → ℝ) (f : Plane → ℂ)
    (hroot : ∀ (k : ℕ) (V X : Fin k → Plane) (ψ : Fin k → Plane → ℂ),
      (∀ i j, i ≠ j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖) →
      (∀ i, IsRootWindow (ψ i)) →
      (∑ i, (ρ⁻¹ * ‖∫ v, rootPacket lam ρ Φ (V i) (X i) (ψ i) v * f v‖) ^ 2)
        ≤ B * s ∧
      ∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
      ∀ (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane),
      (∀ i, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧
        |(U (V i - z)) 1| ≤ lam ^ (-a)) →
      (∑ i, (ρ⁻¹ * ‖∫ v, rootPacket lam ρ Φ (V i) (X i) (ψ i) v * f v‖) ^ 2)
        ≤ B * lam ^ (-(a + b)))
    {n J : ℕ} (V X : Fin n → Plane) (ψ : Fin n → Plane → ℂ)
    (co : Fin n → ℂ) (col : Fin n → Fin J)
    (hsep : ∀ i j, i ≠ j → col i = col j →
      ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖)
    (hψ : ∀ i, IsRootWindow (ψ i))
    (hco : ∀ i, co i = (C : ℂ) * (ρ⁻¹ : ℂ) *
      ∫ v, rootPacket lam ρ Φ (V i) (X i) (ψ i) v * f v) :
    (∑ i, ‖co i‖ ^ 2) ≤ (J * C ^ 2 * B) * s ∧
    ∀ (cap : Finset (Fin n)) (b a : ℝ), 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
    ∀ (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane),
    (∀ i ∈ cap, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧
      |(U (V i - z)) 1| ≤ lam ^ (-a)) →
    (∑ i ∈ cap, ‖co i‖ ^ 2) ≤ (J * C ^ 2 * B) * lam ^ (-(a + b)) := by
  let mass : Fin n → ℝ := fun i =>
    (ρ⁻¹ * ‖∫ v, rootPacket lam ρ Φ (V i) (X i) (ψ i) v * f v‖) ^ 2
  have hm (i : Fin n) : ‖co i‖ ^ 2 = C ^ 2 * mass i := by
    rw [hco i]
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC,
      abs_of_pos hρ, mass, mul_pow]
    ring
  have hb (F : Finset (Fin n)) (K : ℝ)
      (h : ∀ (k : ℕ) (e : Fin k → Fin n), Function.Injective e →
        (∀ i, e i ∈ F) → (∀ i j, col (e i) = col (e j)) →
        (∑ i, mass (e i)) ≤ K) :
      (∑ i ∈ F, ‖co i‖ ^ 2) ≤ C ^ 2 * (J * K) := by
    simp_rw [hm]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (colored_sum_le mass col F K h) (sq_nonneg C)
  constructor
  · have H := hb univ (B * s) (by
      intro k e he _ hcol
      exact (hroot k (fun i => V (e i)) (fun i => X (e i)) (fun i => ψ (e i))
        (fun i j hij => hsep _ _ (fun h => hij (he h)) (hcol i j))
        (fun i => hψ (e i))).1)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using H
  · intro cap b a hb₀ hba ha U z hcap
    have H := hb cap (B * lam ^ (-(a + b))) (by
      intro k e he hem hcol
      exact (hroot k (fun i => V (e i)) (fun i => X (e i)) (fun i => ψ (e i))
        (fun i j hij => hsep _ _ (fun h => hij (he h)) (hcol i j))
        (fun i => hψ (e i))).2 b a hb₀ hba ha U z (fun i => hcap _ (hem i)))
    simpa only [mul_assoc, mul_left_comm, mul_comm] using H

theorem energy_three_halves_le {E C N B s : ℝ}
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (henergy : E ≤ C * N ^ 2) (hnorm : N ^ 3 ≤ B * s) :
    E ^ ((3 : ℝ) / 2) ≤ (C ^ ((3 : ℝ) / 2) * B) * s := by
  have h := Real.rpow_le_rpow hE henergy (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [Real.mul_rpow hC (sq_nonneg N), ← Real.rpow_natCast N 2,
    ← Real.rpow_mul hN] at h
  norm_num at h
  exact h.trans (by
    have H := mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hC (3 / 2))
    simpa only [mul_assoc] using H)

/-- A fourth-dimensional packing bound suffices for summing the endpoint
approximation errors. The redundant fourth coordinate is zero. -/
theorem endpoint_count_le {R lam : ℝ} (hR : 1 ≤ R) (hlam : 2 ≤ lam)
    {m : ℕ} (c : Fin m → ℝ) (Y : Fin m → Plane)
    (hsep : ∀ i j, i ≠ j → lam⁻¹ ≤ |c i - c j| ∨ lam⁻¹ ≤ ‖Y i - Y j‖)
    (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) (hY : ∀ i, ‖Y i‖ ≤ R) :
    (m : ℝ) ≤ 100 * (8 * R + 2) ^ 2 * lam ^ 4 := by
  let e : Plane := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hn (a b : ℝ) : ‖a • e - b • e‖ = |a - b| := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, he, mul_one]
  have hlam0 : 0 < lam := by linarith
  have hscale (x y : Plane) : ‖lam • x - lam • y‖ = lam * ‖x - y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hlam0]
  have h := phase_space_count_le (K := lam) (r := R * lam) (univ : Finset (Fin m))
    (fun i => lam • (c i • e)) (fun i => lam • Y i)
    (by
      intro i hi j hj hij
      simp only [hscale, hn]
      rcases hsep i j hij with h | h
      · exact Or.inl (by nlinarith [mul_inv_cancel₀ hlam0.ne'])
      · exact Or.inr (by nlinarith [mul_inv_cancel₀ hlam0.ne']))
    0 0 hlam0.le (mul_nonneg (by linarith : 0 ≤ R) hlam0.le)
    (by
      intro i hi
      simp only [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hlam0, he, mul_one]
      rw [abs_of_nonneg (hc i).1]
      exact mul_le_of_le_one_right hlam0.le (hc i).2)
    (by
      intro i hi
      simp only [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hlam0]
      nlinarith [hY i])
  have h1 : (8 * lam + 2) ≤ 10 * lam := by linarith
  have h2 : 8 * (R * lam) + 2 ≤ (8 * R + 2) * lam := by linarith
  have hp : (8 * lam + 2) ^ 2 * (8 * (R * lam) + 2) ^ 2 ≤
      100 * (8 * R + 2) ^ 2 * lam ^ 4 := by
    calc
      _ ≤ (10 * lam) ^ 2 * ((8 * R + 2) * lam) ^ 2 := by gcongr
      _ = _ := by ring
  have h' : (m : ℝ) ≤ (8 * lam + 2) ^ 2 * (8 * (R * lam) + 2) ^ 2 := by
    simpa only [card_univ, Fintype.card_fin] using h
  exact h'.trans hp

end Submission.Obl.br3_finite_synthesis_moment_of_positive_transport
