import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.NormBounds
import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.CapCover

namespace Submission.Obl.br3_finite_synthesis_moment_of_positive_transport

open MeasureTheory Finset
open scoped ContDiff ComplexConjugate Classical
open br3_restricted_root_packet_bounds

/-- The accepted root Gram estimate gives an analysis bound for every `L²`
input, without a pointwise restriction on that input. -/
theorem exists_root_analysis_constant (a₀ a₁ A : ℝ) (ha₀ : 0 < a₀) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 2 ≤ lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      IsRootPhase a₀ a₁ A σ ζ Φ →
      ∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) →
      ∀ (n : ℕ) (V X : Fin n → Plane) (ψ : Fin n → Plane → ℂ),
      (∀ i j, i ≠ j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖) →
      (∀ i, IsRootWindow (ψ i)) →
      ∀ f : Plane → ℂ, MemLp f 2 volume →
      ∑ i, (ρ⁻¹ * ‖∫ v, rootPacket lam ρ Φ (V i) (X i) (ψ i) v * f v‖) ^ 2 ≤
        C * (eLpNorm f 2 volume).toReal ^ 2 := by
  obtain ⟨D, hD, hGram⟩ := exists_RootGramBound a₀ a₁ A ha₀ hA
  refine ⟨D * (800 * (8 * 200 + 2) ^ 2), by positivity, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase ρ hρ n V X ψ hsep hψ f hf
  have hρpos : 0 < ρ := by
    rw [hρ]
    exact Real.rpow_pos_of_pos (by linarith) _
  apply root_mass_le_of_gram
    (fun i => rootPacket lam ρ Φ (V i) (X i) (ψ i))
    (fun i => rootPacket_continuous hPhase.1 (hψ i).1.continuous)
    (fun i => rootPacket_hasCompactSupport hρpos (hψ i).2.1)
    V X hρpos hD hsep (fun i j =>
      hGram lam hlam σ hσ ζ Φ hPhase ρ hρ
        (V i) (V j) (X i) (X j) (ψ i) (ψ j) (hψ i) (hψ j)) f hf

/-- A model atom can contribute only within its prescribed velocity support. -/
theorem modelAtom_eq_zero_of_far {Φ : ℝ → Plane → Plane → ℝ}
    {lam c ρ : ℝ} (hρ : 0 < ρ) {V X : Plane} {η : Plane → ℂ} {R : ℝ}
    (hsupp : ∀ v, η v ≠ 0 → ‖v‖ ≤ R) {v : Plane} (hv : R * ρ < ‖v - V‖) :
    modelAtom Φ lam c ρ V X η v = 0 := by
  have hη : η (ρ⁻¹ • (v - V)) = 0 := by
    by_contra hne
    have h := hsupp _ hne
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_le_iff₀ hρ] at h
    linarith
  simp only [modelAtom, hη, mul_zero, zero_mul]

/-- A canonical root test sees only model coefficients in the fixed enlargement
of its velocity cap. This is an exact support statement. -/
theorem root_model_pairing_localize
    (Φ : ℝ → Plane → Plane → ℝ) (lam : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {n : ℕ} (V X : Fin n → Plane) (η : Fin n → Plane → ℂ) (co : Fin n → ℂ)
    {R : ℝ} (hη : ∀ i v, η i v ≠ 0 → ‖v‖ ≤ R)
    (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane) (α β : ℝ)
    (V₀ X₀ : Plane) (ψ : Plane → ℂ) (hψ : ∀ v, ψ v ≠ 0 → ‖v‖ ≤ 100)
    (hV₀ : V₀ ∈ capSet U z α β) :
    (∫ v, rootPacket lam ρ Φ V₀ X₀ ψ v * modelSynthesis Φ lam ρ V X η co v) =
      ∫ v, rootPacket lam ρ Φ V₀ X₀ ψ v * modelSynthesis Φ lam ρ V X η
        (fun i => if V i ∈ capSet U z (α + (100 + R) * ρ) (β + (100 + R) * ρ)
          then co i else 0) v := by
  classical
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  by_cases htest : rootPacket lam ρ Φ V₀ X₀ ψ v = 0
  · simp [htest]
  have hvtest : ‖v - V₀‖ ≤ 100 * ρ := by
    by_contra hfar
    exact htest (rootPacket_eq_zero hρ hψ (lt_of_not_ge hfar))
  have hvCap := mem_capSet_of_near hV₀ hvtest
  dsimp only [modelSynthesis]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  split_ifs with hi
  · rfl
  · have hzero : modelAtom Φ lam (1 / 2) ρ (V i) (X i) (η i) v = 0 := by
      by_contra hne
      have hvsource : ‖V i - v‖ ≤ R * ρ := by
        rw [norm_sub_rev]
        by_contra hfar
        exact hne (modelAtom_eq_zero_of_far hρ (hη i) (lt_of_not_ge hfar))
      have hmem := mem_capSet_of_near hvCap hvsource
      apply hi
      convert hmem using 1 <;> congr 1 <;> ring
    simp only [hzero, mul_zero]

/-- The bounded synthesis data place the whole input in one fixed ball. -/
theorem modelSynthesis_eq_zero_of_norm_gt
    (Φ : ℝ → Plane → Plane → ℝ) (lam : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {n : ℕ}
    (V X : Fin n → Plane) (η : Fin n → Plane → ℂ) (co : Fin n → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hV : ∀ i, ‖V i‖ ≤ R)
    (hη : ∀ i v, η i v ≠ 0 → ‖v‖ ≤ R) {v : Plane} (hv : 2 * R < ‖v‖) :
    modelSynthesis Φ lam ρ V X η co v = 0 := by
  apply sum_eq_zero
  intro i _
  have hfar : R * ρ < ‖v - V i‖ := by
    have hnorm := norm_add_le (v - V i) (V i)
    rw [sub_add_cancel] at hnorm
    have hRρ := mul_le_mul_of_nonneg_left hρ1 hR
    nlinarith [hV i]
  rw [modelAtom_eq_zero_of_far hρ (hη i) hfar, mul_zero]

theorem modelSynthesis_hasCompactSupport
    (Φ : ℝ → Plane → Plane → ℝ) (lam : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {n : ℕ}
    (V X : Fin n → Plane) (η : Fin n → Plane → ℂ) (co : Fin n → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hV : ∀ i, ‖V i‖ ≤ R)
    (hη : ∀ i v, η i v ≠ 0 → ‖v‖ ≤ R) :
    HasCompactSupport (modelSynthesis Φ lam ρ V X η co) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (2 * R))
  intro v hv
  apply modelSynthesis_eq_zero_of_norm_gt Φ lam hρ hρ1 V X η co hR hV hη
  simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hv

end Submission.Obl.br3_finite_synthesis_moment_of_positive_transport
