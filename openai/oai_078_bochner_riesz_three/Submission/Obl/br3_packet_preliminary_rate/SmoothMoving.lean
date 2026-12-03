-- Adapted from this LOT tree, obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- session x0227, branch x0227, commit 813bd77, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/SmoothMoving.lean.
-- Only the namespace and the module paths were changed (and, where noted, the class bounds).
import Submission.Obl.br3_packet_preliminary_rate.SmoothBessel
import Submission.Obl.br3_packet_preliminary_rate.MovingWindows

namespace Submission.Obl.br3_packet_preliminary_rate.SmoothMoving

open MeasureTheory
open scoped ContDiff

/-- Nearby-time analysis Bessel for an arbitrary fixed sequence of bounds
on the derivatives of the spatial derivative of zeta. -/
theorem exists_analysis (R a₀ K : ℝ) (G M : ℕ → ℝ) (hR : 0 ≤ R)
    (ha₀ : 0 < a₀) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      SmoothBessel.Phase a₀ G σ ζ Φ →
      ∀ cb : ℝ, cb ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ (n : ℕ) (c : Fin n → ℝ) (V Y : Fin n → Plane)
        (ψ : Fin n → Plane → ℂ) (col : Fin n → Fin J),
      (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, |lam * ρ ^ 2 * (c i - cb)| ≤ K) →
      (∀ i j, i ≠ j → col i = col j →
        ρ ≤ ‖V i - V j‖ ∨
        (lam * ρ)⁻¹ ≤ ‖(Y i + (cb - c i) • V i) - (Y j + (cb - c j) • V j)‖) →
      (∀ i, IsModelWindow R M (ψ i)) →
      ∀ f : Plane → ℂ, MemLp f 2 volume →
      ∑ i, (ρ⁻¹ * ‖∫ v,
        Complex.exp (Complex.I * ((lam * Φ (c i) (Y i) v : ℝ) : ℂ)) *
          ψ i (ρ⁻¹ • (v - V i)) * f v‖) ^ 2 ≤
        C * (eLpNorm f 2 volume).toReal ^ 2 := by
  obtain ⟨M', hM'⟩ := exists_moved_window_bounds G M K R
  obtain ⟨C, hC, hAna⟩ := SmoothBessel.exists_analysis R a₀ G M' hR ha₀ J
  refine ⟨C, hC, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase cb hcb ρ hρ hρ1 n c V Y ψ col hc hclose hsep hψ f hf
  let X : Fin n → Plane := fun i => Y i + (cb - c i) • V i
  let ψ' : Fin n → Plane → ℂ := fun i => movedWindow Φ lam cb (c i) ρ (V i) (Y i) (ψ i)
  have hψ' (i : Fin n) : IsModelWindow R M' (ψ' i) :=
    hM' ζ Φ hPhase.1 hPhase.2.2.1 hPhase.2.2.2
      lam cb (c i) ρ (V i) (Y i) (ψ i) hcb (hc i) hρ.le hρ1 (hclose i) (hψ i)
  have hint (i : Fin n) :
      (∫ v, Complex.exp (Complex.I * ((lam * Φ (c i) (Y i) v : ℝ) : ℂ)) *
        ψ i (ρ⁻¹ • (v - V i)) * f v) =
      (∫ v, Complex.exp (Complex.I * ((lam * Φ cb (X i) v : ℝ) : ℂ)) *
        ψ' i (ρ⁻¹ • (v - V i)) * f v) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun v => congrArg (fun q : ℂ => q * f v)
      (kernel_eq_movedWindow Φ lam cb (c i) hρ.ne' (V i) (Y i) (ψ i) v)
  simpa only [hint] using
    hAna lam hlam σ hσ ζ Φ hPhase cb hcb ρ hρ hρ1 n V X ψ' col hsep hψ' f hf

/-- Common-box Bessel, in raw physical data, with different source and
target scales and independently chosen target times and windows. -/
theorem exists_coherence (R a₀ K : ℝ) (G Ms Mt : ℕ → ℝ) (hR : 0 ≤ R)
    (ha₀ : 0 < a₀) (Js Jt : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      SmoothBessel.Phase a₀ G σ ζ Φ →
      ∀ cr cb : ℝ, cr ∈ Set.Icc (0 : ℝ) 1 → cb ∈ Set.Icc (0 : ℝ) 1 →
      ∀ s ρ : ℝ, 0 < s → s ≤ 1 → 0 < ρ → ρ ≤ 1 →
      ∀ (n : ℕ) (V X : Fin n → Plane) (η : Fin n → Plane → ℂ)
        (co : Fin n → ℂ) (cols : Fin n → Fin Js),
      (∀ i j, i ≠ j → cols i = cols j →
        s ≤ ‖V i - V j‖ ∨ (lam * s)⁻¹ ≤ ‖X i - X j‖) →
      (∀ i, IsModelWindow R Ms (η i)) →
      ∀ (m : ℕ) (c : Fin m → ℝ) (W Y : Fin m → Plane)
        (ψ : Fin m → Plane → ℂ) (colt : Fin m → Fin Jt),
      (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, |lam * ρ ^ 2 * (c i - cb)| ≤ K) →
      (∀ i j, i ≠ j → colt i = colt j →
        ρ ≤ ‖W i - W j‖ ∨
        (lam * ρ)⁻¹ ≤ ‖(Y i + (cb - c i) • W i) - (Y j + (cb - c j) • W j)‖) →
      (∀ i, IsModelWindow R Mt (ψ i)) →
      (∑ i, (ρ⁻¹ * ‖∫ v,
        Complex.exp (Complex.I * ((lam * Φ (c i) (Y i) v : ℝ) : ℂ)) *
          ψ i (ρ⁻¹ • (v - W i)) * scaleSynthesis Φ lam cr s V X η co v‖) ^ 2) ≤
        C * ∑ i, ‖co i‖ ^ 2 := by
  obtain ⟨Cs, hCs, hSyn⟩ := SmoothBessel.exists_synthesis R a₀ G Ms hR ha₀ Js
  obtain ⟨Ct, hCt, hAna⟩ := exists_analysis R a₀ K G Mt hR ha₀ Jt
  refine ⟨Ct * Cs, mul_nonneg hCt hCs, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase cr cb hcr hcb s ρ hs hs1 hρ hρ1
    n V X η co cols hsep hη m c W Y ψ colt hc hclose hsept hψ
  have hf := memLp_scaleSynthesis hPhase.2.2.2 hcr lam hs V X η co hη 2
  have hnorm := hSyn lam hlam σ hσ ζ Φ hPhase cr hcr s hs hs1
    n V X η co cols hsep hη
  have h := hAna lam hlam σ hσ ζ Φ hPhase cb hcb ρ hρ hρ1
    m c W Y ψ colt hc hclose hsept hψ (scaleSynthesis Φ lam cr s V X η co) hf
  exact h.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hnorm hCt)

end Submission.Obl.br3_packet_preliminary_rate.SmoothMoving
