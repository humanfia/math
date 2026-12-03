import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.Entry
import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.CellCount
import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.MatrixCell

namespace Submission.Obl.br3_finite_synthesis_moment_of_positive_transport

open MeasureTheory Finset
open scoped ContDiff ComplexConjugate
open br3_restricted_root_packet_bounds.GramDecay

/-- The physical two-dimensional cell estimate. The candidate and output
counts follow from the displayed geometry and colored separation hypotheses.
Every source and test window can be chosen independently. -/
theorem exists_cell_coherence_bound (R K : ℝ) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (Js Jt : ℕ) (Ms Mt : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) →
      ∀ cr ct : ℝ, cr ∈ Set.Icc (0 : ℝ) 1 → ct ∈ Set.Icc (0 : ℝ) 1 →
      ∀ s ρ T : ℝ, 0 < s → 0 < ρ → 1 ≤ T →
      ∀ (vₛ vₜ x : Plane) (n : ℕ) (V X : Fin n → Plane)
        (η : Fin n → Plane → ℂ) (co : Fin n → ℂ) (cols : Fin n → Fin Js),
      (∀ i j, i ≠ j → cols i = cols j → s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖) →
      (∀ i, ‖V i - vₛ‖ ≤ K * s ∧ ‖X i + (ct - cr) • V i - x‖ ≤ T * s) →
      (∀ i, IsModelWindow R Ms (η i)) →
      ∀ (m : ℕ) (V₀ X₀ : Fin m → Plane) (ψ : Fin m → Plane → ℂ) (colt : Fin m → Fin Jt),
      (∀ i j, i ≠ j → colt i = colt j →
        ρ ≤ ‖V₀ i - V₀ j‖ ∨ (lam * ρ)⁻¹ ≤ ‖X₀ i - X₀ j‖) →
      (∀ i, ‖V₀ i - vₜ‖ ≤ K * ρ ∧ ‖X₀ i - x‖ ≤ K * (lam * ρ)⁻¹) →
      (∀ i, IsModelWindow R Mt (ψ i)) →
      (∑ i, (ρ⁻¹ * ‖∫ v,
        Complex.exp (Complex.I * ((lam * Φ ct (X₀ i) v : ℝ) : ℂ)) *
          ψ i (ρ⁻¹ • (v - V₀ i)) * scaleSynthesis Φ lam cr s V X η co v‖) ^ 2) ≤
        C * T ^ 2 * (s / ρ) ^ 2 * ∑ i, ‖co i‖ ^ 2 := by
  let Ns : ℝ := Js * (8 * K + 2) ^ 2 * (10 + 8 * K) ^ 2
  let Nt : ℝ := Jt * ((8 * K + 2) ^ 2 * (8 * K + 2) ^ 2)
  let E : ℝ := 4 * R ^ 2 * |Ms 0| * |Mt 0|
  refine ⟨Nt * Ns * E ^ 2, by dsimp [Nt, Ns]; positivity, ?_⟩
  intro lam hlam ζ Φ hgrad cr ct hcr hct s ρ T hs hρ hT
    vₛ vₜ x n V X η co cols hsep hgeom hη m V₀ X₀ ψ colt hsep₀ hgeom₀ hψ
  have hgap : |ct - cr| ≤ 1 := abs_le.mpr ⟨by linarith [hct.1, hcr.2], by linarith [hct.2, hcr.1]⟩
  have hn : (n : ℝ) ≤ Ns * T ^ 2 := by
    simpa only [card_univ, Fintype.card_fin] using
      transported_candidate_count_le univ V X cols hs hK hT hgap
        (fun i _ j _ hij hc => hsep i j hij hc) vₛ x
        (fun i _ => (hgeom i).1) (fun i _ => (hgeom i).2)
  have hm : (m : ℝ) ≤ Nt := by
    simpa only [card_univ, Fintype.card_fin] using
      colored_phase_space_count_le univ V₀ X₀ colt hρ (by positivity) hK hK
        (fun i _ j _ hij hc => hsep₀ i j hij hc) vₜ x
        (fun i _ => (hgeom₀ i).1) (fun i _ => (hgeom₀ i).2)
  let Ps : Fin n → Lp ℂ 2 (volume : Measure Plane) := fun i =>
    Packet.packetLp hcr hgrad lam hs (V i) (X i) (hη i).conj.1.continuous (hη i).conj.2.1
  let Pt : Fin m → Lp ℂ 2 (volume : Measure Plane) := fun j =>
    Packet.packetLp hct hgrad lam hρ (V₀ j) (X₀ j) (hψ j).1.continuous (hψ j).2.1
  have hPs (i : Fin n) : Ps i =
      (memLp_modelAtom hcr hgrad lam hs (V i) (X i) (hη i) 2).toLp _ := by
    apply Lp.ext
    have h1 := (Packet.memLp_packet hcr hgrad lam hs
      (V i) (X i) (hη i).conj.1.continuous (hη i).conj.2.1 2).coeFn_toLp
    have h2 := (memLp_modelAtom hcr hgrad lam hs (V i) (X i) (hη i) 2).coeFn_toLp
    filter_upwards [h1, h2] with v hv1 hv2
    rw [show Ps i v = Packet.packet Φ lam cr s (V i) (X i) (fun v => conj (η i v)) v from hv1,
      hv2, modelAtom_eq_packet]
  have hEntry (j : Fin m) (i : Fin n) : ‖inner ℂ (Pt j) (Ps i)‖ ≤ E * (s / ρ) := by
    have heq : inner ℂ (Pt j) (Ps i) =
        (ρ⁻¹ : ℂ) * ∫ v,
          Complex.exp (Complex.I * ((lam * Φ ct (X₀ j) v : ℝ) : ℂ)) *
            ψ j (ρ⁻¹ • (v - V₀ j)) * modelAtom Φ lam cr s (V i) (X i) (η i) v := by
      rw [hPs i]
      exact (Packet.inner_packetLp_toLp hct hgrad lam hρ (V₀ j) (X₀ j)
        (hψ j).1.continuous (hψ j).2.1
        (memLp_modelAtom hcr hgrad lam hs (V i) (X i) (hη i) 2)).trans
          (Packet.integral_conj_packet_mul Φ lam ct ρ (V₀ j) (X₀ j) (ψ j) _)
    rw [heq]
    apply norm_atom_pairing_le Φ lam cr ct hs hρ hR (V i) (X i) (V₀ j) (X₀ j)
      (η i) (ψ j) (hη i).2.1
    · intro v
      have h := (hη i).2.2 0 v
      rw [norm_iteratedFDeriv_zero] at h
      exact h.trans (le_abs_self _)
    · intro v
      have h := (hψ j).2.2 0 v
      rw [norm_iteratedFDeriv_zero] at h
      exact h.trans (le_abs_self _)
  let f := scaleSynthesis Φ lam cr s V X η co
  have hf := memLp_scaleSynthesis hgrad hcr lam hs V X η co hη 2
  have hpair (j : Fin m) :
      ‖inner ℂ (Pt j) (∑ i, co i • Ps i)‖ =
      ρ⁻¹ * ‖∫ v, Complex.exp (Complex.I * ((lam * Φ ct (X₀ j) v : ℝ) : ℂ)) *
        ψ j (ρ⁻¹ • (v - V₀ j)) * f v‖ := by
    have heq : inner ℂ (Pt j) (hf.toLp f) =
        (ρ⁻¹ : ℂ) * ∫ v,
          Complex.exp (Complex.I * ((lam * Φ ct (X₀ j) v : ℝ) : ℂ)) *
            ψ j (ρ⁻¹ • (v - V₀ j)) * f v :=
      (Packet.inner_packetLp_toLp hct hgrad lam hρ (V₀ j) (X₀ j)
        (hψ j).1.continuous (hψ j).2.1 hf).trans
          (Packet.integral_conj_packet_mul Φ lam ct ρ (V₀ j) (X₀ j) (ψ j) f)
    have h := congrArg norm heq
    rw [toLp_scaleSynthesis hgrad hcr lam hs V X η co hη] at h
    simpa only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ.le] using h
  have hMatrix := matrix_cell_bound (fun j i => inner ℂ (Pt j) (Ps i)) co
    (by dsimp [E]; positivity) hEntry
  have hmn : (m : ℝ) * n ≤ Nt * (Ns * T ^ 2) :=
    mul_le_mul hm hn (Nat.cast_nonneg _) (by dsimp [Nt]; positivity)
  have hE0 : 0 ≤ ∑ i, ‖co i‖ ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  calc
    _ = ∑ j, ‖inner ℂ (Pt j) (∑ i, co i • Ps i)‖ ^ 2 :=
      sum_congr rfl fun j _ => congrArg (fun x : ℝ => x ^ 2) (hpair j).symm
    _ = ∑ j, ‖∑ i, co i * inner ℂ (Pt j) (Ps i)‖ ^ 2 := by
      simp only [inner_sum, inner_smul_right]
    _ ≤ (m : ℝ) * n * (E * (s / ρ)) ^ 2 * ∑ i, ‖co i‖ ^ 2 := by
      exact hMatrix
    _ ≤ Nt * (Ns * T ^ 2) * (E * (s / ρ)) ^ 2 * ∑ i, ‖co i‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmn (sq_nonneg _)) hE0
    _ = _ := by ring

end Submission.Obl.br3_finite_synthesis_moment_of_positive_transport
