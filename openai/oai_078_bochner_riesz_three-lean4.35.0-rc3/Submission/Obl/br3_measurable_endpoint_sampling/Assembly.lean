import Submission.Obl.br3_measurable_endpoint_sampling.GridSampling
import Submission.Obl.br3_measurable_endpoint_sampling.Operator

open MeasureTheory Set Metric
open scoped ContDiff ENNReal

namespace Submission.Obl.br3_measurable_endpoint_sampling

/-- Assemble parity sampling, literal amplitude slices, and input phase
normalization. Its window bounds are the amplitude's original bounds. -/
theorem samples_of_phase_normalization {Kv Kx : Set Plane} {R : ℝ} (hR : 1 ≤ R)
    (hKv : Bornology.IsBounded Kv)
    (hvR : ∀ v ∈ Kv, ‖v‖ ≤ R) (hxR : ∀ x ∈ Kx, ‖x‖ ≤ R)
    (Mb : ℕ → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (Φ Φ' : ℝ → Plane → Plane → ℝ)
    (hΦ : Measurable (Function.uncurry (fun c => Function.uncurry (Φ c))))
    (hnormal : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v, Φ' c x v = Φ c x v - Φ c x 0)
    (B : Parameters → ℂ) (hB : ContDiff ℝ ∞ B)
    (hsuppB : ∀ q, B q ≠ 0 →
      q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.1 ∈ Kx ∧ q.2.2 ∈ Kv)
    (hMb : ∀ k q, ‖iteratedFDeriv ℝ k B q‖ ≤ Mb k)
    (f : Plane → ℂ) (hf : MemLp f 3 volume)
    (hsuppf : ∀ v, v ∉ Kv → f v = 0) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (X : Fin n → Plane) (ψ : Fin n → Plane → ℂ),
      (∀ i j, i ≠ j → lam⁻¹ ≤ |c i - c j| ∨ lam⁻¹ ≤ ‖X i - X j‖) ∧
      (∀ i, c i ∈ Icc (0 : ℝ) 1 ∧ ‖X i‖ ≤ R ∧ ContDiff ℝ ∞ (ψ i) ∧
        (∀ v, ψ i v ≠ 0 → ‖v‖ ≤ R) ∧
        ∀ k v, ‖iteratedFDeriv ℝ k (ψ i) v‖ ≤ Mb k) ∧
      eLpNorm (fun q : Output => ∫ v,
        Complex.exp (Complex.I * ((lam * Φ q.1 q.2 v : ℝ) : ℂ)) *
          B (q.1, q.2, v) * f v) 3 volume ^ (3 : ℕ) ≤
        ENNReal.ofReal (1024 * Real.pi * lam ^ (-3 : ℝ)) *
          ENNReal.ofReal (∑ i, ‖∫ v,
            Complex.exp (Complex.I * ((lam * Φ' (c i) (X i) v : ℝ) : ℂ)) *
              ψ i v * f v‖ ^ 3) := by
  classical
  let g : Output → ℂ := fun q => ∫ v,
    Complex.exp (Complex.I * ((lam * Φ q.1 q.2 v : ℝ) : ℂ)) *
      B (q.1, q.2, v) * f v
  have hmeas : AEStronglyMeasurable g volume := by
    have hreassoc : Measurable (fun qv : Output × Plane =>
        (qv.1.1, qv.1.2, qv.2)) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    exact (Submission.Lib.BR3Phase.stronglyMeasurable_oscillatoryIntegral_aeInput
      (hΦ.comp hreassoc) (hB.continuous.measurable.comp hreassoc)
      hf.aestronglyMeasurable lam).aestronglyMeasurable
  have hB0 (q : Parameters) : ‖B q‖ ≤ Mb 0 := by
    simpa only [norm_iteratedFDeriv_zero] using hMb 0 q
  have hbound : ∃ D : ℝ, ∀ q, ‖g q‖ ≤ D := by
    exact ⟨Mb 0 * ∫ v, ‖f v‖, fun q =>
      norm_oscillatoryIntegral_le Φ B hB0 (integrable_input hKv hf hsuppf) lam q⟩
  have hsupp : ∀ q, g q ≠ 0 → q ∈ outputStrip R := by
    intro q hq
    have hq' : q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Kx := by
      by_contra hne
      exact hq (oscillatoryIntegral_eq_zero B hsuppB Φ f lam q hne)
    exact ⟨hq'.1, by simpa using hxR q.2 hq'.2⟩
  obtain ⟨s, hs, hsep, hestimate⟩ := parity_endpoint_samples hR hlam g hmeas hbound hsupp
  let e : Fin s.card ≃ s := s.equivFin.symm
  let q : Fin s.card → Output := fun i => (e i).1
  have hq (i : Fin s.card) : q i ∈ s := (e i).2
  let c : Fin s.card → ℝ := fun i => (q i).1
  let X : Fin s.card → Plane := fun i => (q i).2
  let ψ : Fin s.card → Plane → ℂ := fun i v => B (c i, X i, v)
  refine ⟨s.card, c, X, ψ, ?_, ?_, ?_⟩
  · intro i j hne
    apply hsep (q i) (hq i) (q j) (hq j)
    intro heq
    exact hne (e.injective (Subtype.ext heq))
  · intro i
    refine ⟨(hs (q i) (hq i)).1, (hs (q i) (hq i)).2,
      contDiff_amplitude_slice hB (q i), ?_, ?_⟩
    · intro v hv
      exact hvR v (hsuppB (c i, X i, v) hv).2.2
    · intro k v
      exact (norm_iteratedFDeriv_amplitude_slice_le hB (q i) k v).trans (hMb k _)
  · have hnorm (i : Fin s.card) : ‖g (q i)‖ = ‖∫ v,
        Complex.exp (Complex.I * ((lam * Φ' (c i) (X i) v : ℝ) : ℂ)) *
          ψ i v * f v‖ := by
      exact norm_integral_phase_normalization (Φ (c i) (X i)) (Φ' (c i) (X i))
        (hnormal (c i) (hs (q i) (hq i)).1 (X i)) (ψ i) f lam
    have hsum : (∑ i : Fin s.card, ‖∫ v,
        Complex.exp (Complex.I * ((lam * Φ' (c i) (X i) v : ℝ) : ℂ)) *
          ψ i v * f v‖ ^ 3) = ∑ p ∈ s, ‖g p‖ ^ 3 := by
      calc
        _ = ∑ i : Fin s.card, ‖g (q i)‖ ^ 3 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hnorm]
        _ = ∑ p ∈ s, ‖g p‖ ^ 3 :=
          (e.sum_comp (fun p : s => ‖g p‖ ^ 3)).trans (s.sum_coe_sort (fun p : Output => ‖g p‖ ^ 3))
    rw [hsum]
    exact hestimate

end Submission.Obl.br3_measurable_endpoint_sampling
