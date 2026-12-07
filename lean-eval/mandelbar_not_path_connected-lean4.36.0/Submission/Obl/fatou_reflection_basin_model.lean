import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.characteristic_basin_antiquadratic_cover
import Submission.Obl.antiquadratic_fatou_petal_enlargement
import Submission.Obl.antiquadratic_petal_reflection_extension
import Submission.Obl.fatou_reflection_extension_rigidity

/-! The basin-reflection construction, assembled from the double-cover geometry,
petal enlargement, branched-cover lifting, and analytic rigidity obligations. -/

theorem Submission.fatou_reflection_basin_model : ∀ c z : ℂ, Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 z = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n z ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) Filter.atTop (nhds z) → ∀ U : Set ℂ, U = connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c → (c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U) → ∀ (h : ℂ → ℂ) (p : OpenPartialHomeomorph ℂ ℂ) (R : ℝ), (p.source ⊆ U ∧ IsConnected p.source ∧ z ∈ closure p.source ∧ p.target = {t : ℂ | R < Complex.re t} ∧ AnalyticOnNhd ℂ (fun w : ℂ => p w) p.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => p.symm w) p.target ∧ AnalyticOnNhd ℂ h p.source ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) p.source p.source ∧ (∀ w : ℂ, w ∈ p.source → p (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 w) = starRingEnd ℂ (p w) + (1 / 2 : ℂ)) ∧ Set.MapsTo (fun w : ℂ => starRingEnd ℂ (h w)) p.source p.source ∧ (∀ w : ℂ, w ∈ p.source → p (starRingEnd ℂ (h w)) = starRingEnd ℂ (p w)) ∧ (∀ w : ℂ, w ∈ U → ∃ n : ℕ, Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w ∈ p.source) ∧ (∃ N : ℕ, ∀ n : ℕ, N ≤ n → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c ∈ p.source ∧ Complex.im (p (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c)) = 0)) → ∃ b : OpenPartialHomeomorph ℂ ℂ, (b.source = U ∧ b.target = (starRingEnd ℂ) '' U ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ U → starRingEnd ℂ (b (starRingEnd ℂ (b w))) = w) ∧ (∀ w : ℂ, w ∈ U → b (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10 w) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10 (b w)) ∧ Set.EqOn (fun w : ℂ => b w) h p.source) := by
  intro c z horbit hperiod hleast hderiv hsecond hlimit U hUdef hU h p R hp
  rcases hp with ⟨hPU, hPc, hzP, hptarget, hpa, hpia, hha, hTP, hTcoord,
    hreflect, hreflectCoord, habsorb, htail⟩
  have hPn : p.source.Nonempty := by
    by_contra hempty
    have hsource : p.source = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    simp only [hsource, closure_empty, Set.mem_empty_iff_false] at hzP
  obtain ⟨a, d, hcover⟩ := Submission.characteristic_basin_antiquadratic_cover
    c z horbit hperiod hleast hderiv hsecond hlimit U hUdef hU p.source
    ⟨hPn, hPU, hTP⟩
  have htail' : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Nat.iterate (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) n c ∈ p.source ∧
      Complex.im (p (Nat.iterate
        (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) n c)) = 0 := by
    simpa only [← Function.iterate_mul] using htail
  obtain ⟨q, S, hQU, hPQ, hqp, hcQ, hqtarget, hqa, hqia, hTQ, hTq, hqzero⟩ :=
    Submission.antiquadratic_fatou_petal_enlargement U
      (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) c
      hU.2.1 hU.2.2.2.1 a d hcover p R
      ⟨hPU, hptarget, hpa, hpia, hTP, hTcoord, htail'⟩
  have hqabsorb : ∀ w : ℂ, w ∈ U → ∃ n : ℕ,
      Nat.iterate (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) n w ∈
        q.source := by
    intro w hw
    obtain ⟨n, hn⟩ := habsorb w hw
    refine ⟨2 * n, ?_⟩
    simpa only [← Function.iterate_mul, ← Nat.mul_assoc] using hPQ hn
  obtain ⟨H, hHanalytic, hHrange, hHq⟩ :=
    Submission.antiquadratic_petal_reflection_extension U
      (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) c
      hU.2.1 hU.2.2.2.1 a d hcover q S
      ⟨hQU, hcQ, hqtarget, hqa, hqia, hTQ, hTq, hqzero, hqabsorb⟩
  have hHh : Set.EqOn H h p.source := by
    intro w hw
    have hr : starRingEnd ℂ (h w) ∈ q.source := hPQ (hreflect hw)
    have hqr : q (starRingEnd ℂ (h w)) = starRingEnd ℂ (q w) := by
      calc
        q (starRingEnd ℂ (h w)) = p (starRingEnd ℂ (h w)) := hqp (hreflect hw)
        _ = starRingEnd ℂ (p w) := hreflectCoord w hw
        _ = starRingEnd ℂ (q w) := congrArg (starRingEnd ℂ) (hqp hw).symm
    rw [hHq w (hPQ hw), ← hqr, q.left_inv hr, Complex.conj_conj]
  exact Submission.fatou_reflection_extension_rigidity c U h p
    hU.2.1 hU.2.2.1 hU.2.2.2.2.2 hPU hPn hreflect hreflectCoord hTP hTcoord
    ⟨H, hHanalytic, hHrange, hHh⟩
