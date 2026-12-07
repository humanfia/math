import Submission.Obl.k4_horizontal_supercritical_rate_candidates.Conditioning
import Submission.Obl.k4_fixed_budget_quadratic_recovery.ScalarCandidates

namespace Submission.Obl.k4_horizontal_supercritical_rate_candidates

open MeasureTheory Set
open Submission.Obl.k4_fixed_budget_quadratic_recovery

noncomputable section

/-- Assemble the scalar theorem's exact input after conditioning by the full
original prior chart weight. Both cap families retain the same reference ratio. -/
theorem conditioned_scalar_admissible {α : Type} [MeasurableSpace α]
    (ν : Measure α) [SFinite ν] (μ : Measure (α × ℝ)) (A : Set α)
    (b : α → Fin 5 → ℝ) {N η d s m C S U c L : ℝ}
    (hN : 0 ≤ N) (hL : 0 ≤ L) (hLN : L ≤ N ^ η)
    (hA : ν A ≠ 0) (hAfin : ν A ≠ ⊤) (w : ENNReal) (hw : w ≠ ⊤)
    (hc : c = w.toReal / (ν A).toReal)
    (hb : Measurable b) (hcoeff : ∀ l i, |b l i| ≤ N ^ η)
    (hclo : N ^ (-C) ≤ c) (hchi : c ≤ N ^ C)
    (hdom : μ ≤ ENNReal.ofReal (N ^ η) • ν.prod volume)
    (hsupp : μ (univ ×ˢ Icc (0 : ℝ) 1)ᶜ = 0)
    (hcap : ∀ (r : ℝ) (q : Fin 2 → ℤ) (j : ℤ), 0 ≤ r → r ≤ s →
      μ {p | scalarCell (b p.1) p.2 (N ^ (-m)) = q ∧
        ⌊scalarX (b p.1) p.2 / N ^ (-r)⌋ = j} ≤
      ENNReal.ofReal (L * (N ^ (-m)) ^ 2 * (N ^ (-r)) ^ d) * w)
    (hcover : ∃ F : Finset ((Fin 2 → ℤ) × ℤ),
      (F.card : ℝ) * (N ^ (-m)) ^ 2 ≤ N ^ η * c⁻¹ * (N ^ (-s)) ^ (-d) ∧
      ∀ᵐ p ∂μ, (scalarCell (b p.1) p.2 (N ^ (-m)),
        ⌊scalarX (b p.1) p.2 / N ^ (-s)⌋) ∈ F)
    (hang : ∀ (r : ℝ) (q : Fin 2 → ℤ) (j k : ℤ), 0 < r → r ≤ U →
      μ {p | scalarCell (b p.1) p.2 (N ^ (-m)) = q ∧
        ⌊scalarX (b p.1) p.2 / N ^ (-s)⌋ = j ∧ ⌊b p.1 1 / N ^ (-r)⌋ = k} ≤
      ENNReal.ofReal (L * (N ^ (-m)) ^ 2 * (N ^ (-s)) ^ d * N ^ (-S * r)) * w) :
    ScalarAdmissible N η d s m C S U c (ProbabilityTheory.cond ν A) b
      (conditionedIncidences ν μ A) := by
  have hc₀ : 0 ≤ c := by rw [hc]; positivity
  refine ⟨hb, ProbabilityTheory.cond_isProbabilityMeasure_of_finite hA hAfin,
    conditionedIncidences_domination ν μ A _ hdom,
    conditionedIncidences_unit_support ν μ A hsupp, hcoeff, hclo, hchi, ?_, ?_, ?_⟩
  · intro r q j hr hrs
    have h := conditionedIncidences_cap ν μ A hA hAfin _
      (by positivity : 0 ≤ L * (N ^ (-m)) ^ 2 * (N ^ (-r)) ^ d) w hw (hcap r q j hr hrs)
    rw [← hc] at h
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = L * (N ^ (-m)) ^ 2 * c * (N ^ (-r)) ^ d := by ring
      _ ≤ _ := by gcongr
  · obtain ⟨F, hF, hcover⟩ := hcover
    exact ⟨F, hF, conditionedIncidences_ae ν μ A hcover⟩
  · intro r q j k hr hrU
    have h := conditionedIncidences_cap ν μ A hA hAfin _
      (by positivity : 0 ≤ L * (N ^ (-m)) ^ 2 * (N ^ (-s)) ^ d * N ^ (-S * r))
      w hw (hang r q j k hr hrU)
    rw [← hc] at h
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = L * (N ^ (-m)) ^ 2 * c * (N ^ (-s)) ^ d * N ^ (-S * r) := by ring
      _ ≤ _ := by gcongr

end

end Submission.Obl.k4_horizontal_supercritical_rate_candidates
