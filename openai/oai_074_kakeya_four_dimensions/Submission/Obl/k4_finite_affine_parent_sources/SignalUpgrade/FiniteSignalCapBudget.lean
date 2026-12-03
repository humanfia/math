-- Adapted from o232 (k4_finite_positive_prepared_models), session branches merged: x0891 1eea2098, x0807 96b53fe0, x0812 ed32fd12, x0923 e804508c; namespace and module path renamed to k4_finite_affine_parent_sources.
-- Adapted from this LOT tree, o107, session x0735, commit 334b24fb.
-- Source: Submission/Obl/k4_finite_narrowness_path_improvement/FiniteSignalCapBudget.lean.
-- Only the namespace and own-module import prefix are changed here.
import Submission.Obl.k4_finite_affine_parent_sources.SignalUpgrade.CandidateCapInputs
import Submission.Obl.k4_matching_abstract_switching_mixture.Scales

/-! Finite source preparation can reserve a smaller input power and obtain
both Boolean cap alternatives at its prescribed output power. All exponent
and threshold choices precede the original laws, labels, and polynomials. -/

namespace Submission.Obl.k4_finite_affine_parent_sources.SignalUpgrade

noncomputable section

open MeasureTheory Set MvPolynomial
open scoped ENNReal

/-- Increasing only the common cap budget preserves all three fields. -/
theorem fullCellCaps_mono_budget {Ω : Type*} [MeasurableSpace Ω]
    {N K K' d S R : ℝ} {μ : Measure Ω} {π : Measure ℝ}
    {x : Ω → Fin 4 → ℝ} {P : MvPolynomial (Fin 4) ℝ} {velocity : Ω → ℝ}
    (hN : 0 ≤ N) (hKK : K ≤ K') (h : FullCellCaps N K d S R μ π x P velocity) :
    FullCellCaps N K' d S R μ π x P velocity := by
  have hscale (u : ℝ) : ENNReal.ofReal (K * N ^ u) ≤ ENNReal.ofReal (K' * N ^ u) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKK (Real.rpow_nonneg hN _))
  intro r s v hr hr' hs hs' hv hv'
  obtain ⟨hπ,hp,hj⟩ := h r s v hr hr' hs hs' hv hv'
  exact ⟨fun a => (hπ a).trans (hscale _),
    fun b q a => (hp b q a).trans (hscale _),
    fun b q a z => (hj b q a z).trans (mul_le_mul' (hscale _) le_rfl)⟩

/-- The fixed quadratic cap loss fits any prescribed positive power after
choosing a smaller input exponent, uniformly before all model data. -/
theorem finite_cap_budget (θ : ℝ) (hθ : 0 < θ) :
    ∃ η N₀ : ℝ, 0 < η ∧ η ≤ 1 ∧ 2 ≤ N₀ ∧
      ∀ N K : ℝ, N₀ ≤ N → 1 ≤ K → K ≤ N ^ η →
        K ≤ N ∧ 400*K^2 ≤ N ^ θ := by
  obtain ⟨η,hη,N₀,hN₀,hbound⟩ :=
    Submission.Obl.k4_matching_abstract_switching_mixture.absorb_polynomial
      400 (by norm_num) 2 (by norm_num) θ hθ
  refine ⟨min η 1,N₀,lt_min hη zero_lt_one,min_le_right _ _,hN₀,?_⟩
  intro N K hN hK hKN
  have hN1 : 1 ≤ N := by linarith [hN₀.trans hN]
  have hKη : K ≤ N ^ η := hKN.trans
    (Real.rpow_le_rpow_of_exponent_le hN1 (min_le_left _ _))
  refine ⟨?_,?_⟩
  · calc K ≤ N ^ (min η 1) := hKN
         _ ≤ N ^ (1 : ℝ) :=
           Real.rpow_le_rpow_of_exponent_le hN1 (min_le_right _ _)
         _ = N := Real.rpow_one _
  · have h1η : 1 ≤ N ^ η := Real.one_le_rpow hN1 hη.le
    simpa only [one_mul] using hbound N 1 K hN le_rfl h1η hK hKη

/-- Direct E1-to-E2 finite-stage upgrade with exactly the requested output
power budget. The original incidence law, trajectory prior and palette are
unchanged, and no original coefficient exponent enters the choices. -/
theorem finite_candidate_caps_upgrade_with_budget (R θ : ℝ) (hR : 1 < R) (hθ : 0 < θ) :
    ∃ T η N₀ : ℝ, R < T ∧ 1 < T ∧ 0 < η ∧ η ≤ 1 ∧ 2 ≤ N₀ ∧
      ∀ N K d S : ℝ, N₀ ≤ N → 1 ≤ K → K ≤ N ^ η → 0 ≤ d → d ≤ 1 →
        ∀ (α : Type*) [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
          (μ : Measure (α × ℝ)) (π : Measure ℝ) [IsProbabilityMeasure π]
          (b : α → Fin 6 → ℝ), Measurable b →
          ∀ P : MvPolynomial (Fin 4) ℝ, P.totalDegree ≤ 2 →
          μ ≤ ENNReal.ofReal K • (ν.prod volume) →
          μ (univ ×ˢ Icc (0 : ℝ) 1)ᶜ = 0 →
          (∀ᵐ l ∂ν, |b l 0|+|b l 1|+|b l 3|+|b l 4| ≤ K) →
          (∀ᵐ p ∂μ, ∀ t ∈ Icc (0 : ℝ) 1,
            |eval (candidatePoint b (p.1,t)) P| ≤ K ∧
            |eval (candidatePoint b (p.1,t)) (pderiv (3 : Fin 4) P)| ≤ K ∧
            |eval (candidatePoint b (p.1,t)) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P))| ≤ K) →
          NativeCellCaps N K d S T μ π (candidatePoint b) P (fun p => b p.1 3) →
          FullCellCaps N (N ^ θ) d S R μ π (candidatePoint b) P (fun p => b p.1 3) := by
  obtain ⟨T,N₁,hRT,hT,hN₁,hcap⟩ := finite_candidate_caps_upgrade R hR
  obtain ⟨η,N₂,hη,hη1,hN₂,hbudget⟩ := finite_cap_budget θ hθ
  refine ⟨T,η,max N₁ N₂,hRT,hT,hη,hη1,hN₁.trans (le_max_left _ _),?_⟩
  intro N K d S hN hK hKN hd hd1 α _ ν _ μ π _ b hb P hP hdom hsupp hbase hupper hnative
  obtain ⟨hKN',hcost⟩ := hbudget N K ((le_max_right _ _).trans hN) hK hKN
  have hN0 : 0 ≤ N := by linarith [hN₁, (le_max_left N₁ N₂).trans hN]
  exact fullCellCaps_mono_budget hN0 hcost
    (hcap N K d S ((le_max_left _ _).trans hN) hK hKN' hd hd1 α ν μ π b hb P hP
      hdom hsupp hbase hupper hnative)

end

end Submission.Obl.k4_finite_affine_parent_sources.SignalUpgrade
