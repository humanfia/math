-- Adapted from o232 (k4_finite_positive_prepared_models), session branches merged: x0891 1eea2098, x0807 96b53fe0, x0812 ed32fd12, x0923 e804508c; namespace and module path renamed to k4_finite_affine_parent_sources.
-- Adapted from this LOT tree, o107, session x0735, commit 334b24fb.
-- Source: Submission/Obl/k4_finite_narrowness_path_improvement/CandidateCapInputs.lean.
-- Only the namespace and own-module import prefix are changed here.
import Submission.Obl.k4_finite_affine_parent_sources.SignalUpgrade.FiniteSignalCapUpgrade
import Submission.Lib.K4FinalLawSelection

/-! The existing E1 probability, domination and whole-time bounds supply
all analytic inputs of the uniform E2 cap upgrade. Original labels and
trajectory priors are retained. -/

namespace Submission.Obl.k4_finite_affine_parent_sources.SignalUpgrade

noncomputable section

open MeasureTheory Set MvPolynomial
open scoped ENNReal

/-- The candidate-model point in its original trajectory label. -/
def candidatePoint {α : Type*} (b : α → Fin 6 → ℝ) (p : α × ℝ) : Fin 4 → ℝ :=
  ![p.2, b p.1 0 + p.2*b p.1 3, b p.1 1 + p.2*b p.1 4, b p.1 2 + p.2*b p.1 5]

theorem candidate_base_mesh_eq {α : Type*} (b : α → Fin 6 → ℝ)
    (N r : ℝ) (p : α × ℝ) :
    Submission.Lib.K4AffineMeshCaps.baseMesh (N ^ (-r))
        (fun i : Fin 3 => candidatePoint b p i.castSucc) =
      (fun e => ⌊(![p.2, candidatePoint b p 1, candidatePoint b p 2] : Fin 3 → ℝ) e /
        N ^ (-r)⌋) := by
  funext e
  fin_cases e <;> rfl

/-- E1 alone supplies finite original incidence mass, measurable point
coordinates, and every pointwise bound used by the raw-cap upgrade. -/
theorem candidate_cap_inputs {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (μ : Measure (α × ℝ))
    (b : α → Fin 6 → ℝ) (hb : Measurable b) (K : ℝ) (hK : 1 ≤ K)
    (P : MvPolynomial (Fin 4) ℝ)
    (hdom : μ ≤ ENNReal.ofReal K • (ν.prod volume))
    (hsupp : μ (univ ×ˢ Icc (0 : ℝ) 1)ᶜ = 0)
    (hbase : ∀ᵐ l ∂ν, |b l 0| + |b l 1| + |b l 3| + |b l 4| ≤ K)
    (hupper : ∀ᵐ p ∂μ, ∀ t ∈ Icc (0 : ℝ) 1,
      |eval (candidatePoint b (p.1,t)) P| ≤ K ∧
      |eval (candidatePoint b (p.1,t)) (pderiv (3 : Fin 4) P)| ≤ K ∧
      |eval (candidatePoint b (p.1,t)) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P))| ≤ K) :
    Measurable (candidatePoint b) ∧ IsFiniteMeasure μ ∧
      (∀ᵐ p ∂μ, (∀ i : Fin 3, |candidatePoint b p i.castSucc| ≤ K) ∧
        |eval (candidatePoint b p) P| ≤ K ∧
        |eval (candidatePoint b p) (pderiv (3 : Fin 4) P)| ≤ K ∧
        |eval (candidatePoint b p) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P))| ≤ K) := by
  have hdom' := Submission.Lib.K4FinalLawSelection.dominated_restrict_time
    ν volume μ (ENNReal.ofReal K) (Icc (0 : ℝ) 1) hdom hsupp
  have hmass : μ univ ≤ ENNReal.ofReal K := by
    have href : (ν.prod (volume.restrict (Icc (0 : ℝ) 1))) univ = 1 := by
      rw [← univ_prod_univ, Measure.prod_prod]
      norm_num [Real.volume_Icc]
    have h := hdom' univ
    simpa only [Measure.smul_apply, smul_eq_mul, href, mul_one] using h
  have hfinite : IsFiniteMeasure μ := ⟨hmass.trans_lt ENNReal.ofReal_lt_top⟩
  have hMarginal : μ.map Prod.fst ≤ ENNReal.ofReal K • ν := by
    calc
      _ ≤ (ENNReal.ofReal K • (ν.prod (volume.restrict (Icc (0 : ℝ) 1)))).map Prod.fst :=
        Measure.map_mono hdom' measurable_fst
      _ = _ := by
        rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod]
        norm_num [Real.volume_Icc]
  have hbaseμ : ∀ᵐ p ∂μ, |b p.1 0| + |b p.1 1| + |b p.1 3| + |b p.1 4| ≤ K := by
    exact ae_of_ae_map (p := fun l : α => |b l 0|+|b l 1|+|b l 3|+|b l 4| ≤ K)
      measurable_fst.aemeasurable
      (hbase.filter_mono (Measure.absolutelyContinuous_of_le_smul hMarginal).ae_le)
  have htime : ∀ᵐ p ∂μ, p.2 ∈ Icc (0 : ℝ) 1 := by
    simpa only [mem_prod, mem_univ, true_and] using
      (ae_iff.mpr hsupp : ∀ᵐ p ∂μ, p ∈ univ ×ˢ Icc (0 : ℝ) 1)
  refine ⟨?_, hfinite, ?_⟩
  · unfold candidatePoint
    fun_prop
  · filter_upwards [hbaseμ, htime, hupper] with p hp ht hu
    refine ⟨?_, hu p.2 ht⟩
    have htAbs : |p.2| ≤ 1 := by simpa only [abs_of_nonneg ht.1] using ht.2
    have hpairs (i j : Fin 6) : |b p.1 i + p.2*b p.1 j| ≤ |b p.1 i| + |b p.1 j| := by
      calc
        _ ≤ |b p.1 i| + |p.2| * |b p.1 j| := by
          simpa only [abs_mul] using abs_add_le (b p.1 i) (p.2*b p.1 j)
        _ ≤ _ := by
          have hm : |p.2| * |b p.1 j| ≤ |b p.1 j| := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right htAbs (abs_nonneg (b p.1 j))
          exact add_le_add le_rfl hm
    intro i
    fin_cases i
    · exact htAbs.trans hK
    · exact (hpairs 0 3).trans (by linarith [abs_nonneg (b p.1 1), abs_nonneg (b p.1 4)])
    · exact (hpairs 1 4).trans (by linarith [abs_nonneg (b p.1 0), abs_nonneg (b p.1 3)])

/-- Direct finite-stage adapter from the original E1 hypotheses and native
E2 caps to both frozen Boolean E2 alternatives. -/
theorem finite_candidate_caps_upgrade (R : ℝ) (hR : 1 < R) :
    ∃ T N₀ : ℝ, R < T ∧ 1 < T ∧ 2 ≤ N₀ ∧
      ∀ N K d S : ℝ, N₀ ≤ N → 1 ≤ K → K ≤ N → 0 ≤ d → d ≤ 1 →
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
          FullCellCaps N (400*K^2) d S R μ π (candidatePoint b) P (fun p => b p.1 3) := by
  obtain ⟨T,N₀,hRT,hT,hN₀,hcap⟩ := finite_signal_caps_upgrade R hR
  refine ⟨T,N₀,hRT,hT,hN₀,?_⟩
  intro N K d S hN hK hKN hd hd1 α _ ν _ μ π _ b hb P hP hdom hsupp hbase hupper hnative
  obtain ⟨hx,hfinite,hgood⟩ := candidate_cap_inputs ν μ b hb K hK P hdom hsupp hbase hupper
  letI : IsFiniteMeasure μ := hfinite
  exact hcap N K d S hN hK hKN hd hd1 (α × ℝ) μ π (candidatePoint b) hx P
    (fun p => b p.1 3) hP hgood hnative

end

end Submission.Obl.k4_finite_affine_parent_sources.SignalUpgrade
