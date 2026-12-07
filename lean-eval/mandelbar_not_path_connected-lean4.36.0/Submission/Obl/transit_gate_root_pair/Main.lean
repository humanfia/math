import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_root_pair.Preparation
import Submission.Obl.transit_gate_root_pair.Quadratic
import Submission.Obl.transit_gate_root_pair.LogBound
import Submission.Obl.transit_gate_root_pair.IndexBound

noncomputable section
open Filter Topology Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.transit_gate_root_pair

/-- The local assertion only needs the simple parabolic fixed-point data. -/
theorem gate_pair (c z : ℂ) (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hdd : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) :
    ∃ r₀ B₀ : ℝ, 0 < r₀ ∧ 0 < B₀ ∧ ∀ ρ : ℝ, 0 < ρ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, dist a c < δ →
        (∀ v : ℂ, dist v z < ρ → (Tantibar a)^[5] v ≠ v) →
        ∃ s t : ℂ, dist s z < min ρ r₀ ∧ dist t z < min ρ r₀ ∧ s ≠ t ∧
          (Tantibar a)^[5] s = t ∧ (Tantibar a)^[5] t = s ∧
          (∀ w : ℂ, dist w z < r₀ → ((Tantibar a)^[10] w = w ↔ w = s ∨ w = t)) ∧
          deriv ((Tantibar a)^[10]) t = conj (deriv ((Tantibar a)^[10]) s) ∧
          deriv ((Tantibar a)^[10]) s ≠ 1 ∧
          |((2 * (Real.pi : ℂ) * Complex.I) / Complex.log
            (deriv ((Tantibar a)^[10]) s)).im| ≤ B₀ := by
  obtain ⟨A, B, U, r, K, hr, hAc, hBc, hA0, hB0, hfac, hunit, hLip⟩ :=
    exists_preparation c z hfix hd hdd
  refine ⟨r, 2 * Real.pi * ((K : ℝ) / 2 + 2), hr, by positivity, ?_⟩
  intro ρ hρ
  obtain ⟨d₁, hd₁, hmap⟩ := Metric.continuousAt_iff.1
    (continuous_five.continuousAt (x := (c, z))) r hr
  obtain ⟨d₂, hd₂, hmult⟩ := Metric.continuousAt_iff.1
    (continuous_ten_deriv.continuousAt (x := (c, z))) (1 / 2) (by norm_num)
  let ε := min ρ (min r (min d₁ d₂))
  have hε : 0 < ε := lt_min hρ (lt_min hr (lt_min hd₁ hd₂))
  have hερ : ε ≤ ρ := min_le_left _ _
  have hεr : ε ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hεd₁ : ε ≤ d₁ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεd₂ : ε ≤ d₂ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨dA, hdA, hAsmall⟩ := Metric.continuousAt_iff.1 hAc (ε ^ 2 / 2) (by positivity)
  obtain ⟨dB, hdB, hBsmall⟩ := Metric.continuousAt_iff.1 hBc (ε / 2) (by positivity)
  let δ := min r (min d₁ (min d₂ (min dA dB)))
  have hδ : 0 < δ := lt_min hr (lt_min hd₁ (lt_min hd₂ (lt_min hdA hdB)))
  refine ⟨δ, hδ, ?_⟩
  intro a ha hgate
  have har : dist a c < r := ha.trans_le (min_le_left _ _)
  have had₁ : dist a c < d₁ := ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have had₂ : dist a c < d₂ := ha.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hadA : dist a c < dA := ha.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hadB : dist a c < dB := ha.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hA : ‖A a‖ < ε ^ 2 / 2 := by simpa [hA0] using hAsmall hadA
  have hB : ‖B a‖ < ε / 2 := by simpa [hB0] using hBsmall hadB
  obtain ⟨x, y, hsplit⟩ := quadratic_split (A a) (B a)
  have hx0 : x ^ 2 + B a * x + A a = 0 := by rw [hsplit]; simp
  have hy0 : y ^ 2 + B a * y + A a = 0 := by rw [hsplit]; simp
  have hx := norm_quadratic_root_lt hε hA hB hx0
  have hy := norm_quadratic_root_lt hε hA hB hy0
  let s := z + x
  let t := z + y
  have hsε : dist s z < ε := by simpa [s, dist_eq_norm] using hx
  have htε : dist t z < ε := by simpa [t, dist_eq_norm] using hy
  have hsρ : dist s z < ρ := hsε.trans_le hερ
  have hsr : dist s z < r := hsε.trans_le hεr
  have htr : dist t z < r := htε.trans_le hεr
  have hfac₂ (w : ℂ) (hw : dist w z < r) :
      (Tantibar a)^[10] w - w = U a w * ((w - s) * (w - t)) := by
    rw [hfac a w har hw, hsplit]
    dsimp [s, t]
    ring
  have hroots (w : ℂ) (hw : dist w z < r) :
      (Tantibar a)^[10] w = w ↔ w = s ∨ w = t := by
    rw [← sub_eq_zero, hfac₂ w hw, mul_eq_zero]
    simp only [(hunit a w har hw).1, false_or, mul_eq_zero, sub_eq_zero]
  have hFs : (Tantibar a)^[10] s = s := (hroots s hsr).2 (Or.inl rfl)
  have hgsr : dist ((Tantibar a)^[5] s) z < r := by
    have hpair : dist (a, s) (c, z) < d₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨had₁, hsε.trans_le hεd₁⟩
    simpa only [hfix] using hmap hpair
  have hFgs : (Tantibar a)^[10] ((Tantibar a)^[5] s) = (Tantibar a)^[5] s := by
    rw [← Function.iterate_add_apply, show (10 + 5 : ℕ) = 5 + 10 from rfl,
      Function.iterate_add_apply, hFs]
  have hgs : (Tantibar a)^[5] s = t :=
    ((hroots _ hgsr).1 hFgs).resolve_left (hgate s hsρ)
  have hst : s ≠ t := by
    intro he
    exact hgate s hsρ (hgs.trans he.symm)
  have hgt : (Tantibar a)^[5] t = s := by
    rw [← hgs, ← Function.iterate_add_apply]
    exact hFs
  have hds : deriv ((Tantibar a)^[10]) s - 1 = U a s * (s - t) := by
    apply derivative_at_factor_root
    · rw [ten_eq]
      exact (analytic_f a (conj a) s (Set.mem_univ s)).differentiableAt
    · exact (hunit a s har hsr).2
    · filter_upwards [isOpen_ball.mem_nhds (show s ∈ ball z r from hsr)] with w hw
      exact hfac₂ w hw
  have hdt : deriv ((Tantibar a)^[10]) t - 1 = U a t * (t - s) := by
    apply derivative_at_factor_root
    · rw [ten_eq]
      exact (analytic_f a (conj a) t (Set.mem_univ t)).differentiableAt
    · exact (hunit a t har htr).2
    · filter_upwards [isOpen_ball.mem_nhds (show t ∈ ball z r from htr)] with w hw
      simpa only [mul_comm (w - s) (w - t)] using hfac₂ w hw
  have hconj := exchanged_multipliers a s t hgs hgt
  obtain ⟨hne, hbound⟩ := reciprocal_pair_bound hst (hunit a s har hsr).1
    (hunit a t har htr).1 hds hdt (hLip a s t har hsr htr)
  have hclose : ‖deriv ((Tantibar a)^[10]) s - 1‖ ≤ 1 / 2 := by
    have hpair : dist (a, s) (c, z) < d₂ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨had₂, hsε.trans_le hεd₂⟩
    have hh : ‖deriv ((Tantibar a)^[10]) s - 1‖ < 1 / 2 := by
      simpa only [hd, dist_eq_norm] using hmult hpair
    exact hh.le
  refine ⟨s, t, lt_min hsρ hsr, lt_min (htε.trans_le hερ) htr,
    hst, hgs, hgt, hroots, hconj, hne, ?_⟩
  apply logarithmic_period_bound hne hclose
  simpa only [← hconj] using hbound

end Submission.Obl.transit_gate_root_pair
