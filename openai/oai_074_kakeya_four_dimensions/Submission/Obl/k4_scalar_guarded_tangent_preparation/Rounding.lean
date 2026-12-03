import Submission.Obl.k4_scalar_guarded_tangent_preparation.Stage

/-!
# Rounding tangent depths to a finite grid of layers

A stage has finitely many layers, at grid depths `dp`. The chart clause of the tangent
input is required at every tangent depth `s` of a compact range. Choosing for `s` a layer
whose depth lies in `[s, s + μ]` costs only the factor `N ^ μ` in the tangent slack.
-/

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_guarded_tangent_preparation

open Submission.Obl.k4_scalar_linear_critical_extremizers
open MeasureTheory

noncomputable section

/-- The chart clause of the tangent input for one layer `f` of the exact problem `p` at
sample `m`, with incidence laws `ρ`, tangent resolution `N`, slack `K` and tangent depth
`s`. -/
def TangentChart (p : Code) (m : ℕ) (ρ : Fin (p.1 m) → Measure Incidence)
    (N K d κ s : ℝ) (f : Layer (p.1 m)) : Prop :=
  N ^ (κ * s) / K ≤ (2 : ℝ) ^ f.T ∧
    (2 : ℝ) ^ f.T ≤ K * N ^ (κ * s) ∧
    (∀ i, MeasurableSet (f.assignment i)) ∧
    (∀ i i', i ≠ i' → f.world i = f.world i' →
      f.block i = f.block i' → Disjoint (f.assignment i) (f.assignment i')) ∧
    (∀ i, ENNReal.ofReal (N ^ (-d * s) / (K * (2 : ℝ) ^ f.T)) ≤
        p.prior m (f.world i) (f.assignment i) ∧
      p.prior m (f.world i) (f.assignment i) ≤
        ENNReal.ofReal (K * N ^ (-d * s) / (2 : ℝ) ^ f.T) ∧
      ENNReal.ofReal ((K * (2 : ℝ) ^ f.T)⁻¹) *
        p.prior m (f.world i) (f.assignment i) ≤
        ρ (f.world i) (f.assignment i ×ˢ Split.I f.T (f.block i)) ∧
      |f.u i| + |f.v i| ≤ K ∧ (f.graph i).totalDegree ≤ 2 ∧
      (∀ t ∈ Split.I f.T (f.block i), ∀ w ∈ Set.Icc (-2 : ℝ) 2,
        |MvPolynomial.eval ![t, f.u i + t * f.v i + w / (2 : ℝ) ^ f.T]
          (f.graph i)| ≤ K) ∧
      (∀ l ∈ f.assignment i, ∀ t ∈ Split.I f.T (f.block i),
        |Split.y l t - f.u i - t * f.v i| ≤ K / (2 : ℝ) ^ f.T ∧
        |Split.x l t - MvPolynomial.eval ![t, Split.y l t] (f.graph i)| ≤
          K * N ^ (-s))) ∧
    (∀ g : Fin (p.1 m), ρ g
      {q | ∃ i, f.world i = g ∧ q.1 ∈ f.assignment i ∧
        q.2 ∈ Split.I f.T (f.block i)}ᶜ = 0)

theorem Stage.chartsAt_iff (st : Stage) (d κ s : ℝ) :
    st.ChartsAt d κ s ↔
      TangentChart st.p st.sample st.ρ st.N st.K d κ s (st.layers (st.node s)) :=
  Iff.rfl

/-- Rounding a tangent depth `s` up to a grid depth `dp ∈ [s, s + μ]`. -/
theorem TangentChart.round {p : Code} {m : ℕ} {ρ : Fin (p.1 m) → Measure Incidence}
    {N K₀ K d κ s dp μ : ℝ} {f : Layer (p.1 m)}
    (hf : TangentChart p m ρ N K₀ d κ dp f)
    (hN : 1 ≤ N) (hK₀ : 0 < K₀) (hμ : 0 ≤ μ) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hs : s ≤ dp) (hdp : dp ≤ s + μ) (hK : K₀ * N ^ μ ≤ K) :
    TangentChart p m ρ N K d κ s f := by
  obtain ⟨hT1, hT2, hmeas, hdisj, hcells, hsupp⟩ := hf
  have hNpos : 0 < N := by linarith
  have hNμ : 1 ≤ N ^ μ := Real.one_le_rpow hN hμ
  have hK₀K : K₀ ≤ K := by nlinarith
  have hKpos : 0 < K := lt_of_lt_of_le hK₀ hK₀K
  have h2T : (0 : ℝ) < 2 ^ f.T := by positivity
  -- exponent comparisons
  have hκs : N ^ (κ * s) ≤ N ^ (κ * dp) :=
    Real.rpow_le_rpow_of_exponent_le hN (mul_le_mul_of_nonneg_left hs hκ)
  have hκdp : N ^ (κ * dp) ≤ N ^ μ * N ^ (κ * s) := by
    rw [← Real.rpow_add hNpos]
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith
  have hds : N ^ (-d * dp) ≤ N ^ (-d * s) :=
    Real.rpow_le_rpow_of_exponent_le hN (by nlinarith)
  have hdsμ : N ^ (-d * s) ≤ N ^ μ * N ^ (-d * dp) := by
    rw [← Real.rpow_add hNpos]
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith
  have hss : N ^ (-dp) ≤ N ^ (-s) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  refine ⟨?_, ?_, hmeas, hdisj, ?_, hsupp⟩
  · calc N ^ (κ * s) / K ≤ N ^ (κ * dp) / K₀ := by
          apply div_le_div₀ (by positivity) hκs hK₀ hK₀K
      _ ≤ 2 ^ f.T := hT1
  · calc (2 : ℝ) ^ f.T ≤ K₀ * N ^ (κ * dp) := hT2
      _ ≤ K₀ * (N ^ μ * N ^ (κ * s)) := by gcongr
      _ = (K₀ * N ^ μ) * N ^ (κ * s) := by ring
      _ ≤ K * N ^ (κ * s) := by gcongr
  · intro i
    obtain ⟨hν1, hν2, hρ, huv, hdeg, hband, hfit⟩ := hcells i
    refine ⟨?_, ?_, ?_, huv.trans hK₀K, hdeg, fun t ht w hw => (hband t ht w hw).trans hK₀K,
      fun l hl t ht => ⟨((hfit l hl t ht).1).trans ?_, ((hfit l hl t ht).2).trans ?_⟩⟩
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hν1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc N ^ (-d * s) * (K₀ * 2 ^ f.T) ≤ (N ^ μ * N ^ (-d * dp)) * (K₀ * 2 ^ f.T) := by
            gcongr
        _ = N ^ (-d * dp) * ((K₀ * N ^ μ) * 2 ^ f.T) := by ring
        _ ≤ N ^ (-d * dp) * (K * 2 ^ f.T) := by gcongr
    · refine hν2.trans (ENNReal.ofReal_le_ofReal ?_)
      apply div_le_div_of_nonneg_right _ h2T.le
      exact mul_le_mul hK₀K hds (by positivity) hKpos.le
    · refine le_trans ?_ hρ
      gcongr
    · exact div_le_div_of_nonneg_right hK₀K h2T.le
    · exact mul_le_mul hK₀K hss (by positivity) hKpos.le

end

end Submission.Obl.k4_scalar_guarded_tangent_preparation
