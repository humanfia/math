import Submission.Obl.br3_rw_critical_endpoint.EndpointCounts

namespace Submission.Obl.br3_rw_critical_endpoint

open Submission.Lib.BR3Incidence

/-- A failed endpoint estimate for sparse critical data exhibits excess
concentration of the whole line union at a radius between the two input scales. -/
theorem endpoint_or_excess_concentration (s α : ℝ)
    (hs : 0 < s) (hs1 : s < 1) (hα : 0 < α) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ c ≤ 1 ∧ ∀ δ M : ℝ,
      0 < δ → δ ≤ 1 → 0 < M →
      ∀ (P : Finset Plane) (T : Plane → Finset Plane),
      Configuration δ η s (2 - s) M P T →
      (P.card : ℝ) ≤ δ ^ (-(2 - s) - η) → M ≤ δ ^ (-s - η) →
      c * δ ^ (-1 + α) * M ≤ ((P.biUnion T).card : ℝ) ∨
        ∃ z : Plane, ∃ r : ℝ, δ ≤ r ∧ r ≤ 1 ∧
          δ ^ (-(2 * η)) * (r / δ) ^ (1 + s) <
            (((P.biUnion T).filter (fun l => dist l z ≤ r)).card : ℝ) := by
  classical
  let η := α / 12
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨B, hB, hbound⟩ := endpoint_bound_of_union_counts (α / 4) (by positivity)
  let c := min 1 (1 / (8 * B ^ 2))
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcB : c ≤ 1 / (8 * B ^ 2) := min_le_right _ _
  refine ⟨η, c, hη, hc, hc1, ?_⟩
  intro δ M hδ hδ1 hM P T hcfg hcard hMcard
  by_cases hout : c * δ ^ (-1 + α) * M ≤ ((P.biUnion T).card : ℝ)
  · exact Or.inl hout
  · apply Or.inr
    by_contra hfail
    push Not at hfail
    have hUcard : ((P.biUnion T).card : ℝ) ≤ δ ^ (-(1 + s) - 2 * η) := by
      calc
        _ ≤ c * δ ^ (-1 + α) * M := (not_le.mp hout).le
        _ ≤ 1 * δ ^ (-1 + α) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (by positivity)) hM.le
        _ = δ ^ (-1 + α) * M := by ring
        _ ≤ δ ^ (-1 + α) * δ ^ (-s - η) :=
          mul_le_mul_of_nonneg_left hMcard (by positivity)
        _ = δ ^ (-1 + α - s - η) := by rw [← Real.rpow_add hδ]; congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by dsimp [η]; linarith)
    have hglobal : KatzTao δ (1 + s) (δ ^ (-(2 * η))) (P.biUnion T) := by
      intro z r hδr
      by_cases hr : r ≤ 1
      · exact hfail z r hδr hr
      · have hr1 : 1 ≤ r := le_of_not_ge hr
        have hpow : (1 / δ) ^ (1 + s) ≤ (r / δ) ^ (1 + s) :=
          Real.rpow_le_rpow (by positivity)
            (div_le_div_of_nonneg_right hr1 hδ.le) (by linarith)
        calc
          _ ≤ ((P.biUnion T).card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
          _ ≤ δ ^ (-(1 + s) - 2 * η) := hUcard
          _ = δ ^ (-(2 * η)) * (1 / δ) ^ (1 + s) := by
            rw [Real.div_rpow zero_le_one hδ.le, Real.one_rpow, one_div,
              ← Real.rpow_neg hδ.le, ← Real.rpow_add hδ]
            congr 1
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hh := hbound δ η s M hδ hδ1 hη.le hs hs1 hM P T hcfg hcard hglobal
    have hpower : -1 + 6 * η + 2 * (α / 4) = -1 + α := by dsimp [η]; ring
    rw [hpower] at hh
    apply hout
    have hB2 : 0 < 8 * B ^ 2 := by positivity
    apply (mul_le_mul_iff_right₀ hB2).mp
    calc
      _ ≤ (8 * B ^ 2) * ((1 / (8 * B ^ 2)) * δ ^ (-1 + α) * M) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcB (by positivity)) hM.le)
          hB2.le
      _ = δ ^ (-1 + α) * M := by field_simp
      _ ≤ 8 * B ^ 2 * ((P.biUnion T).card : ℝ) := hh


end Submission.Obl.br3_rw_critical_endpoint
