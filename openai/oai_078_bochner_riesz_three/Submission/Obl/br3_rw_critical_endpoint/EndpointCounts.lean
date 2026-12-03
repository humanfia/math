import Submission.Obl.br3_rw_critical_endpoint.CriticalIncidence

/-! The high alternative gives the sharp endpoint when `d+s ≥ 2`. -/

-- Adapted from this LOT tree, o012, session x0234, cb736b3a848d,
-- Submission/Obl/br3_rw_regular_middle/HighCaseEndpoint.lean.
namespace Submission.Obl.br3_rw_critical_endpoint

open Submission.Lib.BR3Incidence
open Submission.Lib.BR3HighLow hiding Plane

/-- Point and fiber nonconcentration turn the squared high-case estimate into
the endpoint exponent. The entire input loss is displayed as `2η`. -/
theorem endpoint_bound_of_high_case {ρ η s d M A K : ℝ}
    {P : Finset Plane} {T : Plane → Finset Plane}
    (h : Configuration ρ η s d M P T) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hM : 0 < M) (hd : 2 ≤ d + s)
    (hhigh : ρ * (P.card : ℝ) * M ^ 2 ≤ A * K ^ 4 * ((P.biUnion T).card : ℝ)) :
    ρ ^ (-1 + 2 * η) * M ≤ 2 * A * K ^ 4 * ((P.biUnion T).card : ℝ) := by
  obtain ⟨x, hx⟩ := h.nonempty
  have hp := h.card_lower_point hρ hρ1
  have hm := (h.card_lower_line hρ hρ1 hM hx).trans (h.card_upper x hx)
  have hprod : ρ ^ (η - d) * ρ ^ (η - s) ≤ (P.card : ℝ) * (2 * M) :=
    mul_le_mul hp hm (Real.rpow_nonneg hρ.le _) (Nat.cast_nonneg _)
  have hpow : ρ ^ (-1 + 2 * η) ≤ ρ ^ (1 + 2 * η - d - s) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  have heq : ρ * (ρ ^ (η - d) * ρ ^ (η - s)) = ρ ^ (1 + 2 * η - d - s) := by
    calc
      _ = ρ ^ (1 : ℝ) * (ρ ^ (η - d) * ρ ^ (η - s)) := by rw [Real.rpow_one]
      _ = ρ ^ (1 + 2 * η - d - s) := by
        rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
        congr 1
        ring
  have hmass : ρ ^ (1 + 2 * η - d - s) * M ≤
      2 * (ρ * (P.card : ℝ) * M ^ 2) := by
    calc
      _ = (ρ * (ρ ^ (η - d) * ρ ^ (η - s))) * M := by rw [heq]
      _ ≤ (ρ * ((P.card : ℝ) * (2 * M))) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hρ.le) hM.le
      _ = _ := by ring
  calc
    _ ≤ ρ ^ (1 + 2 * η - d - s) * M := mul_le_mul_of_nonneg_right hpow hM.le
    _ ≤ 2 * (ρ * (P.card : ℝ) * M ^ 2) := hmass
    _ ≤ 2 * (A * K ^ 4 * ((P.biUnion T).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hhigh (by norm_num)
    _ = _ := by ring


/-- A normalized ball bound becomes an absolute one after an upper cardinality
normalization, with twice the input loss. -/
theorem normalized_to_katzTao {δ η t : ℝ} {S : Finset Plane}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 ≤ η) (ht : 0 ≤ t)
    (h : Nonconcentrated δ t (δ ^ (-η)) S)
    (hcard : (S.card : ℝ) ≤ δ ^ (-t - η)) :
    KatzTao δ t (δ ^ (-(2 * η))) S := by
  have hC : 1 ≤ δ ^ (-η) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : -η ≤ 0)
  intro z r hδr
  have hr : 0 < r := hδ.trans_le hδr
  calc
    _ ≤ δ ^ (-η) * r ^ t * S.card := h.count_le hC ht z r hδr
    _ ≤ δ ^ (-η) * r ^ t * δ ^ (-t - η) :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = r ^ t * (δ ^ (-η) * δ ^ (-t - η)) := by ring
    _ = r ^ t * δ ^ (-t - 2 * η) := by
      rw [← Real.rpow_add hδ]
      congr 2
      ring
    _ = δ ^ (-(2 * η)) * (r / δ) ^ t := by
      rw [Real.div_rpow hr.le hδ.le,
        show -t - 2 * η = -(2 * η) - t by ring, Real.rpow_sub hδ]
      ring

/-- Any square-root incidence upper bound yields the critical endpoint, with
its coefficient squared and the input loss displayed explicitly. -/
theorem endpoint_bound_of_incidence_upper {δ η s d M D : ℝ}
    {P : Finset Plane} {T : Plane → Finset Plane}
    (h : Configuration δ η s d M P T) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hM : 0 < M) (hds : 2 ≤ d + s) (hD : 0 ≤ D)
    (hI : incidenceCount δ P (P.biUnion T) ≤
      D * Real.sqrt ((P.card : ℝ) * (P.biUnion T).card / δ)) :
    δ ^ (-1 + 2 * η) * M ≤ 8 * D ^ 2 * ((P.biUnion T).card : ℝ) := by
  classical
  have hmass := (assigned_le_incidenceCount h.card_lower h.incident).trans hI
  have hroot : 0 ≤ D * Real.sqrt ((P.card : ℝ) * (P.biUnion T).card / δ) := by positivity
  have hh := high_case_squared (C := D) (K := 1) hδ hD
    (Nat.cast_pos.mpr h.nonempty.card_pos) (Nat.cast_nonneg _) hM.le
    (by simpa only [one_pow, mul_one] using hmass.trans (by linarith :
      D * Real.sqrt ((P.card : ℝ) * (P.biUnion T).card / δ) ≤
      2 * (D * Real.sqrt ((P.card : ℝ) * (P.biUnion T).card / δ))))
  have he := endpoint_bound_of_high_case h hδ hδ1 hM hds hh
  convert he using 1 <;> simp only [one_pow, mul_one] <;> ring

/-- Once the sparse point set and the entire union satisfy the complementary
absolute ball counts, the global incidence estimate gives the endpoint. -/
theorem endpoint_bound_of_union_counts (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ δ η s M : ℝ,
      0 < δ → δ ≤ 1 → 0 ≤ η → 0 < s → s < 1 → 0 < M →
      ∀ (P : Finset Plane) (T : Plane → Finset Plane),
      Configuration δ η s (2 - s) M P T →
      (P.card : ℝ) ≤ δ ^ (-(2 - s) - η) →
      KatzTao δ (1 + s) (δ ^ (-(2 * η))) (P.biUnion T) →
      δ ^ (-1 + 6 * η + 2 * ε) * M ≤
        8 * B ^ 2 * ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨B, hB, hinc⟩ := critical_katzTao_incidence ε hε
  refine ⟨B, hB, ?_⟩
  intro δ η s M hδ hδ1 hη hs hs1 hM P T hcfg hcard hU
  have hC : 1 ≤ δ ^ (-(2 * η)) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : -(2 * η) ≤ 0)
  have hP := normalized_to_katzTao hδ hδ1 hη (by linarith : 0 ≤ 2 - s)
    hcfg.point_nc hcard
  have hUb (l : Plane) (hl : l ∈ P.biUnion T) : |l 0| ≤ 1 ∧ |l 1| ≤ 1 := by
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    exact hcfg.line_bound x hx l hl
  have hi := hinc δ (δ ^ (-(2 * η))) (2 - s) (1 + s) hδ hδ1 hC
    (by linarith) (by linarith) (by ring) P (P.biUnion T)
    hcfg.point_bound hUb hP hU
  let D := B * δ ^ (-(2 * η) - ε)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have he := endpoint_bound_of_incidence_upper hcfg hδ hδ1 hM (by linarith) hD (by
    convert hi using 1
    dsimp [D]
    rw [show -(2 * η) - ε = -(2 * η) + -ε by ring, Real.rpow_add hδ]
    ring)
  calc
    _ = δ ^ (4 * η + 2 * ε) * (δ ^ (-1 + 2 * η) * M) := by
      rw [← mul_assoc, ← Real.rpow_add hδ]
      congr 2
      ring
    _ ≤ δ ^ (4 * η + 2 * ε) * (8 * D ^ 2 * ((P.biUnion T).card : ℝ)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      dsimp [D]
      rw [mul_pow, ← Real.rpow_mul_natCast hδ.le]
      have hcancel : δ ^ (4 * η + 2 * ε) * δ ^ ((-(2 * η) - ε) * (2 : ℕ)) = 1 := by
        rw [← Real.rpow_add hδ]
        convert Real.rpow_zero δ using 2 <;> push_cast <;> ring
      calc
        _ = 8 * B ^ 2 * ((P.biUnion T).card : ℝ) *
            (δ ^ (4 * η + 2 * ε) * δ ^ ((-(2 * η) - ε) * (2 : ℕ))) := by ring
        _ = _ := by rw [hcancel, mul_one]

end Submission.Obl.br3_rw_critical_endpoint
