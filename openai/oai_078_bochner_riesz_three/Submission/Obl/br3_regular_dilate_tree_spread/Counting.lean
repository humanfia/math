import Mathlib

namespace Submission.Obl.br3_regular_dilate_tree_spread

open scoped BigOperators

/-- The full m-levels occupy at most m times the number of designated levels. -/
theorem full_bits_card_le (m : ℕ) (J : Finset ℕ) :
    ((J.biUnion (fun j => Finset.Ico (m*j) (m*(j+1)))).card : ℝ) ≤
      (m : ℝ)*J.card := by
  classical
  have hcard : (J.biUnion (fun j => Finset.Ico (m*j) (m*(j+1)))).card ≤
      m * J.card := by
    calc
      _ ≤ ∑ j ∈ J, (Finset.Ico (m*j) (m*(j+1))).card := Finset.card_biUnion_le
      _ = m * J.card := by simp [Nat.card_Ico, Nat.mul_add, mul_comm]
  exact_mod_cast hcard

/-- The union has at most the common full bits plus the sum of the missing bits. -/
theorem union_card_le_full_add {K : ℕ} (A : Fin K → Finset ℕ)
    (F : Finset ℕ) (E : ℝ)
    (hA : ∀ i, ((A i \ F).card : ℝ) ≤ E) :
    ((Finset.univ.biUnion A).card : ℝ) ≤ (F.card : ℝ) + (K : ℝ)*E := by
  classical
  have hsub : Finset.univ.biUnion A ⊆ F ∪
      Finset.univ.biUnion (fun i => A i \ F) := by
    intro k hk
    by_cases hkF : k ∈ F
    · exact Finset.mem_union_left _ hkF
    · obtain ⟨i, _, hki⟩ := Finset.mem_biUnion.mp hk
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hki, hkF⟩⟩)
  calc
    _ ≤ ((F ∪ Finset.univ.biUnion (fun i => A i \ F)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ (F.card : ℝ) + (Finset.univ.biUnion (fun i => A i \ F)).card := by
      exact_mod_cast Finset.card_union_le F _
    _ ≤ (F.card : ℝ) + ∑ i : Fin K, ((A i \ F).card : ℝ) := by
      gcongr
      exact_mod_cast (Finset.card_biUnion_le :
        (Finset.univ.biUnion (fun i : Fin K => A i \ F)).card ≤
          ∑ i : Fin K, (A i \ F).card)
    _ ≤ (F.card : ℝ) + ∑ _i : Fin K, E := by
      gcongr
      exact hA _
    _ = _ := by simp

/-- Comparing the logarithms of the inverse size bound and the scale root. -/
theorem level_budget {a σ δ : ℝ} {m l : ℕ} {J : Finset ℕ}
    (ha : 0 ≤ a) (hδ : 0 < δ) (hscale : 1 ≤ δ*(2 : ℝ)^(m*l))
    (hsize : (2 : ℝ)^((1-σ)*m*J.card) ≤ δ^(-a)) :
    (1-σ)*(m : ℝ)*J.card ≤ a*(m*l) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hroot := Real.log_le_log (by norm_num : (0 : ℝ) < 1) hscale
  rw [Real.log_one, Real.log_mul hδ.ne' (by positivity), Real.log_pow] at hroot
  have hsizeLog := Real.log_le_log (by positivity :
      0 < (2 : ℝ)^((1-σ)*m*J.card)) hsize
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow hδ] at hsizeLog
  have hbound : -a*Real.log δ ≤ a*((m*l : ℕ) : ℝ)*Real.log 2 := by
    nlinarith [mul_nonneg ha hroot]
  have hmul : ((1-σ)*(m : ℝ)*J.card)*Real.log 2 ≤
      (a*(m*l))*Real.log 2 := by
    push_cast at hbound ⊢
    exact hsizeLog.trans hbound
  exact (mul_le_mul_iff_left₀ hlog2).mp hmul

/-- Shrinking the scale threshold forces every admissible inverse depth to be large. -/
theorem depth_lower_bound {δ : ℝ} {m l l₀ : ℕ} (hδ : 0 < δ)
    (hsmall : δ < 1/(2 : ℝ)^(m*l₀))
    (hscale : 1 ≤ δ*(2 : ℝ)^(m*l)) : l₀ ≤ l := by
  by_contra hn
  have hpow : (2 : ℝ)^(m*l) ≤ (2 : ℝ)^(m*l₀) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left m (by omega))
  have hlt : δ*(2 : ℝ)^(m*l₀) < 1 :=
    (lt_div_iff₀ (by positivity)).mp hsmall
  have hle := mul_le_mul_of_nonneg_left hpow hδ.le
  linarith

/-- A small positive sigma leaves a definite gap above the size exponent. -/
theorem choose_sigma {a ε τ : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ σ ≤ τ ∧ a < (1-σ)*(a+ε/2) := by
  let σ : ℝ := min (τ/2) (ε/(2*(2*a+ε)))
  have hden : 0 < 2*(2*a+ε) := by positivity
  have hσ : 0 < σ := lt_min (by positivity) (div_pos hε hden)
  have hστ : σ ≤ τ/2 := min_le_left _ _
  have hσbound : σ ≤ ε/(2*(2*a+ε)) := min_le_right _ _
  have hprod := (le_div_iff₀ hden).mp hσbound
  refine ⟨σ, hσ, by linarith, by linarith, ?_⟩
  nlinarith

end Submission.Obl.br3_regular_dilate_tree_spread
