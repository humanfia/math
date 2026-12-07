import Mathlib

open  Real Filter Topology

noncomputable abbrev putnam_1986_a3_solution : ℝ := Real.pi / 2
-- Real.pi / 2
/--
Evaluate $\sum_{n=0}^\infty \mathrm{Arccot}(n^2+n+1)$, where $\mathrm{Arccot}\,t$ for $t \geq 0$ denotes the number $\theta$ in the interval $0 < \theta \leq \pi/2$ with $\cot \theta = t$.
-/
theorem putnam_1986_a3
(cot : ℝ → ℝ)
(fcot : cot = fun θ ↦ cos θ / sin θ)
(arccot : ℝ → ℝ)
(harccot : ∀ t : ℝ, t ≥ 0 → arccot t ∈ Set.Ioc 0 (Real.pi / 2) ∧ cot (arccot t) = t)
: (∑' n : ℕ, arccot (n ^ 2 + n + 1) = putnam_1986_a3_solution) :=
by
  have harccot_eq_arctan_inv : ∀ t : ℝ, 0 < t → arccot t = Real.arctan t⁻¹ := by
    intro t ht
    have ht_nonneg : t ≥ 0 := le_of_lt ht
    have hθ := harccot t ht_nonneg
    have hθpos : 0 < arccot t := hθ.1.1
    have hθle : arccot t ≤ Real.pi / 2 := hθ.1.2
    have hθlt : arccot t < Real.pi / 2 := by
      by_contra hnot
      have hge : Real.pi / 2 ≤ arccot t := le_of_not_gt hnot
      have h_eq : arccot t = Real.pi / 2 := le_antisymm hθle hge
      have hcot_zero : cot (arccot t) = 0 := by
        rw [h_eq, fcot]
        simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
      have : t = 0 := by
        rw [← hθ.2, hcot_zero]
      linarith
    have hsin : sin (arccot t) ≠ 0 := by
      exact (Real.sin_pos_of_pos_of_lt_pi hθpos (by linarith [hθlt, Real.pi_pos])).ne'
    have hcos : cos (arccot t) ≠ 0 := by
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθpos, Real.pi_pos], hθlt⟩).ne'
    have hcot_eq : cos (arccot t) / sin (arccot t) = t := by
      simpa [fcot] using hθ.2
    have htan : tan (arccot t) = t⁻¹ := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos, hsin, ht.ne']
      field_simp [hcos, hsin] at hcot_eq
      nlinarith
    have hmem : arccot t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      exact ⟨by linarith [hθpos, Real.pi_pos], hθlt⟩
    exact (Real.arctan_eq_of_tan_eq htan hmem).symm
  have hterm : ∀ n : ℕ,
      arccot (n ^ 2 + n + 1) = Real.arctan ((n : ℝ) + 1) - Real.arctan (n : ℝ) := by
    intro n
    let t : ℝ := (n : ℝ) ^ 2 + (n : ℝ) + 1
    have ht : 0 < t := by
      positivity
    have hmul : (n : ℝ) * t⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ ht]
      nlinarith [sq_nonneg (n : ℝ)]
    have hadd := Real.arctan_add (x := (n : ℝ)) (y := t⁻¹) hmul
    have hden : 1 - (n : ℝ) * t⁻¹ ≠ 0 := by
      exact ne_of_gt (sub_pos.mpr hmul)
    have harg : ((n : ℝ) + t⁻¹) / (1 - (n : ℝ) * t⁻¹) = (n : ℝ) + 1 := by
      rw [div_eq_iff hden]
      field_simp [ne_of_gt ht]
      dsimp [t]
      ring_nf
    have hsum : Real.arctan (n : ℝ) + Real.arctan t⁻¹ = Real.arctan ((n : ℝ) + 1) := by
      simpa [harg] using hadd
    have harctan : Real.arctan t⁻¹ = Real.arctan ((n : ℝ) + 1) - Real.arctan (n : ℝ) := by
      rw [eq_sub_iff_add_eq]
      simpa [add_comm, add_left_comm, add_assoc] using hsum
    change arccot (((n : ℝ) ^ 2 + (n : ℝ) + 1)) =
      Real.arctan ((n : ℝ) + 1) - Real.arctan (n : ℝ)
    simpa [t] using (harccot_eq_arctan_inv t ht).trans harctan
  have hseries : HasSum (fun n : ℕ => Real.arctan ((n : ℝ) + 1) - Real.arctan (n : ℝ))
      (Real.pi / 2) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg ?_ _).2 ?_
    · intro n
      exact sub_nonneg.mpr (Real.arctan_le_arctan_iff.mpr (by norm_num))
    · have hlim : Tendsto (fun n : ℕ => Real.arctan (n : ℝ)) atTop (𝓝 (Real.pi / 2)) := by
        exact ((tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1).comp
          tendsto_natCast_atTop_atTop
      have hlim' : Tendsto (fun n : ℕ => Real.arctan (n : ℝ) - Real.arctan (0 : ℝ)) atTop
          (𝓝 (Real.pi / 2 - Real.arctan (0 : ℝ))) := by
        exact hlim.sub tendsto_const_nhds
      convert hlim' using 1
      · ext n
        simpa using (Finset.sum_range_sub (fun k : ℕ => Real.arctan (k : ℝ)) n)
      · simp [Real.arctan_zero]
  calc
    (∑' n : ℕ, arccot (n ^ 2 + n + 1)) =
        ∑' n : ℕ, (Real.arctan ((n : ℝ) + 1) - Real.arctan (n : ℝ)) := tsum_congr hterm
    _ = putnam_1986_a3_solution := by
      simpa [putnam_1986_a3_solution] using hseries.tsum_eq
