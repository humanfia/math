import Submission.Obl.br3_rw_two_scale_projection_exclusion.Final

namespace Submission.Obl.br3_regular_common_graph_convolution

/-- A positive exponent gap absorbs a fixed multiplicative constant. -/
private theorem power_gap {a b M : ℝ} (hab : a < b) :
    ∃ D > 0, ∀ δ : ℝ, 0 < δ → δ < D → M*δ^b ≤ δ^a := by
  obtain ⟨D,hD,hsmall⟩ :=
    Submission.Obl.br3_rw_two_scale_projection_exclusion.exists_small_rpow M (b-a) (by linarith)
  refine ⟨D,hD,fun δ hδ hδD => ?_⟩
  have h := Submission.Obl.br3_rw_two_scale_projection_exclusion.mul_rpow_add_le
    (x := a) hδ (hsmall δ hδ hδD)
  simpa only [add_sub_cancel] using h

/-- Choose sample count before graph density, leaving a positive power reserve for
both tuple deletion and the rich-row convolution estimate. -/
theorem convolution_parameters (η τ : ℝ) (hη : 0 < η) (hτ : 0 < τ)
    (K : ℕ) (hK : 0 < K) :
    ∃ t : ℕ, ∃ e s D : ℝ, 0 < e ∧ e ≤ τ ∧ e ≤ η/4 ∧ 0 < s ∧ 0 < D ∧
      ∀ δ : ℝ, 0 < δ → δ < D →
        (3/δ)^(K+1)*(δ^s)^t ≤ (δ^e/2)^t/2 ∧
        δ^(η+τ) ≤ (δ^e/2)^t*δ^e*δ^(η/2)/8 ∧
        δ^τ ≤ ((δ^s)^3/(32*(K : ℝ)*(δ^(-e))^3))^K/2 := by
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let s : ℝ := τ/(100*((K : ℝ)+1))
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨t,ht⟩ := exists_nat_gt (2*((K : ℝ)+2)/s)
  have htpos : (0 : ℝ) < t := lt_trans (by positivity) ht
  have hsample : 2*((K : ℝ)+2) < s*t := by
    have := (div_lt_iff₀ hs).mp ht
    nlinarith
  let e : ℝ := min (s/2) (η/(100*((t : ℝ)+1)))
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have hes : e ≤ s/2 := min_le_left _ _
  have het : e*(t+1) ≤ η/100 := by
    have h := min_le_right (s/2) (η/(100*((t : ℝ)+1)))
    have ht1 : (0 : ℝ) < t+1 := by positivity
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 100*(t+1))).mp h
    nlinarith
  have heτ : e ≤ τ := by
    have hst : s ≤ τ/100 := by
      dsimp [s]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have heη : e ≤ η/4 := by
    have : e ≤ e*(t+1) := by nlinarith
    linarith
  have hbadgap : e*t < s*t-(K+1) := by nlinarith [hsample]
  have hpopgap : e*t+e+η/2 < η+τ := by linarith
  have henergygap : (3*s+3*e)*(K : ℝ) < τ := by
    have hsτ : s*(100*((K : ℝ)+1)) = τ := by dsimp [s]; field_simp
    nlinarith
  obtain ⟨D₁,hD₁,hbad⟩ := power_gap (M := (2 : ℝ)^(t+1)*3^(K+1)) hbadgap
  obtain ⟨D₂,hD₂,hpop⟩ := power_gap (M := 8*(2 : ℝ)^t) hpopgap
  obtain ⟨D₃,hD₃,henergy⟩ := power_gap (M := 2*(32*(K : ℝ))^K) henergygap
  refine ⟨t,e,s,min D₁ (min D₂ D₃),he,heτ,heη,hs,lt_min hD₁ (lt_min hD₂ hD₃),?_⟩
  intro δ hδ hδD
  have hbad' := hbad δ hδ (lt_of_lt_of_le hδD (min_le_left _ _))
  have hpop' := hpop δ hδ (lt_of_lt_of_le hδD ((min_le_right _ _).trans (min_le_left _ _)))
  have henergy' := henergy δ hδ (lt_of_lt_of_le hδD ((min_le_right _ _).trans (min_le_right _ _)))
  have hidbad : (3/δ)^(K+1)*(δ^s)^t =
      3^(K+1)*δ^(s*(t : ℝ)-((K+1 : ℕ) : ℝ)) := by
    rw [Real.rpow_sub hδ, Real.rpow_mul_natCast hδ.le, Real.rpow_natCast, div_pow]
    ring
  have hidpop : (δ^e/2)^t*δ^e*δ^(η/2)/8 =
      δ^(e*(t : ℝ)+e+η/2)/(8*(2 : ℝ)^t) := by
    rw [Real.rpow_add hδ, Real.rpow_add hδ, Real.rpow_mul_natCast hδ.le, div_pow]
    ring
  have hidinner : (δ^s)^3/(32*(K : ℝ)*(δ^(-e))^3) =
      δ^(3*s+3*e)/(32*(K : ℝ)) := by
    calc
      _ = ((δ^s)^3/(δ^(-e))^3)/(32*(K : ℝ)) := by ring
      _ = _ := by
        congr 1
        rw [← Real.rpow_mul_natCast hδ.le, ← Real.rpow_mul_natCast hδ.le,
          ← Real.rpow_sub hδ]
        congr 1
        ring
  have hidenergy : ((δ^s)^3/(32*(K : ℝ)*(δ^(-e))^3))^K/2 =
      δ^((3*s+3*e)*(K : ℝ))/((32*(K : ℝ))^K*2) := by
    rw [hidinner, div_pow, ← Real.rpow_mul_natCast hδ.le, div_div]
  refine ⟨?_,?_,?_⟩
  · rw [hidbad, div_pow, div_div, le_div_iff₀ (by positivity)]
    rw [Real.rpow_mul_natCast hδ.le] at hbad'
    simp only [Nat.cast_add, Nat.cast_one, pow_succ] at hbad' ⊢
    nlinarith [hbad']
  · rw [hidpop, le_div_iff₀ (by positivity)]
    nlinarith [hpop']
  · rw [hidenergy, le_div_iff₀ (by positivity)]
    nlinarith [henergy']

end Submission.Obl.br3_regular_common_graph_convolution
