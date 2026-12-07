import Submission.Lib.BR3PacketFinite.Information

/-!
The finite information comparison in Section 11, on the single assembled law.
The resampled aperture is compared with the original coarse aperture through
their joint laws; no separate conditioning of the incoming credit is assumed.
-/

open MeasureTheory ProbabilityTheory

namespace Submission.Lib.BR3PacketFinite.Information

variable {Ω S T U V : Type*} [MeasurableSpace Ω]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace V]
  [Fintype S] [Fintype T] [Fintype U] [Fintype V]
  [MeasurableSingletonClass S] [MeasurableSingletonClass T]
  [MeasurableSingletonClass U] [MeasurableSingletonClass V]

/-- Conditional mutual information is symmetric in its two observations. -/
theorem information_symm (μ : Measure Ω)
    {X : Ω → S} {Y : Ω → T} {Z : Ω → U}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    information μ X Y Z = information μ Y X Z := by
  unfold information
  rw [entropy_swap_front μ hX hY hZ]
  ring

/-- Replacing an observation by another costs at most the conditional entropy
needed to recover the former observation from the latter. -/
theorem information_comparison (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → T} {D : Ω → V} {Z : Ω → U}
    (hX : Measurable X) (hY : Measurable Y) (hD : Measurable D) (hZ : Measurable Z) :
    information μ X Y Z - information μ X D Z ≤
      conditional μ Y (fun ω => (D ω, Z ω)) := by
  have hi := incoming_credit_information μ hX hD hY hZ
  rw [information_symm μ hX hY hZ, information_eq_conditional]
  linarith

/-- The interaction identity used to compare the two aperture copies in
normal prediction. Every quantity is evaluated under the same current law. -/
theorem information_interaction (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → T} {D : Ω → V} {Z : Ω → U}
    (hX : Measurable X) (hY : Measurable Y) (hD : Measurable D) (hZ : Measurable Z) :
    information μ X Y (fun ω => (D ω, Z ω)) - information μ X Y Z =
      information μ D Y (fun ω => (X ω, Z ω)) - information μ D Y Z := by
  have hXD := entropy_swap_front μ hX hD hZ
  have hYX := entropy_swap_front μ hY hX hZ
  have hYD := entropy_swap_front μ hY hD hZ
  have hquad : entropy μ (fun ω => (X ω, Y ω, D ω, Z ω)) =
      entropy μ (fun ω => (D ω, Y ω, X ω, Z ω)) := by
    symm
    apply entropy_comp_injective μ (hX.prodMk (hY.prodMk (hD.prodMk hZ)))
      (fun p : S × T × V × U => (p.2.2.1, p.2.1, p.1, p.2.2.2))
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.2.1 (Prod.ext h.2.1 (Prod.ext h.1 h.2.2.2))
  unfold information
  linarith

theorem information_increment_le_dependence (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → T} {D : Ω → V} {Z : Ω → U}
    (hX : Measurable X) (hY : Measurable Y) (hD : Measurable D) (hZ : Measurable Z) :
    information μ X Y (fun ω => (D ω, Z ω)) - information μ X Y Z ≤
      information μ D Y (fun ω => (X ω, Z ω)) := by
  rw [information_interaction μ hX hY hD hZ]
  have h := information_nonneg μ hD hY hZ
  linarith

section JointLaw

variable {Ω' B : Type*} [MeasurableSpace Ω'] [MeasurableSpace B]

/-- Every measurable observation of two equally distributed finite labels has
the same entropy. -/
theorem entropy_comp_eq_of_map_eq (μ : Measure Ω) (ν : Measure Ω')
    {X : Ω → S} {X' : Ω' → S} (hX : Measurable X) (hX' : Measurable X')
    (hlaw : μ.map X = ν.map X') (f : S → B) :
    entropy μ (f ∘ X) = entropy ν (f ∘ X') := by
  unfold entropy
  rw [← Measure.map_map (Measurable.of_discrete : Measurable f) hX,
    ← Measure.map_map (Measurable.of_discrete : Measurable f) hX', hlaw]

/-- Equal joint laws give equal conditional information, even when the laws
are carried on different augmented sample spaces. -/
theorem information_eq_of_joint_map_eq (μ : Measure Ω) (ν : Measure Ω')
    {X : Ω → S} {Y : Ω → T} {Z : Ω → U}
    {X' : Ω' → S} {Y' : Ω' → T} {Z' : Ω' → U}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hX' : Measurable X') (hY' : Measurable Y') (hZ' : Measurable Z')
    (hlaw : μ.map (fun ω => (X ω, Y ω, Z ω)) =
      ν.map (fun ω => (X' ω, Y' ω, Z' ω))) :
    information μ X Y Z = information ν X' Y' Z' := by
  have hXZ := entropy_comp_eq_of_map_eq μ ν
    (hX.prodMk (hY.prodMk hZ)) (hX'.prodMk (hY'.prodMk hZ')) hlaw
    (fun p : S × T × U => (p.1, p.2.2))
  have hYZ := entropy_comp_eq_of_map_eq μ ν
    (hX.prodMk (hY.prodMk hZ)) (hX'.prodMk (hY'.prodMk hZ')) hlaw
    (fun p : S × T × U => (p.2.1, p.2.2))
  have hZeq := entropy_comp_eq_of_map_eq μ ν
    (hX.prodMk (hY.prodMk hZ)) (hX'.prodMk (hY'.prodMk hZ')) hlaw
    (fun p : S × T × U => p.2.2)
  simp only [Function.comp_def] at hXZ hYZ hZeq
  unfold information
  rw [hXZ, hYZ, hZeq]
  unfold entropy
  rw [hlaw]

end JointLaw

section FiniteTable

variable [Fintype Ω] [MeasurableSingletonClass Ω]

open scoped Classical

/-- The exact conditional mutual-information sum, including zero table entries. -/
theorem information_table_eq_sum (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) (X : Ω → S) (Y : Ω → T) (Z : Ω → U) :
    information (tableMeasure p) X Y Z =
      ∑ ω, p ω * Real.log
        (fiberMass p (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω) *
          fiberMass p Z (Z ω) /
          (fiberMass p (fun v => (X v, Z v)) (X ω, Z ω) *
            fiberMass p (fun v => (Y v, Z v)) (Y ω, Z ω))) := by
  have hpoint (ω : Ω) : p ω * Real.log
        (fiberMass p (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω) *
          fiberMass p Z (Z ω) /
          (fiberMass p (fun v => (X v, Z v)) (X ω, Z ω) *
            fiberMass p (fun v => (Y v, Z v)) (Y ω, Z ω))) =
      p ω * (Real.log (fiberMass p (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω)) +
        Real.log (fiberMass p Z (Z ω)) -
        Real.log (fiberMass p (fun v => (X v, Z v)) (X ω, Z ω)) -
        Real.log (fiberMass p (fun v => (Y v, Z v)) (Y ω, Z ω))) := by
    rcases (hp ω).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hxyz := fiber_mass_pos p hp (fun v => (X v, Y v, Z v)) ω hpos
      have hz := fiber_mass_pos p hp Z ω hpos
      have hxz := fiber_mass_pos p hp (fun v => (X v, Z v)) ω hpos
      have hyz := fiber_mass_pos p hp (fun v => (Y v, Z v)) ω hpos
      rw [Real.log_div (mul_pos hxyz hz).ne' (mul_pos hxz hyz).ne',
        Real.log_mul hxyz.ne' hz.ne', Real.log_mul hxz.ne' hyz.ne']
      ring
  unfold information
  rw [entropy_table_expectation p hp hsum, entropy_table_expectation p hp hsum,
    entropy_table_expectation p hp hsum, entropy_table_expectation p hp hsum]
  simp_rw [hpoint, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Conditional factorization on the positive part of the table makes the
conditional information exactly zero. This applies to explicit resampling kernels. -/
theorem information_eq_zero_of_fiber_factorization (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (X : Ω → S) (Y : Ω → T) (Z : Ω → U)
    (hfactor : ∀ ω, 0 < p ω →
      fiberMass p (fun v => (X v, Y v, Z v)) (X ω, Y ω, Z ω) *
          fiberMass p Z (Z ω) =
        fiberMass p (fun v => (X v, Z v)) (X ω, Z ω) *
          fiberMass p (fun v => (Y v, Z v)) (Y ω, Z ω)) :
    information (tableMeasure p) X Y Z = 0 := by
  rw [information_table_eq_sum p hp hsum X Y Z]
  apply Finset.sum_eq_zero
  intro ω _
  rcases (hp ω).eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hxz := fiber_mass_pos p hp (fun v => (X v, Z v)) ω hpos
    have hyz := fiber_mass_pos p hp (fun v => (Y v, Z v)) ω hpos
    rw [hfactor ω hpos, div_self (mul_pos hxz hyz).ne', Real.log_one, mul_zero]

end FiniteTable

section Repayment

variable {W JTime JLocal P Fine : Type*}
  [MeasurableSpace W] [MeasurableSpace JTime] [MeasurableSpace JLocal]
  [MeasurableSpace P] [MeasurableSpace Fine]
  [Fintype W] [Fintype JTime] [Fintype JLocal] [Fintype P] [Fintype Fine]
  [MeasurableSingletonClass W] [MeasurableSingletonClass JTime]
  [MeasurableSingletonClass JLocal] [MeasurableSingletonClass P]
  [MeasurableSingletonClass Fine]

/-- The faithful resampling and approximate coarse observation leave exactly
the incoming fine information, up to the stated coarse observation cost. -/
theorem information_before_credit (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (D : Ω → T) (G : Ω → U) (Y : Ω → U)
    (C : Ω → JTime) (F : Ω → W) (J : Ω → JLocal)
    (hX : Measurable X) (hD : Measurable D) (hG : Measurable G)
    (hY : Measurable Y) (hJ : Measurable J)
    (cD : T → JTime) (cG : U → JTime) (f : S × JTime × JLocal → W)
    (hCD : ∀ ω, C ω = cD (D ω)) (hCG : ∀ ω, C ω = cG (G ω))
    (hF : ∀ ω, F ω = f (X ω, C ω, J ω))
    (hlaw : μ.map (fun ω => (F ω, G ω, C ω, J ω)) =
      μ.map (fun ω => (F ω, Y ω, C ω, J ω)))
    (hindep : information μ X G (fun ω => (F ω, J ω)) = 0) :
    information μ X D (fun ω => (F ω, J ω)) -
        conditional μ Y (fun ω => (D ω, C ω, J ω)) ≤
      information μ X D J - information μ X G J := by
  have hC : Measurable C := by
    rw [show C = cD ∘ D from funext hCD]
    exact Measurable.of_discrete.comp hD
  have hFm : Measurable F := by
    rw [show F = f ∘ (fun ω => (X ω, C ω, J ω)) from funext hF]
    exact Measurable.of_discrete.comp (hX.prodMk (hC.prodMk hJ))
  have hpres := information_eq_of_joint_map_eq μ μ hFm hG (hC.prodMk hJ)
    hFm hY (hC.prodMk hJ) hlaw
  have hcmp := information_comparison μ hFm hY hD (hC.prodMk hJ)
  have hsplit := time_correct_information_splitting μ X D G C F J
    hX hD hG hJ cD cG f hCD hCG hF
  rw [hindep, hpres] at hsplit
  linarith

/-- The incoming fine statistic is used on the full assembled law. Coarse-label
conversion and the two prediction lists are the only information losses. -/
theorem incoming_information_of_credit (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} {D : Ω → T} {Z : Ω → U} {P₀ : Ω → P} {W₀ : Ω → Fine}
    (hX : Measurable X) (hD : Measurable D) (hZ : Measurable Z)
    (hP : Measurable P₀) (hW : Measurable W₀)
    {k α η₀ ηD ηX : ℝ}
    (hcredit : k - α ≤ conditional μ W₀ P₀)
    (hcoarse : conditional μ Z P₀ ≤ η₀)
    (hpredD : conditional μ W₀ (fun ω => (D ω, Z ω)) ≤ ηD)
    (hpredX : conditional μ W₀ (fun ω => (X ω, Z ω)) ≤ ηX) :
    k - α - η₀ - ηD - ηX ≤ information μ X D Z := by
  have hchange := conditional_comparison μ hW hP hZ
  have hin := incoming_credit_information μ hX hD hW hZ
  linarith

end Repayment

end Submission.Lib.BR3PacketFinite.Information
