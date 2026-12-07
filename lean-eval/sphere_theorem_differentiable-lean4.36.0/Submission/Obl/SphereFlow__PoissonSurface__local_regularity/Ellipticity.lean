import Mathlib

open Set Metric

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A continuous positive definite coefficient field is uniformly elliptic
on every compact subset of its domain. Symmetry is not needed. -/
theorem uniform_ellipticity_on_compact
    {K : Set E} (hK : IsCompact K)
    {A : E → (E →L[ℝ] ℝ) →L[ℝ] E} (hA : ContinuousOn A K)
    (hpos : ∀ y ∈ K, ∀ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 → 0 < ℓ (A y ℓ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, ∀ ℓ : E →L[ℝ] ℝ,
      c * ‖ℓ‖ ^ 2 ≤ ℓ (A y ℓ) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, by simp⟩
  cases subsingleton_or_nontrivial (E →L[ℝ] ℝ) with
  | inl hsub =>
    let := hsub
    refine ⟨1, zero_lt_one, ?_⟩
    intro y hy ℓ
    rw [Subsingleton.elim ℓ 0]
    simp
  | inr hnt =>
    let := hnt
    let S : Set (E × (E →L[ℝ] ℝ)) := K ×ˢ sphere 0 1
    let q : E × (E →L[ℝ] ℝ) → ℝ := fun p => p.2 (A p.1 p.2)
    have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
    have hSne : S.Nonempty :=
      hKne.prod (NormedSpace.sphere_nonempty.mpr (by norm_num))
    have hq : ContinuousOn q S := by
      exact continuous_snd.continuousOn.clm_apply
        ((hA.comp (continuous_fst.continuousOn (s := S)) (fun _ hp => hp.1)).clm_apply
          continuous_snd.continuousOn)
    obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hSne hq
    have hp_norm : ‖p.2‖ = 1 := by simpa using hp.2
    have hqp : 0 < q p := hpos p.1 hp.1 p.2 (by
      intro h
      simp [h] at hp_norm)
    refine ⟨q p, hqp, ?_⟩
    intro y hy ℓ
    by_cases hℓ : ℓ = 0
    · simp [hℓ]
    have hn : 0 < ‖ℓ‖ := norm_pos_iff.mpr hℓ
    have hunit : ‖‖ℓ‖⁻¹ • ℓ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg ℓ)),
        inv_mul_cancel₀ hn.ne']
    have hbound : q p ≤ q (y, ‖ℓ‖⁻¹ • ℓ) :=
      hmin ⟨hy, by simpa using hunit⟩
    have hscaled : q (y, ‖ℓ‖⁻¹ • ℓ) = ‖ℓ‖⁻¹ ^ 2 * ℓ (A y ℓ) := by
      simp only [q, smul_apply, map_smul, smul_eq_mul]
      ring
    rw [hscaled] at hbound
    have hmul := mul_le_mul_of_nonneg_right hbound (sq_nonneg ‖ℓ‖)
    have hcancel : (‖ℓ‖⁻¹ ^ 2 * ℓ (A y ℓ)) * ‖ℓ‖ ^ 2 = ℓ (A y ℓ) := by
      field_simp
    exact hmul.trans_eq hcancel

/-- Every point in the domain has a closed-ball neighborhood with a positive
uniform ellipticity constant. -/
theorem exists_uniformly_elliptic_closedBall
    {U : Set E} (hU : IsOpen U)
    {A : E → (E →L[ℝ] ℝ) →L[ℝ] E} (hA : ContinuousOn A U)
    (hpos : ∀ y ∈ U, ∀ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 → 0 < ℓ (A y ℓ))
    {x : E} (hx : x ∈ U) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ closedBall x r ⊆ U ∧
      ∀ y ∈ closedBall x r, ∀ ℓ : E →L[ℝ] ℝ,
        c * ‖ℓ‖ ^ 2 ≤ ℓ (A y ℓ) := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨c, hc, hbound⟩ := uniform_ellipticity_on_compact (isCompact_closedBall x r)
    (hA.mono hsub) (fun y hy => hpos y (hsub hy))
  exact ⟨r, c, hr, hc, hsub, hbound⟩

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
