import Submission.Obl.k4_scalar_grid_cartesian_field.CoreErrorBudget
import Submission.Obl.k4_scalar_grid_cartesian_field.CoreReduction

namespace Submission.Obl.k4_scalar_grid_cartesian_field

open Set MeasureTheory MvPolynomial

noncomputable def coreCandidateConstant (M : ℕ) (Cb R Cp Cm Cn : ℝ) : ℝ :=
  max 4 (max (coreAnchorConstant M Cb) (max (coreSourceConstant M Cb)
    (max (2 * Cn * coreFieldConstant M Cb ^ 2)
      (1 + 2 * coreErrorConstant M R Cp Cm (coreFieldConstant M Cb)))))

def coreCandidatePower (M : ℕ) : ℕ := coreSourcePower M + (2 * coreFieldPower M + 1) +
  (coreErrorPower M (coreFieldPower M) + 1)

/-- Concrete output of the timed Cartesian mesh theorem, before fixed-power absorption. -/
structure CorePacket.MeshCandidate {M : ℕ} (p : CorePacket M) (Cb R Cp Cm Cn : ℝ) where
  𝒯 : Fin 2 → MvPolynomial (Fin 2) ℝ
  S : Set Incidence
  measurable_S : MeasurableSet S
  subset_source : S ⊆ p.S₀
  degree : ∀ e, (𝒯 e).totalDegree ≤ 2 * M
  coefficients : ∀ e b, |(𝒯 e).coeff b| ≤
    Cn * ((p.εT + p.Λ) * coreFieldWeight M Cb p.Λ ^ 2)
  mass : ENNReal.ofReal (coreSourceFraction M Cb p.Λ) * p.ρ p.S₀ ≤ p.ρ S
  residual : ∀ x ∈ S, |coreResidual 𝒯 p.h ![p.a, p.y₀] x.1 x.2| ≤
    p.εT + (1 + p.Λ) * coreInterpolationError M (coreFieldPower M) R Cp Cm
      (coreFieldConstant M Cb) p.Λ p.εT

/-- The concrete finite mesh output has all bounds needed for source-only interpolation. -/
theorem CorePacket.MeshCandidate.pointwise {M : ℕ} {p : CorePacket M} {Cb R Cp Cm Cn : ℝ}
    (s : p.MeshCandidate Cb R Cp Cm Cn) (hR : 0 ≤ R) (hCp : 0 ≤ Cp)
    (hCm : 0 ≤ Cm) (hCn : 0 ≤ Cn) (hεone : p.εT ≤ 1) :
    p.PointwiseOutput (coreCandidateConstant M Cb R Cp Cm Cn) (coreCandidatePower M) := by
  let C := coreCandidateConstant M Cb R Cp Cm Cn
  let w := coreFieldPower M
  let A := coreFieldConstant M Cb
  let E := coreErrorConstant M R Cp Cm A
  have hΛp : 0 < p.Λ := by linarith [p.hΛ]
  have hε : 0 ≤ p.εT := by rw [p.hεT]; exact Real.rpow_nonneg (by linarith [p.hN]) _
  have hK₀ : 0 < coreListConstant M Cb := by unfold coreListConstant; positivity
  have hCη : 0 < coreEtaConstant M Cb := by unfold coreEtaConstant; positivity
  have hCgap : 0 < coreAnchorConstant M Cb := by unfold coreAnchorConstant; positivity
  have hA : 0 ≤ A := by dsimp [A, coreFieldConstant]; positivity
  have hE : 0 ≤ E := by dsimp [E, coreErrorConstant, coreTimeErrorConstant]; positivity
  have hC₄ : 4 ≤ C := le_max_left _ _
  have hCpC : 2 * Cn * A ^ 2 ≤ C :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hEmC : 1 + 2 * E ≤ C :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hS₀C : coreSourceConstant M Cb ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hSC : 0 < coreSourceConstant M Cb :=
    lt_of_lt_of_le zero_lt_one (coreSourceFraction_bounds M Cb p.hΛ).1
  have hCpos : 0 < C := by linarith
  have hqS : coreSourcePower M ≤ coreCandidatePower M := by unfold coreCandidatePower; omega
  have hqnorm : 2 * w + 1 ≤ coreCandidatePower M := by dsimp [w, coreCandidatePower]; omega
  have hqerr : coreErrorPower M w + 1 ≤ coreCandidatePower M := by dsimp [w, coreCandidatePower]; omega
  refine ⟨s.𝒯, s.S, s.measurable_S, s.subset_source, s.degree, ?_, ?_, ?_⟩
  · intro e b
    have hnorm := core_field_norm_bound w hA p.hΛ hεone
    rw [← coreFieldWeight_eq M Cb hΛp] at hnorm
    calc
      _ ≤ Cn * ((p.εT + p.Λ) * coreFieldWeight M Cb p.Λ ^ 2) := s.coefficients e b
      _ ≤ Cn * ((2 * A ^ 2) * p.Λ ^ (2 * w + 1)) := mul_le_mul_of_nonneg_left hnorm hCn
      _ = (2 * Cn * A ^ 2) * p.Λ ^ (2 * w + 1) := by ring
      _ ≤ C * p.Λ ^ coreCandidatePower M :=
        mul_le_mul hCpC (pow_le_pow_right₀ p.hΛ hqnorm) (by positivity) hCpos.le
  · apply le_trans _ s.mass
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    rw [coreSourceFraction_eq M Cb hΛp]
    exact one_div_le_one_div_of_le (by positivity : 0 < coreSourceConstant M Cb * p.Λ ^ coreSourcePower M)
      (mul_le_mul hS₀C (pow_le_pow_right₀ p.hΛ hqS) (by positivity) hCpos.le)
  · intro x hx
    have herror := core_interpolation_error_bound M w hR hCp hCm hA p.hΛ hε hεone
    calc
      _ ≤ p.εT + (1 + p.Λ) * coreInterpolationError M w R Cp Cm A p.Λ p.εT := s.residual x hx
      _ ≤ p.εT + (1 + p.Λ) * (E * p.Λ ^ coreErrorPower M w * p.εT) := by gcongr
      _ ≤ (1 + 2 * E) * p.Λ ^ (coreErrorPower M w + 1) * p.εT :=
        core_directional_error_bound (coreErrorPower M w) hE p.hΛ hε
      _ ≤ C * p.Λ ^ coreCandidatePower M * p.εT :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hEmC (pow_le_pow_right₀ p.hΛ hqerr) (by positivity) hCpos.le) hε

/-- The fixed smallness condition supplies the only extra finite-mesh requirements. -/
theorem core_candidate_mesh_requirements {M : ℕ} (p : CorePacket M) (Cb R Cp Cm Cn : ℝ)
    (hsmall : coreCandidateConstant M Cb R Cp Cm Cn * p.Λ ^ coreAnchorPower M * p.εT ≤ 1) :
    p.εT ≤ 1 / 4 ∧ p.ξ ≤ coreAnchorGap M Cb p.Λ := by
  have hε : 0 ≤ p.εT := by rw [p.hεT]; exact Real.rpow_nonneg (by linarith [p.hN]) _
  have hΛ0 : 0 ≤ p.Λ := by linarith [p.hΛ]
  have hC : 4 ≤ coreCandidateConstant M Cb R Cp Cm Cn := le_max_left _ _
  have hbudget : 4 ≤ coreCandidateConstant M Cb R Cp Cm Cn * p.Λ ^ coreAnchorPower M := by
    apply hC.trans
    exact le_mul_of_one_le_right (by linarith : 0 ≤ coreCandidateConstant M Cb R Cp Cm Cn) (one_le_pow₀ p.hΛ)
  have hεsmall : p.εT ≤ 1 / 4 := by
    have hm := (mul_le_mul_of_nonneg_right hbudget hε).trans hsmall
    nlinarith
  refine ⟨hεsmall, ?_⟩
  have hξ : p.ξ ≤ p.εT :=
    (le_mul_of_one_le_left p.hξ.le (one_le_pow₀ p.hΛ)).trans p.base_precision
  apply core_anchor_mesh_small M Cb p.hΛ hξ
  have hCg : coreAnchorConstant M Cb ≤ coreCandidateConstant M Cb R Cp Cm Cn :=
    le_max_of_le_right (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCg (pow_nonneg hΛ0 _)) hε).trans hsmall

/-- All numerical, original-mass and whole-block parts of the finite core are discharged;
only the actual timed Cartesian mesh candidate needs construction. -/
theorem cartesian_core_of_mesh_candidates (M : ℕ) (Cb R Cp Cm Cn : ℝ)
    (hR : 0 ≤ R) (hCp : 0 ≤ Cp) (hCm : 0 ≤ Cm) (hCn : 0 ≤ Cn)
    (hcandidate : ∀ p : CorePacket M, p.εT ≤ 1 / 4 → p.ξ ≤ coreAnchorGap M Cb p.Λ →
      Nonempty (p.MeshCandidate Cb R Cp Cm Cn)) : CartesianCoreStatement M := by
  apply cartesian_core_of_pointwise
  refine ⟨coreCandidateConstant M Cb R Cp Cm Cn, coreCandidatePower M, coreAnchorPower M,
    (by exact le_trans (by norm_num : (1 : ℝ) ≤ 4) (le_max_left _ _)), fun p hsmall => ?_⟩
  obtain ⟨hε, hξ⟩ := core_candidate_mesh_requirements p Cb R Cp Cm Cn hsmall
  obtain ⟨s⟩ := hcandidate p hε hξ
  exact s.pointwise hR hCp hCm hCn (hε.trans (by norm_num))

end Submission.Obl.k4_scalar_grid_cartesian_field
