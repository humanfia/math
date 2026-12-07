import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.CompactSobolev

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

noncomputable def coordinateCovector (G : Fin 2 → R2 → ℝ) (x : R2) : R2 →L[ℝ] ℝ :=
  ∑ j, G j x • EuclideanSpace.proj j

theorem coordinateCovector_apply (G : Fin 2 → R2 → ℝ) (x v : R2) :
    coordinateCovector G x v = ∑ j, G j x * v j := by
  simp [coordinateCovector, sum_apply, smul_apply]

theorem coordinateCovector_eb (G : Fin 2 → R2 → ℝ) (x : R2) (i : Fin 2) :
    coordinateCovector G x (eb i) = G i x := by
  rw [coordinateCovector_apply]
  fin_cases i <;> simp [eb, Fin.sum_univ_two]

theorem coordinateCovector_memLp {G : Fin 2 → R2 → ℝ} (hG : ∀ j, MemLp (G j) 2 volume) :
    MemLp (coordinateCovector G) 2 volume := by
  unfold coordinateCovector
  refine memLp_finsetSum (μ := (volume : Measure R2)) (p := 2)
    (f := fun j x => G j x • (EuclideanSpace.proj j : R2 →L[ℝ] ℝ)) Finset.univ ?_
  intro j hj
  let T : ℝ →L[ℝ] (R2 →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.proj j)
  exact T.comp_memLp' (hG j)

theorem coordinateCovector_support {G : Fin 2 → R2 → ℝ}
    (hG : ∀ j, HasCompactSupport (G j)) : HasCompactSupport (coordinateCovector G) := by
  have h (j : Fin 2) : HasCompactSupport (fun x => G j x • (EuclideanSpace.proj j : R2 →L[ℝ] ℝ)) :=
    (hG j).smul_right
  convert (h 0).add (h 1) using 1
  funext x
  simp [coordinateCovector, Fin.sum_univ_two]

theorem fderiv_eq_sum_pderiv (ψ : R2 → ℝ) (x v : R2) :
    fderiv ℝ ψ x v = ∑ i, v i * pderiv i ψ x := by
  have hv : v = ∑ i : Fin 2, v i • eb i := by
    ext j
    fin_cases j <;> simp [eb, Fin.sum_univ_two]
  conv_lhs => rw [hv]
  simp [pderiv, B1.pd, map_sum, map_smul]

theorem hasWeakGradient_of_partials {u : R2 → ℝ} {G : Fin 2 → R2 → ℝ}
    (hu : LocallyIntegrable u volume) (hG : ∀ j, LocallyIntegrable (G j) volume)
    (hgrad : ∀ j, HasWeakPartial u (G j) j) :
    HasWeakGradientOn volume univ u (coordinateCovector G) := by
  intro ψ hψ hψc hψU v
  simp_rw [fderiv_eq_sum_pderiv, coordinateCovector_apply, Finset.mul_sum, Finset.sum_mul]
  have hI (j : Fin 2) : Integrable (fun x => u x * (v j * pderiv j ψ x)) := by
    simpa only [mul_left_comm] using
      (integrable_partial_test hu (pderiv_smooth hψ j).continuous (pderiv_support hψc j)).const_mul (v j)
  have hJ (j : Fin 2) : Integrable (fun x => G j x * v j * ψ x) := by
    simpa only [mul_assoc, mul_comm (v j)] using (integrable_partial_test (hG j) hψ.continuous hψc).mul_const (v j)
  rw [integral_finsetSum _ (fun j _ => hI j), integral_finsetSum _ (fun j _ => hJ j),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    (∫ x, u x * (v j * pderiv j ψ x)) = v j * ∫ x, u x * pderiv j ψ x := by
      simp_rw [mul_left_comm (u _) (v j)]
      exact integral_const_mul _ _
    _ = -(∫ x, G j x * v j * ψ x) := by
      rw [hgrad j ψ hψ hψc, mul_neg]
      congr 1
      rw [← integral_const_mul]
      congr 1
      funext x
      ring

/-- The global H2 gain stated entirely with scalar coordinate derivatives. -/
theorem exists_compact_weak_second_partials
    {a : Fin 2 → Fin 2 → R2 → ℝ} {u F : R2 → ℝ} {G : Fin 2 → R2 → ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    (hu : CompactSobolev 0 u) (hG : ∀ j, CompactSobolev 0 (G j))
    (hF : MemLp F 2 volume) (hgrad : ∀ j, HasWeakPartial u (G j) j)
    (hdiv : HasWeakCoordinateDivergence (fun i y => ∑ j, a i j y * G j y) F)
    {c L : ℝ} (hc : 0 < c)
    (hell : ∀ x (v : Fin 2 → ℝ),
      c * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, a i j x * v j * v i)
    (hDa : ∀ i j x, ‖fderiv ℝ (a i j) x‖ ≤ L) :
    ∃ H : Fin 2 → Fin 2 → R2 → ℝ, ∀ k j,
      CompactSobolev 0 (H k j) ∧ HasWeakPartial (G j) (H k j) k := by
  have hdiv' : HasWeakCoordinateDivergence
      (fun i y => ∑ j, a i j y * coordinateCovector G y (eb j)) F := by
    simpa only [coordinateCovector_eb] using hdiv
  obtain ⟨H, hH⟩ := exists_weak_second_partials ha hu.memLp hu.support
    (coordinateCovector_memLp fun j => (hG j).memLp)
    (coordinateCovector_support fun j => (hG j).support) hF
    (hasWeakGradient_of_partials hu.locallyIntegrable (fun j => (hG j).locallyIntegrable) hgrad)
    hdiv' hc hell hDa
  have hex (k j : Fin 2) : ∃ h : R2 → ℝ,
      CompactSobolev 0 h ∧ HasWeakPartial (G j) h k := by
    have hh : HasWeakPartial (G j) (H k j) k := by
      simpa only [coordinateCovector_eb] using (hH k j).2
    obtain ⟨h, hhL, hhc, _, hhw⟩ := hh.compact_representative (hH k j).1 (hG j).support
    exact ⟨h, ⟨hhL, hhc⟩, hhw⟩
  choose H hH using hex
  exact ⟨H, hH⟩

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
