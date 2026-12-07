import Mathlib

open Module MeasureTheory Set ContinuousLinearMap
set_option linter.unusedSectionVars false
open scoped ContDiff

namespace Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A positive definite symmetric continuous bilinear form. -/
structure PositiveMetric (g : E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  symm : ∀ v w, g v w = g w v
  pos : ∀ v, v ≠ 0 → 0 < g v v

lemma PositiveMetric.invertible {g : E →L[ℝ] E →L[ℝ] ℝ} (hg : PositiveMetric g) :
    g.IsInvertible := by
  have hi : Function.Injective g := by
    apply (g : E →ₗ[ℝ] E →L[ℝ] ℝ).ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change g v = 0 at hv
    by_contra h
    have hp := hg.pos v h
    have hz : g v v = 0 := congrArg (fun l : E →L[ℝ] ℝ => l v) hv
    exact (ne_of_gt hp) hz
  have hd : finrank ℝ E = finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap :
      (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).finrank_eq, Subspace.dual_finrank_eq]
  have hs : Function.Surjective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  exact ⟨(LinearEquiv.ofBijective (g : E →ₗ[ℝ] E →L[ℝ] ℝ) ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩

lemma PositiveMetric.inverse_symm {g : E →L[ℝ] E →L[ℝ] ℝ} (hg : PositiveMetric g)
    (l k : E →L[ℝ] ℝ) : k (g.inverse l) = l (g.inverse k) := by
  calc
    k (g.inverse l) = g (g.inverse k) (g.inverse l) := by
      rw [hg.invertible.self_apply_inverse]
    _ = g (g.inverse l) (g.inverse k) := hg.symm _ _
    _ = l (g.inverse k) := by rw [hg.invertible.self_apply_inverse]

lemma PositiveMetric.inverse_pos {g : E →L[ℝ] E →L[ℝ] ℝ} (hg : PositiveMetric g)
    (l : E →L[ℝ] ℝ) (hl : l ≠ 0) : 0 < l (g.inverse l) := by
  have hv : g.inverse l ≠ 0 := by
    intro h
    apply hl
    rw [← hg.invertible.self_apply_inverse l, h, map_zero]
  simpa only [hg.invertible.self_apply_inverse] using hg.pos (g.inverse l) hv

lemma contDiffOn_inverse_metric [CompleteSpace E] {U : Set E}
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ContDiffOn ℝ ∞ g U)
    (hp : ∀ y ∈ U, PositiveMetric (g y)) :
    ContDiffOn ℝ ∞ (fun y => (g y).inverse) U := by
  intro y hy
  exact ((hp y hy).invertible.contDiffAt_map_inverse).comp_contDiffWithinAt y (hg y hy)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def gramMatrix (b : Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ) :
    Matrix ι ι ℝ := LinearMap.BilinForm.toMatrix b g.toBilinForm

lemma gramMatrix_apply (b : Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (i j : ι) : gramMatrix b g i j = g (b i) (b j) := by
  simp only [gramMatrix, LinearMap.BilinForm.toMatrix_apply, toBilinForm_apply]

lemma PositiveMetric.gram_posDef {g : E →L[ℝ] E →L[ℝ] ℝ} (hg : PositiveMetric g)
    (b : Basis ι ℝ E) : (gramMatrix b g).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simpa [gramMatrix_apply] using hg.symm (b j) (b i)
  · intro x hx
    simp only [star_trivial, gramMatrix,
      LinearMap.BilinForm.dotProduct_toMatrix_mulVec, ContinuousLinearMap.toBilinForm_apply]
    apply hg.pos
    intro h
    apply hx
    exact b.equivFun.symm.map_eq_zero_iff.mp h

lemma PositiveMetric.gram_det_pos {g : E →L[ℝ] E →L[ℝ] ℝ} (hg : PositiveMetric g)
    (b : Basis ι ℝ E) : 0 < (gramMatrix b g).det := (hg.gram_posDef b).det_pos

lemma gramMatrix_comp (b : Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (A : E →L[ℝ] E) :
    gramMatrix b (g.bilinearComp A A) =
      (LinearMap.toMatrix b b A.toLinearMap).transpose * gramMatrix b g *
        LinearMap.toMatrix b b A.toLinearMap := by
  exact LinearMap.BilinForm.toMatrix_comp b b g.toBilinForm A.toLinearMap A.toLinearMap

lemma gramMatrix_comp_det (b : Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (A : E →L[ℝ] E) :
    (gramMatrix b (g.bilinearComp A A)).det = A.det ^ 2 * (gramMatrix b g).det := by
  rw [gramMatrix_comp, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix b]
  change A.det * (gramMatrix b g).det * A.det = _
  ring

variable [MeasurableSpace E] [BorelSpace E]

noncomputable def metricDensity (b : Basis ι ℝ E) (ν : Measure E)
    (g : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  Real.sqrt (gramMatrix b g).det / (ν (parallelepiped b)).toReal

lemma basis_measure_pos (b : Basis ι ℝ E) (ν : Measure E) [Measure.IsAddHaarMeasure ν] :
    0 < ν (parallelepiped b) :=
  Measure.measure_pos_of_nonempty_interior ν b.parallelepiped.interior_nonempty

lemma basis_measure_ne_top (b : Basis ι ℝ E) (ν : Measure E) [Measure.IsAddHaarMeasure ν] :
    ν (parallelepiped b) ≠ ⊤ := b.parallelepiped.isCompact.measure_ne_top

lemma basis_measure_toReal_pos (b : Basis ι ℝ E) (ν : Measure E) [Measure.IsAddHaarMeasure ν] :
    0 < (ν (parallelepiped b)).toReal :=
  ENNReal.toReal_pos (ne_of_gt (basis_measure_pos b ν)) (basis_measure_ne_top b ν)

lemma metricDensity_pos (b : Basis ι ℝ E) (ν : Measure E) [Measure.IsAddHaarMeasure ν]
    {g : E →L[ℝ] E →L[ℝ] ℝ} (hg : PositiveMetric g) : 0 < metricDensity b ν g :=
  div_pos (Real.sqrt_pos.mpr (hg.gram_det_pos b)) (basis_measure_toReal_pos b ν)

lemma metricDensity_comp (b : Basis ι ℝ E) (ν : Measure E)
    (g : E →L[ℝ] E →L[ℝ] ℝ) (A : E →L[ℝ] E) :
    metricDensity b ν (g.bilinearComp A A) = |A.det| * metricDensity b ν g := by
  simp only [metricDensity, gramMatrix_comp_det, Real.sqrt_mul (sq_nonneg A.det),
    Real.sqrt_sq_eq_abs]
  ring

lemma haar_parallelepiped (b : Basis ι ℝ E) (ν : Measure E) [Measure.IsAddHaarMeasure ν]
    (v : ι → E) :
    ν (parallelepiped v) = ENNReal.ofReal |b.det v| * ν (parallelepiped b) := by
  have hν := Measure.addHaarMeasure_unique ν b.parallelepiped
  rw [← Basis.addHaar_def, Basis.coe_parallelepiped] at hν
  conv_lhs => rw [hν]
  rw [Measure.smul_apply, smul_eq_mul, Measure.addHaar_parallelepiped]
  exact mul_comm _ _

omit [MeasurableSpace E] [BorelSpace E] in
lemma inverse_apply_orthonormal_basis (b : Basis ι ℝ E)
    {g : E →L[ℝ] E →L[ℝ] ℝ} (hg : PositiveMetric g)
    (hb : ∀ i j, g (b i) (b j) = if i = j then 1 else 0) (l : E →L[ℝ] ℝ) :
    g.inverse l = ∑ i, l (b i) • b i := by
  apply hg.invertible.inverse_apply_eq.mpr
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro j
  change l (b j) = g (∑ i, l (b i) • b i) (b j)
  simp [hb]

omit [MeasurableSpace E] [BorelSpace E] in
lemma inverse_pair_orthonormal_basis (b : Basis ι ℝ E)
    {g : E →L[ℝ] E →L[ℝ] ℝ} (hg : PositiveMetric g)
    (hb : ∀ i j, g (b i) (b j) = if i = j then 1 else 0) (l k : E →L[ℝ] ℝ) :
    k (g.inverse l) = ∑ i, l (b i) * k (b i) := by
  rw [inverse_apply_orthonormal_basis b hg hb]
  simp only [map_sum, map_smul, smul_eq_mul]

set_option maxHeartbeats 20000000 in
lemma contDiffOn_metricDensity (b : Basis (Fin 2) ℝ E) (ν : Measure E)
    {U : Set E} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hg : ContDiffOn ℝ ∞ g U) (hp : ∀ y ∈ U, PositiveMetric (g y)) :
    ContDiffOn ℝ ∞ (fun y => metricDensity b ν (g y)) U := by
  have he (i j : Fin 2) : ContDiffOn ℝ ∞ (fun y => g y (b i) (b j)) U :=
    (hg.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hd : ContDiffOn ℝ ∞ (fun y => (gramMatrix b (g y)).det) U := by
    simpa only [Matrix.det_fin_two, gramMatrix_apply] using
      ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  have hs : ContDiffOn ℝ ∞ (fun y => Real.sqrt (gramMatrix b (g y)).det) U := by
    intro y hy
    exact (Real.contDiffAt_sqrt (ne_of_gt ((hp y hy).gram_det_pos b))).comp_contDiffWithinAt y
      (hd y hy)
  exact hs.div_const _

lemma metricDensity_normalization (b : Basis (Fin 2) ℝ E) (ν : Measure E)
    [Measure.IsAddHaarMeasure ν] {g : E →L[ℝ] E →L[ℝ] ℝ} (hg : PositiveMetric g)
    (v w : E) (hv : g v v = 1) (hw : g w w = 1) (hvw : g v w = 0) :
    ENNReal.ofReal (metricDensity b ν g) * ν (parallelepiped ![v, w]) = 1 := by
  let A : E →L[ℝ] E := (b.constr ℕ ![v, w]).toContinuousLinearMap
  have hA (i : Fin 2) : A (b i) = ![v, w] i := b.constr_basis ℕ _ i
  have hgram : gramMatrix b (g.bilinearComp A A) = 1 := by
    ext i j
    simp only [gramMatrix_apply, bilinearComp_apply, hA]
    fin_cases i <;> fin_cases j <;> simp [hv, hw, hvw, hg.symm w v]
  have hdet : A.det = b.det ![v, w] := by
    change LinearMap.det (b.constr ℕ ![v, w]) = _
    rw [← LinearMap.det_toMatrix b, ← Basis.toMatrix_eq_toMatrix_constr, Basis.det_apply]
  have heq : Real.sqrt (gramMatrix b g).det * |b.det ![v, w]| = 1 := by
    have h := congrArg Real.sqrt (gramMatrix_comp_det b g A)
    rw [hgram, Matrix.det_one, Real.sqrt_one, Real.sqrt_mul (sq_nonneg A.det),
      Real.sqrt_sq_eq_abs, hdet] at h
    simpa only [mul_comm] using h.symm
  rw [haar_parallelepiped]
  have hm := basis_measure_toReal_pos b ν
  rw [← ENNReal.ofReal_toReal (basis_measure_ne_top b ν)]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (le_of_lt (metricDensity_pos b ν hg))]
  rw [metricDensity]
  have hreal : Real.sqrt (gramMatrix b g).det / (ν (parallelepiped b)).toReal *
      (|b.det ![v, w]| * (ν (parallelepiped b)).toReal) = 1 := by
    field_simp
    nlinarith [heq]
  rw [hreal, ENNReal.ofReal_one]

end Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume
