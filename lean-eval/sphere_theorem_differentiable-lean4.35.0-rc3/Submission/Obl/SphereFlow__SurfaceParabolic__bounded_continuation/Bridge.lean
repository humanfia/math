import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Defs
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Frame
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Chart
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Slice
import Submission.Obl.constant_curvature_sphere.ChartMetric

/-!
# From the manifold equation to the chart equation

For the chart `φ = extChartAt I x₀` with target `Ω`:

* `chartP`, `chartΓ`: inverse metric and Christoffel components in the basis `chartBasis`;
  `chart_coeffHyp`: they satisfy `CoeffHyp` on `Ω`.
* `chart_lap`: the orthonormal-frame operator of the equation equals `lapOp` of the chart
  representative, at every point of the chart source.
* `chart_gradSq`: `(df u)² + (df v)² = gradSq` for every orthonormal pair `u, v`.
* `gaussK`: the curvature term, evaluated with a chosen orthonormal pair.
* `chartSol_of_solution`: a solution of the manifold equation on `(0, T)` gives a chart solution,
  with curvature term `gaussK ∘ φ.symm`, which is smooth on `Ω`.
-/

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M]

/-- A fixed basis of the two-dimensional model space. -/
noncomputable def chartBasis (hdim : Module.finrank ℝ E = 2) : Module.Basis (Fin 2) ℝ E :=
  Module.finBasisOfFinrankEq ℝ E hdim

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- The model space is finite dimensional. -/
theorem brg_finiteDimensional (hdim : Module.finrank ℝ E = 2) : FiniteDimensional ℝ E :=
  Module.finite_of_finrank_pos (by rw [hdim]; norm_num)

/-- Gram matrix entries `g₀(∂ᵢ, ∂ⱼ)` at `(extChartAt I x₀).symm z` of the coordinate fields of the
chart at `x₀` in the basis `chartBasis` (meaningful for `z` in the chart target). -/
noncomputable def brgGram (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2) (x₀ : M) (i j : Fin 2) (z : E) : ℝ :=
  g₀.inner ((extChartAt I x₀).symm z)
    (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z
      (@chartBasis E _ _ (brg_finiteDimensional hdim) hdim i))
    (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z
      (@chartBasis E _ _ (brg_finiteDimensional hdim) hdim j))

/-- Inverse metric components `Pⁱʲ(z)` in the chart at `x₀`, in the basis `chartBasis`. -/
noncomputable def chartP (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2) (x₀ : M) : Fin 2 → Fin 2 → E → ℝ :=
  fun i j z => ![![brgGram g₀ hdim x₀ 1 1 z, -brgGram g₀ hdim x₀ 0 1 z],
      ![-brgGram g₀ hdim x₀ 0 1 z, brgGram g₀ hdim x₀ 0 0 z]] i j /
    (brgGram g₀ hdim x₀ 0 0 z * brgGram g₀ hdim x₀ 1 1 z - brgGram g₀ hdim x₀ 0 1 z ^ 2)

open Submission.Obl.constant_curvature_sphere.ChartConnection in
/-- Christoffel components: `chartΓ cov hdim x₀ i j k z` is the `k`-th coordinate of `Γ(bᵢ, bⱼ)` at
`z` in the chart at `x₀`. -/
noncomputable def chartΓ (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2) (x₀ : M) : Fin 2 → Fin 2 → Fin 2 → E → ℝ :=
  fun i j k z => (@chartBasis E _ _ (brg_finiteDimensional hdim) hdim).coord k
    (@gammaInChart E _ _ (brg_finiteDimensional hdim) H _ I M _ _ _ cov x₀ z
      (@chartBasis E _ _ (brg_finiteDimensional hdim) hdim i)
      (@chartBasis E _ _ (brg_finiteDimensional hdim) hdim j))

/-- The curvature term of the equation, evaluated with a chosen orthonormal pair of smooth fields. -/
noncomputable def gaussK (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (y : M) : ℝ :=
  let h := Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.exists_orthonormal_pair
    (I := I) g₀ hdim.ge y
  g₀.inner y (LeanEval.Geometry.SphereTheorem.curv cov h.choose h.choose_spec.choose
    h.choose_spec.choose y) (h.choose y)

section Coefficients

open Submission.Obl.constant_curvature_sphere.ChartConnection

/-- The metric `g₀` at `(extChartAt I x₀).symm z`, read in the coordinates of the chart at `x₀`. -/
noncomputable def brgB (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M) (z : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  metricInChart (I := I) x₀ z

/-- Determinant of the Gram matrix of `g₀` in the basis `chartBasis`. -/
noncomputable def brgDet (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2) (x₀ : M) (z : E) : ℝ :=
  brgB g₀ x₀ z (chartBasis hdim 0) (chartBasis hdim 0) *
    brgB g₀ x₀ z (chartBasis hdim 1) (chartBasis hdim 1) -
    brgB g₀ x₀ z (chartBasis hdim 0) (chartBasis hdim 1) ^ 2

/-- Adjugate of the Gram matrix of `g₀` in the basis `chartBasis`. -/
noncomputable def brgAdj (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2) (x₀ : M) (i j : Fin 2) (z : E) : ℝ :=
  ![![brgB g₀ x₀ z (chartBasis hdim 1) (chartBasis hdim 1),
      -brgB g₀ x₀ z (chartBasis hdim 0) (chartBasis hdim 1)],
    ![-brgB g₀ x₀ z (chartBasis hdim 0) (chartBasis hdim 1),
      brgB g₀ x₀ z (chartBasis hdim 0) (chartBasis hdim 0)]] i j

/-- The inverse metric, written with `brgB`; it agrees with `chartP` on the chart target. -/
noncomputable def brgP (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2) (x₀ : M) (i j : Fin 2) (z : E) : ℝ :=
  brgAdj g₀ hdim x₀ i j z / brgDet g₀ hdim x₀ z

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem brg_chartΓ_apply (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2) (x₀ : M) (i j k : Fin 2) (z : E) :
    chartΓ cov hdim x₀ i j k z =
      (chartBasis hdim).repr (gammaInChart cov x₀ z (chartBasis hdim i) (chartBasis hdim j)) k :=
  rfl

/-! ### Algebra -/

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- Expansion of a bilinear form in a basis of size two. -/
theorem brg_bilin_expand (b : Module.Basis (Fin 2) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) (e e' : E) :
    B e e' = ∑ i, ∑ j, b.repr e i * b.repr e' j * B (b i) (b j) := by
  conv_lhs => rw [← b.sum_repr e, ← b.sum_repr e']
  simp only [Fin.sum_univ_two, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- Expansion of a vector-valued bilinear map in a basis of size two. -/
theorem brg_bilin_expand' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Module.Basis (Fin 2) ℝ E) (B : E →L[ℝ] E →L[ℝ] F) (e e' : E) :
    B e e' = ∑ i, ∑ j, (b.repr e i * b.repr e' j) • B (b i) (b j) := by
  conv_lhs => rw [← b.sum_repr e, ← b.sum_repr e']
  simp only [Fin.sum_univ_two, map_add, map_smul, add_apply, smul_apply, mul_smul]
  module

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- Expansion of a linear form in a basis of size two. -/
theorem brg_lin_expand (b : Module.Basis (Fin 2) ℝ E) (α : E →L[ℝ] ℝ) (e : E) :
    α e = ∑ i, b.repr e i * α (b i) := by
  conv_lhs => rw [← b.sum_repr e]
  simp only [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul]

/-- An orthonormal pair for a symmetric bilinear form on `ℝ²` computes the inverse of its Gram
matrix (in adjugate form). -/
theorem brg_alg_orth (g : Fin 2 → Fin 2 → ℝ) (u v : Fin 2 → ℝ) (hg : g 1 0 = g 0 1)
    (E1 : ∑ i, ∑ j, u i * u j * g i j = 1) (E2 : ∑ i, ∑ j, v i * v j * g i j = 1)
    (E3 : ∑ i, ∑ j, u i * v j * g i j = 0) (i j : Fin 2) :
    ![![g 1 1, -g 0 1], ![-g 0 1, g 0 0]] i j / (g 0 0 * g 1 1 - g 0 1 ^ 2) =
      u i * u j + v i * v j := by
  simp only [Fin.sum_univ_two, hg] at E1 E2 E3
  set D := g 0 0 * g 1 1 - g 0 1 ^ 2 with hDdef
  set c := u 0 * v 1 - u 1 * v 0 with hc
  have h1 : c ^ 2 * D = 1 := by
    linear_combination
      (v 0 * v 0 * g 0 0 + v 0 * v 1 * g 0 1 + (v 1 * v 0 * g 0 1 + v 1 * v 1 * g 1 1)) * E1
      + E2 - (u 0 * v 0 * g 0 0 + u 0 * v 1 * g 0 1 + (u 1 * v 0 * g 0 1 + u 1 * v 1 * g 1 1)) * E3
  have hD : D ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact zero_ne_one h1
  have h00 : c ^ 2 * g 1 1 = u 0 * u 0 + v 0 * v 0 := by
    linear_combination (v 0 ^ 2) * E1 + (u 0 ^ 2) * E2 - (2 * u 0 * v 0) * E3
  have h01 : c ^ 2 * (-g 0 1) = u 0 * u 1 + v 0 * v 1 := by
    linear_combination (v 0 * v 1) * E1 + (u 0 * u 1) * E2 - (u 0 * v 1 + v 0 * u 1) * E3
  have h11 : c ^ 2 * g 0 0 = u 1 * u 1 + v 1 * v 1 := by
    linear_combination (v 1 ^ 2) * E1 + (u 1 ^ 2) * E2 - (2 * u 1 * v 1) * E3
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> rw [div_eq_iff hD]
  · linear_combination (-g 1 1) * h1 + D * h00
  · linear_combination (g 0 1) * h1 + D * h01
  · linear_combination (g 0 1) * h1 + D * h01
  · linear_combination (-g 0 0) * h1 + D * h11

/-- Derivative of the inverse (in adjugate form) of a symmetric `2 × 2` matrix whose derivative is
given by metric compatibility. -/
theorem brg_alg_compat (G dG A P dP : Fin 2 → Fin 2 → ℝ) (D : ℝ) (hGs : G 1 0 = G 0 1)
    (hDdef : D = G 0 0 * G 1 1 - G 0 1 ^ 2) (hD : D ≠ 0)
    (hP : ∀ i j, P i j = ![![G 1 1, -G 0 1], ![-G 0 1, G 0 0]] i j / D)
    (hdG : ∀ k l, dG k l = ∑ c, A k c * G c l + ∑ c, A l c * G k c)
    (hdP : ∀ i j, dP i j = (![![dG 1 1, -dG 0 1], ![-dG 0 1, dG 0 0]] i j * D -
        ![![G 1 1, -G 0 1], ![-G 0 1, G 0 0]] i j *
        (dG 0 0 * G 1 1 + G 0 0 * dG 1 1 - 2 * G 0 1 * dG 0 1)) / D ^ 2) (i j : Fin 2) :
    dP i j = -∑ c, (A c j * P i c + A c i * P c j) := by
  simp only [hdP, hP, hdG, Fin.sum_univ_two, hGs]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> field_simp <;> rw [hDdef] <;> ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- Derivative of a quotient of real functions. -/
theorem brg_fderiv_div {f g : E → ℝ} {z : E} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (hz : g z ≠ 0) (v : E) :
    fderiv ℝ (fun y => f y / g y) z v = (fderiv ℝ f z v * g z - f z * fderiv ℝ g z v) / g z ^ 2 := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(g z ^ 2)⁻¹)).comp (fderiv ℝ g z)) z :=
    (hasFDerivAt_inv hz).comp z hg.hasFDerivAt
  have h := hf.hasFDerivAt.fun_mul hinv
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  field_simp
  ring

/-! ### The metric in the chart -/

variable (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (hdim : Module.finrank ℝ E = 2)
  (x₀ : M)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem brg_symm_mem_domain {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    (extChartAt I x₀).symm z ∈ domain (I := I) x₀ := by
  simpa only [domain_eq, extChartAt_source] using (extChartAt I x₀).map_target hz

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem brgB_apply (z e e' : E) :
    brgB g₀ x₀ z e e' = g₀.inner ((extChartAt I x₀).symm z)
      ((triv (I := I) x₀).symmL ℝ ((extChartAt I x₀).symm z) e)
      ((triv (I := I) x₀).symmL ℝ ((extChartAt I x₀).symm z) e') := rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem brgB_symm (z e e' : E) : brgB g₀ x₀ z e e' = brgB g₀ x₀ z e' e := by
  rw [brgB_apply, brgB_apply]
  exact g₀.symm _ _ _

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem brgB_pos {z : E} (hz : z ∈ (extChartAt I x₀).target) {e : E} (he : e ≠ 0) :
    0 < brgB g₀ x₀ z e e := by
  rw [brgB_apply]
  apply g₀.pos
  intro h0
  apply he
  have := (triv (I := I) x₀).continuousLinearMapAt_symmL (R := ℝ) (brg_symm_mem_domain x₀ hz) e
  rw [h0, map_zero] at this
  exact this.symm

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem brgGram_eq {z : E} (hz : z ∈ (extChartAt I x₀).target) (k l : Fin 2) :
    brgGram g₀ hdim x₀ k l z = brgB g₀ x₀ z (chartBasis hdim k) (chartBasis hdim l) := by
  have hx : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    have := (extChartAt I x₀).map_target hz
    rwa [extChartAt_source] at this
  have hs := TangentBundle.symmL_trivializationAt (𝕜 := ℝ) (I := I) hx
  rw [(extChartAt I x₀).right_inv hz] at hs
  rw [brgB_apply]
  unfold brgGram
  rw [← hs]
  rfl

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem brg_chartP_eq {z : E} (hz : z ∈ (extChartAt I x₀).target) (i j : Fin 2) :
    chartP g₀ hdim x₀ i j z = brgP g₀ hdim x₀ i j z := by
  simp only [chartP, brgP, brgAdj, brgDet, brgGram_eq g₀ hdim x₀ hz]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem brgDet_pos {z : E} (hz : z ∈ (extChartAt I x₀).target) : 0 < brgDet g₀ hdim x₀ z := by
  set b := chartBasis hdim
  have hb0 : b 0 ≠ 0 := b.ne_zero 0
  have ha := brgB_pos g₀ x₀ hz hb0
  set a := brgB g₀ x₀ z (b 0) (b 0)
  set w := a • b 1 - brgB g₀ x₀ z (b 0) (b 1) • b 0
  have hw : w ≠ 0 := by
    intro h
    have := congrArg (fun v => b.repr v 1) h
    simp [w, b.repr_self] at this
    exact ha.ne' this
  have hpos := brgB_pos g₀ x₀ hz hw
  have hexp : brgB g₀ x₀ z w w = a * brgDet g₀ hdim x₀ z := by
    simp only [w, brgDet, map_sub, map_smul, sub_apply,
      smul_apply, smul_eq_mul]
    rw [brgB_symm g₀ x₀ z (b 1) (b 0)]
    ring
  rw [hexp] at hpos
  exact pos_of_mul_pos_right hpos ha.le

theorem brgB_contDiffOn
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x))) (e e' : E) :
    ContDiffOn ℝ ∞ (fun z => brgB g₀ x₀ z e e') (extChartAt I x₀).target := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg, fun _ _ _ ↦ rfl⟩
  exact ((contDiffOn_metricInChart (I := I) x₀).clm_apply contDiffOn_const).clm_apply
    contDiffOn_const

omit [CompleteSpace E] in
theorem brgB_fderiv
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov) {z : E} (hz : z ∈ (extChartAt I x₀).target) (h k v : E) :
    fderiv ℝ (fun y => brgB g₀ x₀ y k v) z h =
      brgB g₀ x₀ z (gammaInChart cov x₀ z h k) v + brgB g₀ x₀ z k (gammaInChart cov x₀ z h v) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg, fun _ _ _ ↦ rfl⟩
  exact metricInChart_compatible cov hmet x₀ hz h k v

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem brg_gamma_expand (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (z : E)
    (a k : Fin 2) :
    gammaInChart cov x₀ z (chartBasis hdim a) (chartBasis hdim k) =
      ∑ c, chartΓ cov hdim x₀ a k c z • chartBasis hdim c := by
  simp only [brg_chartΓ_apply]
  exact ((chartBasis hdim).sum_repr _).symm

omit [CompleteSpace E] [I.Boundaryless] in
theorem brg_chartΓ_contDiffOn (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (i j k : Fin 2) :
    ContDiffOn ℝ ∞ (chartΓ cov hdim x₀ i j k) (extChartAt I x₀).target := by
  have := hcov
  have h := ((contDiffOn_gammaInChart cov x₀).clm_apply
    (contDiffOn_const (c := chartBasis hdim i))).clm_apply
      (contDiffOn_const (c := chartBasis hdim j))
  exact (LinearMap.toContinuousLinearMap ((chartBasis hdim).coord k)).contDiff.comp_contDiffOn h

omit [I.Boundaryless] [T2Space M] in
theorem brg_chartΓ_symm (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.torsion = 0) {z : E} (hz : z ∈ (extChartAt I x₀).target) (i j k : Fin 2) :
    chartΓ cov hdim x₀ i j k z = chartΓ cov hdim x₀ j i k z := by
  rw [brg_chartΓ_apply, brg_chartΓ_apply]
  simp only [gammaInChart]
  rw [gamma_symmetric cov htor x₀ (brg_symm_mem_domain x₀ hz)]

theorem brgDet_contDiffOn
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x))) :
    ContDiffOn ℝ ∞ (brgDet g₀ hdim x₀) (extChartAt I x₀).target :=
  ((brgB_contDiffOn g₀ x₀ hg _ _).mul (brgB_contDiffOn g₀ x₀ hg _ _)).sub
    ((brgB_contDiffOn g₀ x₀ hg _ _).pow 2)

theorem brgAdj_contDiffOn
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x))) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (brgAdj g₀ hdim x₀ i j) (extChartAt I x₀).target := by
  fin_cases i <;> fin_cases j
  · exact brgB_contDiffOn g₀ x₀ hg _ _
  · exact (brgB_contDiffOn g₀ x₀ hg _ _).neg
  · exact (brgB_contDiffOn g₀ x₀ hg _ _).neg
  · exact brgB_contDiffOn g₀ x₀ hg _ _

theorem brgP_contDiffOn
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x))) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (brgP g₀ hdim x₀ i j) (extChartAt I x₀).target :=
  (brgAdj_contDiffOn g₀ hdim x₀ hg i j).div (brgDet_contDiffOn g₀ hdim x₀ hg)
    (fun _ hz => (brgDet_pos g₀ hdim x₀ hz).ne')

theorem brg_chartP_contDiffOn
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x))) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (chartP g₀ hdim x₀ i j) (extChartAt I x₀).target :=
  (brgP_contDiffOn g₀ hdim x₀ hg i j).congr (fun _ hz => brg_chartP_eq g₀ hdim x₀ hz i j)

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem brg_chartP_pos {z : E} (hz : z ∈ (extChartAt I x₀).target) (ξ : Fin 2 → ℝ) (hξ : ξ ≠ 0) :
    0 < ∑ i, ∑ j, chartP g₀ hdim x₀ i j z * ξ i * ξ j := by
  simp only [brg_chartP_eq g₀ hdim x₀ hz]
  have hw : ξ 1 • chartBasis hdim 0 - ξ 0 • chartBasis hdim 1 ≠ 0 := by
    intro h
    apply hξ
    have h0 := congrArg (fun v => (chartBasis hdim).repr v 0) h
    have h1 := congrArg (fun v => (chartBasis hdim).repr v 1) h
    simp [Module.Basis.repr_self] at h0 h1
    funext i
    fin_cases i
    · simpa using h1
    · simpa using h0
  have hpos := brgB_pos g₀ x₀ hz hw
  have hD := brgDet_pos g₀ hdim x₀ hz
  have hexp : ∑ i, ∑ j, brgP g₀ hdim x₀ i j z * ξ i * ξ j =
      brgB g₀ x₀ z (ξ 1 • chartBasis hdim 0 - ξ 0 • chartBasis hdim 1)
        (ξ 1 • chartBasis hdim 0 - ξ 0 • chartBasis hdim 1) / brgDet g₀ hdim x₀ z := by
    simp only [brgP, brgAdj, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [brgB_symm g₀ x₀ z (chartBasis hdim 1) (chartBasis hdim 0)]
    field_simp
    ring
  rw [hexp]
  exact div_pos hpos hD

omit [CompleteSpace E] in
theorem brg_chartP_compat
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov) {z : E} (hz : z ∈ (extChartAt I x₀).target) (a i j : Fin 2) :
    dd (chartP g₀ hdim x₀ i j) (chartBasis hdim a) z =
      -∑ c, (chartΓ cov hdim x₀ a c j z * chartP g₀ hdim x₀ i c z +
        chartΓ cov hdim x₀ a c i z * chartP g₀ hdim x₀ c j z) := by
  have hU : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  have hev : ∀ i j, chartP g₀ hdim x₀ i j =ᶠ[𝓝 z] brgP g₀ hdim x₀ i j := fun i j =>
    Filter.eventuallyEq_of_mem (hU.mem_nhds hz) (fun z' hz' => brg_chartP_eq g₀ hdim x₀ hz' i j)
  have hddP : dd (chartP g₀ hdim x₀ i j) (chartBasis hdim a) z =
      dd (brgP g₀ hdim x₀ i j) (chartBasis hdim a) z := by
    simp only [dd]
    rw [(hev i j).fderiv_eq]
  rw [hddP]
  simp only [brg_chartP_eq g₀ hdim x₀ hz]
  have hGd : ∀ k l, DifferentiableAt ℝ
      (fun y => brgB g₀ x₀ y (chartBasis hdim k) (chartBasis hdim l)) z := fun k l =>
    ((brgB_contDiffOn g₀ x₀ hg _ _).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hDd : DifferentiableAt ℝ (brgDet g₀ hdim x₀) z :=
    ((brgDet_contDiffOn g₀ hdim x₀ hg).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hAd : ∀ i j, DifferentiableAt ℝ (brgAdj g₀ hdim x₀ i j) z := fun i j =>
    ((brgAdj_contDiffOn g₀ hdim x₀ hg i j).contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)
  have hD0 : brgDet g₀ hdim x₀ z ≠ 0 := (brgDet_pos g₀ hdim x₀ hz).ne'
  have hDet : fderiv ℝ (brgDet g₀ hdim x₀) z (chartBasis hdim a) =
      fderiv ℝ (fun y => brgB g₀ x₀ y (chartBasis hdim 0) (chartBasis hdim 0)) z
          (chartBasis hdim a) * brgB g₀ x₀ z (chartBasis hdim 1) (chartBasis hdim 1) +
        brgB g₀ x₀ z (chartBasis hdim 0) (chartBasis hdim 0) *
          fderiv ℝ (fun y => brgB g₀ x₀ y (chartBasis hdim 1) (chartBasis hdim 1)) z
            (chartBasis hdim a) -
        2 * brgB g₀ x₀ z (chartBasis hdim 0) (chartBasis hdim 1) *
          fderiv ℝ (fun y => brgB g₀ x₀ y (chartBasis hdim 0) (chartBasis hdim 1)) z
            (chartBasis hdim a) := by
    have h := ((hGd 0 0).hasFDerivAt.fun_mul (hGd 1 1).hasFDerivAt).fun_sub
      ((hGd 0 1).hasFDerivAt.pow 2)
    have h' : brgDet g₀ hdim x₀ = fun y =>
        brgB g₀ x₀ y (chartBasis hdim 0) (chartBasis hdim 0) *
          brgB g₀ x₀ y (chartBasis hdim 1) (chartBasis hdim 1) -
          brgB g₀ x₀ y (chartBasis hdim 0) (chartBasis hdim 1) ^ 2 := rfl
    rw [h', h.fderiv]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hAdj : ∀ i j, fderiv ℝ (brgAdj g₀ hdim x₀ i j) z (chartBasis hdim a) =
      ![![fderiv ℝ (fun y => brgB g₀ x₀ y (chartBasis hdim 1) (chartBasis hdim 1)) z
            (chartBasis hdim a),
          -fderiv ℝ (fun y => brgB g₀ x₀ y (chartBasis hdim 0) (chartBasis hdim 1)) z
            (chartBasis hdim a)],
        ![-fderiv ℝ (fun y => brgB g₀ x₀ y (chartBasis hdim 0) (chartBasis hdim 1)) z
            (chartBasis hdim a),
          fderiv ℝ (fun y => brgB g₀ x₀ y (chartBasis hdim 0) (chartBasis hdim 0)) z
            (chartBasis hdim a)]] i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · show fderiv ℝ (fun y => -brgB g₀ x₀ y (chartBasis hdim 0) (chartBasis hdim 1)) z
        (chartBasis hdim a) = _
      rw [fderiv_fun_neg]; rfl
    · show fderiv ℝ (fun y => -brgB g₀ x₀ y (chartBasis hdim 0) (chartBasis hdim 1)) z
        (chartBasis hdim a) = _
      rw [fderiv_fun_neg]; rfl
    · rfl
  refine brg_alg_compat (fun k l => brgB g₀ x₀ z (chartBasis hdim k) (chartBasis hdim l))
    (fun k l => fderiv ℝ (fun y => brgB g₀ x₀ y (chartBasis hdim k) (chartBasis hdim l)) z
      (chartBasis hdim a))
    (fun c d => chartΓ cov hdim x₀ a c d z) (fun i j => brgP g₀ hdim x₀ i j z)
    (fun i j => dd (brgP g₀ hdim x₀ i j) (chartBasis hdim a) z) (brgDet g₀ hdim x₀ z)
    (brgB_symm g₀ x₀ z _ _) rfl hD0 (fun i j => rfl) ?_ ?_ i j
  · intro k l
    rw [brgB_fderiv g₀ x₀ hg cov hmet hz, brg_gamma_expand, brg_gamma_expand]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul]
  · intro i j
    show fderiv ℝ (fun y => brgAdj g₀ hdim x₀ i j y / brgDet g₀ hdim x₀ y) z (chartBasis hdim a) = _
    rw [brg_fderiv_div (hAd i j) hDd hD0, hAdj i j, hDet]
    rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] in
/-- The metric in the chart, evaluated on chart coordinates of tangent vectors at a point of the
chart source. -/
theorem brgB_chart {y : M} (hy : y ∈ (extChartAt I x₀).source) (u v : TangentSpace I y) :
    brgB g₀ x₀ (extChartAt I x₀ y) ((triv (I := I) x₀).continuousLinearMapAt ℝ y u)
      ((triv (I := I) x₀).continuousLinearMapAt ℝ y v) = g₀.inner y u v := by
  have hyy : (extChartAt I x₀).symm (extChartAt I x₀ y) = y := (extChartAt I x₀).left_inv hy
  have hyd : y ∈ domain (I := I) x₀ := by simpa only [domain_eq, extChartAt_source] using hy
  rw [brgB_apply, hyy, (triv (I := I) x₀).symmL_continuousLinearMapAt hyd,
    (triv (I := I) x₀).symmL_continuousLinearMapAt hyd]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
/-- For a `g₀`-orthonormal pair `u, v` at `y`, the inverse metric in the chart at `y` is
`û ⊗ û + v̂ ⊗ v̂`, where `û, v̂` are the chart coordinates of `u, v`. -/
theorem brg_chartP_eq_frame {y : M} (hy : y ∈ (extChartAt I x₀).source) (u v : TangentSpace I y)
    (h1 : g₀.inner y u u = 1) (h2 : g₀.inner y v v = 1) (h3 : g₀.inner y u v = 0) (i j : Fin 2) :
    chartP g₀ hdim x₀ i j (extChartAt I x₀ y) =
      (chartBasis hdim).repr ((triv (I := I) x₀).continuousLinearMapAt ℝ y u) i *
          (chartBasis hdim).repr ((triv (I := I) x₀).continuousLinearMapAt ℝ y u) j +
        (chartBasis hdim).repr ((triv (I := I) x₀).continuousLinearMapAt ℝ y v) i *
          (chartBasis hdim).repr ((triv (I := I) x₀).continuousLinearMapAt ℝ y v) j := by
  rw [brg_chartP_eq g₀ hdim x₀ ((extChartAt I x₀).map_source hy)]
  have E1 := brg_bilin_expand (chartBasis hdim) (brgB g₀ x₀ (extChartAt I x₀ y))
    ((triv (I := I) x₀).continuousLinearMapAt ℝ y u) ((triv (I := I) x₀).continuousLinearMapAt ℝ y u)
  have E2 := brg_bilin_expand (chartBasis hdim) (brgB g₀ x₀ (extChartAt I x₀ y))
    ((triv (I := I) x₀).continuousLinearMapAt ℝ y v) ((triv (I := I) x₀).continuousLinearMapAt ℝ y v)
  have E3 := brg_bilin_expand (chartBasis hdim) (brgB g₀ x₀ (extChartAt I x₀ y))
    ((triv (I := I) x₀).continuousLinearMapAt ℝ y u) ((triv (I := I) x₀).continuousLinearMapAt ℝ y v)
  rw [brgB_chart g₀ x₀ hy, h1] at E1
  rw [brgB_chart g₀ x₀ hy, h2] at E2
  rw [brgB_chart g₀ x₀ hy, h3] at E3
  exact brg_alg_orth (fun k l => brgB g₀ x₀ (extChartAt I x₀ y) (chartBasis hdim k)
    (chartBasis hdim l)) _ _ (brgB_symm g₀ x₀ _ _ _) E1.symm E2.symm E3.symm i j

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] in
/-- Derivatives on the manifold in the chart at `x₀`, with the tangent-bundle trivialization. -/
theorem brg_mvfderiv_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : M → F}
    {y : M} (hy : y ∈ (extChartAt I x₀).source)
    (hgd : DifferentiableAt ℝ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y))
    (v : TangentSpace I y) :
    mvfderiv I g y v = fderiv ℝ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)
      ((triv (I := I) x₀).continuousLinearMapAt ℝ y v) := by
  have hy' : y ∈ (chartAt H x₀).source := by rwa [← extChartAt_source I]
  rw [Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.mvfderiv_eq_fderiv_chart x₀
    hy hgd v, TangentBundle.continuousLinearMapAt_trivializationAt hy']
  rfl

omit [CompleteSpace E] [T2Space M] in
/-- The second derivative along a smooth field, corrected by the covariant derivative of the field,
in the chart at `x₀`. -/
theorem brg_hess_field (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {y : M} (hy : y ∈ (extChartAt I x₀).source)
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x : M => TotalSpace.mk' E x (X x))) :
    mvfderiv I (fun y' : M => mvfderiv I f y' (X y')) y (X y) - mvfderiv I f y (cov X y (X y)) =
      ∑ i, ∑ j, ((chartBasis hdim).repr ((triv (I := I) x₀).continuousLinearMapAt ℝ y (X y)) i *
        (chartBasis hdim).repr ((triv (I := I) x₀).continuousLinearMapAt ℝ y (X y)) j) *
        (dd (dd (f ∘ (extChartAt I x₀).symm) (chartBasis hdim j)) (chartBasis hdim i)
            (extChartAt I x₀ y) -
          ∑ k, chartΓ cov hdim x₀ i j k (extChartAt I x₀ y) *
            dd (f ∘ (extChartAt I x₀).symm) (chartBasis hdim k) (extChartAt I x₀ y)) := by
  have hU : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  have hz : extChartAt I x₀ y ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hy
  have hyy : (extChartAt I x₀).symm (extChartAt I x₀ y) = y := (extChartAt I x₀).left_inv hy
  have hyd : y ∈ domain (I := I) x₀ := by simpa only [domain_eq, extChartAt_source] using hy
  have hfh : ContDiffOn ℝ ∞ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
    Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.contDiffOn_comp_extChartAt_symm
      x₀ hf
  have hfd : ∀ z' ∈ (extChartAt I x₀).target,
      DifferentiableAt ℝ (f ∘ (extChartAt I x₀).symm) z' := fun z' hz' =>
    (hfh.contDiffAt (hU.mem_nhds hz')).differentiableAt (by simp)
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (f ∘ (extChartAt I x₀).symm)) (extChartAt I x₀ y) :=
    ((hfh.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  -- the chart representative of `X`
  have hXc : ContDiffOn ℝ ∞ (coord (I := I) x₀ X ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀).target := by
    have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (coord (I := I) x₀ X) (domain (I := I) x₀) :=
      fun x hx => ((contMDiffAt_coord_iff x₀ hx).mpr (hX x)).contMDiffWithinAt
    exact (h1.comp (contMDiffOn_extChartAt_symm x₀)
      (fun z' hz' => brg_symm_mem_domain x₀ hz')).contDiffOn
  have hXd : DifferentiableAt ℝ (coord (I := I) x₀ X ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀ y) := (hXc.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hw : (triv (I := I) x₀).continuousLinearMapAt ℝ y (X y) =
      (coord (I := I) x₀ X ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y) := by
    rw [Function.comp_apply, hyy]; rfl
  -- `X (X f)` in the chart
  have hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y' : M => mvfderiv I f y' (X y')) := fun y' =>
    Submission.Obl.SphereFlow__connection_regularity.contMDiffAt_mvfderiv_apply (hf y') (hX y')
  have hgeq : (fun y' : M => mvfderiv I f y' (X y')) ∘ (extChartAt I x₀).symm
      =ᶠ[𝓝 (extChartAt I x₀ y)] fun z' => fderiv ℝ (f ∘ (extChartAt I x₀).symm) z'
        ((coord (I := I) x₀ X ∘ (extChartAt I x₀).symm) z') := by
    filter_upwards [hU.mem_nhds hz] with z' hz'
    have hy'' : (extChartAt I x₀).symm z' ∈ (extChartAt I x₀).source :=
      (extChartAt I x₀).map_target hz'
    rw [Function.comp_apply, brg_mvfderiv_chart x₀ hy''
      (by rw [(extChartAt I x₀).right_inv hz']; exact hfd z' hz'),
      (extChartAt I x₀).right_inv hz']
    rfl
  have hgd : DifferentiableAt ℝ ((fun y' : M => mvfderiv I f y' (X y')) ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀ y) :=
    ((Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.contDiffOn_comp_extChartAt_symm
      x₀ hg).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hT1 : mvfderiv I (fun y' : M => mvfderiv I f y' (X y')) y (X y) =
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x₀).symm)) (extChartAt I x₀ y)
          ((triv (I := I) x₀).continuousLinearMapAt ℝ y (X y))
          ((triv (I := I) x₀).continuousLinearMapAt ℝ y (X y)) +
        fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)
          (fderiv ℝ (coord (I := I) x₀ X ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)
            ((triv (I := I) x₀).continuousLinearMapAt ℝ y (X y))) := by
    rw [brg_mvfderiv_chart x₀ hy hgd, hgeq.fderiv_eq, fderiv_clm_apply hD2 hXd]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    rw [← hw]
    ring
  -- `df (∇_X X)` in the chart
  have hT2 : mvfderiv I f y (cov X y (X y)) =
      fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)
          (fderiv ℝ (coord (I := I) x₀ X ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)
            ((triv (I := I) x₀).continuousLinearMapAt ℝ y (X y))) +
        fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)
          (gammaInChart cov x₀ (extChartAt I x₀ y)
            ((triv (I := I) x₀).continuousLinearMapAt ℝ y (X y))
            ((triv (I := I) x₀).continuousLinearMapAt ℝ y (X y))) := by
    rw [brg_mvfderiv_chart x₀ hy (hfd _ hz),
      coord_cov cov x₀ hyd ((hX y).mdifferentiableAt (by simp)), map_add,
      brg_mvfderiv_chart x₀ hy hXd, gammaInChart_apply cov x₀ hyd]
    rfl
  rw [hT1, hT2]
  -- expand in the basis
  have hdd : ∀ i j, dd (dd (f ∘ (extChartAt I x₀).symm) (chartBasis hdim j)) (chartBasis hdim i)
      (extChartAt I x₀ y) = fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x₀).symm)) (extChartAt I x₀ y)
        (chartBasis hdim i) (chartBasis hdim j) := by
    intro i j
    show fderiv ℝ (fun z => fderiv ℝ (f ∘ (extChartAt I x₀).symm) z (chartBasis hdim j))
      (extChartAt I x₀ y) (chartBasis hdim i) = _
    rw [fderiv_clm_apply hD2 (differentiableAt_const _)]
    simp
  have hG : ∀ i j, fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)
      (gammaInChart cov x₀ (extChartAt I x₀ y) (chartBasis hdim i) (chartBasis hdim j)) =
      ∑ k, (chartBasis hdim).repr (gammaInChart cov x₀ (extChartAt I x₀ y) (chartBasis hdim i)
        (chartBasis hdim j)) k * fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)
          (chartBasis hdim k) := fun i j => brg_lin_expand _ _ _
  simp only [hdd]
  simp only [dd, brg_chartΓ_apply]
  rw [brg_bilin_expand (chartBasis hdim)
      (fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x₀).symm)) (extChartAt I x₀ y)),
    brg_bilin_expand' (chartBasis hdim) (gammaInChart cov x₀ (extChartAt I x₀ y))]
  simp only [map_sum, map_smul, smul_eq_mul, hG]
  simp only [Fin.sum_univ_two]
  ring

end Coefficients

/-! ### Smoothness of the chart operator -/

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem brg_dd_contDiffOn {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (v : E) : ContDiffOn ℝ ∞ (dd f v) U :=
  (hf.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem brg_lapOp_contDiffOn {U : Set E} (hU : IsOpen U) (b : Module.Basis (Fin 2) ℝ E)
    {P : Fin 2 → Fin 2 → E → ℝ} {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ}
    (hP : ∀ i j, ContDiffOn ℝ ∞ (P i j) U) (hΓ : ∀ i j k, ContDiffOn ℝ ∞ (Γ i j k) U)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (lapOp b P Γ f) U := by
  unfold lapOp
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  apply (hP i j).mul
  apply (brg_dd_contDiffOn hU (brg_dd_contDiffOn hU hf _) _).sub
  apply ContDiffOn.sum
  intro k _
  exact (hΓ i j k).mul (brg_dd_contDiffOn hU hf _)

theorem chart_coeffHyp (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov) (x₀ : M) :
    CoeffHyp (chartBasis hdim) (chartP g₀ hdim x₀) (chartΓ cov hdim x₀)
      (extChartAt I x₀).target := by
  exact
    { isOpen := isOpen_extChartAt_target x₀
      P_smooth := brg_chartP_contDiffOn g₀ hdim x₀ hg
      Γ_smooth := brg_chartΓ_contDiffOn hdim x₀ cov hcov
      P_symm := fun i j _ _ => by fin_cases i <;> fin_cases j <;> rfl
      Γ_symm := fun i j k _ hz => brg_chartΓ_symm hdim x₀ cov htor hz i j k
      P_pos := fun _ hz ξ hξ => brg_chartP_pos g₀ hdim x₀ hz ξ hξ
      compat := fun _ hz a i j => brg_chartP_compat g₀ hdim x₀ hg cov hmet hz a i j }

theorem chart_lap (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov) (x₀ : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {y : M} (hy : y ∈ (extChartAt I x₀).source) (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x : M => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x : M => TotalSpace.mk' E x (Y x)))
    (h1 : g₀.inner y (X y) (X y) = 1) (h2 : g₀.inner y (Y y) (Y y) = 1)
    (h3 : g₀.inner y (X y) (Y y) = 0) :
    (mvfderiv I (fun y' : M => mvfderiv I f y' (X y')) y (X y) - mvfderiv I f y (cov X y (X y)))
      + (mvfderiv I (fun y' : M => mvfderiv I f y' (Y y')) y (Y y)
        - mvfderiv I f y (cov Y y (Y y))) =
      lapOp (chartBasis hdim) (chartP g₀ hdim x₀) (chartΓ cov hdim x₀)
        (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y) := by
  rw [brg_hess_field hdim x₀ cov hf hy X hX, brg_hess_field hdim x₀ cov hf hy Y hY]
  simp only [lapOp, brg_chartP_eq_frame g₀ hdim x₀ hy (X y) (Y y) h1 h2 h3, Fin.sum_univ_two]
  ring

open Submission.Obl.constant_curvature_sphere.ChartConnection in
theorem chart_gradSq (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (x₀ : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {y : M} (hy : y ∈ (extChartAt I x₀).source) (u v : TangentSpace I y)
    (h1 : g₀.inner y u u = 1) (h2 : g₀.inner y v v = 1) (h3 : g₀.inner y u v = 0) :
    (mvfderiv I f y u) ^ 2 + (mvfderiv I f y v) ^ 2 =
      gradSq (chartBasis hdim) (chartP g₀ hdim x₀) (f ∘ (extChartAt I x₀).symm)
        (extChartAt I x₀ y) := by
  have hU : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  have hz : extChartAt I x₀ y ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hy
  have hfd : DifferentiableAt ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y) :=
    ((Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.contDiffOn_comp_extChartAt_symm
      x₀ hf).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  rw [brg_mvfderiv_chart x₀ hy hfd u, brg_mvfderiv_chart x₀ hy hfd v,
    brg_lin_expand (chartBasis hdim)
      (fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y))
      ((triv (I := I) x₀).continuousLinearMapAt ℝ y u),
    brg_lin_expand (chartBasis hdim)
      (fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y))
      ((triv (I := I) x₀).continuousLinearMapAt ℝ y v)]
  simp only [gradSq, dd, brg_chartP_eq_frame g₀ hdim x₀ hy u v h1 h2 h3, Fin.sum_univ_two]
  ring

theorem chartSol_of_solution (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov) (k : ℝ) {T : ℝ} (hT : 0 < T) {w : ℝ → M → ℝ}
    (hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p : ℝ × M | 0 < p.1 ∧ p.1 < T})
    (hpde : ∀ t : ℝ, 0 < t → t < T → ∀ (X Y : (x : M) → TangentSpace I x),
      ContMDiff I I.tangent ∞ (fun x : M => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x : M => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
        g₀.inner x (X x) (Y x) = 0 →
        HasDerivAt (fun s : ℝ => w s x) (k + Real.exp (-2 * w t x) *
          (((mvfderiv I (fun y : M => mvfderiv I (w t) y (X y)) x (X x)
              - mvfderiv I (w t) x (cov X x (X x)))
            + (mvfderiv I (fun y : M => mvfderiv I (w t) y (Y y)) x (Y x)
              - mvfderiv I (w t) x (cov Y x (Y x))))
            - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t)
    (x₀ : M) :
    ChartSol (chartBasis hdim) (chartP g₀ hdim x₀) (chartΓ cov hdim x₀)
        (fun z => gaussK g₀ hdim cov ((extChartAt I x₀).symm z)) k (extChartAt I x₀).target 0 T
        (fun t z => w t ((extChartAt I x₀).symm z)) ∧
      ContDiffOn ℝ ∞ (fun z => gaussK g₀ hdim cov ((extChartAt I x₀).symm z))
        (extChartAt I x₀).target := by
  have hU : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  have hUo : IsOpen (Ioo (0 : ℝ) T ×ˢ (extChartAt I x₀).target) := isOpen_Ioo.prod hU
  -- joint smoothness in the chart
  have hjoint : ContDiffOn ℝ ∞ (fun q : ℝ × E => w q.1 ((extChartAt I x₀).symm q.2))
      (Ioo (0 : ℝ) T ×ˢ (extChartAt I x₀).target) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ (fun q : ℝ × E => (extChartAt I x₀).symm q.2)
        (Ioo (0 : ℝ) T ×ˢ (extChartAt I x₀).target) :=
      (contMDiffOn_extChartAt_symm x₀).comp contDiff_snd.contMDiff.contMDiffOn
        (fun q hq => hq.2)
    have hφ : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × E => (q.1, (extChartAt I x₀).symm q.2))
        (Ioo (0 : ℝ) T ×ˢ (extChartAt I x₀).target) :=
      (contDiff_fst.contMDiff.contMDiffOn).prodMk h1
    exact (hs.comp hφ (fun q hq => ⟨hq.1.1, hq.1.2⟩)).contDiffOn
  -- the equation in the chart
  have hpde' : ∀ t ∈ Ioo (0 : ℝ) T, ∀ z ∈ (extChartAt I x₀).target,
      HasDerivAt (fun s => w s ((extChartAt I x₀).symm z))
        (k + Real.exp (-2 * w t ((extChartAt I x₀).symm z)) *
          (lapOp (chartBasis hdim) (chartP g₀ hdim x₀) (chartΓ cov hdim x₀)
            (fun z' => w t ((extChartAt I x₀).symm z')) z -
            gaussK g₀ hdim cov ((extChartAt I x₀).symm z))) t := by
    intro t ht z hz
    have hy : (extChartAt I x₀).symm z ∈ (extChartAt I x₀).source :=
      (extChartAt I x₀).map_target hz
    have hwt : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w t) :=
      Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.contMDiff_slice
        (S := Ioo (0 : ℝ) T) isOpen_Ioo hs ht
    let h := Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.exists_orthonormal_pair
      (I := I) g₀ hdim.ge ((extChartAt I x₀).symm z)
    obtain ⟨hX, hY, h1, h2, h3⟩ := h.choose_spec.choose_spec
    have hL := chart_lap g₀ hdim hg cov hcov htor hmet x₀ hwt hy h.choose h.choose_spec.choose
      hX hY h1 h2 h3
    rw [(extChartAt I x₀).right_inv hz] at hL
    have hd := hpde t ht.1 ht.2 h.choose h.choose_spec.choose hX hY _ h1 h2 h3
    rw [hL] at hd
    exact hd
  -- smoothness of the curvature term
  have ht₁ : T / 2 ∈ Ioo (0 : ℝ) T := ⟨by linarith, by linarith⟩
  have hsl : ContDiffOn ℝ ∞ (fun z : E => ((T / 2 : ℝ), z)) (extChartAt I x₀).target :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hdW : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun q : ℝ × E => w q.1 ((extChartAt I x₀).symm q.2))
      ((T / 2 : ℝ), z) ((1 : ℝ), (0 : E))) (extChartAt I x₀).target :=
    ((hjoint.fderiv_of_isOpen hUo (m := ∞) (by simp)).comp hsl
      (fun z hz => ⟨ht₁, hz⟩)).clm_apply contDiffOn_const
  have hf1 : ContDiffOn ℝ ∞ (fun z' => w (T / 2) ((extChartAt I x₀).symm z'))
      (extChartAt I x₀).target :=
    hjoint.comp hsl (fun z hz => ⟨ht₁, hz⟩)
  have hderiv : ∀ z ∈ (extChartAt I x₀).target,
      HasDerivAt (fun s => w s ((extChartAt I x₀).symm z))
        (fderiv ℝ (fun q : ℝ × E => w q.1 ((extChartAt I x₀).symm q.2))
          ((T / 2 : ℝ), z) ((1 : ℝ), (0 : E))) (T / 2) := by
    intro z hz
    have hWd : DifferentiableAt ℝ (fun q : ℝ × E => w q.1 ((extChartAt I x₀).symm q.2))
        ((T / 2 : ℝ), z) :=
      (hjoint.contDiffAt (hUo.mem_nhds ⟨ht₁, hz⟩)).differentiableAt (by simp)
    have hl : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : E)) (T / 2) :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    exact hWd.hasFDerivAt.comp_hasDerivAt (T / 2) hl
  have hκ : ∀ z ∈ (extChartAt I x₀).target, gaussK g₀ hdim cov ((extChartAt I x₀).symm z) =
      lapOp (chartBasis hdim) (chartP g₀ hdim x₀) (chartΓ cov hdim x₀)
          (fun z' => w (T / 2) ((extChartAt I x₀).symm z')) z -
        Real.exp (2 * w (T / 2) ((extChartAt I x₀).symm z)) *
          (fderiv ℝ (fun q : ℝ × E => w q.1 ((extChartAt I x₀).symm q.2))
            ((T / 2 : ℝ), z) ((1 : ℝ), (0 : E)) - k) := by
    intro z hz
    have he := (hderiv z hz).unique (hpde' (T / 2) ht₁ z hz)
    rw [he]
    have hexp : Real.exp (2 * w (T / 2) ((extChartAt I x₀).symm z)) *
        Real.exp (-2 * w (T / 2) ((extChartAt I x₀).symm z)) = 1 := by
      rw [← Real.exp_add]; simp
    generalize lapOp (chartBasis hdim) (chartP g₀ hdim x₀) (chartΓ cov hdim x₀)
      (fun z' => w (T / 2) ((extChartAt I x₀).symm z')) z = L
    generalize gaussK g₀ hdim cov ((extChartAt I x₀).symm z) = K
    linear_combination (L - K) * hexp
  have hκs : ContDiffOn ℝ ∞ (fun z =>
      lapOp (chartBasis hdim) (chartP g₀ hdim x₀) (chartΓ cov hdim x₀)
          (fun z' => w (T / 2) ((extChartAt I x₀).symm z')) z -
        Real.exp (2 * w (T / 2) ((extChartAt I x₀).symm z)) *
          (fderiv ℝ (fun q : ℝ × E => w q.1 ((extChartAt I x₀).symm q.2))
            ((T / 2 : ℝ), z) ((1 : ℝ), (0 : E)) - k)) (extChartAt I x₀).target := by
    have hcoef := chart_coeffHyp g₀ hdim hg cov hcov htor hmet x₀
    exact (brg_lapOp_contDiffOn hU _ hcoef.P_smooth hcoef.Γ_smooth hf1).sub
      ((contDiffOn_const.mul hf1).exp.mul (hdW.sub contDiffOn_const))
  unfold ChartSol
  exact ⟨⟨hjoint, fun t ht z hz => hpde' t ht z hz⟩, hκs.congr hκ⟩


end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
