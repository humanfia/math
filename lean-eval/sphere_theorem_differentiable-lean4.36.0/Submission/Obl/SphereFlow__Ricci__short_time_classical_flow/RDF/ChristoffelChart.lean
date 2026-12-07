import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF.Bridge
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF.Christoffel

/-!
# The DeTurck vector under chart transitions

For two charts (at `x₀` and `x₁`) and the transition map
`Φ = chartTransition I x₀ x₁ = extChartAt I x₁ ∘ (extChartAt I x₀).symm` (smooth on the open set
`isOpen_transDomain`):

* `frameMap_chartTransition`: the coordinate frames are related by `DΦ`:
  `frameMap I x₁ q (DΦ u) = frameMap I x₀ q u`; hence `DΦ` is injective and its matrix
  `transA` in the basis `b` is invertible (`transA_det_ne_zero`);
* `coordMetric1_chartTransition`: `G₀(z)(u, v) = G₁(Φ z)(DΦ u, DΦ v)`;
* `metJ0_chartTransition`, `metJ1_chartTransition`: the coordinate 1-jet of the metric in the
  chart at `x₀` is the pull-back `pull0`, `pull1` of the one in the chart at `x₁` by `DΦ`
  (`transA`) and `D²Φ` (`transS`, symmetric);
* `deTVec b h g₀ x₀ z = Σ_k deT(…) k • b k`, the DeTurck vector of `h` relative to `g₀` computed in
  the chart at `x₀`;
* `fderiv_chartTransition_deTVec`: `DΦ(z) (deTVec x₀ z) = deTVec x₁ (Φ z)` (via `deT_pull`), and
  `frameMap_deTVec`: the vector `frameMap I x q (deTVec x (extChartAt I x q))` does not depend on
  the chart.
-/


open Bundle Set Filter
open scoped Manifold ContDiff Topology BigOperators

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative along a line is the directional derivative. -/
lemma hasDerivAt_line {f : E → F} {z : E} (v : E) (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun τ : ℝ => f (z + τ • v)) (fderiv ℝ f z v) 0 := by
  have hγ : HasDerivAt (fun τ : ℝ => z + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)

end Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] {d : ℕ}

variable (I) in
/-- The transition map from the chart at `x₀` to the chart at `x₁`. -/
noncomputable def chartTransition (x₀ x₁ : M) : E → E :=
  extChartAt I x₁ ∘ (extChartAt I x₀).symm

lemma chartTransition_contDiffAt {x₀ x₁ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (hz₁ : (extChartAt I x₀).symm z ∈ (chartAt H x₁).source) :
    ContDiffAt ℝ ∞ (chartTransition I x₀ x₁) z := by
  have hψ : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x₀).symm z :=
    (contMDiffWithinAt_extChartAt_symm_target x₀ hz).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)
  exact contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' hz₁).comp z hψ)

lemma isOpen_transDomain (x₀ x₁ : M) :
    IsOpen ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (chartAt H x₁).source) :=
  (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
    (chartAt H x₁).open_source

lemma chartTransition_apply {x₀ x₁ q : M} (hq₀ : q ∈ (chartAt H x₀).source) :
    chartTransition I x₀ x₁ (extChartAt I x₀ q) = extChartAt I x₁ q := by
  simp only [chartTransition, Function.comp_apply]
  rw [(extChartAt I x₀).left_inv (by simpa using hq₀)]

lemma chartTransition_mem_target {x₀ x₁ : M} {z : E}
    (hz₁ : (extChartAt I x₀).symm z ∈ (chartAt H x₁).source) :
    chartTransition I x₀ x₁ z ∈ (extChartAt I x₁).target :=
  (extChartAt I x₁).map_source (by simpa using hz₁)

/-- The coordinate frames of two charts are related by the derivative of the transition map. -/
lemma frameMap_chartTransition {x₀ x₁ q : M} (hq₀ : q ∈ (chartAt H x₀).source)
    (hq₁ : q ∈ (chartAt H x₁).source) (u : E) :
    frameMap I x₁ q (fderiv ℝ (chartTransition I x₀ x₁) (extChartAt I x₀ q) u) =
      frameMap I x₀ q u := by
  have hq₀' : q ∈ (extChartAt I x₀).source := by simpa using hq₀
  have hz : extChartAt I x₀ q ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hq₀'
  have hz₁ : (extChartAt I x₀).symm (extChartAt I x₀ q) ∈ (chartAt H x₁).source := by
    rwa [(extChartAt I x₀).left_inv hq₀']
  have hΦ := chartTransition_contDiffAt hz hz₁
  have hev : (extChartAt I x₁ : M → E) =ᶠ[𝓝 q] chartTransition I x₀ x₁ ∘ extChartAt I x₀ := by
    filter_upwards [(chartAt H x₀).open_source.mem_nhds hq₀] with q' hq'
    simp only [chartTransition, Function.comp_apply]
    rw [(extChartAt I x₀).left_inv (by simpa using hq')]
  have h1 : mfderiv I 𝓘(ℝ, E) (extChartAt I x₁) q (frameMap I x₀ q u) =
      fderiv ℝ (chartTransition I x₀ x₁) (extChartAt I x₀ q) u := by
    have hc := mfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) (x := q)
      (hΦ.differentiableAt (by simp)).mdifferentiableAt (mdifferentiableAt_extChartAt hq₀)
      (frameMap I x₀ q u)
    rw [crl_mfderiv_frame hq₀ u, mfderiv_eq_fderiv] at hc
    rw [hev.mfderiv_eq]
    exact hc
  calc frameMap I x₁ q (fderiv ℝ (chartTransition I x₀ x₁) (extChartAt I x₀ q) u)
      = frameMap I x₁ q (mfderiv I 𝓘(ℝ, E) (extChartAt I x₁) q (frameMap I x₀ q u)) := by
        rw [h1]
    _ = (mfderiv I 𝓘(ℝ, E) (extChartAt I x₁) q).inverse
          (mfderiv I 𝓘(ℝ, E) (extChartAt I x₁) q (frameMap I x₀ q u)) :=
        (chart_inverse_derivative hq₁ _).symm
    _ = frameMap I x₀ q u :=
        (isInvertible_mfderiv_extChartAt (by simpa using hq₁)).inverse_apply_self _

lemma fderiv_chartTransition_injective {x₀ x₁ q : M} (hq₀ : q ∈ (chartAt H x₀).source)
    (hq₁ : q ∈ (chartAt H x₁).source) :
    Function.Injective (fderiv ℝ (chartTransition I x₀ x₁) (extChartAt I x₀ q)) := by
  intro u v huv
  have h1 := congrArg (frameMap I x₁ q) huv
  rw [frameMap_chartTransition hq₀ hq₁, frameMap_chartTransition hq₀ hq₁] at h1
  have h2 := congrArg (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) q) h1
  rwa [crl_mfderiv_frame hq₀, crl_mfderiv_frame hq₀] at h2

/-- **The metric coefficients in two charts.** -/
lemma coordMetric1_chartTransition (h : RiemannianMetric (TangentSpace I : M → Type _))
    {x₀ x₁ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (hz₁ : (extChartAt I x₀).symm z ∈ (chartAt H x₁).source) (u v : E) :
    coordMetric1 h x₀ z u v = coordMetric1 h x₁ (chartTransition I x₀ x₁ z)
      (fderiv ℝ (chartTransition I x₀ x₁) z u) (fderiv ℝ (chartTransition I x₀ x₁) z v) := by
  set q := (extChartAt I x₀).symm z with hqdef
  have hq₀ : q ∈ (chartAt H x₀).source := by
    have h0 := (extChartAt I x₀).map_target hz
    rw [extChartAt_source] at h0
    exact h0
  have hzq : extChartAt I x₀ q = z := (extChartAt I x₀).right_inv hz
  have hq₁' : q ∈ (extChartAt I x₁).source := by simpa using hz₁
  have hback : (extChartAt I x₁).symm (chartTransition I x₀ x₁ z) = q :=
    (extChartAt I x₁).left_inv hq₁'
  have hf := frameMap_chartTransition (I := I) hq₀ hz₁
  rw [hzq] at hf
  unfold coordMetric1
  rw [hback, hf u, hf v]

variable (b : Module.Basis (Fin d) ℝ E)

variable (I) in
/-- The matrix of `DΦ(z)` in the basis `b`, `Φ` the transition map. -/
noncomputable def transA (x₀ x₁ : M) (z : E) : Fin d → Fin d → ℝ :=
  fun m i => b.repr (fderiv ℝ (chartTransition I x₀ x₁) z (b i)) m

variable (I) in
/-- The components of `D²Φ(z)(b_c, b_i)` in the basis `b`. -/
noncomputable def transS (x₀ x₁ : M) (z : E) : Fin d → Fin d → Fin d → ℝ :=
  fun m c i => b.repr (fderiv ℝ (fderiv ℝ (chartTransition I x₀ x₁)) z (b c) (b i)) m

lemma fderiv_chartTransition_sum (x₀ x₁ : M) (z : E) (w : Fin d → ℝ) :
    fderiv ℝ (chartTransition I x₀ x₁) z (∑ k, w k • b k) =
      ∑ m, (∑ k, transA I b x₀ x₁ z m k * w k) • b m := by
  have e : ∀ k, fderiv ℝ (chartTransition I x₀ x₁) z (b k) =
      ∑ m, transA I b x₀ x₁ z m k • b m := fun k => (b.sum_repr _).symm
  simp only [map_sum, map_smul, e, Finset.smul_sum, smul_smul, Finset.sum_smul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl
    fun k _ => ?_)
  rw [mul_comm]

lemma transA_det_ne_zero {x₀ x₁ q : M} (hq₀ : q ∈ (chartAt H x₀).source)
    (hq₁ : q ∈ (chartAt H x₁).source) :
    (Matrix.of (transA I b x₀ x₁ (extChartAt I x₀ q))).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 : fderiv ℝ (chartTransition I x₀ x₁) (extChartAt I x₀ q) (∑ k, v k • b k) = 0 := by
    rw [fderiv_chartTransition_sum]
    have hm : ∀ m, ∑ k, transA I b x₀ x₁ (extChartAt I x₀ q) m k * v k = 0 := fun m => by
      have := congrFun hAv m
      simpa [Matrix.mulVec, dotProduct] using this
    simp only [hm, zero_smul, Finset.sum_const_zero]
  have h2 : (∑ k, v k • b k) = 0 :=
    fderiv_chartTransition_injective hq₀ hq₁ (by rw [h1, map_zero])
  exact hv (funext (Fintype.linearIndependent_iff.mp b.linearIndependent v h2))

lemma transS_symm {x₀ x₁ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (hz₁ : (extChartAt I x₀).symm z ∈ (chartAt H x₁).source) (m c i : Fin d) :
    transS I b x₀ x₁ z m c i = transS I b x₀ x₁ z m i c := by
  simp only [transS]
  rw [(chartTransition_contDiffAt hz hz₁).isSymmSndFDerivAt (by simp) (b c) (b i)]

/-- The metric coefficients in the chart at `x₀` are the pull-back of those in the chart at
`x₁`. -/
lemma metJ0_chartTransition (h : RiemannianMetric (TangentSpace I : M → Type _))
    {x₀ x₁ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (hz₁ : (extChartAt I x₀).symm z ∈ (chartAt H x₁).source) :
    metJ0 b h x₀ z = pull0 (transA I b x₀ x₁ z) (metJ0 b h x₁ (chartTransition I x₀ x₁ z)) := by
  funext i j
  simp only [metJ0, pull0]
  rw [coordMetric1_chartTransition h hz hz₁,
    ← b.sum_repr (fderiv ℝ (chartTransition I x₀ x₁) z (b i)),
    ← b.sum_repr (fderiv ℝ (chartTransition I x₀ x₁) z (b j)), coordMetric1_sum]
  rfl

lemma transA_differentiableAt {x₀ x₁ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (hz₁ : (extChartAt I x₀).symm z ∈ (chartAt H x₁).source) (p i : Fin d) :
    DifferentiableAt ℝ (fun z' => transA I b x₀ x₁ z' p i) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ (chartTransition I x₀ x₁)) z :=
    ((chartTransition_contDiffAt hz hz₁).fderiv_right (m := 1) (by simp)).differentiableAt
      one_ne_zero
  exact (LinearMap.toContinuousLinearMap (b.coord p)).differentiableAt.comp z
    (hD.clm_apply (differentiableAt_const (b i)))

lemma transA_hasDerivAt {x₀ x₁ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (hz₁ : (extChartAt I x₀).symm z ∈ (chartAt H x₁).source) (c p i : Fin d) :
    HasDerivAt (fun τ : ℝ => transA I b x₀ x₁ (z + τ • b c) p i)
      (transS I b x₀ x₁ z p c i) 0 := by
  have hD : DifferentiableAt ℝ (fderiv ℝ (chartTransition I x₀ x₁)) z :=
    ((chartTransition_contDiffAt hz hz₁).fderiv_right (m := 1) (by simp)).differentiableAt
      one_ne_zero
  have h1 := (hasDerivAt_line (b c) hD).clm_apply (hasDerivAt_const (0 : ℝ) (b i))
  have h2 := (LinearMap.toContinuousLinearMap (b.coord p)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h1
  rw [map_zero, add_zero] at h2
  exact h2

/-- The first derivatives of the metric coefficients in two charts (chain and product rule). -/
lemma metJ1_chartTransition (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : SmoothMetric h) {x₀ x₁ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (hz₁ : (extChartAt I x₀).symm z ∈ (chartAt H x₁).source) :
    metJ1 b h x₀ z = pull1 (transA I b x₀ x₁ z) (transS I b x₀ x₁ z)
      (metJ0 b h x₁ (chartTransition I x₀ x₁ z)) (metJ1 b h x₁ (chartTransition I x₀ x₁ z)) := by
  funext c i j
  have hΦ := chartTransition_contDiffAt hz hz₁
  have hΦd : DifferentiableAt ℝ (chartTransition I x₀ x₁) z := hΦ.differentiableAt (by simp)
  have hΦz := chartTransition_mem_target (I := I) hz₁
  have hG : ∀ p q, HasDerivAt
      (fun τ : ℝ => metJ0 b h x₁ (chartTransition I x₀ x₁ (z + τ • b c)) p q)
      (∑ r, transA I b x₀ x₁ z r c * metJ1 b h x₁ (chartTransition I x₀ x₁ z) r p q) 0 := by
    intro p q
    have hg := coordMetric1_differentiableAt h hh x₁ (b p) (b q) hΦz
    have h3 := hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line (b c) hΦd) (by simp)
    have e : fderiv ℝ (fun z' => coordMetric1 h x₁ z' (b p) (b q)) (chartTransition I x₀ x₁ z)
        (fderiv ℝ (chartTransition I x₀ x₁) z (b c)) =
        ∑ r, transA I b x₀ x₁ z r c * metJ1 b h x₁ (chartTransition I x₀ x₁ z) r p q := by
      conv_lhs => rw [← b.sum_repr (fderiv ℝ (chartTransition I x₀ x₁) z (b c))]
      simp only [map_sum, map_smul, smul_eq_mul]
      rfl
    rw [e] at h3
    exact h3
  have hGd : ∀ p q, DifferentiableAt ℝ
      (fun z' => metJ0 b h x₁ (chartTransition I x₀ x₁ z') p q) z := fun p q =>
    (coordMetric1_differentiableAt h hh x₁ (b p) (b q) hΦz).comp z hΦd
  have hev : (fun z' => coordMetric1 h x₀ z' (b i) (b j)) =ᶠ[𝓝 z] fun z' =>
      ∑ p, ∑ q, transA I b x₀ x₁ z' p i * transA I b x₀ x₁ z' q j *
        metJ0 b h x₁ (chartTransition I x₀ x₁ z') p q := by
    filter_upwards [(isOpen_transDomain (I := I) x₀ x₁).mem_nhds ⟨hz, hz₁⟩] with z' hz'
    exact congrFun (congrFun (metJ0_chartTransition b h hz'.1 hz'.2) i) j
  have hFd : DifferentiableAt ℝ (fun z' => ∑ p, ∑ q, transA I b x₀ x₁ z' p i *
      transA I b x₀ x₁ z' q j * metJ0 b h x₁ (chartTransition I x₀ x₁ z') p q) z :=
    DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
      ((transA_differentiableAt b hz hz₁ p i).mul (transA_differentiableAt b hz hz₁ q j)).mul
        (hGd p q)
  show fderiv ℝ (fun z' => coordMetric1 h x₀ z' (b i) (b j)) z (b c) = _
  rw [hev.fderiv_eq]
  have h1 := hasDerivAt_line (b c) hFd
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun p _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun q _ =>
      ((transA_hasDerivAt b hz hz₁ c p i).mul (transA_hasDerivAt b hz hz₁ c q j)).mul (hG p q)
  simp only [Pi.mul_apply, zero_smul, add_zero] at h2
  exact h1.unique h2

/-- The DeTurck vector of `h` relative to `g₀`, computed in the chart at `x₀`, in the basis `b`. -/
noncomputable def deTVec (h g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M)
    (z : E) : E :=
  ∑ k, deT (inv (metJ0 b h x₀ z)) (metJ1 b h x₀ z) (inv (metJ0 b g₀ x₀ z)) (metJ1 b g₀ x₀ z) k •
    b k

/-- **The DeTurck vector transforms as a vector field** under a chart transition. -/
theorem fderiv_chartTransition_deTVec (h g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : SmoothMetric h) (hg₀ : SmoothMetric g₀) {x₀ x₁ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hz₁ : (extChartAt I x₀).symm z ∈ (chartAt H x₁).source) :
    fderiv ℝ (chartTransition I x₀ x₁) z (deTVec b h g₀ x₀ z) =
      deTVec b h g₀ x₁ (chartTransition I x₀ x₁ z) := by
  have hq₀ : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa using (extChartAt I x₀).map_target hz
  have hzq : extChartAt I x₀ ((extChartAt I x₀).symm z) = z := (extChartAt I x₀).right_inv hz
  have ha : (Matrix.of (transA I b x₀ x₁ z)).det ≠ 0 := by
    have := transA_det_ne_zero (I := I) b hq₀ hz₁
    rwa [hzq] at this
  have hΦz := chartTransition_mem_target (I := I) hz₁
  unfold deTVec
  rw [fderiv_chartTransition_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [metJ0_chartTransition b h hz hz₁, metJ1_chartTransition b h hh hz hz₁,
    metJ0_chartTransition b g₀ hz hz₁, metJ1_chartTransition b g₀ hg₀ hz hz₁]
  exact deT_pull _ _ _ _ _ _ ha (transS_symm b hz hz₁) (metJ0_symm b h x₁ _)
    (metJ0_det_ne_zero b h x₁ hΦz) (metJ0_symm b g₀ x₁ _) (metJ0_det_ne_zero b g₀ x₁ hΦz) m

/-- **Chart independence of the DeTurck vector field.** -/
theorem frameMap_deTVec (h g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : SmoothMetric h) (hg₀ : SmoothMetric g₀) {x₀ x₁ q : M}
    (hq₀ : q ∈ (chartAt H x₀).source) (hq₁ : q ∈ (chartAt H x₁).source) :
    frameMap I x₀ q (deTVec b h g₀ x₀ (extChartAt I x₀ q)) =
      frameMap I x₁ q (deTVec b h g₀ x₁ (extChartAt I x₁ q)) := by
  have hq₀' : q ∈ (extChartAt I x₀).source := by simpa using hq₀
  have hz : extChartAt I x₀ q ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hq₀'
  have hz₁ : (extChartAt I x₀).symm (extChartAt I x₀ q) ∈ (chartAt H x₁).source := by
    rwa [(extChartAt I x₀).left_inv hq₀']
  rw [← frameMap_chartTransition hq₀ hq₁, fderiv_chartTransition_deTVec b h g₀ hh hg₀ hz hz₁,
    chartTransition_apply hq₀]

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF
