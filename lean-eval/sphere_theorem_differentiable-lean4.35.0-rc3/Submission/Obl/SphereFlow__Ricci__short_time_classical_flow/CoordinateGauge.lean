import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Naturality
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Bridge

/-! The intrinsic gauge term in arbitrary smooth coordinates. -/

open Bundle Set Filter VectorField
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- Coordinate expression of a smooth vector field in the chart based at x₀. -/
noncomputable def chartVector (x₀ : M) (W : (x : M) → TangentSpace I x) (z : E) : E :=
  (trivializationAt E (TangentSpace I) x₀
    ⟨(extChartAt I x₀).symm z, W ((extChartAt I x₀).symm z)⟩).2

noncomputable def chartVectorField (x₀ : M) (W : (x : M) → TangentSpace I x) :
    (z : E) → TangentSpace 𝓘(ℝ, E) z := fun z => chartVector (E := E) (I := I) x₀ W z

lemma chartVector_chart {x₀ y : M} (hy : y ∈ (chartAt H x₀).source)
    (W : (x : M) → TangentSpace I x) :
    chartVector x₀ W (extChartAt I x₀ y) = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y (W y) := by
  have hy' : y ∈ (extChartAt I x₀).source := by simpa using hy
  unfold chartVector
  rw [(extChartAt I x₀).left_inv hy',
    ← TangentBundle.continuousLinearMapAt_trivializationAt hy]
  exact (Trivialization.continuousLinearMapAt_apply_of_mem ℝ (trivializationAt E (TangentSpace I) x₀)
    (mem_baseSet_of_mem_chart hy) (W y)).symm

lemma chartVector_contDiffAt (x₀ : M) (W : Fields I M) {z : E}
    (hz : z ∈ (extChartAt I x₀).target) : ContDiffAt ℝ ∞ (chartVector x₀ W) z := by
  have hy : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa using (extChartAt I x₀).map_target hz
  have hw := ((trivializationAt E (TangentSpace I) x₀).contMDiffAt_section_iff
    (mem_baseSet_of_mem_chart hy)).mp W.contMDiff.contMDiffAt
  have hψ : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x₀).symm z :=
    (contMDiffWithinAt_extChartAt_symm_target x₀ hz).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)
  exact contMDiffAt_iff_contDiffAt.mp (hw.comp z hψ)

lemma chart_inverse_derivative {x₀ y : M} (hy : y ∈ (chartAt H x₀).source) (v : E) :
    (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y).inverse v = frameMap I x₀ y v :=
  crl_mpullback_const hy v

lemma frame_chartVector {x₀ y : M} (hy : y ∈ (chartAt H x₀).source)
    (W : (x : M) → TangentSpace I x) :
    frameMap I x₀ y (chartVector x₀ W (extChartAt I x₀ y)) = W y := by
  have hy' : y ∈ (extChartAt I x₀).source := by simpa using hy
  rw [← chart_inverse_derivative hy, chartVector_chart hy]
  exact (isInvertible_mfderiv_extChartAt hy').inverse_apply_self _

lemma mpullback_chartVector {x₀ y : M} (hy : y ∈ (chartAt H x₀).source)
    (W : (x : M) → TangentSpace I x) :
    mpullback I 𝓘(ℝ, E) (extChartAt I x₀) (chartVectorField x₀ W) y = W y := by
  rw [mpullback_apply]
  change (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y).inverse
    (chartVector (E := E) (I := I) x₀ W (extChartAt I x₀ y)) = _
  rw [chart_inverse_derivative (I := I) hy]
  exact frame_chartVector hy W

/-- The bracket with a constant coordinate field is minus the spatial derivative. -/
lemma bracket_coordinate_field (x₀ : M) (W X : Fields I M) {y : M}
    (hy : y ∈ (chartAt H x₀).source) (u : E)
    (hX : ∀ᶠ q in 𝓝 y, X q = frameMap I x₀ q u) :
    mlieBracket I W X y =
      -frameMap I x₀ y (fderiv ℝ (chartVector x₀ W) (extChartAt I x₀ y) u) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hz : extChartAt I x₀ y ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by simpa using hy)
  have hW' : W =ᶠ[𝓝 y] mpullback I 𝓘(ℝ, E) (extChartAt I x₀) (chartVectorField x₀ W) := by
    filter_upwards [(chartAt H x₀).open_source.mem_nhds hy] with q hq
    exact (mpullback_chartVector hq W).symm
  have hX' : X =ᶠ[𝓝 y] mpullback I 𝓘(ℝ, E) (extChartAt I x₀) (crlConst u) := by
    filter_upwards [hX, (chartAt H x₀).open_source.mem_nhds hy] with q hXq hq
    rw [hXq, crl_mpullback_const hq]
  rw [hW'.mlieBracket_vectorField_eq hX']
  have hw : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun z => TotalSpace.mk' E z (chartVectorField x₀ W z)) (extChartAt I x₀ y) :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).mpr
      ((chartVector_contDiffAt x₀ W hz).of_le (by simp))).mdifferentiableAt one_ne_zero
  have hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun z => TotalSpace.mk' E z (crlConst u z)) (extChartAt I x₀ y) :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).mpr contDiffAt_const).mdifferentiableAt
      one_ne_zero
  rw [← mpullback_mlieBracket hw hu (contMDiffAt_extChartAt' (n := 2) hy) (by simp),
    mpullback_apply, ← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  change (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y).inverse
    (fderivWithin ℝ (fun _ : E => u) univ (extChartAt I x₀ y) (chartVector x₀ W (extChartAt I x₀ y)) -
      fderivWithin ℝ (chartVector x₀ W) univ (extChartAt I x₀ y) u) = _
  simp only [fderivWithin_univ, fderiv_const_apply, zero_apply,
    zero_sub, map_neg, chart_inverse_derivative hy]

/-- Metric compatibility and torsion identify the intrinsic gauge with a Lie derivative. -/
lemma gaugeTerm_lie (g : RiemannianMetric (TangentSpace I : M → Type _))
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (hG : GeometryWitness g c R) (W X : Fields I M) (y : M) :
    gaugeTerm g c W y (X y) =
      mvfderiv I (fun q => g.inner q (X q) (X q)) y (W y) -
        2 * g.inner y (mlieBracket I W X y) (X y) := by
  have hm := hG.2.2.1 X X X.contMDiff X.contMDiff y (W y)
  have ht : c X y (W y) - c W y (X y) = mlieBracket I W X y :=
    (c.torsion_eq_zero_iff.mp hG.2.1) W.mdifferentiableAt X.mdifferentiableAt
  change mvfderiv I (fun q => g.inner q (X q) (X q)) y (W y) =
    g.inner y (c X y (W y)) (X y) + g.inner y (X y) (c X y (W y)) at hm
  rw [g.symm y (X y)] at hm
  rw [← ht, map_sub, sub_apply]
  unfold gaugeTerm
  linarith

/-- Coordinate formula for the gauge term, valid at every point of a chart. -/
theorem gaugeTerm_coordinate (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : SmoothMetric g)
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (hG : GeometryWitness g c R) (W : Fields I M) (x₀ : M) {y : M}
    (hy : y ∈ (chartAt H x₀).source) (u : E) :
    gaugeTerm g c W y (frameMap I x₀ y u) =
      fderiv ℝ (fun z => coordMetric1 g x₀ z u u) (extChartAt I x₀ y)
        (chartVector x₀ W (extChartAt I x₀ y)) +
      2 * coordMetric1 g x₀ (extChartAt I x₀ y)
        (fderiv ℝ (chartVector x₀ W) (extChartAt I x₀ y) u) u := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  have hy' : y ∈ (extChartAt I x₀).source := by simpa using hy
  have hz : extChartAt I x₀ y ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hy'
  obtain ⟨X₀, hX₀, hXe⟩ := crl_exists_field (I := I) x₀ y hy u
  let X : Fields I M := ⟨X₀, hX₀⟩
  have hX : ∀ᶠ q in 𝓝 y, X q = frameMap I x₀ q u := hXe
  have hx : X y = frameMap I x₀ y u := hX.self_of_nhds
  have hs : DifferentiableAt ℝ (fun z => coordMetric1 g x₀ z u u) (extChartAt I x₀ y) :=
    (crlG_contDiffAt (I := I) x₀ u u hz).differentiableAt (by simp)
  have hp : (fun q => g.inner q (X q) (X q)) =ᶠ[𝓝 y]
      (fun z => coordMetric1 g x₀ z u u) ∘ extChartAt I x₀ := by
    filter_upwards [hX, (chartAt H x₀).open_source.mem_nhds hy] with q hXq hq
    simp only [Function.comp_apply, coordMetric1]
    rw [(extChartAt I x₀).left_inv (by simpa using hq), hXq]
  have hd := crl_mvfderiv_frame hy hs hp (chartVector x₀ W (extChartAt I x₀ y))
  rw [frame_chartVector hy W] at hd
  have hc (v w : E) : coordMetric1 g x₀ (extChartAt I x₀ y) v w =
      g.inner y (frameMap I x₀ y v) (frameMap I x₀ y w) := by
    unfold coordMetric1
    rw [(extChartAt I x₀).left_inv hy']
  rw [← hx, gaugeTerm_lie g hG W X y, hd, bracket_coordinate_field x₀ W X hy u hX]
  rw [hc]
  simp only [map_neg, neg_apply, hx]
  ring

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
