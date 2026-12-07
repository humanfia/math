import Submission.Obl.SphereFlow__PoissonSurface__green_identity.Hessian
import Submission.Obl.SphereFlow__PoissonSurface__green_identity.Pairing
import Submission.Obl.SphereFlow__PoissonSurface__green_identity.Analysis

/-!
# The data `ρ, Q` of a chart description

For a chart `φ = extChartAt I x₀` of a measure with the chart description of the frozen
statement:

* `exists_bump_chart`: smooth functions on `M` with prescribed differential in the chart;
* `chart_Q_inv`: `Q y` is the inverse of the chart metric, `g̃_y (Q y m) v = m v`;
* `chart_Q_deriv`: the derivative of `Q`;
* `chart_rho_sq`: `ρ² c² = det_e g̃`, with `c` the measure of the parallelepiped of `e`;
* `chart_rho_deriv`: Jacobi's formula `Dρ(h) = ρ/2 · tr_g̃ (Dg̃(h))`.
-/

open Bundle Set Filter ContinuousLinearMap Module MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace Submission.Obl.SphereFlow__PoissonSurface__green_identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M]

/-- A smooth function on `M` which is a given linear form in the chart near a given point. -/
theorem exists_bump_chart (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target)
    (m : E →L[ℝ] ℝ) :
    ∃ a : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ a ∧
      (fun y' => a ((extChartAt I x₀).symm y')) =ᶠ[𝓝 y] (fun y' => m y') := by
  set p := (extChartAt I x₀).symm y with hp_def
  have hp : p ∈ (chartAt H x₀).source := chart_symm_mem_source x₀ hy
  have hS : (chartAt H x₀).source ∈ 𝓝 p := (chartAt H x₀).open_source.mem_nhds hp
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.mp hS
  refine ⟨fun z => f z * m (extChartAt I x₀ z), ?_, ?_⟩
  · apply contMDiff_of_tsupport
    intro z hz
    have hz' : z ∈ (chartAt H x₀).source := hf (tsupport_mul_subset_left hz)
    have h1 : ContMDiffAt I 𝓘(ℝ) ∞ (fun z => m (extChartAt I x₀ z)) z :=
      m.contDiff.contMDiff.contMDiffAt.comp z (contMDiffAt_extChartAt' hz')
    exact (f.contMDiff z).mul h1
  · have hc : ContinuousAt (extChartAt I x₀).symm y := continuousAt_extChartAt_symm'' hy
    have h1 : ∀ᶠ y' in 𝓝 y, f ((extChartAt I x₀).symm y') = 1 :=
      hc.eventually (f.eventuallyEq_one.mono fun z hz => by simpa using hz)
    filter_upwards [h1, (isOpen_extChartAt_target (I := I) x₀).mem_nhds hy] with y' h1' hy'
    simp only [h1', one_mul, (extChartAt I x₀).right_inv hy']

theorem fderiv_bump_chart (x₀ : M) {y : E} {a : M → ℝ} {m : E →L[ℝ] ℝ}
    (ha : (fun y' => a ((extChartAt I x₀).symm y')) =ᶠ[𝓝 y] (fun y' => m y')) :
    fderiv ℝ (fun y' => a ((extChartAt I x₀).symm y')) y = m := by
  rw [ha.fderiv_eq]
  exact m.fderiv

variable (I) in
/-- The hypothesis on `Q` in the chart description. -/
def QPair (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M)
    (Q : E → (E →L[ℝ] ℝ) →L[ℝ] E) : Prop :=
  ∀ a b P : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) a →
    ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) b → PairPred I g₀ a b P →
    ∀ x ∈ (extChartAt I x₀).source, P x =
      fderiv ℝ (fun y => b ((extChartAt I x₀).symm y)) (extChartAt I x₀ x)
        (Q (extChartAt I x₀ x) (fderiv ℝ (fun y => a ((extChartAt I x₀).symm y)) (extChartAt I x₀ x)))

theorem exists_isON_gChart (hE : finrank ℝ E = 2) (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    ∃ v w : E, IsON (gChart g₀ x₀ y) v w :=
  exists_isON hE (gChart_symm g₀ x₀ y) (gChart_pos g₀ x₀ hy)

/-- `Q` is the inverse of the chart metric. -/
theorem chart_Q_inv (hE : finrank ℝ E = 2) (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (x₀ : M) {Q : E → (E →L[ℝ] ℝ) →L[ℝ] E} (hQ : QPair I g₀ x₀ Q)
    {y : E} (hy : y ∈ (extChartAt I x₀).target) (m : E →L[ℝ] ℝ) (v : E) :
    gChart g₀ x₀ y (Q y m) v = m v := by
  obtain ⟨v₁, v₂, hv⟩ := exists_isON_gChart hE g₀ x₀ hy
  obtain ⟨a, ha, ha'⟩ := exists_bump_chart (I := I) x₀ hy m
  obtain ⟨b, hb, hb'⟩ := exists_bump_chart (I := I) x₀ hy ((gChart g₀ x₀ y).flip v)
  have hp : (extChartAt I x₀).symm y ∈ (extChartAt I x₀).source :=
    (extChartAt I x₀).map_target hy
  have hyy : extChartAt I x₀ ((extChartAt I x₀).symm y) = y := (extChartAt I x₀).right_inv hy
  have hP := hQ a b (pairFn I g₀ hE a b) ha hb (pairPred_pairFn g₀ hE a b) _ hp
  rw [hyy, fderiv_bump_chart x₀ ha', fderiv_bump_chart x₀ hb'] at hP
  have hON : IsON (E := E) (g₀.inner ((extChartAt I x₀).symm y))
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y v₁)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y v₂) := hv
  rw [(pairPred_pairFn g₀ hE a b).apply_isON hON] at hP
  have hda : DifferentiableAt ℝ (a ∘ (extChartAt I x₀).symm) y :=
    (ha'.differentiableAt_iff).mpr m.differentiableAt
  have hdb : DifferentiableAt ℝ (b ∘ (extChartAt I x₀).symm) y :=
    (hb'.differentiableAt_iff).mpr ((gChart g₀ x₀ y).flip v).differentiableAt
  rw [mvfderiv_chart_symm x₀ hy hda, mvfderiv_chart_symm x₀ hy hda,
    mvfderiv_chart_symm x₀ hy hdb, mvfderiv_chart_symm x₀ hy hdb] at hP
  have hfa : fderiv ℝ (a ∘ (extChartAt I x₀).symm) y = m := fderiv_bump_chart x₀ ha'
  have hfb : fderiv ℝ (b ∘ (extChartAt I x₀).symm) y = (gChart g₀ x₀ y).flip v :=
    fderiv_bump_chart x₀ hb'
  rw [hfa, hfb] at hP
  simp only [ContinuousLinearMap.flip_apply] at hP
  rw [← hP]
  have he := hv.expand hE (gChart_symm g₀ x₀ y) v
  conv_rhs => rw [he]
  simp only [map_add, map_smul, smul_eq_mul, gChart_symm g₀ x₀ y v₁ v, gChart_symm g₀ x₀ y v₂ v]
  ring

variable [MeasurableSpace E] [BorelSpace E]

theorem addHaar_parallelepiped_eq (e : Basis (Fin 2) ℝ E) (v : Fin 2 → E) :
    (Measure.addHaar : Measure E) (parallelepiped v) =
      (Measure.addHaar : Measure E) (parallelepiped e) * ENNReal.ofReal |e.det v| := by
  have h := Measure.addHaarMeasure_unique (Measure.addHaar : Measure E) e.parallelepiped
  rw [← Basis.addHaar_def] at h
  conv_lhs => rw [h]
  rw [Measure.smul_apply, Measure.addHaar_parallelepiped, smul_eq_mul, Basis.coe_parallelepiped]

theorem addHaar_parallelepiped_pos (e : Basis (Fin 2) ℝ E) :
    0 < ((Measure.addHaar : Measure E) (parallelepiped e)).toReal := by
  apply ENNReal.toReal_pos
  · rw [← Basis.coe_parallelepiped]
    exact (Measure.measure_pos_of_nonempty_interior _ e.parallelepiped.interior_nonempty).ne'
  · rw [← Basis.coe_parallelepiped]
    exact e.parallelepiped.isCompact.measure_lt_top.ne

/-- The Riemannian density squared is the Gram determinant. -/
theorem chart_rho_sq (hE : finrank ℝ E = 2) (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (x₀ : M) {ρ : E → ℝ} (hρpos : ∀ y ∈ (extChartAt I x₀).target, 0 < ρ y)
    (hvol : ∀ y ∈ (extChartAt I x₀).target, ∀ v w : E,
      gChart g₀ x₀ y v v = 1 → gChart g₀ x₀ y w w = 1 → gChart g₀ x₀ y v w = 0 →
      ENNReal.ofReal (ρ y) * (Measure.addHaar : Measure E) (parallelepiped ![v, w]) = 1)
    (e : Basis (Fin 2) ℝ E) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    ρ y ^ 2 * ((Measure.addHaar : Measure E) (parallelepiped e)).toReal ^ 2 =
      detB (gChart g₀ x₀ y) e := by
  obtain ⟨v₁, v₂, hv⟩ := exists_isON_gChart hE g₀ x₀ hy
  have h := hvol y hy v₁ v₂ hv.1 hv.2.1 hv.2.2
  rw [addHaar_parallelepiped_eq e] at h
  set c := (Measure.addHaar : Measure E) (parallelepiped e) with hc_def
  have hc : c ≠ ⊤ := by
    rw [hc_def, ← Basis.coe_parallelepiped]; exact e.parallelepiped.isCompact.measure_lt_top.ne
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hρpos y hy).le,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_one] at h'
  have hd := hv.det_sq (gChart_symm g₀ x₀ y) e
  unfold detB
  have habs : |e.det ![v₁, v₂]| ^ 2 = (e.det ![v₁, v₂]) ^ 2 := sq_abs _
  calc ρ y ^ 2 * c.toReal ^ 2
      = ρ y ^ 2 * c.toReal ^ 2 * ((e.det ![v₁, v₂]) ^ 2 *
          (gChart g₀ x₀ y (e 0) (e 0) * gChart g₀ x₀ y (e 1) (e 1) -
            gChart g₀ x₀ y (e 0) (e 1) * gChart g₀ x₀ y (e 1) (e 0))) := by rw [hd, mul_one]
    _ = (ρ y * (c.toReal * |e.det ![v₁, v₂]|)) ^ 2 *
          (gChart g₀ x₀ y (e 0) (e 0) * gChart g₀ x₀ y (e 1) (e 1) -
            gChart g₀ x₀ y (e 0) (e 1) * gChart g₀ x₀ y (e 1) (e 0)) := by rw [← habs]; ring
    _ = _ := by rw [h']; ring

end Submission.Obl.SphereFlow__PoissonSurface__green_identity
