import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ChartTransition

/-!
# Node curves and endpoint corrections of a chainwise variation

At a node of a chart chain the variation passes through the node curve `u ↦ φ_q⁻¹(c₀ + u a)`
written in the chart at `q` (`c₀` the node in that chart, `a` the variation vector there). Seen
in the chart at `p` (transition `ψ = φ_p ∘ φ_q⁻¹`), its deviation from the affine curve is
`transitionCorrection ψ c₀ a u = ψ (c₀ + u a) - ψ c₀ - u Dψ(c₀) a`: it vanishes to first order
at `u = 0`, its second derivative there is `D²ψ (a, a)`, and the second variation's boundary
values computed in the two charts agree (`node_boundary_value_match`).
Myers backup inside o083.
-/

set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace ParallelTransport

open Set Filter Bundle Manifold ChartMetric
open scoped Topology ContDiff Manifold

section Correction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The deviation of `u ↦ ψ (c₀ + u a)` from its tangent line at `u = 0`. -/
noncomputable def transitionCorrection (ψ : E → E) (c₀ a : E) (u : ℝ) : E :=
  ψ (c₀ + u • a) - ψ c₀ - u • fderiv ℝ ψ c₀ a

theorem transitionCorrection_zero (ψ : E → E) (c₀ a : E) :
    transitionCorrection ψ c₀ a 0 = 0 := by
  simp [transitionCorrection]

/-- First derivative of the correction. -/
theorem hasDerivAt_transitionCorrection {ψ : E → E} {c₀ a : E} {u : ℝ}
    (hψ : DifferentiableAt ℝ ψ (c₀ + u • a)) :
    HasDerivAt (transitionCorrection ψ c₀ a)
      (fderiv ℝ ψ (c₀ + u • a) a - fderiv ℝ ψ c₀ a) u := by
  have hline : HasDerivAt (fun v : ℝ => c₀ + v • a) a u := by
    simpa using ((hasDerivAt_id u).smul_const a).const_add c₀
  have h1 : HasDerivAt (fun v : ℝ => ψ (c₀ + v • a)) (fderiv ℝ ψ (c₀ + u • a) a) u :=
    hψ.hasFDerivAt.comp_hasDerivAt u hline
  have h2 : HasDerivAt (fun v : ℝ => v • fderiv ℝ ψ c₀ a) (fderiv ℝ ψ c₀ a) u := by
    simpa using (hasDerivAt_id u).smul_const (fderiv ℝ ψ c₀ a)
  have := (h1.sub_const (ψ c₀)).sub h2
  exact this

/-- The derivative of the correction vanishes at `u = 0`. -/
theorem deriv_transitionCorrection_zero {ψ : E → E} {c₀ a : E}
    (hψ : DifferentiableAt ℝ ψ c₀) :
    HasDerivAt (transitionCorrection ψ c₀ a) 0 0 := by
  have := hasDerivAt_transitionCorrection (a := a) (u := 0) (by simpa using hψ)
  simpa using this

/-- Second derivative of the correction. -/
theorem hasDerivAt_deriv_transitionCorrection {ψ : E → E} {c₀ a : E} {u : ℝ}
    (hψ : DifferentiableAt ℝ (fderiv ℝ ψ) (c₀ + u • a)) :
    HasDerivAt (fun v : ℝ => fderiv ℝ ψ (c₀ + v • a) a - fderiv ℝ ψ c₀ a)
      (fderiv ℝ (fderiv ℝ ψ) (c₀ + u • a) a a) u := by
  have hline : HasDerivAt (fun v : ℝ => c₀ + v • a) a u := by
    simpa using ((hasDerivAt_id u).smul_const a).const_add c₀
  have h1 : HasDerivAt (fun v : ℝ => fderiv ℝ ψ (c₀ + v • a))
      (fderiv ℝ (fderiv ℝ ψ) (c₀ + u • a) a) u :=
    hψ.hasFDerivAt.comp_hasDerivAt u hline
  have := (h1.clm_apply (hasDerivAt_const u a)).sub_const (fderiv ℝ ψ c₀ a)
  simpa using this

end Correction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The node curve through `φ_q⁻¹ c₀` with chart velocity `a`, in the chart at `q`. -/
noncomputable def nodeCurve (q : M) (c₀ a : E) (u : ℝ) : M :=
  (extChartAt I q).symm (c₀ + u • a)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- In its own chart the node curve is the affine curve, as long as it stays in the target. -/
theorem extChartAt_nodeCurve {q : M} {c₀ a : E} {u : ℝ}
    (hu : c₀ + u • a ∈ (extChartAt I q).target) :
    extChartAt I q (nodeCurve (I := I) q c₀ a u) = c₀ + u • a :=
  (extChartAt I q).right_inv hu

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The affine curve stays in the (open) chart target for small `u`. -/
theorem eventually_mem_target {q : M} {c₀ : E} (hc₀ : c₀ ∈ (extChartAt I q).target) (a : E) :
    ∀ᶠ u in 𝓝 (0 : ℝ), c₀ + u • a ∈ (extChartAt I q).target := by
  have hcont : Continuous (fun u : ℝ => c₀ + u • a) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have := hcont.continuousAt (x := 0) |>.preimage_mem_nhds
    ((isOpen_extChartAt_target q).mem_nhds (by simpa using hc₀))
  exact this

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Seen in the chart at `p`, the node curve of the chart at `q` is
`ψ (c₀ + u a) = ψ c₀ + u Dψ(c₀) a + transitionCorrection ψ c₀ a u`, `ψ` the transition. -/
theorem extChartAt_nodeCurve_transition {p q : M} {c₀ a : E} {u : ℝ} :
    extChartAt I p (nodeCurve (I := I) q c₀ a u) =
      chartTransition (I := I) q p c₀ + u • fderiv ℝ (chartTransition (I := I) q p) c₀ a +
        transitionCorrection (chartTransition (I := I) q p) c₀ a u := by
  simp only [transitionCorrection, nodeCurve]
  show chartTransition (I := I) q p (c₀ + u • a) = _
  abel

/-- Matching of the boundary values of the second variation at a node: with the node curve
`u ↦ φ_q⁻¹(c₀ + u a)`, the boundary value computed in the chart at `p`
(acceleration `D²ψ(a,a)`, variation vector `Dψ a`, velocity `Dψ T`) equals the one computed in
the chart at `q` (acceleration `0`, variation vector `a`, velocity `T`). -/
theorem node_boundary_value_match (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (h.inner x)))
    {p q : M} {c₀ : E} (hc₀ : c₀ ∈ overlap (I := I) q p) (a T : E) :
    chartMetric h p (chartTransition (I := I) q p c₀)
        (fderiv ℝ (fderiv ℝ (chartTransition (I := I) q p)) c₀ a a +
          christoffel (chartMetric h p) (chartTransition (I := I) q p c₀)
            (fderiv ℝ (chartTransition (I := I) q p) c₀ a)
            (fderiv ℝ (chartTransition (I := I) q p) c₀ a))
        (fderiv ℝ (chartTransition (I := I) q p) c₀ T) =
      chartMetric h q c₀ (christoffel (chartMetric h q) c₀ a a) T := by
  have hc : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt (fun v : ℝ => c₀ + v • a) a x :=
    Filter.Eventually.of_forall fun x => by
      simpa using ((hasDerivAt_id x).smul_const a).const_add c₀
  have hc' : HasDerivAt (fun _ : ℝ => a) (0 : E) 0 := hasDerivAt_const 0 a
  have hcV : (fun v : ℝ => c₀ + v • a) 0 ∈ overlap (I := I) q p := by simpa using hc₀
  obtain ⟨-, hm⟩ := node_boundary_match (c := fun v : ℝ => c₀ + v • a) (c' := fun _ => a)
    (c'' := fun _ => 0) h hh hcV hc hc' T
  simp only [zero_smul, add_zero, map_zero, zero_add] at hm
  exact hm

omit [FiniteDimensional ℝ E] in
/-- The chart derivative is injective on the chart target. -/
theorem chartDeriv_injective {p : M} {u : E} (hu : u ∈ (extChartAt I p).target) :
    Function.Injective (chartDeriv (I := I) p u) := by
  obtain ⟨e, he⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := p) hu
  intro a b hab
  have hc : ∀ x : E, chartDeriv (I := I) p u x =
      (e : TangentSpace 𝓘(ℝ, E) u →L[ℝ] TangentSpace I ((extChartAt I p).symm u)) x := by
    intro x
    rw [he]
    rfl
  rw [hc, hc] at hab
  exact e.injective hab

omit [FiniteDimensional ℝ E] in
/-- A vector represented in two charts: if `chartDeriv p (ψ u) w = chartDeriv q u v`, then
`w = Dψ u v` (`ψ` the transition from `q` to `p`). -/
theorem eq_fderiv_chartTransition_of_chartDeriv {p q : M} {u : E}
    (hu : u ∈ overlap (I := I) q p) {v w : E}
    (h : chartDeriv (I := I) p (chartTransition (I := I) q p u) w =
      chartDeriv (I := I) q u v) :
    w = fderiv ℝ (chartTransition (I := I) q p) u v := by
  apply chartDeriv_injective (I := I) (p := p) ((extChartAt I p).map_source hu.2)
  show chartDeriv (I := I) p (chartTransition (I := I) q p u) w =
    chartDeriv (I := I) p (chartTransition (I := I) q p u)
      (fderiv ℝ (chartTransition (I := I) q p) u v)
  rw [h, chartDeriv_transition_apply hu]

end ParallelTransport

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
