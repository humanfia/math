import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ChristoffelChange
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ParallelChain

/-!
# Transition between two extended charts

`chartTransition p q = extChartAt I q ∘ (extChartAt I p).symm` on `overlap p q`: it is smooth,
its derivative is invertible, the coordinate metric at `p` is the pullback of the one at `q`
(`chartMetric_pullback`), chart velocities transform by its derivative, and the pairing of the
covariant acceleration of a curve with a transformed vector is the same in both charts
(`node_boundary_match`). Used for the node terms of the second variation along a chart chain
(Myers backup inside o083).
-/

set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace ParallelTransport

open Set Filter Bundle Manifold ChartMetric
open scoped Topology ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The transition map from the extended chart at `p` to the one at `q`. -/
noncomputable def chartTransition (p q : M) : E → E := extChartAt I q ∘ (extChartAt I p).symm

/-- The overlap of the charts at `p` and `q`, in the coordinates of the chart at `p`. -/
def overlap (p q : M) : Set E :=
  (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' (extChartAt I q).source

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
theorem overlap_eq (p q : M) :
    overlap (I := I) p q = ((extChartAt I p).symm ≫ extChartAt I q).source := by
  simp only [overlap, PartialEquiv.trans_source, PartialEquiv.symm_source]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem isOpen_overlap (p q : M) : IsOpen (overlap (I := I) p q) :=
  (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p)
    (isOpen_extChartAt_source q)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem chartTransition_contDiffOn (p q : M) :
    ContDiffOn ℝ ∞ (chartTransition (I := I) p q) (overlap (I := I) p q) := by
  rw [overlap_eq]
  exact contDiffOn_ext_coord_change q p

omit [FiniteDimensional ℝ E] in
theorem chartTransition_contDiffAt {p q : M} {u : E} (hu : u ∈ overlap (I := I) p q) :
    ContDiffAt ℝ ∞ (chartTransition (I := I) p q) u :=
  (chartTransition_contDiffOn p q).contDiffAt ((isOpen_overlap p q).mem_nhds hu)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- On a boundaryless model, `chartDeriv` is the manifold derivative of the inverse chart. -/
theorem chartDeriv_eq_mfderiv (p : M) (u v : E) :
    chartDeriv (I := I) p u v = mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm u v := by
  simp only [chartDeriv, I.range_eq_univ, mfderivWithin_univ]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The derivative of the transition map, applied to a vector. -/
theorem fderiv_chartTransition_apply {p q : M} {u : E} (hu : u ∈ overlap (I := I) p q) (v : E) :
    fderiv ℝ (chartTransition (I := I) p q) u v =
      mfderiv I 𝓘(ℝ, E) (extChartAt I q) ((extChartAt I p).symm u)
        (chartDeriv (I := I) p u v) := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I q) ((extChartAt I p).symm u) :=
    mdifferentiableAt_extChartAt (by rw [← extChartAt_source (I := I)]; exact hu.2)
  have h2 : MDifferentiableWithinAt 𝓘(ℝ, E) I (extChartAt I p).symm (range I) u :=
    mdifferentiableWithinAt_extChartAt_symm hu.1
  rw [I.range_eq_univ, mdifferentiableWithinAt_univ] at h2
  have hF := (h1.hasMFDerivAt.comp u h2.hasMFDerivAt).hasFDerivAt
  let L : E →L[ℝ] E := (mfderiv I 𝓘(ℝ, E) (extChartAt I q) ((extChartAt I p).symm u)).comp
    (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm u)
  have hF' : HasFDerivAt (chartTransition (I := I) p q) L u := hF
  rw [hF'.fderiv, chartDeriv_eq_mfderiv]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The chart derivatives of the two charts are related by the transition. -/
theorem chartDeriv_transition_apply {p q : M} {u : E} (hu : u ∈ overlap (I := I) p q) (v : E) :
    chartDeriv (I := I) q (chartTransition (I := I) p q u)
      (fderiv ℝ (chartTransition (I := I) p q) u v) = chartDeriv (I := I) p u v := by
  rw [fderiv_chartTransition_apply hu]
  have hid := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hu.2
  exact congrArg (fun F => F (chartDeriv (I := I) p u v)) hid

omit [FiniteDimensional ℝ E] in
/-- The coordinate metric at `p` is the pullback of the coordinate metric at `q`. -/
theorem chartMetric_pullback (h : RiemannianMetric (TangentSpace I : M → Type _)) {p q : M}
    {u : E} (hu : u ∈ overlap (I := I) p q) (v w : E) :
    chartMetric h p u v w =
      chartMetric h q (chartTransition (I := I) p q u)
        (fderiv ℝ (chartTransition (I := I) p q) u v)
        (fderiv ℝ (chartTransition (I := I) p q) u w) := by
  have key : ∀ x y : M, x = y → ∀ a b : E, h.inner x a b = h.inner y a b := by
    intro x y hxy a b
    subst hxy
    rfl
  have hx : (extChartAt I q).symm (chartTransition (I := I) p q u) = (extChartAt I p).symm u :=
    (extChartAt I q).left_inv hu.2
  rw [chartMetric_apply, chartMetric_apply, chartDeriv_transition_apply hu,
    chartDeriv_transition_apply hu]
  exact key _ _ hx.symm _ _

omit [FiniteDimensional ℝ E] in
/-- The derivative of the transition map is onto. -/
theorem surjective_fderiv_chartTransition {p q : M} {u : E} (hu : u ∈ overlap (I := I) p q) :
    Function.Surjective (fderiv ℝ (chartTransition (I := I) p q) u) := by
  obtain ⟨e1, he1⟩ := isInvertible_mfderiv_extChartAt (I := I) (x := q) hu.2
  obtain ⟨e2, he2⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := p) hu.1
  intro z
  refine ⟨e2.symm (e1.symm z), ?_⟩
  rw [fderiv_chartTransition_apply hu]
  have hB : chartDeriv (I := I) p u (e2.symm (e1.symm z)) = e1.symm z := by
    have : (e2 : TangentSpace 𝓘(ℝ, E) u →L[ℝ] TangentSpace I ((extChartAt I p).symm u))
        (e2.symm (e1.symm z)) = e1.symm z := e2.apply_symm_apply _
    rw [he2] at this
    exact this
  rw [hB]
  have : (e1 : TangentSpace I ((extChartAt I p).symm u) →L[ℝ]
      TangentSpace 𝓘(ℝ, E) (extChartAt I q ((extChartAt I p).symm u))) (e1.symm z) = z :=
    e1.apply_symm_apply _
  rw [he1] at this
  exact this

omit [FiniteDimensional ℝ E] in
/-- Chart velocities transform by the derivative of the transition map. -/
theorem deriv_chartCurve_transition {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {p q : M}
    {s : ℝ} (hsp : γ s ∈ (extChartAt I p).source) (hsq : γ s ∈ (extChartAt I q).source) :
    chartCurve (I := I) p γ s ∈ overlap (I := I) p q ∧
    chartTransition (I := I) p q (chartCurve (I := I) p γ s) = chartCurve (I := I) q γ s ∧
    deriv (chartCurve (I := I) q γ) s =
      fderiv ℝ (chartTransition (I := I) p q) (chartCurve (I := I) p γ s)
        (deriv (chartCurve (I := I) p γ) s) := by
  have hleft : (extChartAt I p).symm (chartCurve (I := I) p γ s) = γ s :=
    (extChartAt I p).left_inv hsp
  have hov : chartCurve (I := I) p γ s ∈ overlap (I := I) p q := by
    refine ⟨(extChartAt I p).map_source hsp, ?_⟩
    show (extChartAt I p).symm (chartCurve (I := I) p γ s) ∈ (extChartAt I q).source
    rw [hleft]
    exact hsq
  have hval : chartTransition (I := I) p q (chartCurve (I := I) p γ s) =
      chartCurve (I := I) q γ s := by
    show extChartAt I q ((extChartAt I p).symm (chartCurve (I := I) p γ s)) = _
    rw [hleft]
    rfl
  refine ⟨hov, hval, ?_⟩
  obtain ⟨e, he⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := q)
    ((extChartAt I q).map_source hsq)
  have hcdq : ∀ a : E, chartDeriv (I := I) q (chartCurve (I := I) q γ s) a =
      (e : TangentSpace 𝓘(ℝ, E) (extChartAt I q (γ s)) →L[ℝ]
        TangentSpace I ((extChartAt I q).symm (extChartAt I q (γ s)))) a := by
    intro a
    rw [he]
    rfl
  have h1 := chartDeriv_deriv_chartCurve hγ q hsq
  have h2 := chartDeriv_deriv_chartCurve hγ p hsp
  have h3 := chartDeriv_transition_apply hov (deriv (chartCurve (I := I) p γ) s)
  rw [hval] at h3
  apply e.injective
  have k1 := hcdq (deriv (chartCurve (I := I) q γ) s)
  have k2 := hcdq (fderiv ℝ (chartTransition (I := I) p q) (chartCurve (I := I) p γ s)
    (deriv (chartCurve (I := I) p γ) s))
  simp only [ContinuousLinearEquiv.coe_coe] at k1 k2
  rw [← k1, ← k2, h1, h3, h2]

/-- Matching of the second variation's node terms: for a curve `c` in the chart at `p` through
the overlap, the covariant acceleration of `ψ ∘ c` in the chart at `q`, paired with `Dψ T`,
equals the covariant acceleration of `c` paired with `T` (`ψ` the transition map). -/
theorem node_boundary_match (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (h.inner x)))
    {p q : M} {c c' c'' : ℝ → E} {r : ℝ} (hcV : c r ∈ overlap (I := I) p q)
    (hc : ∀ᶠ x in 𝓝 r, HasDerivAt c (c' x) x) (hc' : HasDerivAt c' (c'' r) r) (T : E) :
    HasDerivAt (fun x => fderiv ℝ (chartTransition (I := I) p q) (c x) (c' x))
        (fderiv ℝ (fderiv ℝ (chartTransition (I := I) p q)) (c r) (c' r) (c' r) +
          fderiv ℝ (chartTransition (I := I) p q) (c r) (c'' r)) r ∧
      chartMetric h q (chartTransition (I := I) p q (c r))
          (fderiv ℝ (fderiv ℝ (chartTransition (I := I) p q)) (c r) (c' r) (c' r) +
            fderiv ℝ (chartTransition (I := I) p q) (c r) (c'' r) +
            christoffel (chartMetric h q) (chartTransition (I := I) p q (c r))
              (fderiv ℝ (chartTransition (I := I) p q) (c r) (c' r))
              (fderiv ℝ (chartTransition (I := I) p q) (c r) (c' r)))
          (fderiv ℝ (chartTransition (I := I) p q) (c r) T) =
        chartMetric h p (c r) (c'' r + christoffel (chartMetric h p) (c r) (c' r) (c' r)) T := by
  have hV := isOpen_overlap (I := I) p q
  have hpull : ∀ x ∈ overlap (I := I) p q, ∀ v w, chartMetric h p x v w =
      chartMetric h q (chartTransition (I := I) p q x)
        (fderiv ℝ (chartTransition (I := I) p q) x v)
        (fderiv ℝ (chartTransition (I := I) p q) x w) :=
    fun x hx v w => chartMetric_pullback h hx v w
  have hψ : ContDiffAt ℝ 2 (chartTransition (I := I) p q) (c r) :=
    (chartTransition_contDiffAt hcV).of_le (by simp)
  have htq : chartTransition (I := I) p q (c r) ∈ (extChartAt I q).target :=
    (extChartAt I q).map_source hcV.2
  have hGt : DifferentiableAt ℝ (chartMetric h q) (chartTransition (I := I) p q (c r)) :=
    ((chartMetric_contDiffOn h hh q).contDiffAt
      ((isOpen_extChartAt_target q).mem_nhds htq)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (chartMetric h p) (c r) :=
    ((chartMetric_contDiffOn h hh p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hcV.1)).differentiableAt (by simp)
  obtain ⟨hd, hacc⟩ := covariant_accel_change hV hcV hpull hψ (surjective_fderiv_chartTransition hcV)
    hGt hG (fun x a b => chartMetric_symm h q x a b)
    (fun v hv => chartMetric_pos h p hcV.1 hv) (fun v hv => chartMetric_pos h q htq hv) hc hc'
  refine ⟨hd, ?_⟩
  rw [hacc]
  exact (hpull (c r) hcV _ T).symm

end ParallelTransport

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
