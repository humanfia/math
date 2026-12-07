import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ParallelTransport
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ChartChain
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ChartMetricSmooth

/-!
# Parallel fields along a chain of charts

Along a smooth curve `γ` covered by a chain of extended charts (`γ (Icc (t i) (t (i+1)))` in the
source of the chart at `p i`), there are coordinate fields `e i`, parallel on the `i`-th piece
for the coordinate metric `chartMetric h (p i)` along the chart curve, which represent the same
tangent vector at every node (`exists_parallel_chain`). The tangent vector they represent is
`chartDeriv (I := I) (p i) (chartCurve (I := I) (p i) γ s) (e i s)`.
Piece (M2) of the Myers backup inside o083.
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

/-- The coordinate expression of `γ` in the extended chart at `p`. -/
noncomputable def chartCurve (p : M) (γ : ℝ → M) (s : ℝ) : E := extChartAt I p (γ s)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
theorem chartCurve_apply (p : M) (γ : ℝ → M) (s : ℝ) :
    chartCurve (I := I) p γ s = extChartAt I p (γ s) := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The chart curve is smooth near every parameter whose image lies in the chart source. -/
theorem chartCurve_contDiffAt {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (p : M) {s : ℝ}
    (hs : γ s ∈ (extChartAt I p).source) :
    ContDiffAt ℝ ∞ (chartCurve (I := I) p γ) s := by
  have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I p) (γ s) := by
    have := contMDiffOn_extChartAt (I := I) (x := p) (n := ∞)
    rw [extChartAt_source] at hs
    exact this.contMDiffAt ((chartAt H p).open_source.mem_nhds hs)
  exact (h1.comp s (hγ s)).contDiffAt

omit [I.Boundaryless] in
/-- On a closed piece inside the chart source, the chart curve and its derivative are
continuous. -/
theorem chartCurve_continuousOn {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (p : M)
    {a b : ℝ} (hsrc : ∀ s ∈ Icc a b, γ s ∈ (extChartAt I p).source) :
    ContinuousOn (chartCurve (I := I) p γ) (Icc a b) ∧
      ContinuousOn (deriv (chartCurve (I := I) p γ)) (Icc a b) := by
  constructor
  · exact fun s hs => (chartCurve_contDiffAt hγ p (hsrc s hs)).continuousAt.continuousWithinAt
  · intro s hs
    have hO : IsOpen (γ ⁻¹' (extChartAt I p).source) :=
      (isOpen_extChartAt_source p).preimage hγ.continuous
    have hcd : ContDiffOn ℝ ∞ (chartCurve (I := I) p γ) (γ ⁻¹' (extChartAt I p).source) :=
      fun u hu => (chartCurve_contDiffAt hγ p hu).contDiffWithinAt
    have hder : ContDiffOn ℝ ∞ (deriv (chartCurve (I := I) p γ))
        (γ ⁻¹' (extChartAt I p).source) := hcd.deriv_of_isOpen hO (by simp)
    exact (hder.continuousOn.continuousAt (hO.mem_nhds (hsrc s hs))).continuousWithinAt

/-- Parallel coordinate fields along a chain of charts, representing the same tangent vector at
each node. -/
theorem exists_parallel_chain (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (h.inner x)))
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {N : ℕ} {t : ℕ → ℝ} {p : ℕ → M}
    (hmono : ∀ i < N, t i ≤ t (i + 1))
    (hsrc : ∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)), γ s ∈ (extChartAt I (p i)).source)
    (v₀ : E) :
    ∃ e : ℕ → ℝ → E,
      (∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)),
        HasDerivWithinAt (e i)
          (-christoffel (chartMetric h (p i)) (chartCurve (I := I) (p i) γ s)
            (deriv (chartCurve (I := I) (p i) γ) s) (e i s)) (Icc (t i) (t (i + 1))) s) ∧
      e 0 (t 0) = v₀ ∧
      ∀ i, i + 1 < N →
        chartDeriv (I := I) (p (i + 1)) (chartCurve (I := I) (p (i + 1)) γ (t (i + 1))) (e (i + 1) (t (i + 1))) =
          chartDeriv (I := I) (p i) (chartCurve (I := I) (p i) γ (t (i + 1))) (e i (t (i + 1))) := by
  -- a parallel solution on each piece, for every initial vector
  have hsol : ∀ i : ℕ, ∀ v : E, ∃ e : ℝ → E, e (t i) = v ∧ (i < N → ∀ s ∈ Icc (t i) (t (i + 1)),
      HasDerivWithinAt e
        (-christoffel (chartMetric h (p i)) (chartCurve (I := I) (p i) γ s)
          (deriv (chartCurve (I := I) (p i) γ) s) (e s)) (Icc (t i) (t (i + 1))) s) := by
    intro i v
    by_cases hi : i < N
    · obtain ⟨hc, hc'⟩ := chartCurve_continuousOn hγ (p i) (hsrc i hi)
      obtain ⟨e, he0, he⟩ := exists_parallel (G := chartMetric h (p i))
        (isOpen_extChartAt_target (p i)) (chartMetric_contDiffOn h hh (p i))
        (fun u hu v hv => chartMetric_pos h (p i) hu hv) (hmono i hi)
        (fun s hs => (extChartAt I (p i)).map_source (hsrc i hi s hs)) hc hc' v
      exact ⟨e, he0, fun _ => he⟩
    · exact ⟨fun _ => v, rfl, fun h' => absurd h' hi⟩
  choose sol hsol0 hsolD using hsol
  -- the tangent vector at node `i + 1`, in the next chart
  let transfer : ℕ → E → E := fun i w =>
    mfderiv I 𝓘(ℝ, E) (extChartAt I (p (i + 1))) (γ (t (i + 1)))
      (chartDeriv (I := I) (p i) (chartCurve (I := I) (p i) γ (t (i + 1))) w)
  let e : ℕ → ℝ → E := fun n =>
    Nat.rec (motive := fun _ => ℝ → E) (sol 0 v₀)
      (fun i ei => sol (i + 1) (transfer i (ei (t (i + 1))))) n
  have he0 : e 0 = sol 0 v₀ := rfl
  have hesucc : ∀ i, e (i + 1) = sol (i + 1) (transfer i (e i (t (i + 1)))) := fun i => rfl
  have hesol : ∀ i, ∃ v, e i = sol i v := by
    intro i
    cases i with
    | zero => exact ⟨v₀, he0⟩
    | succ i => exact ⟨_, hesucc i⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i hi s hs
    obtain ⟨v, hv⟩ := hesol i
    rw [hv]
    exact hsolD i v hi s hs
  · rw [he0]
    exact hsol0 0 v₀
  · intro i hi
    rw [hesucc i, hsol0]
    have hmem : γ (t (i + 1)) ∈ (extChartAt I (p (i + 1))).source :=
      hsrc (i + 1) hi (t (i + 1)) ⟨le_rfl, hmono (i + 1) hi⟩
    have hid := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hmem
    have := congrArg (fun F => F (chartDeriv (I := I) (p i) (chartCurve (I := I) (p i) γ (t (i + 1)))
      (e i (t (i + 1))))) hid
    exact this

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The chart velocity represents the velocity of `γ`. -/
theorem chartDeriv_deriv_chartCurve {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (p : M) {s : ℝ}
    (hs : γ s ∈ (extChartAt I p).source) :
    chartDeriv (I := I) p (chartCurve (I := I) p γ s) (deriv (chartCurve (I := I) p γ) s) =
      mfderiv 𝓘(ℝ, ℝ) I γ s 1 := by
  have hφ : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) (γ s) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := I)])
  have hγs : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := (hγ s).mdifferentiableAt (by simp)
  have hd : deriv (chartCurve (I := I) p γ) s =
      mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (chartCurve (I := I) p γ) s
        ((mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ s)).comp (mfderiv 𝓘(ℝ, ℝ) I γ s)) :=
      hφ.hasMFDerivAt.comp s hγs.hasMFDerivAt
    have h2 := h1.hasFDerivAt
    exact h2.hasDerivAt.deriv
  rw [hd]
  have hid := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hs
  have := congrArg (fun F => F (mfderiv 𝓘(ℝ, ℝ) I γ s 1)) hid
  exact this

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- The coordinate metric at a chart point of `γ` is the metric at `γ s`, read through the
chart derivative. -/
theorem chartMetric_chartCurve (h : RiemannianMetric (TangentSpace I : M → Type _)) {γ : ℝ → M}
    (p : M) {s : ℝ} (hs : γ s ∈ (extChartAt I p).source) (v w : E) :
    chartMetric h p (chartCurve (I := I) p γ s) v w =
      h.inner (γ s) (chartDeriv (I := I) p (chartCurve (I := I) p γ s) v)
        (chartDeriv (I := I) p (chartCurve (I := I) p γ s) w) := by
  have key : ∀ x y : M, x = y → ∀ a b : E, h.inner x a b = h.inner y a b := by
    intro x y hxy a b
    subst hxy
    rfl
  rw [chartMetric_apply]
  exact key _ _ ((extChartAt I p).left_inv hs) _ _

/-- Along a chain on which every chart velocity is parallel (`γ` a geodesic), parallel fields
matched at the nodes keep unit length and stay orthogonal to the velocity. -/
theorem parallel_chain_unit_normal (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (h.inner x)))
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {N : ℕ} {t : ℕ → ℝ} {p : ℕ → M}
    (hmono : ∀ i < N, t i ≤ t (i + 1))
    (hsrc : ∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)), γ s ∈ (extChartAt I (p i)).source)
    {e : ℕ → ℝ → E}
    (he : ∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)),
      HasDerivWithinAt (e i)
        (-christoffel (chartMetric h (p i)) (chartCurve (I := I) (p i) γ s)
          (deriv (chartCurve (I := I) (p i) γ) s) (e i s)) (Icc (t i) (t (i + 1))) s)
    (hnode : ∀ i, i + 1 < N →
      chartDeriv (I := I) (p (i + 1)) (chartCurve (I := I) (p (i + 1)) γ (t (i + 1)))
          (e (i + 1) (t (i + 1))) =
        chartDeriv (I := I) (p i) (chartCurve (I := I) (p i) γ (t (i + 1))) (e i (t (i + 1))))
    (hgeo : ∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)),
      HasDerivWithinAt (deriv (chartCurve (I := I) (p i) γ))
        (-christoffel (chartMetric h (p i)) (chartCurve (I := I) (p i) γ s)
          (deriv (chartCurve (I := I) (p i) γ) s) (deriv (chartCurve (I := I) (p i) γ) s))
        (Icc (t i) (t (i + 1))) s)
    (hunit0 : chartMetric h (p 0) (chartCurve (I := I) (p 0) γ (t 0)) (e 0 (t 0)) (e 0 (t 0)) = 1)
    (horth0 : chartMetric h (p 0) (chartCurve (I := I) (p 0) γ (t 0)) (e 0 (t 0))
      (deriv (chartCurve (I := I) (p 0) γ) (t 0)) = 0) :
    ∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)),
      chartMetric h (p i) (chartCurve (I := I) (p i) γ s) (e i s) (e i s) = 1 ∧
      chartMetric h (p i) (chartCurve (I := I) (p i) γ s) (e i s)
        (deriv (chartCurve (I := I) (p i) γ) s) = 0 := by
  -- constancy on each piece
  have hconst : ∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)),
      chartMetric h (p i) (chartCurve (I := I) (p i) γ s) (e i s) (e i s) =
        chartMetric h (p i) (chartCurve (I := I) (p i) γ (t i)) (e i (t i)) (e i (t i)) ∧
      chartMetric h (p i) (chartCurve (I := I) (p i) γ s) (e i s)
          (deriv (chartCurve (I := I) (p i) γ) s) =
        chartMetric h (p i) (chartCurve (I := I) (p i) γ (t i)) (e i (t i))
          (deriv (chartCurve (I := I) (p i) γ) (t i)) := by
    intro i hi s hs
    have hU := isOpen_extChartAt_target (I := I) (p i)
    have hG := chartMetric_contDiffOn h hh (p i)
    have hsy : ∀ x a b, chartMetric h (p i) x a b = chartMetric h (p i) x b a :=
      fun x a b => chartMetric_symm h (p i) x a b
    have hpos : ∀ u ∈ (extChartAt I (p i)).target, ∀ v, v ≠ 0 →
        0 < chartMetric h (p i) u v v := fun u hu v hv => chartMetric_pos h (p i) hu hv
    have hyU : ∀ s ∈ Icc (t i) (t (i + 1)),
        chartCurve (I := I) (p i) γ s ∈ (extChartAt I (p i)).target :=
      fun s hs => (extChartAt I (p i)).map_source (hsrc i hi s hs)
    have hy : ∀ s ∈ Icc (t i) (t (i + 1)), HasDerivWithinAt (chartCurve (I := I) (p i) γ)
        (deriv (chartCurve (I := I) (p i) γ) s) (Icc (t i) (t (i + 1))) s := fun s hs =>
      ((chartCurve_contDiffAt hγ (p i) (hsrc i hi s hs)).differentiableAt
        (by simp)).hasDerivAt.hasDerivWithinAt
    exact ⟨parallel_inner_const hU hG hsy hpos (hmono i hi) hyU hy (he i hi) (he i hi) s hs,
      parallel_inner_const hU hG hsy hpos (hmono i hi) hyU hy (he i hi) (hgeo i hi) s hs⟩
  intro i
  induction i with
  | zero =>
    intro hi s hs
    obtain ⟨h1, h2⟩ := hconst 0 hi s hs
    exact ⟨h1.trans hunit0, h2.trans horth0⟩
  | succ i ih =>
    intro hi s hs
    have hi' : i < N := by omega
    have hnodeIcc : t (i + 1) ∈ Icc (t i) (t (i + 1)) := ⟨hmono i hi', le_rfl⟩
    obtain ⟨hn1, hn2⟩ := ih hi' (t (i + 1)) hnodeIcc
    have hsrc₁ : γ (t (i + 1)) ∈ (extChartAt I (p (i + 1))).source :=
      hsrc (i + 1) hi (t (i + 1)) ⟨le_rfl, hmono (i + 1) hi⟩
    have hsrc₀ : γ (t (i + 1)) ∈ (extChartAt I (p i)).source := hsrc i hi' _ hnodeIcc
    -- the values at the node agree in the two charts
    have hu : chartMetric h (p (i + 1)) (chartCurve (I := I) (p (i + 1)) γ (t (i + 1)))
        (e (i + 1) (t (i + 1))) (e (i + 1) (t (i + 1))) = 1 := by
      rw [chartMetric_chartCurve h _ hsrc₁, hnode i hi, ← chartMetric_chartCurve h _ hsrc₀]
      exact hn1
    have ho : chartMetric h (p (i + 1)) (chartCurve (I := I) (p (i + 1)) γ (t (i + 1)))
        (e (i + 1) (t (i + 1))) (deriv (chartCurve (I := I) (p (i + 1)) γ) (t (i + 1))) = 0 := by
      rw [chartMetric_chartCurve h _ hsrc₁, hnode i hi,
        chartDeriv_deriv_chartCurve hγ _ hsrc₁, ← chartDeriv_deriv_chartCurve hγ _ hsrc₀,
        ← chartMetric_chartCurve h _ hsrc₀]
      exact hn2
    obtain ⟨h1, h2⟩ := hconst (i + 1) hi s hs
    exact ⟨h1.trans hu, h2.trans ho⟩

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- Normalization of a nonzero vector orthogonal to `T`. -/
theorem exists_unit_of_ne_zero {B : E →L[ℝ] E →L[ℝ] ℝ} (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    {T u : E} (hu0 : u ≠ 0) (huT : B u T = 0) : ∃ v : E, B v v = 1 ∧ B v T = 0 := by
  have huu : 0 < B u u := hpos u hu0
  refine ⟨(Real.sqrt (B u u))⁻¹ • u, ?_, ?_⟩
  · have h1 : B ((Real.sqrt (B u u))⁻¹ • u) ((Real.sqrt (B u u))⁻¹ • u) =
        ((Real.sqrt (B u u))⁻¹ * (Real.sqrt (B u u))⁻¹) * B u u := by
      simp only [map_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, ← mul_inv, ← sq, Real.sq_sqrt huu.le, inv_mul_cancel₀ huu.ne']
  · simp only [map_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, huT,
      mul_zero]

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- In dimension at least two, for a positive definite form there is a unit vector orthogonal
to any given vector. -/
theorem exists_unit_orthogonal {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) (hdim : 2 ≤ Module.finrank ℝ E) (T : E) :
    ∃ v : E, B v v = 1 ∧ B v T = 0 := by
  -- a vector outside the line through `T`
  obtain ⟨w, hw⟩ : ∃ w : E, w ∉ Submodule.span ℝ {T} := by
    by_contra hcon
    push Not at hcon
    have htop : Submodule.span ℝ {T} = ⊤ := Submodule.eq_top_iff'.mpr hcon
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({T} : Set E)) ≤ 1 := by
      have := finrank_span_le_card (R := ℝ) ({T} : Set E)
      simpa using this
    rw [htop, finrank_top] at h1
    omega
  by_cases hT : T = 0
  · have hw0 : w ≠ 0 := by
      intro h0
      exact hw (h0 ▸ Submodule.zero_mem _)
    exact exists_unit_of_ne_zero hpos hw0 (by rw [hT, map_zero])
  · have hTT : B T T ≠ 0 := (hpos T hT).ne'
    set u : E := w - (B w T / B T T) • T with hudef
    have hu0 : u ≠ 0 := by
      intro h0
      apply hw
      rw [hudef, sub_eq_zero] at h0
      rw [h0]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self T)
    have huT : B u T = 0 := by
      have h1 : B u T = B w T - (B w T / B T T) * B T T := by
        simp only [hudef, map_sub, map_smul, ContinuousLinearMap.coe_sub', Pi.sub_apply,
          ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
      rw [h1, div_mul_cancel₀ _ hTT, sub_self]
    exact exists_unit_of_ne_zero hpos hu0 huT

/-- A unit parallel normal field along a chain of charts on which `γ` is a geodesic: parallel
coordinate fields on every piece, representing the same tangent vector at the nodes, of unit
length and orthogonal to the chart velocity everywhere. -/
theorem exists_unit_normal_parallel_chain (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (h.inner x)))
    (hdim : 2 ≤ Module.finrank ℝ E)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {N : ℕ} (hN : 0 < N) {t : ℕ → ℝ} {p : ℕ → M}
    (hmono : ∀ i < N, t i ≤ t (i + 1))
    (hsrc : ∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)), γ s ∈ (extChartAt I (p i)).source)
    (hgeo : ∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)),
      HasDerivWithinAt (deriv (chartCurve (I := I) (p i) γ))
        (-christoffel (chartMetric h (p i)) (chartCurve (I := I) (p i) γ s)
          (deriv (chartCurve (I := I) (p i) γ) s) (deriv (chartCurve (I := I) (p i) γ) s))
        (Icc (t i) (t (i + 1))) s) :
    ∃ e : ℕ → ℝ → E,
      (∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)),
        HasDerivWithinAt (e i)
          (-christoffel (chartMetric h (p i)) (chartCurve (I := I) (p i) γ s)
            (deriv (chartCurve (I := I) (p i) γ) s) (e i s)) (Icc (t i) (t (i + 1))) s) ∧
      (∀ i, i + 1 < N →
        chartDeriv (I := I) (p (i + 1)) (chartCurve (I := I) (p (i + 1)) γ (t (i + 1)))
            (e (i + 1) (t (i + 1))) =
          chartDeriv (I := I) (p i) (chartCurve (I := I) (p i) γ (t (i + 1))) (e i (t (i + 1)))) ∧
      ∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)),
        chartMetric h (p i) (chartCurve (I := I) (p i) γ s) (e i s) (e i s) = 1 ∧
        chartMetric h (p i) (chartCurve (I := I) (p i) γ s) (e i s)
          (deriv (chartCurve (I := I) (p i) γ) s) = 0 := by
  have hsrc0 : γ (t 0) ∈ (extChartAt I (p 0)).source := hsrc 0 hN (t 0) ⟨le_rfl, hmono 0 hN⟩
  obtain ⟨v₀, hv₀1, hv₀2⟩ := exists_unit_orthogonal
    (B := chartMetric h (p 0) (chartCurve (I := I) (p 0) γ (t 0)))
    (fun v hv => chartMetric_pos h (p 0) ((extChartAt I (p 0)).map_source hsrc0) hv) hdim
    (deriv (chartCurve (I := I) (p 0) γ) (t 0))
  obtain ⟨e, he, he0, hnode⟩ := exists_parallel_chain h hh hγ hmono hsrc v₀
  refine ⟨e, he, hnode, ?_⟩
  exact parallel_chain_unit_normal h hh hγ hmono hsrc he hnode hgeo (by rw [he0]; exact hv₀1)
    (by rw [he0]; exact hv₀2)

end ParallelTransport

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
