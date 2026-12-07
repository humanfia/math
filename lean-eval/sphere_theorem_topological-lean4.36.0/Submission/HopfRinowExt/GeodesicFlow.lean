import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Submission.HopfRinowExt.DifferentiableFlow
import Submission.HopfRinowExt.GeodesicODE

open Bundle Metric Set
open scoped NNReal ContDiff Manifold Topology

namespace Submission.GeodesicFlow

theorem totalSpace_t2Space
    {B : Type*} [TopologicalSpace B] [T2Space B]
    {F : Type*} [TopologicalSpace F] [T2Space F]
    (V : B → Type*) [∀ b, TopologicalSpace (V b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] :
    T2Space (TotalSpace F V) := by
  constructor
  rintro ⟨b, x⟩ ⟨c, y⟩ hne
  by_cases hbc : b = c
  · subst c
    let e := FiberBundle.trivializationAt F V b
    have hx : (⟨b, x⟩ : TotalSpace F V) ∈ e.source := by
      simpa [e] using (FiberBundle.mem_trivializationAt_proj_source
        (F := F) (E := V) (x := (⟨b, x⟩ : TotalSpace F V)))
    have hy : (⟨b, y⟩ : TotalSpace F V) ∈ e.source := by
      simpa [e] using (FiberBundle.mem_trivializationAt_proj_source
        (F := F) (E := V) (x := (⟨b, y⟩ : TotalSpace F V)))
    letI : T2Space e.source :=
      e.toOpenPartialHomeomorph.toHomeomorphSourceTarget.symm.t2Space
    have hxy : (⟨⟨b, x⟩, hx⟩ : e.source) ≠ ⟨⟨b, y⟩, hy⟩ := by
      intro h
      apply hne
      exact congrArg Subtype.val h
    exact separated_by_isOpenEmbedding
      e.toOpenPartialHomeomorph.open_source.isOpenEmbedding_subtypeVal hxy
  · exact separated_by_continuous (FiberBundle.continuous_proj F V) hbc

theorem localOrbit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (state₀ : TangentBundle I M) (t₀ : ℝ) :
    ∃ orbit : ℝ → TangentBundle I M, orbit t₀ = state₀ ∧
      IsMIntegralCurveAt orbit (GeodesicODE.geodesicSpray I M) t₀ := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless t₀
    (GeodesicODE.geodesicSpray_contMDiff I M).contMDiffAt

theorem localOrbit_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {a b t₀ : ℝ} {first second : ℝ → TangentBundle I M}
    (ht₀ : t₀ ∈ Ioo a b)
    (hfirst : IsMIntegralCurveOn first (GeodesicODE.geodesicSpray I M) (Ioo a b))
    (hsecond : IsMIntegralCurveOn second (GeodesicODE.geodesicSpray I M) (Ioo a b))
    (hinitial : first t₀ = second t₀) : EqOn first second (Ioo a b) :=
  letI : T2Space (TangentBundle I M) :=
    totalSpace_t2Space (fun x : M => TangentSpace I x)
  isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht₀
    (GeodesicODE.geodesicSpray_contMDiff I M) hfirst hsecond hinitial

noncomputable def fiberScale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (r : ℝ) (z : TangentBundle I M) : TangentBundle I M :=
  ⟨z.1, r • z.2⟩

set_option backward.isDefEq.respectTransparency false in
lemma fiberScale_joint_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    Continuous (fun data : ℝ × TangentBundle I M => fiberScale I data.1 data.2) := by
  rw [continuous_iff_continuousAt]
  intro data
  rw [FiberBundle.continuousAt_totalSpace]
  constructor
  · change ContinuousAt ((fun z : TangentBundle I M => z.1) ∘
        (fun pair : ℝ × TangentBundle I M => pair.2)) data
    exact (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp
      (continuousAt_snd : ContinuousAt
        (fun pair : ℝ × TangentBundle I M => pair.2) data)
  · let e := FiberBundle.trivializationAt E (fun x : M => TangentSpace I x) data.2.1
    have hdata : data.2 ∈ e.source := by
      simpa only [e] using (FiberBundle.mem_trivializationAt_proj_source
        (F := E) (E := fun x : M => TangentSpace I x) (x := data.2))
    have he : ContinuousAt (fun z : TangentBundle I M => (e z).2) data.2 :=
      continuous_snd.continuousAt.comp
        (e.toOpenPartialHomeomorph.continuousAt hdata)
    have hmodel : ContinuousAt (fun pair : ℝ × TangentBundle I M =>
        pair.1 • (e pair.2).2) data :=
      continuousAt_fst.smul (he.comp continuousAt_snd)
    apply hmodel.congr_of_eventuallyEq
    filter_upwards [((FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp
      continuousAt_snd).preimage_mem_nhds
        (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt
          E (fun x : M => TangentSpace I x) data.2.1))] with pair hpair
    change (e (fiberScale I pair.1 pair.2)).2 = pair.1 • (e pair.2).2
    exact (e.linear ℝ hpair).map_smul pair.1 pair.2.2

lemma fiberScale_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    (r : ℝ) (z : TangentBundle I M) :
    ‖(fiberScale I r z).2‖ = |r| * ‖z.2‖ := by
  change ‖r • z.2‖ = _
  rw [norm_smul, Real.norm_eq_abs]

theorem fiberScale_contMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (r : ℝ) : ContMDiff I.tangent I.tangent ∞ (fiberScale (M := M) I r) := by
  intro z
  let e := FiberBundle.trivializationAt E (fun x : M => TangentSpace I x) z.1
  have hid : ContMDiffAt I.tangent I.tangent ∞
      (id : TangentBundle I M → TangentBundle I M) z := contMDiffAt_id
  rw [contMDiffAt_totalSpace] at hid ⊢
  refine ⟨hid.1, ?_⟩
  have hc : ContMDiffAt I.tangent 𝓘(ℝ, ℝ) ∞
      (fun _ : TangentBundle I M => r) z := contMDiffAt_const
  apply (hc.smul hid.2).congr_of_eventuallyEq
  filter_upwards [e.toOpenPartialHomeomorph.open_source.mem_nhds
      (FiberBundle.mem_trivializationAt_proj_source
        (F := E) (E := fun x : M => TangentSpace I x) (x := z))] with w hw
  change w.1 ∈ e.baseSet at hw
  change (e (fiberScale (M := M) I r w)).2 = r • (e w).2
  exact (e.linear ℝ hw).2 r w.2

noncomputable def modelFiberScale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) :
    E × E →L[ℝ] E × E :=
  (ContinuousLinearMap.fst ℝ E E).prod
    (r • ContinuousLinearMap.snd ℝ E E)

@[simp]
theorem modelFiberScale_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (z : E × E) :
    modelFiberScale r z = (z.1, r • z.2) := by
  rfl

theorem writtenInExtChartAt_fiberScale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (r : ℝ) (z : TangentBundle I M) {y : E × E}
    (hy : y ∈ (extChartAt I.tangent z).target) :
    writtenInExtChartAt I.tangent I.tangent z (fiberScale (M := M) I r) y =
      modelFiberScale r y := by
  let w := (extChartAt I.tangent z).symm y
  have hw : extChartAt I.tangent z w = y :=
    (extChartAt I.tangent z).right_inv hy
  have hbase : extChartAt I z.1 w.1 = y.1 := by
    have := congrArg Prod.fst hw
    simpa only [GeodesicODE.extChartAt_tangent_apply] using this
  have hvel : tangentCoordChange I w.1 z.1 w.1 w.2 = y.2 := by
    have := congrArg Prod.snd hw
    simpa only [GeodesicODE.extChartAt_tangent_apply] using this
  change extChartAt I.tangent (fiberScale (M := M) I r z)
      (fiberScale (M := M) I r w) = modelFiberScale r y
  rw [GeodesicODE.extChartAt_tangent_apply, modelFiberScale_apply]
  apply Prod.ext
  · exact hbase
  · change tangentCoordChange I w.1 z.1 w.1 (r • w.2) = r • y.2
    calc
      _ = r • tangentCoordChange I w.1 z.1 w.1 w.2 := by
        exact map_smul (tangentCoordChange I w.1 z.1 w.1) r w.2
      _ = r • y.2 := congrArg (r • ·) hvel

theorem fiberScale_hasMFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (r : ℝ) (z : TangentBundle I M) :
    HasMFDerivAt I.tangent I.tangent (fiberScale (M := M) I r) z
      (modelFiberScale r) := by
  refine ⟨(fiberScale_contMDiff I r).continuous.continuousAt, ?_⟩
  have hmodel : HasFDerivWithinAt (modelFiberScale (E := E) r)
      (modelFiberScale (E := E) r) (range I.tangent) (extChartAt I.tangent z z) :=
    (modelFiberScale (E := E) r).hasFDerivAt.hasFDerivWithinAt
  apply hmodel.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (extChartAt_target_mem_nhds (I := I.tangent) z)] with y hy
    exact writtenInExtChartAt_fiberScale I r z hy
  · exact writtenInExtChartAt_fiberScale I r z (mem_extChartAt_target z)

theorem modelFiberScale_smul_geodesicSpray
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (r : ℝ) (z : TangentBundle I M) :
    modelFiberScale r (r • GeodesicODE.geodesicSpray I M z) =
      GeodesicODE.geodesicSpray I M (fiberScale I r z) := by
  rcases z with ⟨x, v⟩
  change modelFiberScale r
      (r • (show E × E from GeodesicODE.geodesicSpray I M ⟨x, v⟩)) =
    GeodesicODE.geodesicSpray I M (⟨x, r • v⟩ : TangentBundle I M)
  rw [GeodesicODE.geodesicSpray_velocity_homogeneous]
  apply Prod.ext
  · rfl
  · simp [modelFiberScale_apply, GeodesicODE.geodesicSpray,
      GeodesicODE.coordinateField, GeodesicODE.centeredStateCoordinates, smul_smul, pow_two]

theorem comp_smulRight_one_of_map_eq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] V) {v w : V} (h : L v = w) :
    L ∘L (1 : ℝ →L[ℝ] ℝ).smulRight v =
      (1 : ℝ →L[ℝ] ℝ).smulRight w := by
  apply ContinuousLinearMap.ext
  intro a
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, map_smul, h]

set_option backward.isDefEq.respectTransparency false in
theorem orbit_timeRescale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {s : Set ℝ} {orbit : ℝ → TangentBundle I M} (r : ℝ)
    (horbit : IsMIntegralCurveOn orbit (GeodesicODE.geodesicSpray I M) s) :
    IsMIntegralCurveOn (fiberScale I r ∘ orbit ∘ (· * r))
      (GeodesicODE.geodesicSpray I M) {t | t * r ∈ s} := by
  have htime := horbit.comp_mul r
  intro t ht
  have hcomp := (fiberScale_hasMFDerivAt I r (orbit (t * r))).comp_hasMFDerivWithinAt t
    (htime t ht)
  have hvector := modelFiberScale_smul_geodesicSpray I M r (orbit (t * r))
  have hvector' : modelFiberScale r
        (r • (show E × E from GeodesicODE.geodesicSpray I M (orbit (t * r)))) =
      (show E × E from GeodesicODE.geodesicSpray I M
        (fiberScale I r (orbit (t * r)))) := hvector
  have hderiv : modelFiberScale r ∘L
        (1 : ℝ →L[ℝ] ℝ).smulRight
          (r • GeodesicODE.geodesicSpray I M (orbit (t * r))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight
        (GeodesicODE.geodesicSpray I M (fiberScale I r (orbit (t * r)))) := by
    exact comp_smulRight_one_of_map_eq (V := E × E) (modelFiberScale (E := E) r)
      (v := r • (show E × E from GeodesicODE.geodesicSpray I M (orbit (t * r))))
      (w := (show E × E from GeodesicODE.geodesicSpray I M
        (fiberScale I r (orbit (t * r))))) hvector'
  apply hcomp.congr_mfderiv
  simpa only [Function.comp_apply, Pi.smul_apply] using hderiv

noncomputable def coordinateField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (christoffel : GeodesicODE.CoordChristoffel E) : GeodesicODE.CoordField E :=
  fun state => (state.2, -christoffel state.1 state.2 state.2)

@[simp]
theorem coordinateField_fst
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (christoffel : GeodesicODE.CoordChristoffel E) (state : E × E) :
    (coordinateField christoffel state).1 = state.2 :=
  rfl

@[simp]
theorem coordinateField_snd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (christoffel : GeodesicODE.CoordChristoffel E) (state : E × E) :
    (coordinateField christoffel state).2 = -christoffel state.1 state.2 state.2 :=
  rfl

theorem coordinateField_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (christoffel : GeodesicODE.CoordChristoffel E)
    (hchristoffel : ContDiff ℝ 1 christoffel) :
    ContDiff ℝ 1 (coordinateField christoffel) := by
  have h₁ : ContDiff ℝ 1 (fun state : E × E => christoffel state.1) :=
    hchristoffel.comp contDiff_fst
  have h₂ : ContDiff ℝ 1 (fun state : E × E => christoffel state.1 state.2) :=
    h₁.clm_apply contDiff_snd
  have h₃ : ContDiff ℝ 1 (fun state : E × E => christoffel state.1 state.2 state.2) :=
    h₂.clm_apply contDiff_snd
  have hsnd : ContDiff ℝ 1 (fun state : E × E => state.2) := contDiff_snd
  exact hsnd.prodMk h₃.neg

theorem exists_coordinate_localSolution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (christoffel : GeodesicODE.CoordChristoffel E) (state₀ : E × E)
    (hchristoffel : ContDiff ℝ 1 christoffel) (t₀ : ℝ) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ state ∈ closedBall state₀ r, ∃ orbit : ℝ → E × E,
        orbit t₀ = state ∧ ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
          HasDerivAt orbit (coordinateField christoffel (orbit t)) t :=
  (coordinateField_contDiff christoffel hchristoffel).contDiffAt
    |>.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt t₀

theorem exists_coordinate_localFlow_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (christoffel : GeodesicODE.CoordChristoffel E) (state₀ : E × E)
    (hchristoffel : ContDiff ℝ 1 christoffel) (t₀ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ r : ℝ≥0, 0 < r ∧ ∃ flow : (E × E) × ℝ → E × E,
      (∀ state ∈ closedBall state₀ r,
        flow (state, t₀) = state ∧
          ∀ t ∈ Icc (t₀ - ε) (t₀ + ε),
            HasDerivWithinAt (fun s => flow (state, s))
              (coordinateField christoffel (flow (state, t)))
              (Icc (t₀ - ε) (t₀ + ε)) t) ∧
        ContinuousOn flow (closedBall state₀ r ×ˢ Icc (t₀ - ε) (t₀ + ε)) := by
  obtain ⟨ε, hε, radius, r, lipschitz, bound, hr, hpl⟩ :=
    IsPicardLindelof.of_contDiffAt_one
      (coordinateField_contDiff christoffel hchristoffel).contDiffAt
  obtain ⟨flow, hflow, hcontinuous⟩ :=
    (hpl t₀).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  exact ⟨ε, hε, r, hr, flow, hflow, hcontinuous⟩

theorem coordinate_solution_unique_from_endpoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (christoffel : GeodesicODE.CoordChristoffel E)
    {a b : ℝ} {K : ℝ≥0} {s : Set (E × E)} {first second : ℝ → E × E}
    (hlipschitz : LipschitzOnWith K (coordinateField christoffel) s)
    (hfirst : ContinuousOn first (Icc a b))
    (hfirst' : ∀ t ∈ Ioc a b,
      HasDerivWithinAt first (coordinateField christoffel (first t)) (Iic t) t)
    (hfirsts : ∀ t ∈ Ioc a b, first t ∈ s)
    (hsecond : ContinuousOn second (Icc a b))
    (hsecond' : ∀ t ∈ Ioc a b,
      HasDerivWithinAt second (coordinateField christoffel (second t)) (Iic t) t)
    (hseconds : ∀ t ∈ Ioc a b, second t ∈ s)
    (hend : first b = second b) :
    EqOn first second (Icc a b) :=
  ODE_solution_unique_of_mem_Icc_left
    (v := fun _ => coordinateField christoffel) (s := fun _ => s)
    (fun _ _ => hlipschitz) hfirst hfirst' hfirsts hsecond hsecond' hseconds hend

/-- Two coordinate solutions in one Lipschitz region that have the same state
at an interior time agree on their common closed interval. -/
theorem coordinate_localFlow_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (christoffel : GeodesicODE.CoordChristoffel E)
    {a b t₀ : ℝ} {K : ℝ≥0} {s : Set (E × E)}
    {first second : ℝ → E × E}
    (hlipschitz : LipschitzOnWith K (coordinateField christoffel) s)
    (ht₀ : t₀ ∈ Ioo a b)
    (hfirst : ContinuousOn first (Icc a b))
    (hfirst' : ∀ t ∈ Ioo a b,
      HasDerivAt first (coordinateField christoffel (first t)) t)
    (hfirsts : ∀ t ∈ Ioo a b, first t ∈ s)
    (hsecond : ContinuousOn second (Icc a b))
    (hsecond' : ∀ t ∈ Ioo a b,
      HasDerivAt second (coordinateField christoffel (second t)) t)
    (hseconds : ∀ t ∈ Ioo a b, second t ∈ s)
    (hinitial : first t₀ = second t₀) :
    EqOn first second (Icc a b) := by
  apply ODE_solution_unique_of_mem_Icc
    (v := fun _ => coordinateField christoffel) (s := fun _ => s) (K := K)
  · intro _ _
    exact hlipschitz
  · exact ht₀
  · exact hfirst
  · exact hfirst'
  · exact hfirsts
  · exact hsecond
  · exact hsecond'
  · exact hseconds
  · exact hinitial

theorem actualCoordinateField_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state : E × E}
    (hstate : state ∈ (extChartAt I p).target ×ˢ (Set.univ : Set E)) :
    ContDiffAt ℝ 1 (GeodesicODE.coordinateField I M p) state := by
  apply (GeodesicODE.coordinateField_contDiffOn I M p state hstate).contDiffAt
  exact ((isOpen_extChartAt_target p).prod isOpen_univ).mem_nhds hstate

theorem actualCoordinate_isPicardLindelof
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E)
    (hstate₀ : state₀ ∈ (extChartAt I p).target ×ˢ (Set.univ : Set E)) :
    ∃ (ε : ℝ) (hε : 0 < ε) (a r L K : ℝ≥0) (_ : 0 < r), ∀ t₀ : ℝ,
      closedBall state₀ a ⊆ (extChartAt I p).target ×ˢ (Set.univ : Set E) ∧
        IsPicardLindelof (fun _ => GeodesicODE.coordinateField I M p)
          (tmin := t₀ - ε) (tmax := t₀ + ε)
          ⟨t₀, by simp [le_of_lt hε]⟩ state₀ a r L K := by
  let field := GeodesicODE.coordinateField I M p
  let domain := (extChartAt I p).target ×ˢ (Set.univ : Set E)
  have hfield : ContDiffAt ℝ 1 field state₀ :=
    actualCoordinateField_contDiffAt I M p hstate₀
  obtain ⟨K, s, hs, hl⟩ := hfield.exists_lipschitzOnWith
  have hdomain : domain ∈ 𝓝 state₀ :=
    ((isOpen_extChartAt_target p).prod isOpen_univ).mem_nhds hstate₀
  obtain ⟨a, ha : 0 < a, has⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hs hdomain)
  set L := K * a + ‖field state₀‖ + 1 with hL
  have hL0 : 0 < L := by positivity
  have hb (state : E × E) (hstate : state ∈ closedBall state₀ (a / 2)) :
      ‖field state‖ ≤ L := by
    rw [hL]
    calc
      ‖field state‖ ≤ ‖field state - field state₀‖ + ‖field state₀‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ K * ‖state - state₀‖ + ‖field state₀‖ := by
        gcongr
        apply hl.norm_sub_le
        · exact (has (closedBall_subset_ball (half_lt_self ha) hstate)).1
        · exact mem_of_mem_nhds hs
      _ ≤ K * a + ‖field state₀‖ := by
        gcongr
        rw [← mem_closedBall_iff_norm]
        exact closedBall_subset_closedBall (half_le_self ha.le) hstate
      _ ≤ L := le_add_of_nonneg_right zero_le_one
  let ε := a / L / 2 / 2
  have hε : 0 < ε := by positivity
  let a' : ℝ≥0 := .mk (a / 2) (half_pos ha).le
  let r : ℝ≥0 := a' / 2
  have hr : 0 < r := half_pos (half_pos ha)
  refine ⟨ε, hε, a', r, .mk L hL0.le, K, hr, fun t₀ => ?_⟩
  have hball : closedBall state₀ a' ⊆ domain := by
    intro state hstate
    exact (has (closedBall_subset_ball (half_lt_self ha) hstate)).2
  refine ⟨hball, ?_⟩
  apply IsPicardLindelof.of_time_independent hb
  · apply hl.mono
    intro state hstate
    exact (has (closedBall_subset_ball (half_lt_self ha) hstate)).1
  · simp only [ε, a', r, NNReal.coe_mk, NNReal.coe_div, NNReal.coe_ofNat]
    rw [sub_sub_cancel, add_sub_cancel_left, max_self]
    change L * (a / L / 2 / 2) ≤ a / 2 - a / 2 / 2
    have hleft : L * (a / L / 2 / 2) = a / 4 := by
      field_simp [ne_of_gt hL0]
      ring
    have hright : a / 2 - a / 2 / 2 = a / 4 := by ring
    rw [hleft, hright]

theorem IsPicardLindelof.exists_flow_continuous_mem_closedBall
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ → F → F} {tmin tmax : ℝ} {t₀ : Icc tmin tmax}
    {x₀ : F} {a r L K : ℝ≥0}
    (hf : IsPicardLindelof f t₀ x₀ a r L K) :
    ∃ flow : F × ℝ → F,
      (∀ x ∈ closedBall x₀ r,
        flow (x, t₀) = x ∧
          ∀ t ∈ Icc tmin tmax,
            HasDerivWithinAt (fun s => flow (x, s)) (f t (flow (x, t)))
              (Icc tmin tmax) t) ∧
      (∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc tmin tmax,
        flow (x, t) ∈ closedBall x₀ a) ∧
      ContinuousOn flow (closedBall x₀ r ×ˢ Icc tmin tmax) := by
  classical
  have hex (x : F) (hx : x ∈ closedBall x₀ r) :=
    ODE.FunSpace.exists_isFixedPt_next hf hx
  choose orbit horbit using hex
  let selected : F → ℝ → F := fun x =>
    if hx : x ∈ closedBall x₀ r then (orbit x hx).compProj else 0
  have hflow : ∀ x ∈ closedBall x₀ r,
      Function.uncurry selected (x, t₀) = x ∧
        ∀ t ∈ Icc tmin tmax,
          HasDerivWithinAt (fun s => Function.uncurry selected (x, s))
            (f t (Function.uncurry selected (x, t))) (Icc tmin tmax) t := by
    intro x hx
    constructor
    · simp only [Function.uncurry_apply_pair, selected, hx, ↓reduceDIte,
        ODE.FunSpace.compProj_val]
      rw [← horbit, ODE.FunSpace.next_apply₀]
    · intro t ht
      simp only [Function.uncurry_apply_pair, selected, hx, ↓reduceDIte]
      apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
        (orbit x hx).continuous_compProj.continuousOn
        (fun _ _ => (orbit x hx).compProj_mem_closedBall hf.mul_max_le)
        x ht |>.congr_of_mem _ ht
      intro s hs
      nth_rw 1 [← horbit x hx]
      rw [ODE.FunSpace.compProj_of_mem hs, ODE.FunSpace.next_apply]
  refine ⟨Function.uncurry selected, hflow, ?_, ?_⟩
  · intro x hx t ht
    simp only [Function.uncurry_apply_pair, selected, hx, ↓reduceDIte]
    exact (orbit x hx).compProj_mem_closedBall hf.mul_max_le
  · obtain ⟨L', hL'⟩ := ODE.FunSpace.exists_forall_closedBall_funSpace_dist_le_mul hf
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ L'
    · intro x hx
      exact HasDerivWithinAt.continuousOn (hflow x hx).2
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simp only [Function.uncurry_apply_pair, selected, hx, hy, ↓reduceDIte]
      rw [ODE.FunSpace.compProj_of_mem ht, ODE.FunSpace.compProj_of_mem ht]
      rw [← ODE.FunSpace.toContinuousMap_apply_eq_apply,
        ← ODE.FunSpace.toContinuousMap_apply_eq_apply]
      have hnonempty : Nonempty (Icc tmin tmax) := ⟨t₀⟩
      apply ContinuousMap.dist_le_iff_of_nonempty.mp
      exact hL' x y hx hy (orbit x hx) (orbit y hy) (horbit x hx) (horbit y hy)

theorem exists_actualCoordinate_localFlow_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E)
    (hstate₀ : state₀ ∈ (extChartAt I p).target ×ˢ (Set.univ : Set E)) (t₀ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ r : ℝ≥0, 0 < r ∧ ∃ flow : (E × E) × ℝ → E × E,
      (∀ state ∈ closedBall state₀ r,
        flow (state, t₀) = state ∧
          ∀ t ∈ Icc (t₀ - ε) (t₀ + ε),
            HasDerivWithinAt (fun s => flow (state, s))
              (GeodesicODE.coordinateField I M p (flow (state, t)))
              (Icc (t₀ - ε) (t₀ + ε)) t) ∧
        (∀ state ∈ closedBall state₀ r, ∀ t ∈ Icc (t₀ - ε) (t₀ + ε),
          flow (state, t) ∈ (extChartAt I p).target ×ˢ (Set.univ : Set E)) ∧
        ContinuousOn flow (closedBall state₀ r ×ˢ Icc (t₀ - ε) (t₀ + ε)) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨ε, hε, radius, r, lipschitz, bound, hr, hpl⟩ :=
    actualCoordinate_isPicardLindelof I M p state₀ hstate₀
  obtain ⟨flow, hflow, hmem, hcontinuous⟩ :=
    Submission.GeodesicFlow.IsPicardLindelof.exists_flow_continuous_mem_closedBall
      (hpl t₀).2
  exact ⟨ε, hε, r, hr, flow, hflow,
    fun state hstate t ht => (hpl t₀).1 (hmem state hstate t ht), hcontinuous⟩

alias coordinate_isPicardLindelof := actualCoordinate_isPicardLindelof

alias coordinate_localFlow := exists_actualCoordinate_localFlow_continuous

alias localFlow_continuous := exists_actualCoordinate_localFlow_continuous

alias localFlow_mem_chartTarget_continuous := exists_actualCoordinate_localFlow_continuous

end Submission.GeodesicFlow
