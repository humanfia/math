-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Exponential/Defs.lean, DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/Basic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Connected.Clopen
import Submission.DG.Geometry.Geodesic.Equation.Basic
import Submission.DG.Geometry.Geodesic.Local.Existence
import Submission.DG.Geometry.Geodesic.Maximal.Interval
import Submission.DG.Geometry.Geodesic.Flow.ChartPhase
import Mathlib.Analysis.ODE.Gronwall

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Exponential/Defs.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Integral.Measure

def expMap (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) : M :=
  maximalGeodesic (I := I) g p v 1

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma expMap_def (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    expMap (I := I) g p v = maximalGeodesic (I := I) g p v 1 := rfl

def expDomain (g : SmoothRiemannianMetric I M) (p : M) : Set (TangentSpace I p) :=
  {v | (1 : ℝ) ∈ maximalGeodesicInterval (I := I) g p v}

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma mem_expDomain_iff
    {g : SmoothRiemannianMetric I M} {p : M} {v : TangentSpace I p} :
    v ∈ expDomain (I := I) g p ↔
      (1 : ℝ) ∈ maximalGeodesicInterval (I := I) g p v := Iff.rfl

section StationaryWitness

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] in
theorem hasGeodesicAt_zero_all_times
    (g : SmoothRiemannianMetric I M) (p : M) (t : ℝ) :
    HasGeodesicAt (I := I) g p (0 : TangentSpace I p) t := by
  classical
  refine ⟨fun _ : ℝ => p, Set.univ, isOpen_univ, isPreconnected_univ,
    Set.mem_univ _, Set.mem_univ _, ?_⟩
  refine ⟨fun _ : ℝ => (⟨p, (0 : E)⟩ : TangentBundle I M), ?_, rfl, ?_⟩
  · intro _; rfl
  · have hvf_zero : geodesicVectorField (I := I) g
        (⟨p, (0 : E)⟩ : TangentBundle I M) = 0 :=
      geodesicVectorField_zero_section (I := I) g p
    exact (isMIntegralCurve_const hvf_zero).isMIntegralCurveOn Set.univ

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] in
theorem zero_mem_expDomain (g : SmoothRiemannianMetric I M) (p : M) :
    (0 : TangentSpace I p) ∈ expDomain (I := I) g p :=
  hasGeodesicAt_zero_all_times (I := I) g p 1

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] in
theorem expDomain_nonempty (g : SmoothRiemannianMetric I M) (p : M) :
    (expDomain (I := I) g p).Nonempty :=
  ⟨0, zero_mem_expDomain (I := I) g p⟩

end StationaryWitness

section JunkValue

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] in
theorem expMap_of_not_mem_expDomain
    {g : SmoothRiemannianMetric I M} {p : M} {v : TangentSpace I p}
    (hv : v ∉ expDomain (I := I) g p) :
    expMap (I := I) g p v = p := by
  unfold expMap
  exact maximalGeodesic_of_not_mem (I := I) hv

end JunkValue

section ExpMapZeroWitnessLevel

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] in
theorem maximalGeodesicChosenCurve_zero_start_eq
    (g : SmoothRiemannianMetric I M) (p : M) :
    maximalGeodesicChosenCurve (I := I) g p (0 : TangentSpace I p)
      (hasGeodesicAt_zero_all_times (I := I) g p 1) 0 = p := by
  obtain ⟨_J, _hJ_open, _hJ_conn, _h0J, _h1J, hγ⟩ :=
    maximalGeodesicChosenCurve_spec (I := I) g p (0 : TangentSpace I p)
      (hasGeodesicAt_zero_all_times (I := I) g p 1)
  exact hγ.start_eq

end ExpMapZeroWitnessLevel

section ZeroVelocityPropagation

variable [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
    [T2Space (TangentBundle I M)] in
private lemma isMIntegralCurve_const_zero_section
    (g : SmoothRiemannianMetric I M) (p : M) :
    IsMIntegralCurve (fun _ : ℝ => (⟨p, (0 : E)⟩ : TangentBundle I M))
      (geodesicVectorFieldChart (I := I) g p) :=
  isMIntegralCurve_const (geodesicVectorFieldChart_zero_section (I := I) g p)

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem isMIntegralCurveOn_zero_section_eq_const
    (g : SmoothRiemannianMetric I M) (p : M)
    {f : ℝ → TangentBundle I M} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conn : IsPreconnected J) (h0J : (0 : ℝ) ∈ J)
    (hf : IsMIntegralCurveOn f (geodesicVectorFieldChart (I := I) g p) J)
    (hf0 : f 0 = (⟨p, (0 : E)⟩ : TangentBundle I M)) :
    ∀ t ∈ J, f t = (⟨p, (0 : E)⟩ : TangentBundle I M) := by
  classical
  set c : ℝ → TangentBundle I M :=
    fun _ : ℝ => (⟨p, (0 : E)⟩ : TangentBundle I M) with hc_def
  have hc_int : IsMIntegralCurve c (geodesicVectorFieldChart (I := I) g p) :=
    isMIntegralCurve_const_zero_section (I := I) g p
  have : PreconnectedSpace (↥J) :=
    isPreconnected_iff_preconnectedSpace.mp hJ_conn
  set Tsub : Set (↥J) := {t : ↥J | f (t : ℝ) = c (t : ℝ)} with hTsub_def
  suffices hTsub_univ : Tsub = Set.univ by
    intro t ht
    have ht_sub : (⟨t, ht⟩ : ↥J) ∈ Tsub := by
      have hu : (⟨t, ht⟩ : ↥J) ∈ (Set.univ : Set ↥J) := Set.mem_univ _
      rw [← hTsub_univ] at hu
      exact hu
    have hft : f t = c t := ht_sub
    simpa [hc_def] using hft
  have h0_mem : (⟨0, h0J⟩ : ↥J) ∈ Tsub := by
    change f 0 = c 0
    rw [hf0, hc_def]
  have hf_cont : ContinuousOn f J := hf.continuousOn
  have hc_cont : Continuous c := continuous_const
  have hf_sub_cont : Continuous (fun t : ↥J => f (t : ℝ)) := by
    refine continuousOn_iff_continuous_domRestrict.mp ?_
    exact hf_cont
  have hc_sub_cont : Continuous (fun t : ↥J => c (t : ℝ)) :=
    hc_cont.comp continuous_subtype_val
  have : T2Space (TangentBundle I M) := inferInstance
  have hTsub_closed : IsClosed Tsub := by
    have hdiag : IsClosed {p : TangentBundle I M × TangentBundle I M | p.1 = p.2} :=
      isClosed_diagonal
    have hpair_cont : Continuous
        (fun t : ↥J => (f (t : ℝ), c (t : ℝ))) :=
      hf_sub_cont.prodMk hc_sub_cont
    have : Tsub = (fun t : ↥J => (f (t : ℝ), c (t : ℝ))) ⁻¹'
        {p : TangentBundle I M × TangentBundle I M | p.1 = p.2} := by
      ext t; rfl
    rw [this]
    exact hdiag.preimage hpair_cont
  have hTsub_open : IsOpen Tsub := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    have hft₀ : f (t₀ : ℝ) = (⟨p, (0 : E)⟩ : TangentBundle I M) := ht₀
    have hp_source : (f (t₀ : ℝ)).proj ∈ (chartAt H p).source := by
      rw [hft₀]
      exact mem_chart_source H p
    have hf_at : IsMIntegralCurveAt f (geodesicVectorFieldChart (I := I) g p)
        (t₀ : ℝ) :=
      hf.isMIntegralCurveAt (hJ_open.mem_nhds t₀.2)
    have hc_at : IsMIntegralCurveAt c (geodesicVectorFieldChart (I := I) g p)
        (t₀ : ℝ) := hc_int.isMIntegralCurveAt _
    have hfc_eq : f (t₀ : ℝ) = c (t₀ : ℝ) := hft₀
    have hf_eq_c : f =ᶠ[𝓝 (t₀ : ℝ)] c :=
      isMIntegralCurveAt_geodesicVectorFieldChart_eventuallyEq
        (I := I) (g := g) (α := p) (t₀ := (t₀ : ℝ))
        (f₁ := f) (f₂ := c) hp_source hf_at hc_at hfc_eq
    rcases Filter.eventually_iff_exists_mem.mp hf_eq_c with ⟨U, hU_nhds, hU_eq⟩
    rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hV_mem⟩
    refine Filter.mem_of_superset (hV_open.preimage continuous_subtype_val
      |>.mem_nhds hV_mem) ?_
    intro s hs
    change f (s : ℝ) = c (s : ℝ)
    exact hU_eq _ (hVU hs)
  have hTsub_clopen : IsClopen Tsub := ⟨hTsub_closed, hTsub_open⟩
  exact hTsub_clopen.eq_univ ⟨_, h0_mem⟩

end ZeroVelocityPropagation

section ExpMapZero

variable [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasGeodesicAt_zero_curve_eq_p
    {g : SmoothRiemannianMetric I M} {p : M}
    {γ : ℝ → M} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conn : IsPreconnected J) (h0J : (0 : ℝ) ∈ J)
    (hγ : IsGeodesicOnWithInitial (I := I) g γ J p (0 : TangentSpace I p)) :
    ∀ s ∈ J, γ s = p := by
  obtain ⟨f, hproj, hf0, hf_int⟩ := hγ
  intro s hs
  have hf_eq : f s = (⟨p, (0 : E)⟩ : TangentBundle I M) :=
    integralCurve_eqOn (I := I) g hJ_open hJ_conn h0J hf_int
      ((isMIntegralCurve_const (geodesicVectorField_zero_section g p)).isMIntegralCurveOn J)
      hf0 hs
  have := hproj s
  rw [hf_eq] at this
  exact this.symm

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem expMap_zero
    (g : SmoothRiemannianMetric I M) (p : M) :
    expMap (I := I) g p (0 : TangentSpace I p) = p := by
  unfold expMap
  have h1 : (1 : ℝ) ∈ maximalGeodesicInterval (I := I) g p
      (0 : TangentSpace I p) :=
    hasGeodesicAt_zero_all_times (I := I) g p 1
  rw [maximalGeodesic_of_mem (I := I) (g := g) (p := p)
    (v := (0 : TangentSpace I p)) h1]
  obtain ⟨J, hJ_open, hJ_conn, h0J, h1J, hγ⟩ :=
    maximalGeodesicChosenCurve_spec (I := I) g p (0 : TangentSpace I p) h1
  exact hasGeodesicAt_zero_curve_eq_p (I := I)
    hJ_open hJ_conn h0J hγ 1 h1J

end ExpMapZero

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/Defs.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/Basic.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Set Function Filter Metric Bundle Manifold
open scoped Topology NNReal Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Riemannian.Geodesic

section ChartPhaseODE

variable [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma chartPhaseVFTime_eq_chartPhaseVF_of_mem_closedBall
    (g : SmoothRiemannianMetric I M) (α : M)
    (z₀ : E × E) (b : ContDiffBump z₀) {z : E × E}
    (hz : z ∈ Metric.closedBall z₀ b.rIn) (τ : ℝ) :
    chartPhaseVFTime (I := I) g α z₀ b τ z = chartPhaseVF (I := I) g α z := by
  simp only [chartPhaseVFTime_apply]
  exact chartPhaseVFCutoff_eq_of_mem_closedBall (I := I) g α z₀ b hz

end ChartPhaseODE

section ChartPhaseUniqueness

variable [I.Boundaryless]

def chartPhaseVFAuto (g : SmoothRiemannianMetric I M) (α : M) :
    ℝ → (E × E) → E × E :=
  fun t z =>
    let _ := t
    chartPhaseVF (I := I) g α z

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] lemma chartPhaseVFAuto_apply
    (g : SmoothRiemannianMetric I M) (α : M) (t : ℝ) (z : E × E) :
    chartPhaseVFAuto (I := I) g α t z = chartPhaseVF (I := I) g α z := rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartPhaseVF_lipschitzOnWith_locally
    (g : SmoothRiemannianMetric I M) (α : M)
    {z : E × E} (hz : z ∈ (interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) :
    ∃ K : ℝ≥0, ∃ s ∈ 𝓝 z, LipschitzOnWith K (chartPhaseVF (I := I) g α) s := by
  have hC1 : ContDiffOn ℝ 1 (chartPhaseVF (I := I) g α)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) := by
    have h := chartPhaseVF_contDiffOn (I := I) g α
    exact h.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hopen : IsOpen ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) :=
    isOpen_interior.prod isOpen_univ
  have hC1_at : ContDiffAt ℝ 1 (chartPhaseVF (I := I) g α) z :=
    hC1.contDiffAt (hopen.mem_nhds hz)
  exact hC1_at.exists_lipschitzOnWith

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartPhaseVF_orbit_uniqueness
    {g : SmoothRiemannianMetric I M} {α : M}
    {c₁ c₂ : ℝ → E × E} {z₀ : E × E}
    (hz₀ : z₀ ∈ (interior (extChartAt I α).target) ×ˢ (Set.univ : Set E))
    (h1 : c₁ 0 = z₀) (h2 : c₂ 0 = z₀)
    (hd1 : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt c₁ (chartPhaseVF (I := I) g α (c₁ t)) t ∧
        c₁ t ∈ (interior (extChartAt I α).target) ×ˢ (Set.univ : Set E))
    (hd2 : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt c₂ (chartPhaseVF (I := I) g α (c₂ t)) t ∧
        c₂ t ∈ (interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) :
    c₁ =ᶠ[𝓝 (0 : ℝ)] c₂ := by
  classical
  obtain ⟨K, sNhd, hsNhd, hlip⟩ :=
    chartPhaseVF_lipschitzOnWith_locally (I := I) g α hz₀
  set v : ℝ → (E × E) → E × E := chartPhaseVFAuto (I := I) g α with hv_def
  set s : ℝ → Set (E × E) := fun _ => sNhd with hs_def
  have hv_lip : ∀ᶠ t in 𝓝 (0 : ℝ), LipschitzOnWith K (v t) (s t) :=
    Filter.Eventually.of_forall (fun _ => hlip)
  have hc1_in_s : ∀ᶠ t in 𝓝 (0 : ℝ), c₁ t ∈ sNhd := by
    have ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, (HasDerivAt c₁ (chartPhaseVF (I := I) g α (c₁ t₀)) t₀ ∧
        c₁ t₀ ∈ (interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) ∧
        ∀ᶠ t in 𝓝 t₀, HasDerivAt c₁ (chartPhaseVF (I := I) g α (c₁ t)) t ∧
          c₁ t ∈ (interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) := by
      refine ⟨0, ?_, hd1⟩
      exact hd1.self_of_nhds
    have hcont : ContinuousAt c₁ 0 := (hd1.self_of_nhds).1.continuousAt
    have hc1_z₀ : c₁ 0 ∈ sNhd := by rw [h1]; exact mem_of_mem_nhds hsNhd
    exact hcont.preimage_mem_nhds (by rw [h1]; exact hsNhd)
  have hc2_in_s : ∀ᶠ t in 𝓝 (0 : ℝ), c₂ t ∈ sNhd := by
    have hcont : ContinuousAt c₂ 0 := (hd2.self_of_nhds).1.continuousAt
    exact hcont.preimage_mem_nhds (by rw [h2]; exact hsNhd)
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt c₁ (v t (c₁ t)) t ∧ c₁ t ∈ s t := by
    filter_upwards [hd1, hc1_in_s] with t htD htS
    exact ⟨htD.1, htS⟩
  have hg : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt c₂ (v t (c₂ t)) t ∧ c₂ t ∈ s t := by
    filter_upwards [hd2, hc2_in_s] with t htD htS
    exact ⟨htD.1, htS⟩
  have heq : c₁ 0 = c₂ 0 := h1.trans h2.symm
  exact ODE_solution_unique_of_eventually (v := v) (s := s) (K := K) (t₀ := 0)
    hv_lip hf hg heq

end ChartPhaseUniqueness

section ChartFlowOrbit

variable [I.Boundaryless]

def chartFlowOrbit (Φ : (E × E) × ℝ → E × E) (z₀ : E × E) : ℝ → E × E :=
  fun t => Φ (z₀, t)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
    [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartFlowOrbit_apply (Φ : (E × E) × ℝ → E × E) (z₀ : E × E) (t : ℝ) :
    chartFlowOrbit Φ z₀ t = Φ (z₀, t) := rfl

end ChartFlowOrbit

section ChartFlowGeodesicCurve

variable [I.Boundaryless]

def chartFlowGeodesicCurve (Φ : (E × E) × ℝ → E × E) (p : M) (v_chart : E) :
    ℝ → M :=
  fun t => (extChartAt I p).symm
    (chartFlowOrbit Φ ((extChartAt I p p, v_chart)) t).1

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [I.Boundaryless] in
@[simp] lemma chartFlowGeodesicCurve_apply
    (Φ : (E × E) × ℝ → E × E) (p : M) (v_chart : E) (t : ℝ) :
    chartFlowGeodesicCurve (I := I) Φ p v_chart t =
      (extChartAt I p).symm (Φ ((extChartAt I p p, v_chart), t)).1 := rfl

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [I.Boundaryless] in
theorem chartFlowGeodesicCurve_zero
    {Φ : (E × E) × ℝ → E × E} {p : M} {v_chart : E}
    (hinit : Φ ((extChartAt I p p, v_chart), 0) = (extChartAt I p p, v_chart)) :
    chartFlowGeodesicCurve (I := I) Φ p v_chart 0 = p := by
  unfold chartFlowGeodesicCurve chartFlowOrbit
  rw [hinit]
  exact (extChartAt I p).left_inv (mem_extChartAt_source (I := I) p)

end ChartFlowGeodesicCurve

section ChartFlowExistencePackaging

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chartFlowGeodesicCurve
    (g : SmoothRiemannianMetric I M) (p : M) (v_chart : E) :
    ∃ (ρ T : ℝ) (Φ : (E × E) × ℝ → E × E),
      0 < ρ ∧ 0 < T ∧
      ContDiffOn ℝ 1 Φ
        ((Metric.ball (((extChartAt I p p, v_chart)) : E × E) ρ) ×ˢ Set.Ioo (-T) T) ∧
      Φ (((extChartAt I p p, v_chart) : E × E), 0) = (extChartAt I p p, v_chart) ∧
      chartFlowGeodesicCurve (I := I) Φ p v_chart 0 = p := by
  set x₀ : E := extChartAt I p p with hx₀_def
  have hx₀_source : p ∈ (extChartAt I p).source :=
    mem_extChartAt_source (I := I) p
  have hx₀_target : x₀ ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hx₀_source
  have hx₀_interior : x₀ ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p hx₀_target
  obtain ⟨_b, ρ, T, Φ, hρ_pos, hT_pos, _hb_sub, hcd, hinit⟩ :=
    exists_chartPhase_contDiffOn_isLocalFlow (I := I) (M := M)
      (g := g) (α := p) (x₀ := x₀) (v₀ := v_chart) hx₀_interior
  refine ⟨ρ, T, Φ, hρ_pos, hT_pos, hcd, hinit, ?_⟩
  exact chartFlowGeodesicCurve_zero (I := I) (Φ := Φ) (p := p) (v_chart := v_chart) hinit

end ChartFlowExistencePackaging

section OrbitODE

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] in
theorem chartFlowOrbit_hasDerivAt_chartPhaseVF_of_isLocalFlow
    {g : SmoothRiemannianMetric I M} {α : M}
    {z₀ : E × E} {b : ContDiffBump z₀} {r : ℝ≥0} {ε : ℝ}
    {Φ : (E × E) × ℝ → E × E}
    (hΦ : DifferentialGeometry.Analysis.ODE.Flow.IsLocalFlow
        (chartPhaseVFTime (I := I) g α z₀ b) (0 : ℝ) z₀ r (-ε) ε Φ)
    (hz₀_ball : z₀ ∈ Metric.closedBall z₀ r) :
    ∀ t ∈ Set.Ioo (-ε) ε,
      HasDerivAt (fun s : ℝ => Φ (z₀, s))
        (chartPhaseVFCutoff (I := I) g α z₀ b (Φ (z₀, t))) t := by
  intro t ht
  have ht_icc : t ∈ Set.Icc (-ε) ε := Set.Ioo_subset_Icc_self ht
  have hd := hΦ.hasDerivWithinAt z₀ hz₀_ball t ht_icc
  have hIoo_nhds : Set.Ioo (-ε) ε ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hIcc_mem : Set.Icc (-ε) ε ∈ 𝓝 t :=
    Filter.mem_of_superset hIoo_nhds Set.Ioo_subset_Icc_self
  have hVFTime_apply :
      chartPhaseVFTime (I := I) g α z₀ b t (Φ (z₀, t)) =
        chartPhaseVFCutoff (I := I) g α z₀ b (Φ (z₀, t)) := rfl
  rw [hVFTime_apply] at hd
  exact hd.hasDerivAt hIcc_mem

end OrbitODE

section ChartCoordBridge

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chartFlow_orbit_eq_chartPhase_solution_eventually
    (g : SmoothRiemannianMetric I M) (p : M) (v_chart : E)
    {c : ℝ → E × E}
    (h0 : c 0 = ((extChartAt I p p, v_chart) : E × E))
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt c (chartPhaseVF (I := I) g p (c t)) t ∧
        c t ∈ (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    ∃ (Φ : (E × E) × ℝ → E × E),
      Φ (((extChartAt I p p, v_chart) : E × E), 0) =
        (extChartAt I p p, v_chart) ∧
      c =ᶠ[𝓝 (0 : ℝ)] (fun t => Φ (((extChartAt I p p, v_chart) : E × E), t)) := by
  classical
  set x₀ : E := extChartAt I p p with hx₀_def
  have hx₀_source : p ∈ (extChartAt I p).source :=
    mem_extChartAt_source (I := I) p
  have hx₀_target : x₀ ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hx₀_source
  have hx₀_interior : x₀ ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p hx₀_target
  obtain ⟨b, r, ε, Φ, hr, hε, hb_sub, hΦ⟩ :=
    exists_chartPhase_isLocalFlow (I := I) (M := M)
      (g := g) (α := p) (x₀ := x₀) (v₀ := v_chart) hx₀_interior
  have hΦinitial : Φ (((x₀, v_chart) : E × E), 0) = (x₀, v_chart) :=
    hΦ.apply_initial ((x₀, v_chart) : E × E)
      (Metric.mem_closedBall_self (by exact_mod_cast (le_of_lt hr)))
  refine ⟨Φ, hΦinitial, ?_⟩
  set Φorbit : ℝ → E × E := fun t => Φ ((x₀, v_chart), t) with hΦorbit_def
  have hz₀_interior : ((x₀, v_chart) : E × E) ∈
      (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) :=
    ⟨hx₀_interior, Set.mem_univ _⟩
  have hΦorbit_zero : Φorbit 0 = (x₀, v_chart) := hΦinitial
  have hc_zero : c 0 = (x₀, v_chart) := h0
  have hΦorbit_cont0 : ContinuousAt Φorbit 0 := by
    have hcont_on : ContinuousOn Φorbit (Set.Icc (-ε) ε) :=
      hΦ.orbit_continuousOn ((x₀, v_chart) : E × E)
        (Metric.mem_closedBall_self (by exact_mod_cast (le_of_lt hr)))
    have hIcc_nhds : Set.Icc (-ε) ε ∈ 𝓝 (0 : ℝ) := by
      have hIoo_nhds : Set.Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) :=
        isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩
      exact Filter.mem_of_superset hIoo_nhds Set.Ioo_subset_Icc_self
    exact (hcont_on.continuousAt hIcc_nhds)
  have hΦorbit_inner_eventually : ∀ᶠ t in 𝓝 (0 : ℝ),
      Φorbit t ∈ Metric.closedBall ((x₀, v_chart) : E × E) b.rIn := by
    have hinner_nhds : Metric.closedBall ((x₀, v_chart) : E × E) b.rIn ∈
        𝓝 ((x₀, v_chart) : E × E) :=
      Metric.closedBall_mem_nhds _ b.rIn_pos
    exact hΦorbit_cont0.preimage_mem_nhds
      (by rw [hΦorbit_zero]; exact hinner_nhds)
  have hball_sub_chart : Metric.closedBall ((x₀, v_chart) : E × E) b.rIn ⊆
      (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) := by
    refine Subset.trans ?_ hb_sub
    exact Metric.closedBall_subset_closedBall (le_of_lt b.rIn_lt_rOut)
  have hΦorbit_deriv : ∀ t ∈ Set.Ioo (-ε) ε,
      HasDerivAt Φorbit
        (chartPhaseVFCutoff (I := I) g p (x₀, v_chart) b (Φorbit t)) t := by
    intro t ht
    exact chartFlowOrbit_hasDerivAt_chartPhaseVF_of_isLocalFlow
      (I := I) (g := g) (α := p) (z₀ := (x₀, v_chart)) (b := b) (r := r) (ε := ε)
      (Φ := Φ) hΦ (Metric.mem_closedBall_self (by
        exact_mod_cast (le_of_lt hr))) t ht
  have hΦorbit_deriv_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt Φorbit
        (chartPhaseVF (I := I) g p (Φorbit t)) t ∧
        Φorbit t ∈ (interior (extChartAt I p).target) ×ˢ
          (Set.univ : Set E) := by
    have hIoo_nhds : Set.Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩
    filter_upwards [hΦorbit_inner_eventually, hIoo_nhds] with t htInner htIoo
    refine ⟨?_, hball_sub_chart htInner⟩
    have hcutoff_eq :
        chartPhaseVFCutoff (I := I) g p (x₀, v_chart) b (Φorbit t) =
        chartPhaseVF (I := I) g p (Φorbit t) :=
      chartPhaseVFCutoff_eq_of_mem_closedBall (I := I) g p (x₀, v_chart) b htInner
    have hd_cutoff : HasDerivAt Φorbit
        (chartPhaseVFCutoff (I := I) g p (x₀, v_chart) b (Φorbit t)) t :=
      hΦorbit_deriv t htIoo
    rw [hcutoff_eq] at hd_cutoff
    exact hd_cutoff
  exact chartPhaseVF_orbit_uniqueness (I := I) (g := g) (α := p)
    (c₁ := c) (c₂ := Φorbit) (z₀ := (x₀, v_chart))
    hz₀_interior hc_zero hΦorbit_zero hd hΦorbit_deriv_ev

end ChartCoordBridge

section ManifoldBridge

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartFlowGeodesicCurve_eq_of_chartPhase_solution_eventually
    (g : SmoothRiemannianMetric I M) (p : M) (v_chart : E)
    {γ : ℝ → M}
    (hγ_chart_eventually : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ (extChartAt I p).source)
    {w : ℝ → E}
    (hu0 : extChartAt I p (γ 0) = extChartAt I p p)
    (hw0 : w 0 = v_chart)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => ((extChartAt I p (γ s), w s) : E × E))
        (chartPhaseVF (I := I) g p (extChartAt I p (γ t), w t)) t ∧
      ((extChartAt I p (γ t), w t) : E × E) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :
    ∃ (Φ : (E × E) × ℝ → E × E),
      Φ (((extChartAt I p p, v_chart) : E × E), 0) =
        (extChartAt I p p, v_chart) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        γ t = chartFlowGeodesicCurve (I := I) Φ p v_chart t) := by
  classical
  have hc0 : ((extChartAt I p (γ 0), w 0) : E × E) =
      (extChartAt I p p, v_chart) := by
    rw [hu0, hw0]
  obtain ⟨Φ, hΦ_initial, hc_eq_orbit⟩ :=
    exists_chartFlow_orbit_eq_chartPhase_solution_eventually
      (I := I) (g := g) (p := p) (v_chart := v_chart)
      (c := fun s => (extChartAt I p (γ s), w s)) hc0 hd
  refine ⟨Φ, hΦ_initial, ?_⟩
  filter_upwards [hc_eq_orbit, hγ_chart_eventually] with t ht_eq ht_source
  have ht_eq_fst :
      extChartAt I p (γ t) = (Φ (((extChartAt I p p, v_chart) : E × E), t)).1 := by
    have := congrArg Prod.fst ht_eq
    exact this
  have hγ_recover : (extChartAt I p).symm (extChartAt I p (γ t)) = γ t :=
    (extChartAt I p).left_inv ht_source
  rw [← hγ_recover, ht_eq_fst]
  rfl

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [I.Boundaryless] [CompleteSpace E] in
theorem chartFlowGeodesicCurve_zero_velocity_eq_const
    (p : M) {Φ : (E × E) × ℝ → E × E}
    (hinit : Φ (((extChartAt I p p, (0 : E)) : E × E), 0) =
      (extChartAt I p p, (0 : E))) :
    chartFlowGeodesicCurve (I := I) Φ p (0 : E) 0 = p :=
  chartFlowGeodesicCurve_zero (I := I) hinit

end ManifoldBridge

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/ChartFlow/Orbit/Basic.lean ======
