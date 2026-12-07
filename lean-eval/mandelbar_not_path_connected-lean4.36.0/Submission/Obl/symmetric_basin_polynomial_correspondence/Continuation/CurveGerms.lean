import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.LocalPairLift
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.NormalizationFilters
import Mathlib.Geometry.Manifold.ChartedSpace

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Function Topology Metric

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

/-- An injective holomorphic disk model with a linear or quadratic first
coordinate. Its source may be any open set of the parameter plane. -/
structure PowerCurveModel where
  base : ℂ
  degree : ℕ
  degree_one_or_two : degree = 1 ∨ degree = 2
  second : ℂ → ℂ
  source : Set ℂ
  open_source : IsOpen source
  second_analytic : AnalyticOnNhd ℂ second source
  injective_pair : InjOn (fun t => (base + t ^ degree, second t)) source

def PowerCurveModel.eval (M : PowerCurveModel) (t : ℂ) : ℂ × ℂ :=
  (M.base + t ^ M.degree, M.second t)

def PowerCurveModel.germData (M : PowerCurveModel) (t : ℂ) :
    (ℂ × ℂ) × Filter (ℂ × ℂ) :=
  (M.eval t, Filter.map M.eval (𝓝 t))

/-- Primitive image germs are represented by their ambient base point and
image neighborhood filter. -/
def PowerCurveGerm := {g : (ℂ × ℂ) × Filter (ℂ × ℂ) //
  ∃ (M : PowerCurveModel) (t : ℂ), t ∈ M.source ∧ M.germData t = g}

def PowerCurveModel.germ (M : PowerCurveModel) (t : M.source) : PowerCurveGerm :=
  ⟨M.germData t, M, t, t.property, rfl⟩

theorem PowerCurveModel.germ_injective (M : PowerCurveModel) : Injective M.germ := by
  intro s t he
  apply Subtype.ext
  apply M.injective_pair s.property t.property
  exact congrArg (fun g : PowerCurveGerm => g.val.1) he

theorem PowerCurveModel.eval_analytic (M : PowerCurveModel) :
    AnalyticOnNhd ℂ M.eval M.source := by
  intro t ht
  exact (analyticAt_const.add (analyticAt_id.pow M.degree)).prod
    (M.second_analytic t ht)

/-- Equality at one image germ extends to a biholomorphic change of
parameter on a neighborhood, and hence to equality of all nearby germs. -/
theorem PowerCurveModel.local_germ_change (M N : PowerCurveModel)
    {a b : ℂ} (ha : a ∈ M.source) (hb : b ∈ N.source)
    (he : M.germData a = N.germData b) :
    ∃ φ : OpenPartialHomeomorph ℂ ℂ, a ∈ φ.source ∧ φ a = b ∧
      AnalyticOnNhd ℂ φ φ.source ∧ AnalyticOnNhd ℂ φ.symm φ.target ∧
      ∀ᶠ t in 𝓝 a, t ∈ M.source ∧ φ t ∈ N.source ∧
        M.germData t = N.germData (φ t) := by
  have hbase : M.base + a ^ M.degree = N.base + b ^ N.degree :=
    congrArg (fun g : (ℂ × ℂ) × Filter (ℂ × ℂ) => g.1.1) he
  have hfilter : Filter.map M.eval (𝓝 a) = Filter.map N.eval (𝓝 b) :=
    congrArg Prod.snd he
  obtain ⟨φ, haφ, hφb, hφa, hφsa, hφeq⟩ := primitive_power_chart_reparametrization
    N.degree_one_or_two N.open_source hb
    (analyticAt_const.add (analyticAt_id.pow M.degree)) (M.second_analytic a ha)
    N.second_analytic N.injective_pair (M.open_source.mem_nhds ha) M.injective_pair hbase hfilter
  have heval : M.eval =ᶠ[𝓝 a] N.eval ∘ φ := by
    filter_upwards [hφeq] with t ht
    exact Prod.ext ht.1 ht.2
  have htN : ∀ᶠ t in 𝓝 a, φ t ∈ N.source :=
    (φ.continuousAt haφ).tendsto.eventually (hφb ▸ N.open_source.mem_nhds hb)
  refine ⟨φ, haφ, hφb, hφa, hφsa, ?_⟩
  filter_upwards [M.open_source.mem_nhds ha, φ.open_source.mem_nhds haφ,
    htN, heval, heval.eventually_nhds] with t ht htφ htN hte hnear
  refine ⟨ht, htN, Prod.ext hte ?_⟩
  change Filter.map M.eval (𝓝 t) = Filter.map N.eval (𝓝 (φ t))
  rw [Filter.map_congr hnear, ← Filter.map_map, φ.map_nhds_eq htφ]

/-- The disjoint union of all parameter domains maps onto the germ space. -/
def PowerCurveGerm.fromCharts (t : Σ M : PowerCurveModel, M.source) : PowerCurveGerm :=
  t.1.germ t.2

scoped instance instPowerCurveGermTopology : TopologicalSpace PowerCurveGerm :=
  TopologicalSpace.coinduced PowerCurveGerm.fromCharts inferInstance

theorem PowerCurveModel.continuous_germ (M : PowerCurveModel) : Continuous M.germ := by
  have hc : Continuous PowerCurveGerm.fromCharts := continuous_coinduced_rng
  exact hc.comp (continuous_sigmaMk (i := M))

/-- Each parameter disk is an open subset of the space of image germs. -/
theorem PowerCurveModel.isOpenMap_germ (M : PowerCurveModel) : IsOpenMap M.germ := by
  intro W hW
  apply isOpen_coinduced.mpr
  apply isOpen_sigma_iff.mpr
  intro N
  rw [isOpen_iff_mem_nhds]
  intro a ha
  obtain ⟨b, hbW, he⟩ := ha
  have hdata : N.germData a = M.germData b := congrArg Subtype.val he.symm
  obtain ⟨φ, haφ, hφb, hφan, hφsan, hloc⟩ :=
    N.local_germ_change M a.property b.property hdata
  obtain ⟨O, hOo, hOeq⟩ := isOpen_induced_iff.mp hW
  have hbO : (b : ℂ) ∈ O := by
    rw [← hOeq] at hbW
    exact hbW
  have hφO : ∀ᶠ t in 𝓝 (a : ℂ), φ t ∈ O :=
    (φ.continuousAt haφ).tendsto.eventually (hφb ▸ hOo.mem_nhds hbO)
  have hev : ∀ᶠ t in 𝓝 (a : ℂ), t ∈ N.source ∧ φ t ∈ M.source ∧
      N.germData t = M.germData (φ t) ∧ φ t ∈ O := by
    filter_upwards [hloc, hφO] with t ht htO
    exact ⟨ht.1, ht.2.1, ht.2.2, htO⟩
  have hsub : Tendsto (fun t : N.source => (t : ℂ)) (𝓝 a) (𝓝 (a : ℂ)) :=
    continuous_subtype_val.continuousAt.tendsto
  filter_upwards [hsub.eventually hev] with t ht
  refine ⟨⟨φ t, ht.2.1⟩, ?_, ?_⟩
  · rw [← hOeq]
    exact ht.2.2.2
  · apply Subtype.ext
    exact ht.2.2.1.symm

theorem PowerCurveModel.isOpenEmbedding_germ (M : PowerCurveModel) :
    IsOpenEmbedding M.germ :=
  .of_continuous_injective_isOpenMap M.continuous_germ M.germ_injective M.isOpenMap_germ

/-- Ambient evaluation is continuous even when different germs have the
same ambient value. -/
theorem PowerCurveGerm.continuous_eval :
    Continuous (fun g : PowerCurveGerm => g.val.1) := by
  apply continuous_coinduced_dom.mpr
  apply continuous_sigma
  intro M
  exact continuousOn_iff_continuous_domRestrict.mp M.eval_analytic.continuousOn

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
