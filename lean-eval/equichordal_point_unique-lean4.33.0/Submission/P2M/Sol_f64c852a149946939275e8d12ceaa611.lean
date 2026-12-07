import Submission.P2M.Context_b7f20ae1827b4807b71505ae200d0666
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.DiscreteSubset
                                                      
                                     
                                              
                                      

open Filter Metric Set Topology
open scoped Manifold

theorem _root_.P2M_Sol_f64c852a149946939275e8d12ceaa611.solution {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (Z : Set M)
    (hlocal : ∀ x : M, ∃ f : ℂ → ℂ,
      AnalyticAt ℂ f ((chartAt ℂ x) x) ∧
      ∀ᶠ z in 𝓝 ((chartAt ℂ x) x),
        (chartAt ℂ x).symm z ∈ Z ↔ f z = 0) :
    IsClosed Z ∧ IsClopen (interior Z) ∧ IsDiscrete (Z \ interior Z) := by
  have hclosed : IsClosed Z := by
    apply isClosed_iff_nhds.mpr
    intro x hx
    obtain ⟨f, hf, heq⟩ := hlocal x
    let e := chartAt ℂ x
    have hcent : x ∈ Z ↔ f (e x) = 0 := by
      have h : e.symm (e x) ∈ Z ↔ f (e x) = 0 := heq.self_of_nhds
      rwa [e.left_inv (mem_chart_source ℂ x)] at h
    apply hcent.mpr
    by_contra hn
    have hne := hf.continuousAt.eventually_ne hn
    have hpull := (e.continuousAt (mem_chart_source ℂ x)).eventually (heq.and hne)
    have hnot : ∀ᶠ t in 𝓝 x, t ∉ Z := by
      filter_upwards [hpull, e.open_source.mem_nhds (mem_chart_source ℂ x)]
        with t ht hts
      rw [e.left_inv hts] at ht
      exact fun htZ => ht.2 (ht.1.mp htZ)
    obtain ⟨t, ht, htZ⟩ := hx {t | t ∉ Z} hnot
    exact ht htZ
  have hinterior : IsClosed (interior Z) := by
    apply isClosed_iff_nhds.mpr
    intro x hx
    obtain ⟨f, hf, heq⟩ := hlocal x
    let e := chartAt ℂ x
    have hall : ∀ᶠ z in 𝓝 (e x),
        AnalyticAt ℂ f z ∧ z ∈ e.target ∧ (e.symm z ∈ Z ↔ f z = 0) := by
      filter_upwards [hf.eventually_analyticAt,
        e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ x)), heq]
        with z hz hzt hze
      exact ⟨hz, hzt, hze⟩
    obtain ⟨r, hr, hrprop⟩ := Metric.mem_nhds_iff.mp hall
    let U : Set M := e.source ∩ e ⁻¹' ball (e x) r
    have hUnhds : U ∈ 𝓝 x := inter_mem
      (e.open_source.mem_nhds (mem_chart_source ℂ x))
      ((e.continuousAt (mem_chart_source ℂ x)).preimage_mem_nhds (ball_mem_nhds _ hr))
    obtain ⟨t, htU, htZ⟩ := hx U hUnhds
    have het : e.symm (e t) = t := e.left_inv htU.1
    have htc : Tendsto e.symm (𝓝 (e t)) (𝓝 t) := by
      simpa only [het] using (e.symm.continuousAt (e.map_source htU.1)).tendsto
    have htz : ∀ᶠ z in 𝓝 (e t), f z = 0 := by
      have hball : ball (e x) r ∈ 𝓝 (e t) := isOpen_ball.mem_nhds htU.2
      filter_upwards [htc.eventually (mem_interior_iff_mem_nhds.mp htZ), hball]
        with z hz hzb
      exact (hrprop hzb).2.2.mp hz
    have hFball : AnalyticOnNhd ℂ f (ball (e x) r) := fun z hz => (hrprop hz).1
    have hconstant : EqOn f (fun _ => 0) (ball (e x) r) :=
      hFball.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ _).isPreconnected htU.2 htz
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hUnhds] with z hz
    have hm := (hrprop hz.2).2.2.mpr (hconstant hz.2)
    rwa [e.left_inv hz.1] at hm
  refine ⟨hclosed, ⟨hinterior, isOpen_interior⟩,
    isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_⟩
  intro x hx
  obtain ⟨f, hf, heq⟩ := hlocal x
  let e := chartAt ℂ x
  have hn : ¬ ∀ᶠ z in 𝓝 (e x), f z = 0 := by
    intro hz
    apply hx.2
    apply mem_interior_iff_mem_nhds.mpr
    have hpull := (e.continuousAt (mem_chart_source ℂ x)).eventually (heq.and hz)
    filter_upwards [hpull, e.open_source.mem_nhds (mem_chart_source ℂ x)]
      with t ht hts
    have hm := ht.1.mpr ht.2
    rwa [e.left_inv hts] at hm
  have hne := hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left hn
  have hpull := (e.continuousAt (mem_chart_source ℂ x)).eventually
    (heq.and (eventually_nhdsWithin_iff.mp hne))
  have hisolated : ∀ᶠ t in 𝓝 x, t ∈ Z → t = x := by
    filter_upwards [hpull, e.open_source.mem_nhds (mem_chart_source ℂ x)]
      with t ht hts htZ
    by_contra htne
    have hcoord : e t ≠ e x := fun h => htne (e.injOn hts (mem_chart_source ℂ x) h)
    apply ht.2 hcoord
    apply ht.1.mp
    rwa [e.left_inv hts]
  obtain ⟨U, hU, hUopen, hxU⟩ := eventually_nhds_iff.mp hisolated
  refine ⟨U, hUopen, ?_⟩
  ext t
  constructor
  · rintro ⟨htU, htZ⟩
    exact hU t htU htZ.1
  · rintro rfl
    exact ⟨hxU, hx⟩

