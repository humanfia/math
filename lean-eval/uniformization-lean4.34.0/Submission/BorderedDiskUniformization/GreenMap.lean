import Submission.BorderedDiskUniformization.GreenEtale
import Submission.BorderedDiskUniformization.GreenFunction

/-!
# The global Green map

This file combines the Perron Green function, the removable pole branch, and
covering-space continuation into one holomorphic map of the bordered-disk
interior.  Its modulus controls both its zero and its approach to the outer
boundary.
-/

open LeanEval.Geometry Set Topology Metric Filter Complex
open scoped Manifold Topology

namespace Submission.BorderedDiskUniformization

open Submission ComplexCoordinateDisk Rado

noncomputable section

/-- All data from the Green construction that is used by properness and the
degree argument. -/
structure GreenMapData
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (K : AmbientC1CompactSurface X) (a : X) where
  disk : ComplexCoordinateDisk X
  harmonicMeasure : X → ℝ
  logarithmicConstant : ℝ
  outerConstant : ℝ
  green : X → ℝ
  map : X → ℂ
  disk_center : disk.center = a
  disk_subset : disk.carrier ⊆ interior K.carrier
  logarithmicConstant_pos : 0 < logarithmicConstant
  outerConstant_pos : 0 < outerConstant
  harmonicMeasure_harmonic : SurfaceHarmonicOn harmonicMeasure
    (coordinateAnnulus K (halfCoordinateDisk disk))
  harmonicMeasure_continuous : ContinuousOn harmonicMeasure
    (closure (coordinateAnnulus K (halfCoordinateDisk disk)))
  harmonicMeasure_frontier : ∀ q ∈ frontier K.carrier, harmonicMeasure q = 0
  green_harmonic : SurfaceHarmonicOn green (interior K.carrier \ {a})
  green_pos : ∀ x ∈ interior K.carrier \ {a}, 0 < green x
  green_local : ∀ x ∈ (halfCoordinateDisk disk).openCarrier, x ≠ a →
    poleLog disk 0 x ≤ green x ∧ green x ≤ poleLog disk logarithmicConstant x
  green_outer : ∀ x ∈ interior K.carrier \ {a}, x ∉ disk.openCarrier →
    green x ≤ outerConstant * harmonicMeasure x
  isGreenBranch : IsGreenBranch green a map (interior K.carrier)
  map_zero : map a = 0
  map_chart_analytic : AnalyticAt ℂ (map ∘ disk.chart.symm) (disk.chart disk.center)
  map_chart_deriv_ne : deriv (map ∘ disk.chart.symm) (disk.chart disk.center) ≠ 0

/-- The Green-map data exist for every pointed compact bordered disk. -/
theorem exists_greenMapData
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    (K : AmbientC1CompactSurface X)
    (H : K.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (a : X) (ha : a ∈ interior K.carrier) :
    Nonempty (GreenMapData K a) := by
  classical
  obtain ⟨D, v, C, T, G, hcenter, hDK, hC, hT, hvharm, hvcont,
    hvzero, hGharm, hGpos, hGlocal, hGouter⟩ :=
    exists_positive_greenEnvelope K H a ha
  obtain ⟨V₀, F₀, hV₀o, hV₀c, haV₀, hV₀U, hF₀, hF₀a, hF₀an, hF₀deriv⟩ :=
    exists_greenBranch_at_pole K D G C a hcenter hDK hC.le hGharm hGlocal
  have hloc : ∀ y ∈ interior K.carrier,
      ∃ V F, IsOpen V ∧ IsPreconnected V ∧ y ∈ V ∧
        V ⊆ interior K.carrier ∧ IsGreenBranch G a F V := by
    intro y hy
    by_cases hya : y = a
    · subst y
      exact ⟨V₀, F₀, hV₀o, hV₀c, haV₀, hV₀U, hF₀⟩
    · obtain ⟨V, F, hVo, hVc, hyV, hVU, haV, hF⟩ :=
        exists_greenBranch_away isOpen_interior hGharm hy hya
      exact ⟨V, F, hVo, hVc, hyV, hVU, hF⟩
  obtain ⟨F, hF, hFF₀⟩ := GreenEtale.exists_global_greenBranch isOpen_interior
    (interiorHomeomorph K H) hloc ha hV₀o haV₀ hV₀U hF₀
  have hFa : F a = 0 := (hFF₀.self_of_nhds.trans hF₀a)
  have htarget : D.chart D.center ∈ D.chart.target :=
    D.chart.map_source (mem_chart_source ℂ D.center)
  have hchartEq : (F ∘ D.chart.symm) =ᶠ[𝓝 (D.chart D.center)]
      (F₀ ∘ D.chart.symm) := by
    have hbase : D.chart.symm (D.chart D.center) = a := by
      rw [D.chart.left_inv (mem_chart_source ℂ D.center), hcenter]
    have hlocal : F =ᶠ[𝓝 (D.chart.symm (D.chart D.center))] F₀ := by
      simpa only [hbase] using hFF₀
    have hev := D.chart.symm.continuousAt htarget |>.eventually hlocal
    change ∀ᶠ z in 𝓝 (D.chart D.center),
      F (D.chart.symm z) = F₀ (D.chart.symm z)
    exact hev
  have hFan : AnalyticAt ℂ (F ∘ D.chart.symm) (D.chart D.center) :=
    hF₀an.congr hchartEq.symm
  have hFderiv : deriv (F ∘ D.chart.symm) (D.chart D.center) ≠ 0 := by
    rw [hchartEq.deriv_eq]
    exact hF₀deriv
  exact ⟨{
    disk := D
    harmonicMeasure := v
    logarithmicConstant := C
    outerConstant := T
    green := G
    map := F
    disk_center := hcenter
    disk_subset := hDK
    logarithmicConstant_pos := hC
    outerConstant_pos := hT
    harmonicMeasure_harmonic := hvharm
    harmonicMeasure_continuous := hvcont
    harmonicMeasure_frontier := hvzero
    green_harmonic := hGharm
    green_pos := hGpos
    green_local := hGlocal
    green_outer := hGouter
    isGreenBranch := hF
    map_zero := hFa
    map_chart_analytic := hFan
    map_chart_deriv_ne := hFderiv }⟩

end

end Submission.BorderedDiskUniformization
