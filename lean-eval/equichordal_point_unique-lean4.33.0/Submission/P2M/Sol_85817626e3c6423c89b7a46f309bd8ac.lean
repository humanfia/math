import Submission.P2M.Context_b76fdbcd48494b14b069496586613ebf
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.IsLocalHomeomorph
                                     
                                                      
                                                
                                         

open Set Topology
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_85817626e3c6423c89b7a46f309bd8ac.solution {X : Type*} [TopologicalSpace X]
    (p : X → ℂ) (hp : IsLocalHomeomorph p) :
    ∃ c : ChartedSpace ℂ X,
      (∀ x, (c.chartAt x : X → ℂ) = p) ∧
      (letI := c; IsManifold 𝓘(ℂ, ℂ) ω X ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω p) := by
  classical
  choose e he hep using hp
  let c : ChartedSpace ℂ X := {
    atlas := range e
    chartAt := e
    mem_chart_source := he
    chart_mem_atlas := fun x => mem_range_self x }
  refine ⟨c, fun x => (hep x).symm, ?_⟩
  let := c
  have hident (x y : X) :
      EqOn ((e x).symm.trans (e y)) id ((e x).symm.trans (e y)).source := by
    intro z hz
    change e y ((e x).symm z) = z
    rw [← hep y, hep x]
    exact (e x).right_inv hz.1
  have hg : HasGroupoid X (contDiffGroupoid ω 𝓘(ℂ, ℂ)) := by
    constructor
    intro u v hu hv
    obtain ⟨x, rfl⟩ := hu
    obtain ⟨y, rfl⟩ := hv
    exact (contDiffGroupoid ω 𝓘(ℂ, ℂ)).mem_of_eqOnSource
      (ofSet_mem_contDiffGroupoid ((e x).symm.trans (e y)).open_source)
      ⟨rfl, hident x y⟩
  let := hg
  have hm : IsManifold 𝓘(ℂ, ℂ) ω X := IsManifold.mk' _ _ _
  let := hm
  refine ⟨hm, ?_⟩
  intro x
  have hx : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ x) x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
      (mem_chart_source ℂ x)
  change ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (e x) x at hx
  rwa [← hep x] at hx

