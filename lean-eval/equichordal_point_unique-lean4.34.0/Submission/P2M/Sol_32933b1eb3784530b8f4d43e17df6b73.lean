import Submission.P2M.Context_07e6f31f074d4e239060041c7a246761
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveDivisors
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
                                                              
                                                                      
                                                                                  

open Geometry.Equichordal Filter Set Topology
open scoped Manifold

theorem _root_.P2M_Sol_32933b1eb3784530b8f4d43e17df6b73.solution {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (n d : ℕ) (F : (Fin (n + 1) → ℂ) → ℂ)
    (hF : ∀ v ≠ 0, AnalyticAt ℂ F v)
    (hhom : ∀ (c : ℂ) (v : Fin (n + 1) → ℂ), c ≠ 0 → F (c • v) = c ^ d * F v)
    (p : M → CP n) (hp : HasLocalHolomorphicProjectiveLifts n p) :
    (∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
      projectivizeVector n v hv ∈ projectiveHomogeneousZeroLocus n F ↔ F v = 0) ∧
    (∀ x : M, ∃ f : ℂ → ℂ,
      AnalyticAt ℂ f ((chartAt ℂ x) x) ∧
      ∀ᶠ z in 𝓝 ((chartAt ℂ x) x),
        p ((chartAt ℂ x).symm z) ∈ projectiveHomogeneousZeroLocus n F ↔ f z = 0) := by
  have hrep : ∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
      projectivizeVector n v hv ∈ projectiveHomogeneousZeroLocus n F ↔ F v = 0 := by
    intro v hv
    constructor
    · rintro ⟨w, hw, heq, hzero⟩
      obtain ⟨c, hc, hvc⟩ := (complexProjective_homogeneous_coordinates n).2.2 w v hw hv |>.mp heq
      rw [hvc, hhom c w hc, hzero, mul_zero]
    · intro hz
      exact ⟨v, hv, rfl, hz⟩
  refine ⟨hrep, ?_⟩
  intro x
  obtain ⟨V, hV, hn, hlift⟩ := hp x
  refine ⟨fun z => F (V z), (hF _ hn).comp hV, ?_⟩
  change ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) x x),
    p ((extChartAt 𝓘(ℂ, ℂ) x).symm z) ∈ projectiveHomogeneousZeroLocus n F ↔ F (V z) = 0
  filter_upwards [hlift] with z hz
  obtain ⟨hv, heq⟩ := hz
  rw [heq]
  exact hrep (V z) hv

