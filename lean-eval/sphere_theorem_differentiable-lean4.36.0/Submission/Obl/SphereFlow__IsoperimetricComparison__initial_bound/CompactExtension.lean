import Submission.Obl.SphereFlow__PoissonSurface__green_identity.Parts
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Set Filter Function
open scoped Topology

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth cutoff supported inside a prescribed neighborhood and identically
one on a neighborhood of each point of a compact set. -/
theorem exists_smooth_cutoff_near_compact {K U : Set E} {n : ℕ∞}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ρ : E → ℝ, ContDiff ℝ n ρ ∧ range ρ ⊆ Icc 0 1 ∧ tsupport ρ ⊆ U ∧
      ∀ p ∈ K, ρ =ᶠ[𝓝 p] (fun _ => 1) := by
  obtain ⟨V, hVo, hKV, hVU⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨W, hWo, hKW, hWV⟩ := hK.exists_isOpen_closure_subset (hVo.mem_nhdsSet.mpr hKV)
  obtain ⟨ρ, hρ, hρrange, hρsupp, hρone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := n) hVo isClosed_closure hWV
  refine ⟨ρ, hρ, hρrange, ?_, ?_⟩
  · simpa only [tsupport, hρsupp] using hVU
  · intro p hp
    filter_upwards [hWo.mem_nhds (hKW hp)] with q hq
    exact (hρone q).mp (subset_closure hq)

/-- Smooth data near a compact set extend to the ambient vector space while
preserving their germs at that set. -/
theorem exists_smooth_extension_near_compact {K U : Set E} {n : ℕ∞} {f : E → F}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ n f U) :
    ∃ F₀ : E → F, ContDiff ℝ n F₀ ∧ ∀ p ∈ K, F₀ =ᶠ[𝓝 p] f := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  obtain ⟨ρ, hρ, _, hsupp, hone⟩ := exists_smooth_cutoff_near_compact (n := n) hK hU hKU
  let F₀ : E → F := fun p => ρ p • f p
  have hF : ContDiff ℝ n F₀ := by
    apply Submission.Obl.SphereFlow__PoissonSurface__green_identity.contDiff_of_contDiffOn_of_vanish
      hU (hρ.contDiffOn.smul hf) (isClosed_tsupport ρ) hsupp
    intro p hp
    have hz : ρ p = 0 := image_eq_zero_of_notMem_tsupport hp
    change ρ p • f p = 0
    rw [hz, zero_smul]
  refine ⟨F₀, hF, ?_⟩
  intro p hp
  filter_upwards [hone p hp] with q hq
  simp only [F₀, hq, one_smul]

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
