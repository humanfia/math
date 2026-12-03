import Mathlib

namespace Submission.Obl.hs304_escape_cutoff_decay

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A continuous compactly supported real function is uniformly continuous
under left translation, even when the group is not a SIN group. -/
theorem compact_support_uniform_left_translation (f : G → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set G, U ∈ nhds (1 : G) ∧
      ∀ h ∈ U, ∀ y : G, |f (h * y) - f y| < ε := by
  let : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have hu : UniformContinuous f :=
    hf.uniformContinuous_of_tendsto_cocompact hfc.is_zero_at_infty
  have hεu : {p : ℝ × ℝ | dist p.1 p.2 < ε} ∈ uniformity ℝ :=
    Metric.uniformity_basis_dist.mem_of_mem hε
  have hpre : {p : G × G | dist (f p.1) (f p.2) < ε} ∈ uniformity G :=
    hu hεu
  change {p : G × G | dist (f p.1) (f p.2) < ε} ∈
    Filter.comap (fun p : G × G => p.2 * p.1⁻¹) (nhds (1 : G)) at hpre
  obtain ⟨U, hU, hUsub⟩ := Filter.mem_comap.mp hpre
  refine ⟨U, hU, ?_⟩
  intro h hh y
  have hspec := hUsub (show ((y, h * y) : G × G) ∈
      (fun p : G × G => p.2 * p.1⁻¹) ⁻¹' U by simpa using hh)
  change dist (f y) (f (h * y)) < ε at hspec
  simpa only [Real.dist_eq, abs_sub_comm] using hspec

/-- Conjugation by a compact family sends one sufficiently small identity
neighbourhood into any prescribed identity neighbourhood. -/
theorem compact_conjugators_nhds (T : Set G) (hT : IsCompact T)
    {U : Set G} (hU : U ∈ nhds (1 : G)) :
    ∃ V : Set G, V ∈ nhds (1 : G) ∧
      ∀ h ∈ V, ∀ t ∈ T, t⁻¹ * h * t ∈ U := by
  have hc : Continuous (fun p : G × G => p.2⁻¹ * p.1 * p.2) :=
    (continuous_snd.inv.mul continuous_fst).mul continuous_snd
  have he : ∀ᶠ h in nhds (1 : G), ∀ t ∈ T, t⁻¹ * h * t ∈ U := by
    apply hT.eventually_forall_of_forall_eventually
    intro t ht
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  exact ⟨{h | ∀ t ∈ T, t⁻¹ * h * t ∈ U}, he, fun _ hh => hh⟩

/-- The modulus of continuity needed after changing variables in a Haar
convolution, uniformly over a compact set of integration parameters. -/
theorem compact_support_uniform_conjugate_translation
    (f : G → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (T : Set G) (hT : IsCompact T) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set G, V ∈ nhds (1 : G) ∧
      ∀ h ∈ V, ∀ t ∈ T, ∀ y : G,
        |f (t⁻¹ * h * y) - f (t⁻¹ * y)| < ε := by
  obtain ⟨U, hU, hUf⟩ := compact_support_uniform_left_translation f hf hfc hε
  obtain ⟨V, hV, hVT⟩ := compact_conjugators_nhds T hT hU
  refine ⟨V, hV, ?_⟩
  intro h hh t ht y
  simpa [mul_assoc] using hUf (t⁻¹ * h * t) (hVT h hh t ht) (t⁻¹ * y)

end Submission.Obl.hs304_escape_cutoff_decay
