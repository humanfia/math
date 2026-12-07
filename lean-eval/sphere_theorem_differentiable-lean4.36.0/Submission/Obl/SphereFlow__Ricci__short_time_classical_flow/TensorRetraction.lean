import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TensorPositivity

/-! Smooth extension of admissible tensor coefficients to all scalar matrices. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace SystemGeometry

section CompactTube

variable {X V : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup V]

/-- A jointly continuous family remains uniformly close to its initial section
on a common positive interval. The strict bound also gives an open region where
a coefficient extension agrees with the original equation. -/
lemma shortTime_norm_sub_lt {T : ℝ} (hT : 0 < T) (f : ℝ → X → V)
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 T ×ˢ univ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : ℝ, 0 < S ∧ S < T ∧ ∀ t ∈ Icc 0 S, ∀ x, ‖f t x - f 0 x‖ < δ := by
  have hf0 : Continuous (f 0) :=
    hf.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨⟨le_rfl, hT⟩, mem_univ x⟩)
  exact shortTime_open_property hT f hf
    (isOpen_lt (continuous_snd.sub (hf0.comp continuous_fst)).norm continuous_const)
    (fun x => by simpa using hδ)

lemma uniform_ball_in_open (f : X → V) (hf : Continuous f)
    {U : Set (X × V)} (hU : IsOpen U) (h0 : ∀ x, (x, f x) ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x v, ‖v - f x‖ < ε → (x, v) ∈ U := by
  have hc : Continuous (fun p : V × X => (p.2, f p.2 + p.1)) :=
    continuous_snd.prodMk ((hf.comp continuous_snd).add continuous_fst)
  have hevent : ∀ᶠ v in 𝓝 (0 : V), ∀ x ∈ (univ : Set X), (x, f x + v) ∈ U := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    apply hc.continuousAt (hU.mem_nhds ?_)
    simpa using h0 x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hevent
  refine ⟨ε, hε, fun x v hv => ?_⟩
  have hh := hball (show v - f x ∈ Metric.ball (0 : V) ε from by simpa using hv) x (mem_univ _)
  simpa using hh

end CompactTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

namespace SmoothSpanningFrame

variable {κ : Type} [Fintype κ] (F : SmoothSpanningFrame (I := I) (M := M) κ)

lemma encode_smooth (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g) :
    ContMDiff I 𝓘(ℝ, κ → κ → ℝ) ∞ (fun x => F.encode x (g.inner x).toLinearMap₁₂) := by
  apply contMDiff_pi_space.mpr
  intro a
  apply contMDiff_pi_space.mpr
  intro b x
  have hh := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
    (F.field a).contMDiff (F.field b).contMDiff
  exact (contMDiffAt_totalSpace.mp (hh x)).2

/-- The scalar-system coefficients can be evaluated at this smooth map to ensure
positivity for every scalar unknown, while preserving the original equation in
a fixed neighborhood of the initial metric. -/
theorem exists_positive_retraction [CompactSpace M]
    (U₀ : M → κ → κ → ℝ) (hU₀ : ContMDiff I 𝓘(ℝ, κ → κ → ℝ) ∞ U₀)
    (hpos : ∀ x, F.Positive x (U₀ x)) :
    ∃ (δ : ℝ) (r : M → (κ → κ → ℝ) → (κ → κ → ℝ)), 0 < δ ∧
      ContMDiff (I.prod 𝓘(ℝ, κ → κ → ℝ)) 𝓘(ℝ, κ → κ → ℝ) ∞ (Function.uncurry r) ∧
      (∀ x U, F.Positive x (r x U)) ∧
      (∀ x U, ‖U - U₀ x‖ ≤ δ → r x U = U) := by
  obtain ⟨ε, hε, hball⟩ := uniform_ball_in_open U₀ hU₀.continuous F.isOpen_positive hpos
  let b : ContDiffBump (0 : κ → κ → ℝ) := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  let r : M → (κ → κ → ℝ) → (κ → κ → ℝ) := fun x U => U₀ x + b (U - U₀ x) • (U - U₀ x)
  refine ⟨ε / 4, r, by linarith, ?_, ?_, ?_⟩
  · have hu : ContMDiff (I.prod 𝓘(ℝ, κ → κ → ℝ)) 𝓘(ℝ, κ → κ → ℝ) ∞
        (fun p : M × (κ → κ → ℝ) => U₀ p.1) := hU₀.comp contMDiff_fst
    have hd : ContMDiff (I.prod 𝓘(ℝ, κ → κ → ℝ)) 𝓘(ℝ, κ → κ → ℝ) ∞
        (fun p : M × (κ → κ → ℝ) => p.2 - U₀ p.1) := contMDiff_snd.sub hu
    exact hu.add ((b.contDiff.contMDiff.comp hd).smul hd)
  · intro x U
    by_cases hsmall : ‖U - U₀ x‖ < ε / 2
    · apply hball x (r x U)
      have heq : r x U - U₀ x = b (U - U₀ x) • (U - U₀ x) := by dsimp [r]; abel
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
      have hh : b (U - U₀ x) * ‖U - U₀ x‖ ≤ ‖U - U₀ x‖ :=
        mul_le_of_le_one_left (norm_nonneg _) b.le_one
      linarith
    · have hb : b (U - U₀ x) = 0 := b.zero_of_le_dist (by simpa [b] using le_of_not_gt hsmall)
      simpa only [r, hb, zero_smul, add_zero] using hpos x
  · intro x U hU
    have hb : b (U - U₀ x) = 1 := b.one_of_mem_closedBall (by simpa [b] using hU)
    simp only [r, hb, one_smul, add_sub_cancel]

end SmoothSpanningFrame
end SystemGeometry
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
