import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.CutoffEquation
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.FlowSupport
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.FlowUniqueness
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.EndpointPatch
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.LocalODEBootstrap

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

/-- Local smooth equations with unit speed give a global smooth extension, including
one-sided endpoints. Compact cutoffs keep both endpoint extensions in the given domain. -/
theorem exists_smooth_unit_extension
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) {U : Set E} {γ : ℝ → E} {L : ℝ} (hL : 0 < L)
    (hlocal : ∀ t ∈ Icc (0 : ℝ) L, ∃ δ > 0, ∃ V : Set E,
      IsOpen V ∧ V ⊆ U ∧ γ t ∈ V ∧ ∃ f : E → E, ContDiffOn ℝ ∞ f V ∧
        ∀ r ∈ Icc 0 L, |r - t| < δ → γ r ∈ V ∧
          HasDerivWithinAt γ (f (γ r)) (Icc 0 L) r ∧
          g (γ r) (f (γ r)) (f (γ r)) = 1) :
    ∃ c : ℝ → E, ContDiff ℝ ∞ c ∧ EqOn c γ (Icc 0 L) ∧
      (∀ t, c t ∈ U) ∧ ∀ t ∈ Icc 0 L, g (c t) (deriv c t) (deriv c t) = 1 := by
  have hγ : ContDiffOn ℝ ∞ γ (Icc 0 L) := by
    apply contDiffOn_of_locally_autonomous_ode (uniqueDiffOn_Icc hL)
    intro t ht
    obtain ⟨δ, hδ, V, _, _, _, f, hf, hode⟩ := hlocal t ht
    exact ⟨δ, hδ, V, f, hf, fun r hr hsmall =>
      ⟨(hode r hr hsmall).1, (hode r hr hsmall).2.1⟩⟩
  have hγU : MapsTo γ (Icc 0 L) U := by
    intro t ht
    obtain ⟨_, _, V, _, hVU, htV, _⟩ := hlocal t ht
    exact hVU htV
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLmem : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  obtain ⟨δ₀, hδ₀, V₀, hV₀, hV₀U, h0V, f₀, hf₀, hode₀⟩ := hlocal 0 h0
  obtain ⟨ρ₀, hρ₀, F₀, hF₀, hc₀, hz₀, hFode₀⟩ := exists_compact_cutoff_equation
    hδ₀ (hγ.continuousOn 0 h0) hV₀ hV₀U h0V hf₀
    (fun r hr hs => (hode₀ r hr hs).2.1)
  let ε₀ := min L (ρ₀ / 2)
  have hε₀ : 0 < ε₀ := lt_min hL (half_pos hρ₀)
  have hε₀L : ε₀ ≤ L := min_le_left _ _
  have hε₀ρ : ε₀ < ρ₀ := (min_le_right _ _).trans_lt (half_lt_self hρ₀)
  let χ : ℝ → E := fun t => StaticFlow.flow F₀ hF₀ hc₀ t (γ 0)
  have hχ : ContDiff ℝ ∞ χ := StaticFlow.time_contDiff F₀ hF₀ hc₀ (γ 0)
  have hχU (t : ℝ) : χ t ∈ U := StaticFlow.mapsTo F₀ hF₀ hc₀ U hz₀ t (hγU h0)
  have hleft : EqOn χ γ (Icc 0 ε₀) := by
    have hder (r : ℝ) (hr : r ∈ Icc 0 ε₀) :
        HasDerivWithinAt γ (F₀ (γ r)) (Icc 0 ε₀) r := by
      apply (hFode₀ r ⟨hr.1, hr.2.trans hε₀L⟩ ?_).mono
        (Icc_subset_Icc le_rfl hε₀L)
      simpa only [sub_zero, abs_of_nonneg hr.1] using hr.2.trans_lt hε₀ρ
    intro r hr
    simpa only [sub_zero, χ] using
      (StaticFlow.eqOn_of_hasDerivWithinAt F₀ hF₀ hc₀ hder hr).symm
  obtain ⟨δ₁, hδ₁, V₁, hV₁, hV₁U, hLV, f₁, hf₁, hode₁⟩ := hlocal L hLmem
  obtain ⟨ρ₁, hρ₁, F₁, hF₁, hc₁, hz₁, hFode₁⟩ := exists_compact_cutoff_equation
    hδ₁ (hγ.continuousOn L hLmem) hV₁ hV₁U hLV hf₁
    (fun r hr hs => (hode₁ r hr hs).2.1)
  let ε₁ := min L (ρ₁ / 2)
  have hε₁ : 0 < ε₁ := lt_min hL (half_pos hρ₁)
  have hε₁L : ε₁ ≤ L := min_le_left _ _
  have hε₁ρ : ε₁ < ρ₁ := (min_le_right _ _).trans_lt (half_lt_self hρ₁)
  let ψ : ℝ → E := fun t => StaticFlow.flow F₁ hF₁ hc₁ (t - L) (γ L)
  have hψ : ContDiff ℝ ∞ ψ :=
    (StaticFlow.time_contDiff F₁ hF₁ hc₁ (γ L)).comp (contDiff_id.sub contDiff_const)
  have hψU (t : ℝ) : ψ t ∈ U :=
    StaticFlow.mapsTo F₁ hF₁ hc₁ U hz₁ (t - L) (hγU hLmem)
  have hright : EqOn ψ γ (Icc (L - ε₁) L) := by
    have hder (r : ℝ) (hr : r ∈ Icc (L - ε₁) L) :
        HasDerivWithinAt γ (F₁ (γ r)) (Icc (L - ε₁) L) r := by
      apply (hFode₁ r ⟨by linarith [hr.1], hr.2⟩ ?_).mono
        (Icc_subset_Icc (by linarith) le_rfl)
      rw [abs_of_nonpos (sub_nonpos.mpr hr.2)]
      linarith [hr.1]
    intro r hr
    exact (StaticFlow.eqOn_of_hasDerivWithinAt_from_right F₁ hF₁ hc₁ hder hr).symm
  obtain ⟨c, hc, heq, hcU⟩ := exists_smooth_endpoint_patch
    hL hε₀ hε₁ hγ hγU hχ hψ hχU hψU hleft hright
  refine ⟨c, hc, heq, hcU, ?_⟩
  intro t ht
  obtain ⟨δ, hδ, V, _, _, _, f, hf, hode⟩ := hlocal t ht
  obtain ⟨_, hder, hunit⟩ := hode t ht (by simpa only [sub_self, abs_zero] using hδ)
  have hcder : HasDerivWithinAt γ (deriv c t) (Icc 0 L) t :=
    ((hc.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt).congr
      (fun r hr => (heq hr).symm) (heq ht).symm
  have heqder : deriv c t = f (γ t) :=
    UniqueDiffWithinAt.eq_deriv (Icc 0 L) (uniqueDiffOn_Icc hL t ht) hcder hder
  rw [heq ht, heqder]
  exact hunit

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
