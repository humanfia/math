import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.ManifoldEndpointPatch

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Equal germs have equal squared metric speeds, including the tangent-space transport. -/
theorem metric_curve_energy_congr
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    {f g : ℝ → M} {t : ℝ} (he : f =ᶠ[𝓝 t] g) :
    h.inner (f t) (mfderiv 𝓘(ℝ, ℝ) I f t 1) (mfderiv 𝓘(ℝ, ℝ) I f t 1) =
      h.inner (g t) (mfderiv 𝓘(ℝ, ℝ) I g t 1) (mfderiv 𝓘(ℝ, ℝ) I g t 1) := by
  rw [he.mfderiv_eq, he.self_of_nhds]
  rfl

/-- Local smooth unit-speed representatives of a continuous segment patch to a global
smooth curve. The endpoint germs come from their local representatives. -/
theorem exists_global_unit_of_local
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    {γ : ℝ → M} {L : ℝ} (hL : 0 < L)
    (hlocal : ∀ τ ∈ Icc (0 : ℝ) L,
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ L ∧ τ ∈ Icc a b ∧
        Icc a b ∈ 𝓝[Icc (0 : ℝ) L] τ ∧
        ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ EqOn c γ (Icc a b) ∧
          ∀ t ∈ Icc a b, h.inner (c t)
            (mfderiv 𝓘(ℝ, ℝ) I c t 1) (mfderiv 𝓘(ℝ, ℝ) I c t 1) = 1) :
    ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ EqOn c γ (Icc 0 L) ∧
      ∀ t ∈ Icc 0 L, h.inner (c t)
        (mfderiv 𝓘(ℝ, ℝ) I c t 1) (mfderiv 𝓘(ℝ, ℝ) I c t 1) = 1 := by
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 L) := by
    intro t ht
    obtain ⟨a, b, _, _, _, htab, hn, c, hc, heq, _⟩ := hlocal t ht
    apply (hc t).contMDiffWithinAt.congr_of_eventuallyEq _ (heq htab).symm
    filter_upwards [hn] with u hu
    exact (heq hu).symm
  obtain ⟨a₀, b₀, ha₀, hab₀, hb₀, h0ab, _, χ, hχ, hχeq, hχunit⟩ :=
    hlocal 0 ⟨le_rfl, hL.le⟩
  have ha₀eq : a₀ = 0 := le_antisymm h0ab.1 ha₀
  subst a₀
  obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, hLab, _, ψ, hψ, hψeq, hψunit⟩ :=
    hlocal L ⟨hL.le, le_rfl⟩
  have hb₁eq : b₁ = L := le_antisymm hb₁ hLab.2
  subst b₁
  have hright : EqOn ψ γ (Icc (L - (L - a₁)) L) := by
    rw [show L - (L - a₁) = a₁ by ring]
    exact hψeq
  obtain ⟨c, hc, heq, hzero, hlast⟩ := exists_smooth_manifold_endpoint_patch
    hL hab₀ (sub_pos.mpr hab₁) hγ hχ hψ hχeq hright
  refine ⟨c, hc, heq, ?_⟩
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    exact (metric_curve_energy_congr h hzero).trans (hχunit 0 ⟨le_rfl, hab₀.le⟩)
  by_cases htL : t = L
  · subst t
    exact (metric_curve_energy_congr h hlast).trans (hψunit L ⟨hab₁.le, le_rfl⟩)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have htlt : t < L := lt_of_le_of_ne ht.2 htL
  obtain ⟨a, b, ha, hab, hb, htab, hn, η, hη, hηeq, hηunit⟩ := hlocal t ht
  have hn' : Icc a b ∈ 𝓝 t := by
    simpa only [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds htpos htlt)] using hn
  have hsame : c =ᶠ[𝓝 t] η := by
    filter_upwards [hn'] with u hu
    exact (heq ⟨ha.trans hu.1, hu.2.trans hb⟩).trans (hηeq hu).symm
  exact (metric_curve_energy_congr h hsame).trans (hηunit t htab)

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
