import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.NearTranslation
import Submission.Seed.Mandelbar.Basic

/-!
# Near-conjugacy in a chart, for nearby parameters

Let `χ₂` be injective holomorphic on an open set `S₂`, and suppose that on a compact set `K` the
iterate `f_c^m` is a translation in the charts: `f_c^m (χ₁ ζ) = χ₂ (ζ + v)`. For parameters `a`
close to `c`, the same holds up to `ε`: `f_a^m (χ₁ ζ) = χ₂ ζ'` with `ζ' ∈ S₂`,
`‖ζ' - (ζ + v)‖ < ε`, uniformly on `K` (`chart_near_conjugacy`). This covers the repelling
cylinder (`repelling_near_conjugacy`) and the strip of an attracting cylinder.
-/

open Complex Filter Topology Set Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

theorem chart_near_conjugacy {c : ℂ} {m : ℕ} {χ₁ χ₂ : ℂ → ℂ} {S₂ K : Set ℂ} {v : ℂ}
    (hS₂ : IsOpen S₂) (hχ₂d : DifferentiableOn ℂ χ₂ S₂) (hχ₂i : InjOn χ₂ S₂)
    (hK : IsCompact K) (hχ₁ : ContinuousOn χ₁ K) (hKv : ∀ ζ ∈ K, ζ + v ∈ S₂)
    (hconj : ∀ ζ ∈ K, (Tantibar c)^[m] (χ₁ ζ) = χ₂ (ζ + v)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 c, ∀ ζ ∈ K, ∃ ζ' ∈ S₂, (Tantibar a)^[m] (χ₁ ζ) = χ₂ ζ' ∧
      ‖ζ' - (ζ + v)‖ < ε := by
  obtain ⟨Θ, hΘo, hΘS, hΘχ, hχΘ, hΘd⟩ := exists_holomorphic_inverse hS₂ hχ₂d hχ₂i
  -- the image of the shifted set and a thickening inside `χ₂ '' S₂`
  set K₁ : Set ℂ := (fun ζ => ζ + v) '' K with hK₁
  have hK₁c : IsCompact K₁ := hK.image (continuous_id.add continuous_const)
  have hK₁S : K₁ ⊆ S₂ := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hKv ζ hζ
  have hχK₁c : IsCompact (χ₂ '' K₁) := hK₁c.image_of_continuousOn (hχ₂d.continuousOn.mono hK₁S)
  obtain ⟨η₀, hη₀, hη₀sub⟩ :=
    hχK₁c.exists_cthickening_subset_open hΘo (image_mono hK₁S)
  have hthc : IsCompact (cthickening η₀ (χ₂ '' K₁)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hχK₁c.isBounded.cthickening
  have huc := hthc.uniformContinuousOn_of_continuous (hΘd.continuousOn.mono hη₀sub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η₁, hη₁, hη₁c⟩ := huc ε hε
  set η : ℝ := min η₀ η₁ with hη
  have hηpos : 0 < η := lt_min hη₀ hη₁
  -- `f_a^m` is uniformly close to `f_c^m` on `χ₁ '' K`
  have hχKc : IsCompact (χ₁ '' K) := hK.image_of_continuousOn hχ₁
  obtain ⟨G, hG⟩ : ∃ G : ℂ × ℂ → ℂ, G = fun p => (Tantibar p.1)^[m] p.2 := ⟨_, rfl⟩
  have hcont : Continuous G := by
    rw [hG]; exact Submission.Seed.Mandelbar.continuous_iterate_tantibar m
  have hGapp : ∀ a w, G (a, w) = (Tantibar a)^[m] w := fun a w => by rw [hG]
  have hclose : ∀ᶠ a in 𝓝 c, ∀ w ∈ χ₁ '' K, dist (G (a, w)) (G (c, w)) < η := by
    apply hχKc.eventually_forall_of_forall_eventually
    intro w _
    have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (c, w), dist (G p) (G (c, w)) < η / 2 :=
      (Metric.tendsto_nhds.mp hcont.continuousAt) _ (half_pos hηpos)
    have hc2 : Continuous (fun p : ℂ × ℂ => G (c, p.2)) :=
      hcont.comp (continuous_const.prodMk continuous_snd)
    have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (c, w), dist (G (c, p.2)) (G (c, w)) < η / 2 :=
      (Metric.tendsto_nhds.mp hc2.continuousAt) _ (half_pos hηpos)
    filter_upwards [h1, h2] with p hp1 hp2
    calc dist (G (p.1, p.2)) (G (c, p.2)) ≤ dist (G p) (G (c, w)) + dist (G (c, p.2)) (G (c, w)) :=
          dist_triangle_right _ _ _
      _ < η := by linarith
  filter_upwards [hclose] with a ha
  intro ζ hζ
  have hy₀ : χ₂ (ζ + v) ∈ χ₂ '' K₁ := ⟨ζ + v, ⟨ζ, hζ, rfl⟩, rfl⟩
  set y := (Tantibar a)^[m] (χ₁ ζ) with hy
  have hyd : dist y (χ₂ (ζ + v)) < η := by
    have h1 := ha (χ₁ ζ) ⟨ζ, hζ, rfl⟩
    rw [hGapp, hGapp, hconj ζ hζ] at h1
    exact h1
  have hyth : y ∈ cthickening η₀ (χ₂ '' K₁) :=
    mem_cthickening_of_dist_le y (χ₂ (ζ + v)) η₀ _ hy₀ (hyd.le.trans (min_le_left _ _))
  have hy₀th : χ₂ (ζ + v) ∈ cthickening η₀ (χ₂ '' K₁) := self_subset_cthickening _ hy₀
  have hyS := hη₀sub hyth
  refine ⟨Θ y, hΘS hyS, (hχΘ y hyS).symm, ?_⟩
  have h1 := hη₁c y hyth (χ₂ (ζ + v)) hy₀th (lt_of_lt_of_le hyd (min_le_right _ _))
  rw [hΘχ (ζ + v) (hKv ζ hζ), dist_eq_norm] at h1
  exact h1

end Submission.Obl.attachment_periodic_access_height
