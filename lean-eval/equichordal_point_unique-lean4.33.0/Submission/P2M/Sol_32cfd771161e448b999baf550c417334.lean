import Submission.P2M.Context_cf42c772ac734db4a94a15edeb7f09dc
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_power_ends_compact_image_of_finite_branches
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_power_descent_of_germ
import Mathlib.Analysis.Complex.OpenMapping
                                                                                                
                                                                          
                                           

open Geometry.Equichordal Topology Filter Set Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_32cfd771161e448b999baf550c417334.solution {I J Y E : Type*} [Finite I] [Finite J]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y]
    (f : ℂ → Y)
    (hf : ∀ z ≠ 0, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f z)
    (g₀ : I → ℂ → Y) (g₁ : J → ℂ → Y)
    (hg₀ : ∀ i, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (g₀ i) 0)
    (hg₁ : ∀ j, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (g₁ j) 0)
    (d : ℕ) (hd : 0 < d) (A : ℂ)
    (h₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ i, f z = g₀ i (z ^ d))
    (h₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ j, f z⁻¹ = g₁ j (A * z ^ d)) :
    ∃ (G₀ G₁ : ℂ → Y) (i : I) (j : J),
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω G₀ ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω G₁ ∧
      (∀ z ≠ 0, G₀ (z ^ d) = f z) ∧
      (∀ z ≠ 0, G₁ (z ^ d) = f z⁻¹) ∧
      G₀ =ᶠ[𝓝 0] g₀ i ∧ G₁ =ᶠ[𝓝 0] (fun z => g₁ j (A * z)) ∧
      (∀ z ≠ 0, G₀ z = G₁ z⁻¹) ∧
      IsCompact (range G₀ ∪ range G₁) ∧
      closure (f '' ({0}ᶜ : Set ℂ)) = range G₀ ∪ range G₁ ∧
      range G₀ ∪ range G₁ = f '' ({0}ᶜ : Set ℂ) ∪ {G₀ 0, G₁ 0} := by
  obtain ⟨F₀, F₁, i, j, hF₀, hF₁, hf₀, hf₁, hgerm₀, hgerm₁,
      hglue, hcomp, hclosure, hrange⟩ :=
    holomorphic_power_ends_compact_image_of_finite_branches f hf g₀ g₁ hg₀ hg₁ d hd A h₀ h₁
  obtain ⟨G₀, hG₀, hpow₀, hseed₀, hrange₀, _⟩ :=
    holomorphic_power_descent_of_germ F₀ (g₀ i) hF₀ (hg₀ i) d hd hgerm₀
  have hga : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (fun z => g₁ j (A * z)) 0 := by
    apply (hg₁ j).comp_of_eq
      ((contDiff_const.mul contDiff_id : ContDiff ℂ ω (fun z : ℂ => A * z)).contDiffAt.contMDiffAt)
    exact mul_zero A
  obtain ⟨G₁, hG₁, hpow₁, hseed₁, hrange₁, _⟩ :=
    holomorphic_power_descent_of_germ F₁ (fun z => g₁ j (A * z)) hF₁ hga d hd hgerm₁
  have hzero₀ : G₀ 0 = F₀ 0 := by simpa only [zero_pow hd.ne'] using hpow₀ 0
  have hzero₁ : G₁ 0 = F₁ 0 := by simpa only [zero_pow hd.ne'] using hpow₁ 0
  refine ⟨G₀, G₁, i, j, hG₀, hG₁,
    (fun z hz => (hpow₀ z).trans (hf₀ hz)),
    (fun z hz => (hpow₁ z).trans (hf₁ hz)), hseed₀, hseed₁, ?_, ?_, ?_, ?_⟩
  · intro z hz
    let : NeZero d := ⟨hd.ne'⟩
    obtain ⟨w, hw⟩ := (Complex.isOpenQuotientMap_pow d).surjective z
    have hw0 : w ≠ 0 := by intro h; subst w; simp only [zero_pow hd.ne'] at hw; exact hz hw.symm
    rw [← hw, hpow₀, ← inv_pow, hpow₁]
    exact hglue w hw0
  · simpa only [hrange₀, hrange₁] using hcomp
  · simpa only [hrange₀, hrange₁] using hclosure
  · simpa only [hrange₀, hrange₁, hzero₀, hzero₁] using hrange

