import Submission.P2M.Context_c09622ae18dd476f810576ad3230ac43
import Submission.Theorems.Thm_Geometry_Equichordal_continuous_finite_holomorphic_germ_selection
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
                                                                                     
                                     
                                               

open Geometry.Equichordal Topology Filter Set Function Metric
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_90ba9a72be34417ba98b80ea7ffe3573.solution {I J Y E : Type*} [Finite I] [Finite J]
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
    ∃ (F₀ F₁ : ℂ → Y) (i : I) (j : J),
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω F₀ ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω F₁ ∧
      EqOn F₀ f {0}ᶜ ∧ EqOn F₁ (fun z => f z⁻¹) {0}ᶜ ∧
      F₀ =ᶠ[𝓝 0] (fun z => g₀ i (z ^ d)) ∧
      F₁ =ᶠ[𝓝 0] (fun z => g₁ j (A * z ^ d)) ∧
      (∀ z ≠ 0, F₀ z = F₁ z⁻¹) ∧
      IsCompact (range F₀ ∪ range F₁) ∧
      closure (f '' ({0}ᶜ : Set ℂ)) = range F₀ ∪ range F₁ ∧
      range F₀ ∪ range F₁ = f '' ({0}ᶜ : Set ℂ) ∪ {F₀ 0, F₁ 0} := by
  classical
  have hp : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : ℂ => z ^ d) :=
    (contDiff_id.pow d).contMDiff
  have hAp : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : ℂ => A * z ^ d) :=
    (contDiff_const.mul (contDiff_id.pow d)).contMDiff
  have hg₀' (i : I) : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω
      (fun z => g₀ i (z ^ d)) 0 :=
    (hg₀ i).comp_of_eq (hp 0) (by simp [hd.ne'])
  have hg₁' (j : J) : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω
      (fun z => g₁ j (A * z ^ d)) 0 :=
    (hg₁ j).comp_of_eq (hAp 0) (by simp [hd.ne'])
  have hfa : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt f z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hf z hz).continuousAt
  have hia (z : ℂ) (hz : z ≠ 0) :
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (fun z => f z⁻¹) z :=
    (hf z⁻¹ (inv_ne_zero hz)).comp z (contDiffAt_id.inv hz).contMDiffAt
  have hfc : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt (fun z => f z⁻¹) z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hia z hz).continuousAt
  obtain ⟨i, hi, hi₀⟩ := continuous_finite_holomorphic_germ_selection
    f (fun i z => g₀ i (z ^ d)) 0 hg₀' hfa h₀
  obtain ⟨j, hj, hj₀⟩ := continuous_finite_holomorphic_germ_selection
    (fun z => f z⁻¹) (fun j z => g₁ j (A * z ^ d)) 0 hg₁' hfc h₁
  let F₀ : ℂ → Y := update f 0 (g₀ i (0 ^ d))
  let F₁ : ℂ → Y := update (fun z => f z⁻¹) 0 (g₁ j (A * 0 ^ d))
  have hF₀out : EqOn F₀ f {0}ᶜ := fun z hz => update_of_ne hz _ _
  have hF₁out : EqOn F₁ (fun z => f z⁻¹) {0}ᶜ := fun z hz => update_of_ne hz _ _
  have hF₀a : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω F₀ := by
    intro z
    by_cases hz : z = 0
    · subst z
      exact hi₀
    · exact (hf z hz).congr_of_eventuallyEq
        (hF₀out.eventuallyEq_of_mem (isClosed_singleton.compl_mem_nhds hz))
  have hF₁a : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω F₁ := by
    intro z
    by_cases hz : z = 0
    · subst z
      exact hj₀
    · exact (hia z hz).congr_of_eventuallyEq
        (hF₁out.eventuallyEq_of_mem (isClosed_singleton.compl_mem_nhds hz))
  have hglue (z : ℂ) (hz : z ≠ 0) : F₀ z = F₁ z⁻¹ := by
    rw [hF₀out hz, hF₁out (inv_ne_zero hz)]
    simp only [inv_inv]
  have hglue' (z : ℂ) (hz : z ≠ 0) : F₁ z = F₀ z⁻¹ := by
    simpa only [inv_inv] using (hglue z⁻¹ (inv_ne_zero hz)).symm
  have hcompactPair (G H : ℂ → Y) (hG : Continuous G) (hH : Continuous H)
      (hGH : ∀ z ≠ 0, G z = H z⁻¹) (hHG : ∀ z ≠ 0, H z = G z⁻¹) :
      IsCompact (range G ∪ range H) := by
    have hcover : range G ∪ range H =
        G '' closedBall 0 1 ∪ H '' closedBall 0 1 := by
      apply Subset.antisymm
      · have hhalf (G H : ℂ → Y) (hGH : ∀ z ≠ 0, G z = H z⁻¹) :
            range G ⊆ G '' closedBall 0 1 ∪ H '' closedBall 0 1 := by
          rintro _ ⟨z, rfl⟩
          by_cases hz : ‖z‖ ≤ 1
          · exact Or.inl ⟨z, by simpa only [mem_closedBall, dist_zero_right] using hz, rfl⟩
          · have hz0 : z ≠ 0 := by intro h; simp [h] at hz
            refine Or.inr ⟨z⁻¹, ?_, (hGH z hz0).symm⟩
            simpa only [mem_closedBall, dist_zero_right, norm_inv] using
              inv_le_one_of_one_le₀ (le_of_not_ge hz)
        exact union_subset (hhalf G H hGH) (by
          simpa only [union_comm] using hhalf H G hHG)
      · exact union_subset_union (image_subset_range _ _) (image_subset_range _ _)
    rw [hcover]
    exact ((isCompact_closedBall (0 : ℂ) 1).image hG).union
      ((isCompact_closedBall (0 : ℂ) 1).image hH)
  have hcomp := hcompactPair F₀ F₁ hF₀a.continuous hF₁a.continuous hglue hglue'
  have himg₀ : F₀ '' ({0}ᶜ : Set ℂ) = f '' ({0}ᶜ : Set ℂ) :=
    hF₀out.image_eq
  have himg₁ : F₁ '' ({0}ᶜ : Set ℂ) = f '' ({0}ᶜ : Set ℂ) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z⁻¹, inv_ne_zero hz, (hF₁out hz).symm⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z⁻¹, inv_ne_zero hz, ?_⟩
      simpa only [inv_inv] using hF₁out (inv_ne_zero hz)
  have hclosure : closure (f '' ({0}ᶜ : Set ℂ)) = range F₀ ∪ range F₁ := by
    apply Subset.antisymm
    · apply closure_minimal _ hcomp.isClosed
      rw [← himg₀]
      exact (image_subset_range _ _).trans subset_union_left
    · apply union_subset
      · simpa only [himg₀] using
          hF₀a.continuous.range_subset_closure_image_dense (dense_compl_singleton (0 : ℂ))
      · simpa only [himg₁] using
          hF₁a.continuous.range_subset_closure_image_dense (dense_compl_singleton (0 : ℂ))
  have hfull (G : ℂ → Y) : range G = G '' ({0}ᶜ : Set ℂ) ∪ {G 0} := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      by_cases hz : z = 0
      · exact Or.inr (congrArg G hz)
      · exact Or.inl ⟨z, hz, rfl⟩
    · rintro (⟨z, _, rfl⟩ | rfl)
      · exact mem_range_self z
      · exact mem_range_self 0
  have htwo : range F₀ ∪ range F₁ = f '' ({0}ᶜ : Set ℂ) ∪ {F₀ 0, F₁ 0} := by
    rw [hfull F₀, hfull F₁, himg₀, himg₁]
    ext y
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  refine ⟨F₀, F₁, i, j, hF₀a, hF₁a, hF₀out, hF₁out, ?_, ?_, hglue,
    hcomp, hclosure, htwo⟩
  · change ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = g₀ i (z ^ d) at hi
    rw [eventually_nhdsWithin_iff] at hi
    filter_upwards [hi] with z hz
    by_cases hz0 : z = 0
    · subst z; exact update_self _ _ _
    · exact (hF₀out hz0).trans (hz hz0)
  · change ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z⁻¹ = g₁ j (A * z ^ d) at hj
    rw [eventually_nhdsWithin_iff] at hj
    filter_upwards [hj] with z hz
    by_cases hz0 : z = 0
    · subst z; exact update_self _ _ _
    · exact (hF₁out hz0).trans (hz hz0)

