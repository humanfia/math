import Submission.P2M.Context_4ac1510d8d6c4dc8ba820e6bccf33efe
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_power_ends_descent_of_finite_branches
import Submission.Theorems.Thm_Geometry_Equichordal_two_ended_projective_cartesian_germ_obstruction
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_analyticAt_iff_homogeneous_lift
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
import Mathlib.Analysis.Complex.OpenMapping
                                                                                          
                                                                                        
                                                                                          
                                                                            
                                           

open Geometry.Equichordal Topology Filter Set Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_f034b34b92524b2bb4ef440000320a06.solution {I J : Type*} [Finite I] [Finite J]
    (f : ℂ → CP2)
    (hf : ∀ a ≠ 0, ∃ V : ℂ → Fin 3 → ℂ, AnalyticAt ℂ V a ∧ V a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, ∃ hz : V z ≠ 0, f z = projectivizeVector 2 (V z) hz)
    (g₀ : I → ℂ → CP2) (g₁ : J → ℂ → CP2)
    (hg₀ : ∀ i, ∃ V : ℂ → Fin 3 → ℂ, AnalyticAt ℂ V 0 ∧ V 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, ∃ hz : V z ≠ 0, g₀ i z = projectivizeVector 2 (V z) hz)
    (hg₁ : ∀ j, ∃ V : ℂ → Fin 3 → ℂ, AnalyticAt ℂ V 0 ∧ V 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, ∃ hz : V z ≠ 0, g₁ j z = projectivizeVector 2 (V z) hz)
    (d : ℕ) (hd : 0 < d) (A c : ℂ) (μ b : ℝ)
    (hb : b ∈ Ioo 0 (1 / 2)) (hμeq : μ = (1 - 2 * b) / (1 + 2 * b))
    (hc : c ^ d = (μ : ℂ))
    (h₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ i, f z = g₀ i (z ^ d))
    (h₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ j, f z⁻¹ = g₁ j (A * z ^ d))
    (haff : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ∈ range affineToCP2)
    (hxne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), projectiveCoordinateRatio 2 0 2 (f z) ≠ (b : ℂ))
    (hyne : ∃ᶠ z in 𝓝[≠] (0 : ℂ), projectiveCoordinateRatio 2 1 2 (f z) ≠ 0)
    (hrel : ∀ᶠ z in 𝓝[≠] (0 : ℂ), CartesianProjectiveRelation (b : ℂ)
      (f z) (f (c * z))) : False := by
  obtain ⟨C, hC, hchar⟩ := complexProjective_analyticAt_iff_homogeneous_lift 2
  letI := C
  letI := hC
  letI : T2Space CP2 := (complexProjective_compact_hausdorff 2).2.1
  have hfa : ∀ a ≠ 0, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω f a :=
    fun a ha => (hchar f a).mpr (hf a ha)
  have hg₀a : ∀ i, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω (g₀ i) 0 :=
    fun i => (hchar (g₀ i) 0).mpr (hg₀ i)
  have hg₁a : ∀ j, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω (g₁ j) 0 :=
    fun j => (hchar (g₁ j) 0).mpr (hg₁ j)
  obtain ⟨G₀, G₁, _, _, hG₀a, hG₁a, hG₀, _, _, _, hglue, _, _, _⟩ :=
    holomorphic_power_ends_descent_of_finite_branches f hfa g₀ g₁ hg₀a hg₁a d hd A h₀ h₁
  have hG₀l : HasLocalHolomorphicProjectiveLifts 2 G₀ := by
    intro a
    simpa [chartAt_self_eq] using (hchar G₀ a).mp (hG₀a a)
  have hG₁l : HasLocalHolomorphicProjectiveLifts 2 G₁ := by
    intro a
    simpa [chartAt_self_eq] using (hchar G₁ a).mp (hG₁a a)
  let : NeZero d := ⟨hd.ne'⟩
  have hpre : (fun z : ℂ => z ^ d) ⁻¹' ({0}ᶜ : Set ℂ) = {0}ᶜ := by
    ext z
    simp [hd.ne']
  have hpowfilter : map (fun z : ℂ => z ^ d) (𝓝[≠] (0 : ℂ)) = 𝓝[≠] 0 := by
    calc
      _ = map (fun z : ℂ => z ^ d)
          (𝓝 0 ⊓ 𝓟 ((fun z : ℂ => z ^ d) ⁻¹' ({0}ᶜ : Set ℂ))) := by rw [hpre]; rfl
      _ = map (fun z : ℂ => z ^ d) (𝓝 0) ⊓ 𝓟 ({0}ᶜ : Set ℂ) := map_inf_principal_preimage
      _ = 𝓝[≠] 0 := by
        rw [(Complex.isOpenQuotientMap_pow d).isOpenMap.map_nhds_eq
          (continuous_id.pow d).continuousAt, zero_pow hd.ne']
        rfl
  have hμpos : 0 < μ := by
    rw [hμeq]
    exact div_pos (by linarith [hb.2]) (by linarith [hb.1])
  have hc0 : c ≠ 0 := by
    intro h
    have hμne : (μ : ℂ) ≠ 0 := by exact_mod_cast hμpos.ne'
    exact hμne (by simpa only [h, zero_pow hd.ne'] using hc.symm)
  apply two_ended_projective_cartesian_germ_obstruction G₀ G₁ hG₀l hG₁l
    (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      simpa only [inv_inv] using hglue z⁻¹ (inv_ne_zero hz)) μ b hb hμeq
  · rw [← hpowfilter]
    change ∀ᶠ z in 𝓝[≠] (0 : ℂ), G₀ (z ^ d) ∈ range affineToCP2
    filter_upwards [haff, self_mem_nhdsWithin] with z hz hz0
    rwa [hG₀ z hz0]
  · rw [← hpowfilter]
    change ∀ᶠ z in 𝓝[≠] (0 : ℂ), projectiveCoordinateRatio 2 0 2 (G₀ (z ^ d)) ≠ (b : ℂ)
    filter_upwards [hxne, self_mem_nhdsWithin] with z hz hz0
    rwa [hG₀ z hz0]
  · rw [← hpowfilter]
    change ∃ᶠ z in 𝓝[≠] (0 : ℂ), projectiveCoordinateRatio 2 1 2 (G₀ (z ^ d)) ≠ 0
    apply (hyne.and_eventually self_mem_nhdsWithin).mono
    rintro z ⟨hz, hz0⟩
    rwa [hG₀ z hz0]
  · rw [← hpowfilter]
    change ∀ᶠ z in 𝓝[≠] (0 : ℂ), CartesianProjectiveRelation (b : ℂ)
      (G₀ (z ^ d)) (G₀ ((μ : ℂ) * z ^ d))
    filter_upwards [hrel, self_mem_nhdsWithin] with z hz hz0
    rw [hG₀ z hz0, ← hc, ← mul_pow, hG₀ (c * z) (mul_ne_zero hc0 hz0)]
    exact hz

