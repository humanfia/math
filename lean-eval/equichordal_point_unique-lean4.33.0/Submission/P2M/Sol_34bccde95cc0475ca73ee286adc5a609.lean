import Submission.P2M.Context_15547e16f19146ba8ec2a80aa4c9a439
import Submission.Theorems.Thm_Geometry_Equichordal_proper_primitive_curve_exists_unique_continuous_lift
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_manifold_equalizer_open_discrete_projections
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
                                                                                             
                                                                                                     
                                                      

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_34bccde95cc0475ca73ee286adc5a609.solution {M N X Z Y : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ, ℂ) ω Z]
    (f : M → Y) (g : N → Y)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (π : X → M × N)
    (hπ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π)
    (hproper : IsProperMap π)
    (hfinite : ∀ p : M × N, (π ⁻¹' {p}).Finite)
    (hlocal : ∀ x, ∃ W ∈ 𝓝 x, InjOn π W)
    (hsep : Function.Injective (pointedImageGerm π))
    (hrange : range π = {p | f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)})
    (F : Z → M × N)
    (hF : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω F)
    (hFn : ∀ z, ¬ ∀ᶠ w in 𝓝 z, F w = F z)
    (hrel : ∀ z, f (F z).1 = g (F z).2) :
    ∃ r : Z → X,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω r ∧ IsOpenMap r ∧ π ∘ r = F ∧
      (∀ z, pointedImageGerm π (r z) = pointedImageGerm F z) ∧
      (∀ k : Z → X, (∀ z, pointedImageGerm π (k z) = pointedImageGerm F z) → k = r) ∧
      ∀ k : Z → X, Continuous k → π ∘ k = F → k = r := by
  have hπn (x : X) : ¬ ∀ᶠ y in 𝓝 x, π y = π x := by
    intro h
    let e := extChartAt 𝓘(ℂ, ℂ) x
    have he : e '' (π ⁻¹' {π x}) ∈ 𝓝 (e x) := by
      rw [← map_extChartAt_nhds_of_boundaryless (I := 𝓘(ℂ, ℂ)) x]
      exact Filter.image_mem_map h
    exact (infinite_of_mem_nhds (e x) he) ((hfinite (π x)).image e)
  have hprojections := mdifferentiable_manifold_equalizer_open_discrete_projections
    f g F (hF.mdifferentiable (by simp)) hFn (fun z => hfn _) (fun z => hgn _) hrel
  have hFrange : range F ⊆ range π := by
    rintro _ ⟨z, rfl⟩
    rw [hrange]
    exact ⟨hrel z, (hprojections.2.2 z).2.2.2⟩
  letI : ChartedSpace (ℂ × ℂ) (M × N) := prodChartedSpace ℂ M ℂ N
  letI : IsManifold 𝓘(ℂ, ℂ × ℂ) ω (M × N) := by
    simpa only [modelWithCornersSelf_prod] using
      (IsManifold.prod (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (n := ω) M N)
  have hF' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω F := by
    simpa only [modelWithCornersSelf_prod] using hF
  have hπ' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω π := by
    simpa only [modelWithCornersSelf_prod] using hπ
  exact proper_primitive_curve_exists_unique_continuous_lift F π hF' hπ' hproper hFn hπn
    hlocal hsep hFrange

