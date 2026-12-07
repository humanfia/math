import Submission.P2M.Context_c2cac372720341809d6bd75fc512a35b
import Submission.Theorems.Thm_Geometry_Equichordal_proper_holomorphic_image_germ_inclusion
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_primitive_curve_universal_lift
import Submission.Theorems.Thm_Geometry_Equichordal_contMDiff_of_continuous_of_manifold_comp
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_isOpenMap_and_discrete_fibers
                                                                                
                                                                                   
                                                                                 
                                                                                      

open Geometry.Equichordal Topology Filter Set Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_decbcdfaa66f4f169a9ad40f4e3bf821.solution {X Y M E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M]
    (f : X → M) (p : Y → M)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hp : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω p)
    (hproper : IsProperMap p)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hpn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, p z = p y)
    (hpinj : ∀ y, ∃ V ∈ 𝓝 y, InjOn p V)
    (hsep : Injective (pointedImageGerm p))
    (hrange : range f ⊆ range p) :
    ∃ q : X → Y,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q ∧ IsOpenMap q ∧ p ∘ q = f ∧
      (∀ x, pointedImageGerm p (q x) = pointedImageGerm f x) ∧
      (∀ k : X → Y, (∀ x, pointedImageGerm p (k x) = pointedImageGerm f x) → k = q) ∧
      ∀ k : X → Y, Continuous k → p ∘ k = f → k = q := by
  -- Properness represents each source image germ by a full germ upstairs.
  have hrep := proper_holomorphic_image_germ_inclusion p f hp hf hproper hpn hfn hrange
  obtain ⟨q, hqa, hqo, hqf, hqg, hqgu, hqu⟩ :=
    holomorphic_primitive_curve_universal_lift f p hf hp hpinj hsep (fun x => by
      obtain ⟨y, hy⟩ := hrep ⟨x, rfl⟩
      exact ⟨y, hy.symm⟩)
  refine ⟨q, hqa, hqo, hqf, hqg, hqgu, ?_⟩
  intro k hkc hkf
  have hka : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω k :=
    contMDiff_of_continuous_of_manifold_comp p k hp hpn hkc (hkf.symm ▸ hf)
  have hkn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, k z = k x := by
    intro x he
    apply hfn x
    rw [← hkf]
    exact he.mono fun z hz => congrArg p hz
  have hko := (mdifferentiable_isOpenMap_and_discrete_fibers k
    (hka.mdifferentiable (by simp)) hkn).1
  exact hqu k hkc hko hkf

