import Submission.P2M.Context_c9ec73edf32941cdaa5f8d52c2906f5c
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_compatible_normalization_isProperMap
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_compatible_fiber_product_riemann_surface
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_manifold_equalizer_derivedSet
                                                                                         
                                                                                             
                                                                                  

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_f546c8b6a5094b17bd9d4d8311aca491.solution {M N : Type} {E : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : M → E) (g : N → E)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y) :
    let S : Set (M × N) := {p | f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      T2Space X ∧ SecondCountableTopology X ∧
      ∃ c : ChartedSpace ℂ X, letI := c;
        IsManifold 𝓘(ℂ, ℂ) ω X ∧ ∃ π : X → M × N,
          ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π ∧ range π = S ∧
          (∀ x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ InjOn π W) ∧
          Function.Injective (pointedImageGerm π) ∧
          (∀ p : M × N, (π ⁻¹' {p}).Finite) ∧ IsProperMap π ∧
          ∀ (q : ℂ → M × N) (a : ℂ), ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω q a → q a ∈ S →
            (¬ ∀ᶠ z in 𝓝 a, q z = q a) →
            (∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) →
            ∃! x : X, pointedImageGerm π x = pointedImageGerm q a := by
  dsimp only
  let S : Set (M × N) := {p | f p.1 = g p.2 ∧
    Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
  obtain ⟨X, t, hT2, hSC, c, hM, π, hπ, hrange, hlocal, hsep, hfinite, hlift⟩ :=
    holomorphic_compatible_fiber_product_riemann_surface f g hf hg hfn hgn
  letI := t
  letI := c
  letI := hM
  have hmap (x : X) : π x ∈ S := by
    change π x ∈ {p : M × N | f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
    rw [← hrange]
    exact mem_range_self x
  have hproper := holomorphic_compatible_normalization_isProperMap f g hf hg hfn hgn π hπ
    (fun x => by obtain ⟨W, hW, hx, hi⟩ := hlocal x; exact ⟨W, hW.mem_nhds hx, hi⟩)
    hsep hmap (fun q a hq hqa hqn hrel => (hlift q a hq hqa hqn hrel).exists)
  have hclosed : IsClosed S := by
    change IsClosed {p : M × N | f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
    rw [← holomorphic_manifold_equalizer_derivedSet f g hf hg hfn hgn]
    exact isClosed_derivedSet _
  have hproperπ : IsProperMap π :=
    hclosed.isClosedEmbedding_subtypeVal.isProperMap.comp hproper
  exact ⟨X, t, hT2, hSC, c, hM, π, hπ, hrange, hlocal, hsep, hfinite, hproperπ, hlift⟩

