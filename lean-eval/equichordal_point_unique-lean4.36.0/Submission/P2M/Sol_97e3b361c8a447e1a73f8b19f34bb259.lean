import Submission.P2M.Context_fc883053cf914402abc02e9dffb83268
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_compatible_normalization_isProperMap
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_compatible_fiber_product_riemann_surface
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_isOpenMap_and_discrete_fibers
                                                                                         
                                                                                             
                                                                                      

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_97e3b361c8a447e1a73f8b19f34bb259.solution {M N : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    (f : M → ℂ) (g : N → ℂ)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y) :
    let S : Set (M × N) := {p | f p.1 = g p.2}
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      T2Space X ∧ SecondCountableTopology X ∧
      ∃ c : ChartedSpace ℂ X, letI := c;
        IsManifold 𝓘(ℂ, ℂ) ω X ∧ ∃ π : X → M × N,
          ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π ∧ range π = S ∧
          (∀ x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ InjOn π W) ∧
          Function.Injective (pointedImageGerm π) ∧
          (∀ p : M × N, (π ⁻¹' {p}).Finite) ∧ IsProperMap π ∧
          (∀ hmap : ∀ x, π x ∈ S,
            IsProperMap (fun x => (⟨π x, hmap x⟩ : S))) ∧
          ∀ (q : ℂ → M × N) (a : ℂ),
            ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω q a → q a ∈ S →
            (¬ ∀ᶠ z in 𝓝 a, q z = q a) →
            (∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) →
            ∃! x : X, pointedImageGerm π x = pointedImageGerm q a := by
  have hfo := (mdifferentiable_isOpenMap_and_discrete_fibers f
    (hf.mdifferentiable (by simp)) hfn).1
  have hgo := (mdifferentiable_isOpenMap_and_discrete_fibers g
    (hg.mdifferentiable (by simp)) hgn).1
  have heq : {p : M × N | f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)} = {p : M × N | f p.1 = g p.2} := by
    ext p
    simp only [mem_ofPred_eq]
    constructor
    · exact And.left
    · intro h
      exact ⟨h, by rw [hfo.map_nhds_eq hf.continuous.continuousAt,
        hgo.map_nhds_eq hg.continuous.continuousAt, h]⟩
  obtain ⟨X, t, hT2, hSC, c, hM, π, hπ, hrange, hlocal, hsep, hfinite, hlift⟩ :=
    holomorphic_compatible_fiber_product_riemann_surface f g hf hg hfn hgn
  letI := t
  letI := c
  letI := hM
  rw [heq] at hrange hlift
  have hproper (hmap : ∀ x, π x ∈ {p : M × N | f p.1 = g p.2}) :
      IsProperMap (fun x => (⟨π x, hmap x⟩ : {p : M × N | f p.1 = g p.2})) := by
    have hp := holomorphic_compatible_normalization_isProperMap f g hf hg hfn hgn π hπ
      (fun x => by obtain ⟨W, hW, hx, hi⟩ := hlocal x; exact ⟨W, hW.mem_nhds hx, hi⟩)
      hsep
    dsimp only at hp
    rw [heq] at hp
    exact hp hmap (fun q a hq hqa hqn hrel => (hlift q a hq hqa hqn hrel).exists)
  have hmap (x : X) : π x ∈ {p : M × N | f p.1 = g p.2} := by
    rw [← hrange]
    exact mem_range_self x
  have hclosed : IsClosed {p : M × N | f p.1 = g p.2} :=
    isClosed_eq (hf.continuous.comp continuous_fst) (hg.continuous.comp continuous_snd)
  have hproperπ : IsProperMap π :=
    hclosed.isClosedEmbedding_subtypeVal.isProperMap.comp (hproper hmap)
  exact ⟨X, t, hT2, hSC, c, hM, π, hπ, hrange, hlocal, hsep, hfinite,
    hproperπ, hproper, hlift⟩

