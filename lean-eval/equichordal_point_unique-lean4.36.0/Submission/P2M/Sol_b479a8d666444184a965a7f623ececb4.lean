import Submission.P2M.Context_5510b84ade4d4db58b0beab728fb0f61
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_manifold_compatible_proper_normalization
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_holomorphic_iff_local_lifts
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_manifold_equalizer_derivedSet
                                                                                             
                                                                                      
                                                                            
                                                                                  

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_b479a8d666444184a965a7f623ececb4.solution (n : ℕ) {M N : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    (f : M → CP n) (g : N → CP n)
    (hf : HasLocalHolomorphicProjectiveLifts n f)
    (hg : HasLocalHolomorphicProjectiveLifts n g)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y) :
    let S : Set (M × N) := {p | f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      T2Space X ∧ SecondCountableTopology X ∧
      ∃ c : ChartedSpace ℂ X, letI := c;
        IsManifold 𝓘(ℂ, ℂ) ω X ∧ ∃ π : X → M × N,
          ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π ∧ range π = S ∧
          range π = derivedSet {p : M × N | f p.1 = g p.2} ∧
          HasLocalHolomorphicProjectiveLifts n (fun x => f (π x).1) ∧
          IsProperMap π ∧ (∀ p : M × N, (π ⁻¹' {p}).Finite) ∧
          (∀ x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ InjOn π W) ∧
          Function.Injective (pointedImageGerm π) ∧
          (IsOpenMap (fun x => (π x).1) ∧
            ∀ a : M, IsDiscrete ((fun x => (π x).1) ⁻¹' {a})) ∧
          (IsOpenMap (fun x => (π x).2) ∧
            ∀ b : N, IsDiscrete ((fun x => (π x).2) ⁻¹' {b})) ∧
          ∀ x,
            (¬ ∀ᶠ z in 𝓝 x, (π z).1 = (π x).1) ∧
            (¬ ∀ᶠ z in 𝓝 x, (π z).2 = (π x).2) ∧
            (¬ ∀ᶠ z in 𝓝 x, f (π z).1 = f (π x).1) := by

  letI : T2Space (CP n) := (complexProjective_compact_hausdorff n).2.1
  obtain ⟨C, hC, hiff⟩ := complexProjective_holomorphic_iff_local_lifts n
  letI := C
  letI := hC
  have hfa := (hiff f).mpr hf
  have hga := (hiff g).mpr hg
  obtain ⟨X, t, hT2, hSC, c, hM, π, hπ, hrange, hproper, hfinite,
    hlocal, hsep, h1, h2, h3⟩ := holomorphic_manifold_compatible_proper_normalization
      f g hfa hga hfn hgn
  letI := t
  letI := c
  letI := hM
  refine ⟨X, t, hT2, hSC, c, hM, π, hπ, hrange, ?_,
    (hiff _).mp (hfa.comp hπ.fst), hproper, hfinite, hlocal, hsep, h1, h2, h3⟩
  exact hrange.trans (holomorphic_manifold_equalizer_derivedSet f g hfa hga hfn hgn).symm

