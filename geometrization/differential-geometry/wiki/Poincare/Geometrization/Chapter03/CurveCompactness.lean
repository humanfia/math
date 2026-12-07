module

public import Poincare.Geometrization.Chapter03.MetricBasics
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section

/-!
# GC blueprint, Chapter 3: compactness of uniformly Lipschitz curves

This is the second lemma in source order in MC01.  It is a direct
Arzelà--Ascoli argument in the uniform metric on bounded continuous maps.
-/

open Filter Set
open scoped BoundedContinuousFunction NNReal Topology UniformConvergence

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- **MC01, compactness of uniformly Lipschitz curves.**

For a compact metric target, every sequence of maps on `[0,1]` with one
common Lipschitz constant has a uniformly convergent subsequence, and its
limit retains the same Lipschitz constant.
-/
theorem exists_uniformly_convergent_subsequence_of_lipschitz
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (C : ℝ≥0) (γ : ℕ → Curve 0 1 X)
    (hγ : ∀ n, LipschitzWith C (γ n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ γlim : Curve 0 1 X,
        LipschitzWith C γlim ∧
          TendstoUniformly (fun n ↦ γ (φ n)) γlim atTop := by
  let F : ℕ → (Set.Icc (0 : ℝ) 1 →ᵇ X) := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨γ n, (hγ n).continuous⟩
  let A : Set (Set.Icc (0 : ℝ) 1 →ᵇ X) := Set.range F
  have hAeq : Equicontinuous ((↑) : A → Set.Icc (0 : ℝ) 1 → X) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ C
    rintro ⟨f, n, rfl⟩
    change LipschitzWith C (γ n)
    exact hγ n
  have hcompact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli Set.univ isCompact_univ A
      (fun _ _ _ ↦ Set.mem_univ _) hAeq
  obtain ⟨f, hf, φ, hφ, hF⟩ := hcompact.tendsto_subseq (x := F) fun n ↦
    subset_closure (Set.mem_range_self n)
  have hpoint' (t : Set.Icc (0 : ℝ) 1) :
      Tendsto (fun n ↦ γ (φ n) t) atTop (𝓝 (f t)) := by
    change Tendsto (fun n ↦ (F (φ n)) t) atTop (𝓝 (f t))
    exact ((BoundedContinuousFunction.lipschitz_eval_const t).continuous.tendsto f).comp hF
  have hf_lipschitz : LipschitzWith C (fun t ↦ f t) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    apply le_of_tendsto ((hpoint' s).dist (hpoint' t))
    exact Filter.Eventually.of_forall fun n ↦ (hγ (φ n)).dist_le_mul s t
  refine ⟨φ, hφ, (fun t ↦ f t), hf_lipschitz, ?_⟩
  change TendstoUniformly (fun n t ↦ (F (φ n)) t) (fun t ↦ f t) atTop
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hF

end

end Poincare.Geometrization.Chapter03
