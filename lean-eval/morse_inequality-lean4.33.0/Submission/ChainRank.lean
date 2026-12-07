import Mathlib

namespace Submission

universe u v

structure ChainRankData (homology : ℕ → Type u)
    [∀ j, AddCommGroup (homology j)] [∀ j, Module ℝ (homology j)] where
  chain : ℕ → Type v
  [chainAddCommGroup : ∀ j, AddCommGroup (chain j)]
  [chainModule : ∀ j, Module ℝ (chain j)]
  [chainFiniteDimensional : ∀ j, FiniteDimensional ℝ (chain j)]
  differential : ∀ j, chain j →ₗ[ℝ] chain (j - 1)
  differential_zero : differential 0 = 0
  differential_sq : ∀ j, (differential j).comp (differential (j + 1)) = 0
  boundaryToCycles : ∀ j, chain (j + 1) →ₗ[ℝ] (differential j).ker
  boundaryToCycles_spec : ∀ j,
    (differential j).ker.subtype.comp (boundaryToCycles j) = differential (j + 1)
  chainDimension : ℕ → ℕ
  chain_finrank : ∀ j, Module.finrank ℝ (chain j) = chainDimension j
  homologyEquiv : ∀ j,
    ((differential j).ker ⧸ (boundaryToCycles j).range) ≃ₗ[ℝ] homology j

attribute [instance] ChainRankData.chainAddCommGroup ChainRankData.chainModule
  ChainRankData.chainFiniteDimensional

namespace ChainRankData

variable {homology : ℕ → Type u}
  [∀ j, AddCommGroup (homology j)] [∀ j, Module ℝ (homology j)]

noncomputable def boundaryRank (data : ChainRankData homology) (j : ℕ) : ℕ :=
  Module.finrank ℝ (LinearMap.range (data.differential j))

theorem boundaryRank_zero (data : ChainRankData homology) : data.boundaryRank 0 = 0 := by
  rw [boundaryRank, data.differential_zero, LinearMap.range_zero, finrank_bot]

theorem finrank_boundary_eq_next_boundaryRank (data : ChainRankData homology) (j : ℕ) :
    Module.finrank ℝ (LinearMap.range (data.boundaryToCycles j)) =
      data.boundaryRank (j + 1) := by
  rw [boundaryRank]
  calc
    Module.finrank ℝ (LinearMap.range (data.boundaryToCycles j)) =
        Module.finrank ℝ
          ((LinearMap.range (data.boundaryToCycles j)).map
            (data.differential j).ker.subtype) := by
      rw [Submodule.finrank_map_subtype_eq]
    _ = Module.finrank ℝ
        (LinearMap.range ((data.differential j).ker.subtype.comp
          (data.boundaryToCycles j))) := by
      rw [LinearMap.range_comp]
    _ = Module.finrank ℝ (LinearMap.range (data.differential (j + 1))) := by
      exact congrArg (fun differential => Module.finrank ℝ (LinearMap.range differential))
        (data.boundaryToCycles_spec j)

theorem rank_relation (data : ChainRankData homology) (j : ℕ) :
    Module.finrank ℝ (homology j) + data.boundaryRank j + data.boundaryRank (j + 1) =
      data.chainDimension j := by
  have homology_finrank := (data.homologyEquiv j).finrank_eq
  have quotient_finrank :=
    (LinearMap.range (data.boundaryToCycles j)).finrank_quotient_add_finrank
  have differential_finrank := (data.differential j).finrank_range_add_finrank_ker
  rw [data.finrank_boundary_eq_next_boundaryRank] at quotient_finrank
  rw [data.chain_finrank j] at differential_finrank
  change data.boundaryRank j + Module.finrank ℝ (LinearMap.ker (data.differential j)) =
    data.chainDimension j at differential_finrank
  omega

theorem exists_boundaryRank (data : ChainRankData homology) :
    ∃ boundaryRank : ℕ → ℕ, boundaryRank 0 = 0 ∧
      ∀ j, Module.finrank ℝ (homology j) + boundaryRank j + boundaryRank (j + 1) =
        data.chainDimension j :=
  ⟨data.boundaryRank, data.boundaryRank_zero, data.rank_relation⟩

end ChainRankData

end Submission
