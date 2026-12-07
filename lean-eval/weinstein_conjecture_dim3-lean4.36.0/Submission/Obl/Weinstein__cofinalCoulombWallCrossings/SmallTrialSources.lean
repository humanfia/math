-- Adapted from this LOT tree, o070/x0182 at c39ddc1, SmallTrialSources.lean.
-- Adapted from this LOT tree, o063/6e9dd47 at 6e9dd47, SmallTrialSources.lean.
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic

/-! Compactness and time estimates for vanishing corrections on growing trial spaces. -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SmallTrialSources

open Set Filter Metric
open scoped Topology NNReal

/-- The finite-window correction sets form a compact family when they
shrink uniformly to one point. This allows their dimensions to increase. -/
theorem compact_shrinking {X : Type*} [TopologicalSpace X] (K : ℕ → Set X) (x : X)
    (compact : ∀ n, IsCompact (K n)) (shrinks : ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, K n ⊆ U) :
    IsCompact (insert x (⋃ n, K n)) := by
  classical
  apply isCompact_of_finite_subcover
  intro ι U ho cover
  obtain ⟨j,hj⟩ := mem_iUnion.mp (cover (mem_insert x _))
  obtain ⟨N,tail⟩ := eventually_atTop.mp (shrinks _ ((ho j).mem_nhds hj))
  have first : IsCompact (⋃ n ∈ Finset.range N, K n) := (Finset.range N).isCompact_biUnion
    (fun n _ => compact n)
  obtain ⟨T,hT⟩ := first.elim_finite_subcover U ho (fun y hy => by
    obtain ⟨n,_,hn⟩ := mem_iUnion₂.mp hy
    exact cover (mem_insert_of_mem _ (mem_iUnion.mpr ⟨n,hn⟩)))
  refine ⟨insert j T,?_⟩
  intro y hy
  rcases hy with rfl | hy
  · exact mem_iUnion₂.mpr ⟨j,Finset.mem_insert_self ..,hj⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp hy
  by_cases h : n < N
  · obtain ⟨k,hk,hyk⟩ := mem_iUnion₂.mp (hT (mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr h,hn⟩))
    exact mem_iUnion₂.mpr ⟨k,Finset.mem_insert_of_mem hk,hyk⟩
  · exact mem_iUnion₂.mpr ⟨j,Finset.mem_insert_self ..,tail n (le_of_not_gt h) hn⟩

variable {Y : Type*} [NormedAddCommGroup Y]

/-- A uniformly vanishing finite correction preserves a compact range for
the physical source and disappears uniformly, including on long collars. -/
theorem compact_sources (f e : ℕ → ℝ → Y) {U : Set Y} (compact : IsCompact U)
    (hf : ∀ n t, f n t ∈ U) (K : ℕ → Set Y) (finiteRange : ∀ n, IsCompact (K n))
    (he : ∀ n t, e n t ∈ K n) {δ : ℕ → ℝ} (small : Tendsto δ atTop (𝓝 0))
    (size : ∀ n z, z ∈ K n → ‖z‖ ≤ δ n) :
    (∃ Z : Set Y, IsCompact Z ∧ ∀ n t, f n t+e n t ∈ Z) ∧
    TendstoUniformly e (fun _ => 0) atTop := by
  let S := insert (0:Y) (⋃ n, K n)
  have hs : IsCompact S := by
    apply compact_shrinking K 0 finiteRange
    intro N hN
    obtain ⟨ε,hε,inside⟩ := Metric.mem_nhds_iff.mp hN
    filter_upwards [small.eventually_lt_const hε] with n hn z hz
    exact inside (mem_ball_zero_iff.mpr ((size n z hz).trans_lt hn))
  refine ⟨⟨(fun q : Y × Y => q.1+q.2) '' (U ×ˢ S),
    (compact.prod hs).image (continuous_fst.add continuous_snd),fun n t => ?_⟩,?_⟩
  · exact ⟨(f n t,e n t),⟨hf n t,mem_insert_of_mem _ (mem_iUnion.mpr ⟨n,he n t⟩)⟩,rfl⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [small.eventually_lt_const hε] with n hn t
    simpa [dist_comm] using (size n (e n t) (he n t)).trans_lt hn

/-- Uniformly Lipschitz perturbations preserve the quarter-Hölder source
estimate used in the strong Galerkin graph limit. -/
theorem holder_sum {f e : ℕ → ℝ → Y} {C : ℝ} {D : ℝ≥0}
    (hf : ∀ n s t, |s-t| ≤ 1 → ‖f n s-f n t‖ ≤ C*|s-t|^(1/4:ℝ))
    (he : ∀ n, LipschitzWith D (e n)) (n : ℕ) (s t : ℝ) (h : |s-t| ≤ 1) :
    ‖(f n s+e n s)-(f n t+e n t)‖ ≤ (C+D)*|s-t|^(1/4:ℝ) := by
  have distB : ‖e n s-e n t‖ ≤ D*|s-t| := by simpa [dist_eq_norm] using (he n).dist_le_mul s t
  have power : |s-t| ≤ |s-t|^(1/4:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' (x := |s-t|) (y := (1:ℝ))
      (z := (1/4:ℝ)) (abs_nonneg _) h (by norm_num) (by norm_num)
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le ..).trans (add_le_add (hf n s t h)
    (distB.trans (mul_le_mul_of_nonneg_left power D.coe_nonneg)))

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SmallTrialSources
