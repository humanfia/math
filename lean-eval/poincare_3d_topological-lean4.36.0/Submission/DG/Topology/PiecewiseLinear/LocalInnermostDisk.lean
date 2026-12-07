-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/LocalDiskSeparation.lean, DifferentialGeometry/Topology/PiecewiseLinear/LocalInnermostDisk.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.SphericalDiskComplement
import Submission.DG.Topology.PiecewiseLinear.PLDiskCircleComplement

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LocalDiskSeparation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.inter_closure_sdiff_disk_of_eventually_eq {S T D : Set E}
    (hS : IsPLSphere 2 S) {q : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hDS : D ⊆ S)
    (hlocal : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, y ∈ T ↔ y ∈ S) :
    D ∩ closure (T \ D) = q '' stdSimplexBoundary 2 := by
  have hcl : ∀ x ∈ D, x ∈ closure (T \ D) ↔ x ∈ closure (S \ D) := by
    intro x hx
    obtain ⟨O, hOO, hO, hxO⟩ := _root_.mem_nhds_iff.mp (hlocal x hx)
    constructor
    · intro hxcl
      have hsub : O ∩ (T \ D) ⊆ S \ D := fun y hy => ⟨(hOO hy.1).mp hy.2.1, hy.2.2⟩
      exact closure_mono hsub (hO.inter_closure ⟨hxO, hxcl⟩)
    · intro hxcl
      have hsub : O ∩ (S \ D) ⊆ T \ D := fun y hy => ⟨(hOO hy.1).mpr hy.2.1, hy.2.2⟩
      exact closure_mono hsub (hO.inter_closure ⟨hxO, hxcl⟩)
  have heq : D ∩ closure (T \ D) = D ∩ closure (S \ D) := by
    ext x
    exact ⟨fun hx => ⟨hx.1, (hcl x hx.1).mp hx.2⟩,
      fun hx => ⟨hx.1, (hcl x hx.1).mpr hx.2⟩⟩
  exact heq.trans (hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hDS)

theorem IsPLSphere.subset_or_disjoint_disk_of_eventually_eq {S T D Y : Set E}
    (hS : IsPLSphere 2 S) {q : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hDS : D ⊆ S)
    (hlocal : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, y ∈ T ↔ y ∈ S)
    (hY : IsPreconnected Y) (hYT : Y ⊆ T) (hYJ : Disjoint Y (q '' stdSimplexBoundary 2)) :
    Y ⊆ D ∨ Disjoint D Y := by
  have hD : IsPLBall 2 D := ⟨q, hq⟩
  have hmeet := hS.inter_closure_sdiff_disk_of_eventually_eq hq hDS hlocal
  have hcover : Y ⊆ D ∪ closure (T \ D) := fun y hy => by
    by_cases hyD : y ∈ D
    · exact Or.inl hyD
    · exact Or.inr (subset_closure ⟨hYT hy, hyD⟩)
  have hdis : Y ∩ (D ∩ closure (T \ D)) = ∅ := by
    rw [hmeet]
    exact hYJ.inter_eq
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hY D (closure (T \ D))
      hD.isPolyhedron.isClosed isClosed_closure hcover hdis with h | h
  · exact Or.inl h
  · right
    apply Set.disjoint_left.mpr
    intro y hyD hyY
    exact Set.disjoint_left.mp hYJ hyY (hmeet.subset ⟨hyD, h hyY⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LocalDiskSeparation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LocalInnermostDisk.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.exists_innermost_disk_subset_of_eventually_eq {S T D₀ : Set E}
    (hS : IsPLSphere 2 S) {q₀ : (Fin 3 → ℝ) → E}
    (hq₀ : IsPLHomeomorphOn q₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀) (hD₀S : D₀ ⊆ S)
    (hlocal : ∀ x ∈ D₀, ∀ᶠ y in 𝓝 x, y ∈ T ↔ y ∈ S)
    {ι : Type*} [Finite ι] {J : ι → Set E} (hJ : ∀ i, IsPLSphere 1 (J i))
    (hJT : ∀ i, J i ⊆ T) (hdisj : Pairwise fun i j => Disjoint (J i) (J j))
    (i₀ : ι) (hi₀ : q₀ '' stdSimplexBoundary 2 = J i₀) :
    ∃ (i : ι) (D : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ D₀ ∧
        q '' stdSimplexBoundary 2 = J i ∧ ∀ j, j ≠ i → Disjoint D (J j) := by
  classical
  have hex : ∃ n, ∃ (i : ι) (D : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ D₀ ∧
        q '' stdSimplexBoundary 2 = J i ∧ {j | j ≠ i ∧ J j ⊆ D}.ncard = n :=
    ⟨_, i₀, D₀, q₀, hq₀, Subset.rfl, hi₀, rfl⟩
  obtain ⟨i, D, q, hq, hDD₀, hqJ, hn⟩ := Nat.find_spec hex
  have hnone : ∀ j, j ≠ i → ¬ J j ⊆ D := by
    intro j hji hjD
    obtain ⟨R, Q, q', -, hq', hcover, hmeet, hq'J, houter⟩ :=
      hq.exists_disk_complement_of_circle (hJ j) hjD (by rw [hqJ]; exact hdisj hji)
    have hQD : Q ⊆ D := subset_union_right.trans hcover.subset
    have hQi : Disjoint (J i) Q := by
      apply Set.disjoint_left.mpr
      intro x hxi hxQ
      have hxR := houter (hqJ.symm ▸ hxi)
      exact Set.disjoint_left.mp (hdisj hji) (hmeet.subset ⟨hxR, hxQ⟩) hxi
    have hlt : {k | k ≠ j ∧ J k ⊆ Q}.ncard < {k | k ≠ i ∧ J k ⊆ D}.ncard := by
      refine Set.ncard_lt_ncard (ssubset_of_subset_not_subset
        (fun k hk => ⟨fun hki => ?_, hk.2.trans hQD⟩) fun hsub => ?_)
      · obtain ⟨y, hy⟩ := (hJ k).nonempty
        subst hki
        exact Set.disjoint_left.mp hQi hy (hk.2 hy)
      · exact (hsub ⟨hji, hjD⟩).1 rfl
    have hmin := Nat.find_min' hex ⟨j, Q, q', hq', hQD.trans hDD₀, hq'J, rfl⟩
    omega
  refine ⟨i, D, q, hq, hDD₀, hqJ, fun j hji => ?_⟩
  have hloc : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, y ∈ T ↔ y ∈ S :=
    fun x hx => hlocal x (hDD₀ hx)
  rcases hS.subset_or_disjoint_disk_of_eventually_eq hq (hDD₀.trans hD₀S) hloc
      (hJ j).isConnected.isPreconnected (hJT j) (by rw [hqJ]; exact hdisj hji) with h | h
  · exact (hnone j hji h).elim
  · exact h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LocalInnermostDisk.lean ======
