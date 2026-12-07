import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.PathCoverManifold
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Connected.LocallyConnected

open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

/-- In a locally compact, locally connected Hausdorff space, connected open
neighborhoods can be chosen with compact closure. -/
theorem exists_precompact_connected_neighborhood {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [LocallyConnectedSpace X] (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsConnected U ∧ IsCompact (closure U) := by
  obtain ⟨K, hK, hx, -⟩ := exists_compact_subset (X := X) isOpen_univ (mem_univ x)
  obtain ⟨U, ⟨hUo, hxU, hUc⟩, hUK⟩ :=
    (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp
      (isOpen_interior.mem_nhds hx)
  refine ⟨U, hUo, hxU, hUc, hK.of_isClosed_subset isClosed_closure ?_⟩
  exact closure_minimal (hUK.trans interior_subset) hK.isClosed

/-- A compact set can be joined to a marked point inside a compact connected
set. This does not require a global coordinate on the space. -/
theorem exists_compact_connected_superset {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [LocallyConnectedSpace X]
    [PathConnectedSpace X] (a : X) {K : Set X} (hK : IsCompact K) :
    ∃ L : Set X, IsCompact L ∧ IsConnected L ∧ a ∈ L ∧ K ⊆ L := by
  classical
  choose U hUo hxU hUc hUk using exists_precompact_connected_neighborhood (X := X)
  obtain ⟨t, hcover⟩ := hK.elim_finite_subcover U hUo
    (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  let p : (x : X) → Path a x := fun x => (Joined.somePath (PathConnectedSpace.joined a x))
  let Lx : X → Set X := fun x => closure (U x) ∪ range (p x)
  have hLxC (x : X) : IsCompact (Lx x) :=
    (hUk x).union (isCompact_range (p x).continuous)
  have hLxConn (x : X) : IsConnected (Lx x) := by
    apply IsConnected.union (s := closure (U x)) (t := range (p x))
      ⟨x, subset_closure (hxU x), 1, (p x).target⟩
    · exact (hUc x).closure
    · exact isConnected_range (p x).continuous
  have haLx (x : X) : a ∈ Lx x := Or.inr ⟨0, (p x).source⟩
  let L : Set X := {a} ∪ ⋃ x ∈ t, Lx x
  refine ⟨L, isCompact_singleton.union (t.finite_toSet.isCompact_biUnion
    (fun x _ => hLxC x)), ?_, Or.inl rfl, ?_⟩
  · refine ⟨⟨a, Or.inl rfl⟩, isPreconnected_of_forall a ?_⟩
    intro y hy
    rcases hy with hy | hy
    · exact ⟨{a}, subset_union_left, rfl, hy, isPreconnected_singleton⟩
    · obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp hy
      refine ⟨Lx x, ?_, haLx x, hy, (hLxConn x).isPreconnected⟩
      exact fun z hz => Or.inr (mem_iUnion₂.mpr ⟨x, hx, hz⟩)
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
    exact Or.inr (mem_iUnion₂.mpr ⟨y, hy, Or.inl (subset_closure hxy)⟩)

/-- Connected relatively compact open neighborhoods of compact sets, with a
specified point included. -/
theorem exists_precompact_connected_open_superset {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [LocallyConnectedSpace X]
    [PathConnectedSpace X] (a : X) {K : Set X} (hK : IsCompact K) :
    ∃ U : Set X, IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧ a ∈ U ∧ K ⊆ U := by
  obtain ⟨L, hLc, hLconn, haL, hKL⟩ := exists_compact_connected_superset a hK
  obtain ⟨M, hMc, hLM, -⟩ := exists_compact_between hLc isOpen_univ (subset_univ L)
  let U := connectedComponentIn (interior M) a
  have hLU : L ⊆ U := hLconn.isPreconnected.subset_connectedComponentIn haL hLM
  refine ⟨U, isOpen_interior.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr (hLM haL), ?_, hLU haL, hKL.trans hLU⟩
  apply hMc.of_isClosed_subset isClosed_closure
  exact closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) hMc.isClosed

/-- The neighborhood properties used before imposing the stronger disk
condition in the uniformization exhaustion. -/
structure SurfaceDomainExhaustion (X : Type*) [TopologicalSpace X] (a : X) where
  domain : ℕ → Set X
  isOpen : ∀ n, IsOpen (domain n)
  isConnected : ∀ n, IsConnected (domain n)
  compactClosure : ∀ n, IsCompact (closure (domain n))
  point_mem : ∀ n, a ∈ domain n
  closure_subset_succ : ∀ n, closure (domain n) ⊆ domain (n + 1)
  covers : ⋃ n, domain n = univ


/-- Construct an exhaustion while preserving any property for which suitable
neighborhoods of compact sets exist. This separates the sequential bookkeeping
from the surface-topological engulfing theorem. -/
theorem exists_surfaceDomainExhaustion_with {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    (a : X) (P : Set X → Prop)
    (hP : ∀ K : Set X, IsCompact K → ∃ U : Set X,
      IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧ a ∈ U ∧ K ⊆ U ∧ P U) :
    ∃ D : SurfaceDomainExhaustion X a, ∀ n, P (D.domain n) := by
  classical
  let K := CompactExhaustion.choice X
  let Good := {U : Set X // IsOpen U ∧ IsConnected U ∧
    IsCompact (closure U) ∧ a ∈ U ∧ P U}
  have henlarge (L : Set X) (hL : IsCompact L) : ∃ U : Good, L ⊆ U.val := by
    obtain ⟨U, ho, hc, hk, ha, hLU, hp⟩ := hP L hL
    exact ⟨⟨U, ho, hc, hk, ha, hp⟩, hLU⟩
  let enlarge (L : Set X) (hL : IsCompact L) : Good := (henlarge L hL).choose
  have hEnlarge (L : Set X) (hL : IsCompact L) : L ⊆ (enlarge L hL).val :=
    (henlarge L hL).choose_spec
  let seq : ℕ → Good := fun n => Nat.recOn n
    (enlarge (K 0) (K.isCompact 0))
    (fun n U => enlarge (closure U.val ∪ K (n + 1))
      (U.property.2.2.1.union (K.isCompact (n + 1))))
  have hsub (n : ℕ) : closure (seq n).val ⊆ (seq (n + 1)).val := by
    exact subset_union_left.trans
      (hEnlarge _ ((seq n).property.2.2.1.union (K.isCompact (n + 1))))
  have hKsub (n : ℕ) : K n ⊆ (seq n).val := by
    cases n with
    | zero => exact hEnlarge _ (K.isCompact 0)
    | succ n =>
      exact subset_union_right.trans
        (hEnlarge _ ((seq n).property.2.2.1.union (K.isCompact (n + 1))))
  refine ⟨⟨fun n => (seq n).val, fun n => (seq n).property.1,
    fun n => (seq n).property.2.1, fun n => (seq n).property.2.2.1,
    fun n => (seq n).property.2.2.2.1, hsub, ?_⟩,
    fun n => (seq n).property.2.2.2.2⟩
  apply iUnion_eq_univ_iff.mpr
  intro x
  obtain ⟨n, hn⟩ := K.exists_mem x
  exact ⟨n, hKsub n hn⟩

/-- Every connected Hausdorff complex surface has a connected relatively
compact open exhaustion through any marked point. -/
theorem exists_surfaceDomainExhaustion {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace ℂ X] [ConnectedSpace X] [SecondCountableTopology X]
    (a : X) : Nonempty (SurfaceDomainExhaustion X a) := by
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  letI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  letI : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨D, -⟩ := exists_surfaceDomainExhaustion_with a (fun _ => True) (by
    intro K hK
    obtain ⟨U, ho, hc, hk, ha, hKU⟩ := exists_precompact_connected_open_superset a hK
    exact ⟨U, ho, hc, hk, ha, hKU, trivial⟩)
  exact ⟨D⟩

namespace SurfaceDomainExhaustion

variable {X : Type*} [TopologicalSpace X] {a : X} (D : SurfaceDomainExhaustion X a)

theorem monotone : Monotone D.domain :=
  monotone_nat_of_le_succ fun n => subset_closure.trans (D.closure_subset_succ n)

/-- Compact sets lie in one stage, hence in every later stage. -/
theorem exists_stage {K : Set X} (hK : IsCompact K) : ∃ n, K ⊆ D.domain n := by
  apply hK.elim_directed_cover D.domain D.isOpen
  · rw [D.covers]
    exact subset_univ K
  · exact D.monotone.directed_le

/-- A continuous map from a compact source is contained in a single stage. -/
theorem exists_stage_range {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {f : A → X} (hf : Continuous f) : ∃ n, range f ⊆ D.domain n :=
  D.exists_stage (isCompact_range hf)

end SurfaceDomainExhaustion

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
