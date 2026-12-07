-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ConnectedExhaustion.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/Exhaustion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Compactness.SigmaCompact
import Submission.DG.Topology.Exhaustion
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
import Submission.DG.Topology.Manifold.PartialDiffeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ConnectedExhaustion.lean ======
section


set_option autoImplicit false

namespace DifferentialGeometry.CheegerGromovCompactness

open Set

variable {X : Type*} [TopologicalSpace X]

theorem ExhaustsByOpen.connectedComponentIn [PreconnectedSpace X] [LocallyConnectedSpace X]
    {U : ℕ → Set X} (hU : ExhaustsByOpen U) (p : X) :
    ExhaustsByOpen (fun n => _root_.connectedComponentIn (U n) p) := by
  have hmono : Monotone (fun n => _root_.connectedComponentIn (U n) p) :=
    fun _ _ h => connectedComponentIn_mono p (hU.monotone h)
  have hcover : ∀ y : X, ∃ n, y ∈ U n := by
    intro y
    obtain ⟨n, hn⟩ := hU.subset {y} isCompact_singleton
    exact ⟨n, hn n le_rfl (mem_singleton y)⟩
  let V := ⋃ n, _root_.connectedComponentIn (U n) p
  have hVopen : IsOpen V := isOpen_iUnion fun n => (hU.isOpen n).connectedComponentIn
  have hVclosed : IsClosed V := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    obtain ⟨n, hn⟩ := hcover y
    refine ⟨_root_.connectedComponentIn (U n) y, ?_,
      (hU.isOpen n).connectedComponentIn, mem_connectedComponentIn hn⟩
    intro z hz hzV
    obtain ⟨m, hm⟩ := mem_iUnion.mp hzV
    have hz1 := connectedComponentIn_mono y (hU.monotone (le_max_left n m)) hz
    have hz2 := connectedComponentIn_mono p (hU.monotone (le_max_right n m)) hm
    have heq := (connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm
    apply hy
    apply mem_iUnion.mpr
    refine ⟨max n m, ?_⟩
    rw [← heq]
    exact mem_connectedComponentIn (hU.monotone (le_max_left n m) hn)
  have hVuniv : V = univ := by
    obtain ⟨n, hn⟩ := hcover p
    exact (show IsClopen V from ⟨hVclosed, hVopen⟩).eq_univ
      ⟨p, mem_iUnion.mpr ⟨n, mem_connectedComponentIn hn⟩⟩
  refine ⟨fun n => (hU.isOpen n).connectedComponentIn,
    fun n => hmono (Nat.le_succ n), ?_⟩
  intro K hK
  obtain ⟨n, hn⟩ := hK.elim_directed_cover
    (fun n => _root_.connectedComponentIn (U n) p)
    (fun n => (hU.isOpen n).connectedComponentIn)
    (by change K ⊆ V; rw [hVuniv]; exact subset_univ K)
    hmono.directed_le
  exact ⟨n, fun m hm => hn.trans (hmono hm)⟩

end DifferentialGeometry.CheegerGromovCompactness

namespace CompactExhaustion

open Set DifferentialGeometry.CheegerGromovCompactness

variable {X : Type*} [TopologicalSpace X]

theorem exists_connected_open_exhaustion [PreconnectedSpace X]
    [LocallyConnectedSpace X] [R1Space X] (K : CompactExhaustion X) (p : X) :
    ∃ U : ℕ → Set X, ExhaustsByOpen U ∧
      (∀ n, IsCompact (closure (U n))) ∧ (∀ n, IsConnected (U n)) ∧
      ∀ n, p ∈ U n := by
  obtain ⟨N, hN⟩ := K.exists_mem p
  let V := fun n => interior (K (n + N + 1))
  have hV : ExhaustsByOpen V := by
    refine ⟨fun _ => isOpen_interior, fun n => interior_mono (K.subset (by omega)), ?_⟩
    intro C hC
    obtain ⟨k, hk⟩ := K.exists_superset_of_isCompact hC
    exact ⟨k, fun n hn => hk.trans (K.subset_interior (by omega))⟩
  have hp : ∀ n, p ∈ V n := fun n => K.subset_interior (by omega) hN
  refine ⟨fun n => _root_.connectedComponentIn (V n) p, hV.connectedComponentIn p,
    fun n => ?_, fun n => isConnected_connectedComponentIn_iff.mpr (hp n),
    fun n => mem_connectedComponentIn (hp n)⟩
  exact (K.isCompact (n + N + 1)).closure_of_subset
    ((connectedComponentIn_subset (V n) p).trans interior_subset)

end CompactExhaustion
end
-- ====== end DifferentialGeometry/Topology/ConnectedExhaustion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/Exhaustion.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem PointedRiemannianConvergenceMaps.exists_subsequence_restriction_of_eventually_contains_compacts
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I} [PreconnectedSpace P.M]
    {f : ℕ → ℕ}
    (Phi : ∀ i, PartialDiffeomorph I I P.M (X.obj (f i)).M ∞)
    (hbase : ∀ i, Phi i P.basepoint = (X.obj (f i)).basepoint)
    (hsource : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop, K ⊆ (Phi i).source) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
      ∃ F : PointedRiemannianConvergenceMaps X P (f ∘ sigma),
        (∀ i, F.map i = Phi (sigma i)) ∧
        (∀ i, ((F.partialDiffeomorph i).symm : (X.obj (f (sigma i))).M → P.M) = (Phi (sigma i)).symm) ∧
        (∀ i, F.source i ⊆ (Phi (sigma i)).source) ∧
        (∀ i, IsCompact (closure (F.source i))) ∧
        ∀ i, IsConnected (F.source i) := by
  classical
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace H P.M
  let _ : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let _ : LocallyConnectedSpace P.M := ChartedSpace.locallyConnectedSpace H P.M
  obtain ⟨U, hU, hcompact, hconn, hp⟩ :=
    (default : CompactExhaustion P.M).exists_connected_open_exhaustion P.basepoint
  have hN : ∀ n, ∃ N, ∀ i ≥ N, U n ⊆ (Phi i).source := by
    intro n
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hsource (closure (U n)) (hcompact n))
    exact ⟨N, fun i hi => subset_closure.trans (hN i hi)⟩
  choose N hN using hN
  let sigma : ℕ → ℕ := Nat.rec (N 0) (fun n j => max (j + 1) (N (n + 1)))
  have hsigma : StrictMono sigma := strictMono_nat_of_lt_succ fun n =>
    (Nat.lt_succ_self (sigma n)).trans_le (le_max_left _ _)
  have hge : ∀ n, N n ≤ sigma n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  let Psi := fun i => DifferentialGeometry.Topology.PartialDiffeomorph.restrict
    (Phi (sigma i)) (U i) (hU.isOpen i)
  have hPsi : ∀ i, (Psi i).source = U i := by
    intro i
    change (Phi (sigma i)).source ∩ U i = U i
    exact inter_eq_right.mpr (hN i (sigma i) (hge i))
  let F : PointedRiemannianConvergenceMaps X P (f ∘ sigma) := {
    partialDiffeomorph := Psi
    source_exhausts := by simpa only [hPsi] using hU
    base_mem := fun i => by rw [hPsi]; exact hp i
    basepoint_map := fun i => hbase (sigma i) }
  refine ⟨sigma, hsigma, F, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro i
    exact inter_subset_left
  · intro i
    change IsCompact (closure (Psi i).source)
    rw [hPsi]
    exact hcompact i
  · intro i
    change IsConnected (Psi i).source
    rw [hPsi]
    exact hconn i

theorem PointedRiemannianConvergenceMaps.exists_subsequence_of_eventually_contains_compacts
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I} [PreconnectedSpace P.M]
    {f : ℕ → ℕ}
    (Phi : ∀ i, PartialDiffeomorph I I P.M (X.obj (f i)).M ∞)
    (hbase : ∀ i, Phi i P.basepoint = (X.obj (f i)).basepoint)
    (hsource : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop, K ⊆ (Phi i).source) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
      ∃ F : PointedRiemannianConvergenceMaps X P (f ∘ sigma),
        (∀ i, F.map i = Phi (sigma i)) ∧
        (∀ i, IsCompact (closure (F.source i))) ∧
        ∀ i, IsConnected (F.source i) := by
  obtain ⟨sigma, hsigma, F, hmap, _, _, hcompact, hconnected⟩ :=
    PointedRiemannianConvergenceMaps.exists_subsequence_restriction_of_eventually_contains_compacts
      Phi hbase hsource
  exact ⟨sigma, hsigma, F, hmap, hcompact, hconnected⟩

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/Exhaustion.lean ======
