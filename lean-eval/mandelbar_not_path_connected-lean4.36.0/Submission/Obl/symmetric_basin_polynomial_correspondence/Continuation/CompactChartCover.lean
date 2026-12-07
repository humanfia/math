import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CompactHomotopy

open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

universe u

noncomputable section

/-- Complex chart disks form a simply connected basis with compact closures. -/
theorem complex_precompact_simply_connected_neighborhood
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {U : Set X} (hU : IsOpen U) {x : X} (hxU : x ∈ U) :
    ∃ V : PathCoverDomain X, x ∈ V.carrier ∧ IsCompact (closure V.carrier) ∧
      closure V.carrier ⊆ U := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
    e.symm.continuousOn.isOpen_inter_preimage e.open_target hU
  have heO : e x ∈ e.target ∩ e.symm ⁻¹' U :=
    ⟨e.map_source hx, by simpa only [mem_preimage, e.left_inv hx] using hxU⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO (e x) heO
  have hclosed : closedBall (e x) (r / 2) ⊆ e.target ∩ e.symm ⁻¹' U :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hb : ball (e x) (r / 2) ⊆ e.target :=
    (ball_subset_closedBall.trans hclosed).trans inter_subset_left
  let B : Set ℂ := ball (e x) (r / 2)
  let W : Set X := e.symm '' B
  have hWo : IsOpen W := e.symm.isOpen_image_of_subset_source isOpen_ball hb
  letI : ContractibleSpace B := (convex_ball (e x) (r / 2)).contractibleSpace
    ⟨e x, mem_ball_self (by linarith)⟩
  let k : B ≃ₜ W := e.symm.homeomorphOfImageSubsetSource hb rfl
  have hWsc : SimplyConnectedSpace W := k.symm.toHomotopyEquiv.simplyConnectedSpace
  have hC : IsCompact (e.symm '' closedBall (e x) (r / 2)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (e.symm.continuousOn.mono (hclosed.trans inter_subset_left))
  have hcl : closure W ⊆ e.symm '' closedBall (e x) (r / 2) :=
    closure_minimal (image_mono ball_subset_closedBall) hC.isClosed
  refine ⟨⟨W, hWo, hWsc⟩, ⟨e x, mem_ball_self (by linarith), e.left_inv hx⟩,
    hC.of_isClosed_subset isClosed_closure hcl, ?_⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hcl hy
  exact (hclosed hz).2

/-- A chart neighborhood with a compact buffer inside a larger simply
connected chart neighborhood. -/
structure BufferedCoverDomain (X : Type u) [TopologicalSpace X] where
  outer : PathCoverDomain X
  outerCompact : IsCompact (closure outer.carrier)
  inner : Set X
  innerOpen : IsOpen inner
  innerCompact : IsCompact (closure inner)
  closure_inner_subset : closure inner ⊆ outer.carrier
  center : X
  center_mem : center ∈ inner

theorem BufferedCoverDomain.inner_subset {X : Type u} [TopologicalSpace X]
    (D : BufferedCoverDomain X) : D.inner ⊆ D.outer.carrier :=
  subset_closure.trans D.closure_inner_subset

theorem exists_bufferedCoverDomain {X : Type u} [TopologicalSpace X]
    [T2Space X] [ChartedSpace ℂ X] (x : X) :
    ∃ D : BufferedCoverDomain X, D.center = x := by
  obtain ⟨V, hxV, hVc, -⟩ :=
    complex_precompact_simply_connected_neighborhood (X := X) isOpen_univ (mem_univ x)
  obtain ⟨W, hxW, hWc, hWV⟩ :=
    complex_precompact_simply_connected_neighborhood V.isOpen hxV
  exact ⟨⟨V, hVc, W.carrier, W.isOpen, hWc, hWV, x, hxW⟩, rfl⟩

/-- A compact subset of a complex surface has a finite cover by buffered
simply connected neighborhoods. -/
theorem exists_finite_bufferedCoverDomain {X : Type u} [TopologicalSpace X]
    [T2Space X] [ChartedSpace ℂ X] {K : Set X} (hK : IsCompact K) :
    ∃ (ι : Type u) (_ : Fintype ι) (D : ι → BufferedCoverDomain X),
      K ⊆ ⋃ i, (D i).inner := by
  classical
  choose D hD using exists_bufferedCoverDomain (X := X)
  have hmem (x : X) : x ∈ (D x).inner := by simpa only [hD x] using (D x).center_mem
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => (D x).inner)
    (fun x => (D x).innerOpen) (fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩)
  refine ⟨↥t, inferInstance, fun x => D x.val, ?_⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩

/-- Every compact overlap has finitely many connected test neighborhoods.
An equality of covering sections on one point in each test neighborhood
therefore determines equality throughout the overlap. -/
theorem exists_finite_overlap_neighborhoods {X : Type u} [TopologicalSpace X]
    [T2Space X] [ChartedSpace ℂ X] (D E : BufferedCoverDomain X) :
    ∃ (ι : Type u) (_ : Fintype ι) (W : ι → PathCoverDomain X)
      (point : ∀ i, (W i).carrier),
      closure D.inner ∩ closure E.inner ⊆ ⋃ i, (W i).carrier ∧
      ∀ i, (W i).carrier ⊆ D.outer.carrier ∩ E.outer.carrier := by
  classical
  let K : Set X := closure D.inner ∩ closure E.inner
  have hKc : IsCompact K := D.innerCompact.inter_right isClosed_closure
  have hKsub : K ⊆ D.outer.carrier ∩ E.outer.carrier :=
    inter_subset_inter D.closure_inner_subset E.closure_inner_subset
  have hex (x : K) : ∃ W : PathCoverDomain X,
      x.val ∈ W.carrier ∧ W.carrier ⊆ D.outer.carrier ∩ E.outer.carrier := by
    obtain ⟨W, hxW, -, hW⟩ := complex_precompact_simply_connected_neighborhood
      (D.outer.isOpen.inter E.outer.isOpen) (hKsub x.property)
    exact ⟨W, hxW, subset_closure.trans hW⟩
  choose W hxW hW using hex
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun x : K => (W x).carrier)
    (fun x => (W x).isOpen) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩)
  refine ⟨↥t, inferInstance, fun i => W i.val,
    fun i => ⟨i.val.val, hxW i.val⟩, ?_, fun i => hW i.val⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
