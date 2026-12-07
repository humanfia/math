-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/BoundaryCoverSections/TerminalBoundary.lean.
-- Adapted from: here:o022
module
public import Mathlib
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.SectionHomology
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.ExcisionBasic
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryExterior
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.CollarGeometry
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.FillingChains
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.TerminalFillings

noncomputable section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections
open Set Topology Filter BoundaryHomology BoundaryHomology.SupportedHomology

/-- An ambient chart on the full open cylinder sends its equator to the
frontier and its upper half to the closed region. -/
@[expose] public def HasSideCharts {Y : Type*} [TopologicalSpace Y] (V : Set Y) : Prop :=
  ∀ x : frontier V, ∃ f : C(ℂ × ℝ, Y), IsOpenEmbedding f ∧
    (∀ q, f q ∈ frontier V ↔ q.2 = 0) ∧ (∀ q, f q ∈ V ↔ 0 ≤ q.2) ∧ f (0,0) = x.val

private theorem locallyCollared_of_sideCharts {Y : Type*} [TopologicalSpace Y] {V : Set Y}
    (sides : HasSideCharts V) : SideRegions.LocallyCollared (frontier V) V := by
  intro x
  obtain ⟨f,hf,s,v,c⟩ := sides x
  exact ⟨⟨f,hf,s,v⟩,c⟩

private theorem normed_locally_contractible (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    StronglyLocallyContractibleSpace E :=
  .of_bases (fun _ => Metric.nhds_basis_ball) (fun x _ hr =>
    (convex_ball x _).contractibleSpace ⟨x,Metric.mem_ball_self hr⟩)

private theorem local_basis_of_embedding {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [StronglyLocallyContractibleSpace Z] {f : Z → Y} (hf : IsOpenEmbedding f) (z : Z)
    {U : Set Y} (hU : U ∈ 𝓝 (f z)) :
    ∃ s ∈ 𝓝 (f z), ContractibleSpace s ∧ s ⊆ U := by
  obtain ⟨s,⟨hs,hc⟩,sub⟩ := (contractible_basis z).mem_iff.mp
    (hf.continuous.continuousAt.preimage_mem_nhds hU)
  refine ⟨f '' s,?_,(hf.toIsEmbedding.homeomorphImage s).contractibleSpace_iff.mp hc,
    image_subset_iff.mpr sub⟩
  rw [← hf.map_nhds_eq]
  exact Filter.image_mem_map hs

private theorem region_locally_contractible {Y : Type*} [TopologicalSpace Y]
    [StronglyLocallyContractibleSpace Y] {V : Set Y} (sides : HasSideCharts V) :
    StronglyLocallyContractibleSpace V := by
  constructor
  intro y
  rw [hasBasis_self]
  intro U hU
  by_cases hi : y.val ∈ interior V
  · let f : interior V → Y := Subtype.val
    have hf : IsOpenEmbedding f := isOpen_interior.isOpenEmbedding_subtypeVal
    have whole : f ⁻¹' V = univ := eq_univ_of_forall fun p => (show p.val ∈ V from interior_subset p.property)
    let : StronglyLocallyContractibleSpace (interior V) := isOpen_interior.stronglyLocallyContractibleSpace
    let : StronglyLocallyContractibleSpace (f ⁻¹' V) :=
      (whole ▸ isOpen_univ : IsOpen (f ⁻¹' V)).stronglyLocallyContractibleSpace
    let z : f ⁻¹' V := ⟨⟨y.val,hi⟩,y.property⟩
    exact local_basis_of_embedding (hf.restrictPreimage V) z hU
  · have hy : y.val ∈ frontier V := ⟨subset_closure y.property,hi⟩
    obtain ⟨f,hf,_,side,center⟩ := sides ⟨y.val,hy⟩
    have convex : Convex ℝ (f ⁻¹' V) := by
      have eq : f ⁻¹' V = (LinearMap.snd ℝ ℂ ℝ) ⁻¹' Ici 0 := ext side
      rw [eq]
      exact (convex_Ici (0 : ℝ)).linear_preimage _
    let := stronglyLocallyContractible_convex convex
    let z : f ⁻¹' V := ⟨(0,0), (side _).mpr le_rfl⟩
    have eq : V.restrictPreimage f z = y := Subtype.ext center
    exact eq ▸ local_basis_of_embedding (hf.restrictPreimage V) z (eq.symm ▸ hU)

@[expose] public def EuclideanDomainPrinciple : Prop :=
  ∀ (U : Set (EuclideanSpace ℝ (Fin 3))) (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
    IsOpen U → ContinuousOn g U → InjOn g U → IsOpen (g '' U)

public theorem bicollar_of_side_charts {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {V : Set Y} (compact : IsCompact V)
    (sides : HasSideCharts V) (dom : EuclideanDomainPrinciple) :
    ∃ c : C(frontier V × ℝ, Y), IsOpenEmbedding c ∧ ∀ x : frontier V, c (x,0) = x.val :=
  bicollar_of_locallyCollared dom (compact.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans (le_of_eq compact.isClosed.closure_eq)))
    (frontier_subset_closure.trans (le_of_eq compact.isClosed.closure_eq))
    (locallyCollared_of_sideCharts sides)

/-- Every two-sheeted cover of each boundary component splits when every
two-sheeted cover of the compact path-connected region splits. -/
public theorem boundary_component_sections {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {V : Set Y} [PathConnectedSpace V]
    (compact : IsCompact V) (sides : HasSideCharts V) (dom : EuclideanDomainPrinciple)
    (split : ∀ (W : Type) [TopologicalSpace W] (p : W → V), IsCoveringMap p →
      (∀ x, Nat.card (p ⁻¹' {x}) = 2) → ∃ s : V → W, Continuous s ∧ ∀ x, p (s x) = x)
    (x : frontier V) :
    ∀ (W : Type) [TopologicalSpace W] (p : W → connectedComponent x), IsCoveringMap p →
      (∀ y, Nat.card (p ⁻¹' {y}) = 2) →
      ∃ s : connectedComponent x → W, Continuous s ∧ ∀ y, p (s y) = y := by
  classical
  let := normed_locally_contractible (EuclideanSpace ℝ (Fin 3))
  let := stronglyLocallyContractible_chartedSpace (EuclideanSpace ℝ (Fin 3)) Y
  let := region_locally_contractible sides
  have hv := (sections_iff_homology_zero V).mp split
  have hsup := SupportedFillings.homologyTwo_subsingleton_of_doubleCover_sections compact split
  have localSide := locallyCollared_of_sideCharts sides
  obtain ⟨c,hc,hc0⟩ := bicollar_of_side_charts compact sides dom
  let : Nonempty (frontier V) := ⟨x⟩
  let := boundary_homology_zero_of_supported_homology_zero (ModuleCat.of ℤ (ZMod 2)) 1
    V (frontier V) compact.isClosed rfl (compact.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans (le_of_eq compact.isClosed.closure_eq))) c hc hc0 localSide hv hsup
  let := localSide.plane_charts.some
  let := normed_locally_contractible (EuclideanSpace ℝ (Fin 2))
  let := stronglyLocallyContractible_chartedSpace (EuclideanSpace ℝ (Fin 2)) (frontier V)
  have hcomp := homology_subsingleton_connectedComponent_coeff (ModuleCat.of ℤ (ZMod 2)) 1 x
  let : StronglyLocallyContractibleSpace (connectedComponent x) :=
    isOpen_connectedComponent.stronglyLocallyContractibleSpace
  let : ConnectedSpace (connectedComponent x) := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : PathConnectedSpace (connectedComponent x) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact (sections_iff_homology_zero _).mpr hcomp

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections
