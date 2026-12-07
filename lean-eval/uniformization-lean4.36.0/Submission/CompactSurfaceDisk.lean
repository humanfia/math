/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.CompactDetection
import Submission.ThirdParty.LeanPool.ClassificationOfSurfaces.FiniteCyclicTerminalNormalization
import Submission.ThirdParty.LeanPool.ClassificationOfSurfaces.FiniteCyclicCanonicalRealization
import Submission.ThirdParty.LeanPool.ClassificationOfSurfaces.GeometricTriangulationRealization
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.TietzeExtension

noncomputable section


open scoped ContinuousMap
open Set

open LeanEval.Geometry

namespace Submission

namespace RoundedStageSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

/-- Triviality of the ambient fundamental group descends to every rounded full stage through
the already established injectivity of the stage inclusion. -/
theorem stageFundamentalGroup_subsingleton
    (E : CompactExhaustion X) (x : X) (n : ℕ)
    [Subsingleton (_root_.FundamentalGroup X x)] :
    Subsingleton
      (_root_.FundamentalGroup (Stage E x n) (basepoint E x n)) :=
  ⟨fun a b ↦ ambientFundamentalGroupInclusion_injective E x n
    (Subsingleton.elim
      (ambientFundamentalGroupInclusion E x n a)
      (ambientFundamentalGroupInclusion E x n b))⟩

end RoundedStageSystem

end Submission

namespace Submission.CompactSurfaceDiskAux

noncomputable def unitAddCircleLoop : Path (0 : AddCircle (1 : ℝ)) 0 where
  toFun t := ((t : ℝ) : AddCircle (1 : ℝ))
  continuous_toFun := continuous_quot_mk.comp continuous_subtype_val
  source' := by simp
  target' := by
    exact AddCircle.coe_period (1 : ℝ)

noncomputable def realUnitPath : Path (0 : ℝ) 1 := Path.segment 0 1

theorem unitAddCircleLoop_ne_one :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk unitAddCircleLoop) ≠
      (1 : FundamentalGroup (AddCircle (1 : ℝ)) 0) := by
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let e0 : ((fun x : ℝ => (x : AddCircle (1 : ℝ))) ⁻¹' {0}) :=
    ⟨0, by simp⟩
  let e1 : ((fun x : ℝ => (x : AddCircle (1 : ℝ))) ⁻¹' {0}) :=
    ⟨1, by simp⟩
  have hmap :
      (Path.Homotopic.Quotient.mk realUnitPath).map
          ⟨(fun x : ℝ => (x : AddCircle (1 : ℝ))), cov.continuous⟩ =
        (Path.Homotopic.Quotient.mk unitAddCircleLoop).cast e0.2 e1.2 := by
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    change
      (((AffineMap.lineMap (0 : ℝ) 1) (t : ℝ) : ℝ) :
          AddCircle (1 : ℝ)) =
        ((t : ℝ) : AddCircle (1 : ℝ))
    simp [AffineMap.lineMap_apply]
  have hmon :
      cov.monodromy (Path.Homotopic.Quotient.mk unitAddCircleLoop) e0 = e1 :=
    cov.monodromy_eq_of_map_eq
      (Path.Homotopic.Quotient.mk realUnitPath) hmap
  intro hloop
  have hmon' := congrArg (fun g => cov.monodromy g.asHom e0) hloop
  rw [FundamentalGroup.one_def, cov.monodromy_refl] at hmon'
  have he : e1 = e0 := hmon.symm.trans hmon'
  have : (1 : ℝ) = 0 := congrArg Subtype.val he
  norm_num at this

end Submission.CompactSurfaceDiskAux

namespace LeanEval.Topology.ClassificationOfSurfaces.FiniteCyclicPresentation

/-- A finite cyclic presentation has at least one unpaired boundary edge. -/
def HasBoundary (P : FiniteCyclicPresentation) : Prop :=
  ∃ e : P.Edge, P.IsBoundaryEdge e

theorem hasBoundary_signedIso_iff {P Q : FiniteCyclicPresentation}
    (e : SignedPresentationIso P Q) :
    HasBoundary P ↔ HasBoundary Q := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨e.edgeEquiv a, (e.isBoundaryEdge_iff a).mp ha⟩
  · rintro ⟨b, hb⟩
    let a := e.edgeEquiv.symm b
    refine ⟨a, (e.isBoundaryEdge_iff a).mpr ?_⟩
    simpa [a] using hb

theorem hasBoundary_unorientedIso_iff {P Q : FiniteCyclicPresentation}
    (e : UnorientedPresentationIso P Q) :
    HasBoundary P ↔ HasBoundary Q := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨e.edgeEquiv a, (e.isBoundaryEdge_iff a).mp ha⟩
  · rintro ⟨b, hb⟩
    let a := e.edgeEquiv.symm b
    refine ⟨a, (e.isBoundaryEdge_iff a).mpr ?_⟩
    simpa [a] using hb

theorem hasBoundary_expand_iff (P : FiniteCyclicPresentation) (a : P.Edge) :
    HasBoundary P ↔ HasBoundary (P1.expand P a) := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e.castSucc, ?_⟩
    unfold IsBoundaryEdge at he ⊢
    rwa [← P1.edgeMultiplicity_expand_castSucc P a e]
  · rintro ⟨e, he⟩
    induction e using Fin.lastCases with
    | last =>
        refine ⟨a, ?_⟩
        unfold IsBoundaryEdge at he ⊢
        simpa only [P1.freshEdge] using
          (P1.edgeMultiplicity_expand_freshEdge P a).trans he
    | cast e =>
        refine ⟨e, ?_⟩
        unfold IsBoundaryEdge at he ⊢
        exact (P1.edgeMultiplicity_expand_castSucc P a e).trans he

theorem hasBoundary_split_iff (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    HasBoundary P ↔ HasBoundary (P2.split P cut) := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e.castSucc, ?_⟩
    unfold IsBoundaryEdge at he ⊢
    rwa [← P2.edgeMultiplicity_split_castSucc P cut e]
  · rintro ⟨e, he⟩
    induction e using Fin.lastCases with
    | last =>
        unfold IsBoundaryEdge at he
        have htwo := P2.edgeMultiplicity_split_freshEdge P cut
        change
          (P2.split P cut).edgeMultiplicity (Fin.last P.edgeCount) = 2 at htwo
        omega
    | cast e =>
        refine ⟨e, ?_⟩
        unfold IsBoundaryEdge at he ⊢
        exact (P2.edgeMultiplicity_split_castSucc P cut e).trans he

theorem P1Subdivision.hasBoundary_iff {P Q : FiniteCyclicPresentation}
    (h : P1Subdivision P Q) : HasBoundary P ↔ HasBoundary Q := by
  rcases h with ⟨a, ⟨e⟩⟩
  exact (hasBoundary_expand_iff P a).trans (hasBoundary_signedIso_iff e)

theorem P2Subdivision.hasBoundary_iff {P Q : FiniteCyclicPresentation}
    (h : P2Subdivision P Q) : HasBoundary P ↔ HasBoundary Q := by
  rcases h with ⟨cut, _hcut, ⟨e⟩⟩
  exact (hasBoundary_split_iff P cut).trans (hasBoundary_signedIso_iff e)

theorem SubdivisionStep.hasBoundary_iff {P Q : FiniteCyclicPresentation}
    (h : SubdivisionStep P Q) : HasBoundary P ↔ HasBoundary Q := by
  rcases h with hIso | hRest
  · rcases hIso with ⟨e⟩
    exact hasBoundary_signedIso_iff e
  · rcases hRest with hP1 | hP2
    · exact hP1.hasBoundary_iff
    · exact hP2.hasBoundary_iff

theorem Subdivides.hasBoundary_iff {P Q : FiniteCyclicPresentation}
    (h : Subdivides P Q) : HasBoundary P ↔ HasBoundary Q := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans hstep.hasBoundary_iff

theorem HasCommonSubdivision.hasBoundary_iff {P Q : FiniteCyclicPresentation}
    (h : HasCommonSubdivision P Q) : HasBoundary P ↔ HasBoundary Q := by
  rcases h with ⟨R, hPR, hQR⟩
  exact hPR.hasBoundary_iff.trans hQR.hasBoundary_iff.symm

theorem NormalizationStep.hasBoundary_iff {P Q : ValidPresentation}
    (h : NormalizationStep P Q) :
    HasBoundary P.presentation ↔ HasBoundary Q.presentation := by
  cases h with
  | commonSubdivision h => exact h.hasBoundary_iff
  | unoriented h =>
      rcases h with hForward | hBackward
      · rcases hForward with ⟨e⟩
        exact hasBoundary_unorientedIso_iff e
      · rcases hBackward with ⟨e⟩
        exact (hasBoundary_unorientedIso_iff e).symm
  | oneSidedP2 cut _ => exact hasBoundary_split_iff _ cut

theorem NormalizationEquivalent.hasBoundary_iff {P Q : ValidPresentation}
    (h : NormalizationEquivalent P Q) :
    HasBoundary P.presentation ↔ HasBoundary Q.presentation := by
  induction h with
  | rel _ _ h => exact h.hasBoundary_iff
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end LeanEval.Topology.ClassificationOfSurfaces.FiniteCyclicPresentation

namespace LeanEval.Topology.ClassificationOfSurfaces.GeometricTriangulation

variable {S : Type*} [TopologicalSpace S]

theorem edgeOccurrenceCount_eq_one_of_incidentFaces_card_eq_one
    (T : GeometricTriangulation S) (E : T.Edge)
    (hfaces : (T.faces.filter fun u => E.1 ⊆ u).card = 1) :
    T.toFiniteSurfaceTriangulation.edgeOccurrenceCount E = 1 := by
  classical
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hfaces
  have huFaces : u ∈ T.faces := by
    have : u ∈ T.faces.filter fun v => E.1 ⊆ v := by simp [hu]
    exact (Finset.mem_filter.mp this).1
  have hEu : E.1 ⊆ u := by
    have : u ∈ T.faces.filter fun v => E.1 ⊆ v := by simp [hu]
    exact (Finset.mem_filter.mp this).2
  let t : T.Triangle := ⟨u, huFaces⟩
  have hEmem : E ∈ (T.triangleBoundary t).map OrientedEdge.edge :=
    (T.mem_map_edge_triangleBoundary_iff t E).mpr hEu
  obtain ⟨oe, hoe, hoeEdge⟩ := List.mem_map.mp hEmem
  obtain ⟨i, hi⟩ := List.get_of_mem hoe
  let o₀ : T.toFiniteSurfaceTriangulation.BoundaryPosition := ⟨t, i⟩
  unfold FiniteSurfaceTriangulation.edgeOccurrenceCount
  apply Finset.card_eq_one.mpr
  refine ⟨o₀, ?_⟩
  ext o
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro ho
    rcases o with ⟨f, j⟩
    have hsubset : E.1 ⊆ f.1 := by
      have hget := T.edge_subset_of_mem_triangleBoundary
        (List.get_mem (T.triangleBoundary f) j)
      change ((T.triangleBoundary f).get j).edge = E at ho
      simpa [ho] using hget
    have hfFilter : f.1 ∈ T.faces.filter fun v => E.1 ⊆ v := by
      exact Finset.mem_filter.mpr ⟨f.2, hsubset⟩
    have hfu : f.1 = u := by simpa [hu] using hfFilter
    have hft : f = t := by
      apply Subtype.ext
      exact hfu
    subst f
    have hindex : j = i := by
      apply T.triangleBoundary_edge_get_injective t
      change ((T.triangleBoundary t).get j).edge =
        ((T.triangleBoundary t).get i).edge
      calc
        ((T.triangleBoundary t).get j).edge = E := ho
        _ = oe.edge := hoeEdge.symm
        _ = ((T.triangleBoundary t).get i).edge := by rw [hi]
    subst j
    rfl
  · rintro rfl
    change ((T.triangleBoundary t).get i).edge = E
    rw [hi, hoeEdge]

end LeanEval.Topology.ClassificationOfSurfaces.GeometricTriangulation

namespace Submission.AmbientC1CompactSurface

open LeanEval.Geometry
open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.TriangleFamily

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

noncomputable def boundaryRegularGeometricTriangulation
    (K : AmbientC1CompactSurface X) :
    let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
      K.chartedSpaceCarrierC1
    GeometricTriangulation K.carrier := by
  dsimp only
  let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
    K.chartedSpaceCarrierC1
  let D := K.boundaryRegularTriangulation
  exact {
    Vertex := D.triangulation.Vertex
    faces := D.triangulation.faces
    faces_card := D.triangulation.faces_card
    homeo := K.triangulationHomeomorph }

theorem boundaryRegularPresentation_hasBoundary
    (K : AmbientC1CompactSurface X)
    (hfrontier : (frontier K.carrier).Nonempty) :
    let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
      K.chartedSpaceCarrierC1
    FiniteCyclicPresentation.HasBoundary
      K.boundaryRegularGeometricTriangulation.toFiniteCyclicPresentation := by
  dsimp only
  let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
    K.chartedSpaceCarrierC1
  let T := K.boundaryRegularGeometricTriangulation
  obtain ⟨t, ht, e, heSubset, heCard, heUnique⟩ :=
    K.exists_boundary_root_edge hfrontier
  let E : T.Edge :=
    ⟨e, T.mem_edges_of_subset_face ht heSubset heCard⟩
  let E' : T.toFiniteSurfaceTriangulation.Edge := E
  refine ⟨T.toFiniteSurfaceTriangulation.finiteCyclicEdgeEquiv E', ?_⟩
  unfold FiniteCyclicPresentation.IsBoundaryEdge
  rw [T.toFiniteSurfaceTriangulation.toFiniteCyclicPresentation_edgeMultiplicity]
  exact T.edgeOccurrenceCount_eq_one_of_incidentFaces_card_eq_one E heUnique

end Submission.AmbientC1CompactSurface

namespace LeanEval.Topology.ClassificationOfSurfaces.NormalForm

open SurfaceCellComplex
open FiniteCyclicPresentation

theorem canonicalOrientable_hasBoundary_iff (p n : ℕ) :
    HasBoundary (canonicalPresentation (.orientable p n)) ↔ 0 < n := by
  classical
  change HasBoundary (ofOneFaceWord (orientableBoundaryWord p n)) ↔ 0 < n
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨a, rfl⟩ :=
      (ofOneFaceWordEdgeEquiv (orientableBoundaryWord p n)).surjective e
    unfold IsBoundaryEdge at he
    rw [ofOneFaceWord_edgeMultiplicity] at he
    have hocc := orientableBoundaryWord_edge_occurrences p n a
    rw [wordEdgeOccurrences_card_eq_count_edgeName] at hocc
    rw [map_edgeOfDart_eq_map_edgeName] at he
    cases a with
    | a i => norm_num at hocc; omega
    | b i => norm_num at hocc; omega
    | c i => norm_num at hocc; omega
    | h i => exact i.pos
  · intro hn
    let i : Fin n := ⟨0, hn⟩
    let a : OrientableEdge p n := .h i
    refine ⟨ofOneFaceWordEdgeEquiv (orientableBoundaryWord p n) a, ?_⟩
    unfold IsBoundaryEdge
    rw [ofOneFaceWord_edgeMultiplicity, map_edgeOfDart_eq_map_edgeName]
    have hocc := orientableBoundaryWord_edge_occurrences p n a
    rw [wordEdgeOccurrences_card_eq_count_edgeName] at hocc
    simpa [a] using hocc

theorem canonicalNonOrientable_hasBoundary_iff (p n : ℕ) :
    HasBoundary (canonicalPresentation (.nonOrientable p n)) ↔ 0 < n := by
  classical
  change HasBoundary (ofOneFaceWord (nonOrientableBoundaryWord p n)) ↔ 0 < n
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨a, rfl⟩ :=
      (ofOneFaceWordEdgeEquiv (nonOrientableBoundaryWord p n)).surjective e
    unfold IsBoundaryEdge at he
    rw [ofOneFaceWord_edgeMultiplicity] at he
    have hocc := nonOrientableBoundaryWord_edge_occurrences p n a
    rw [wordEdgeOccurrences_card_eq_count_edgeName] at hocc
    rw [map_edgeOfDart_eq_map_edgeName] at he
    cases a with
    | a i => norm_num at hocc; omega
    | c i => norm_num at hocc; omega
    | h i => exact i.pos
  · intro hn
    let i : Fin n := ⟨0, hn⟩
    let a : NonOrientableEdge p n := .h i
    refine ⟨ofOneFaceWordEdgeEquiv (nonOrientableBoundaryWord p n) a, ?_⟩
    unfold IsBoundaryEdge
    rw [ofOneFaceWord_edgeMultiplicity, map_edgeOfDart_eq_map_edgeName]
    have hocc := nonOrientableBoundaryWord_edge_occurrences p n a
    rw [wordEdgeOccurrences_card_eq_count_edgeName] at hocc
    simpa [a] using hocc

end LeanEval.Topology.ClassificationOfSurfaces.NormalForm

namespace LeanEval.Topology.ClassificationOfSurfaces.WordCircleMap

open SurfaceCellComplex
noncomputable local instance (m : ℕ) : T2Space (PolygonCell m) :=
  (PolygonCell.closedUnitDiscHomeomorph m).symm.t2Space

noncomputable local instance (m : ℕ) : NormalSpace (PolygonCell m) :=
  (PolygonCell.closedUnitDiscHomeomorph m).symm.normalSpace

/-- The signed integral weight carried by an oriented edge occurrence. -/
def dartWeight {Edge : Type*} (weight : Edge → ℤ) : SignedDart Edge → ℤ
  | .pos e => weight e
  | .neg e => -weight e

@[simp]
theorem dartWeight_flip {Edge : Type*} (weight : Edge → ℤ)
    (d : SignedDart Edge) :
    dartWeight weight (SignedDart.flip d) = -dartWeight weight d := by
  cases d <;> simp [dartWeight, SignedDart.flip]

/-- Piecewise-affine accumulation of a finite list of integral slopes. -/
noncomputable def trace : List ℤ → ℝ → ℝ
  | [], _ => 0
  | w :: weights, x =>
      if x ≤ 1 then (w : ℝ) * x else (w : ℝ) + trace weights (x - 1)

@[simp]
theorem trace_nil (x : ℝ) : trace [] x = 0 := rfl

@[simp]
theorem trace_zero (weights : List ℤ) : trace weights 0 = 0 := by
  induction weights with
  | nil => rfl
  | cons w weights _ => simp [trace]

theorem continuous_trace (weights : List ℤ) : Continuous (trace weights) := by
  induction weights with
  | nil => exact continuous_const
  | cons w weights ih =>
      change Continuous (fun x : ℝ =>
        if x ≤ 1 then (w : ℝ) * x
        else (w : ℝ) + trace weights (x - 1))
      apply Continuous.if_le
        (continuous_const.mul continuous_id)
        (continuous_const.add (ih.comp (continuous_id.sub continuous_const)))
        continuous_id continuous_const
      intro x hx
      simp only [id_eq] at hx
      subst x
      simp

@[simp]
theorem trace_length (weights : List ℤ) :
    trace weights weights.length = (weights.sum : ℝ) := by
  induction weights with
  | nil => simp
  | cons w weights ih =>
      cases weights with
      | nil => simp [trace]
      | cons v weights =>
          have hnot :
              ¬((↑((w :: v :: weights).length) : ℝ) ≤ 1) := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one,
              add_le_iff_nonpos_left, not_le]
            positivity
          calc
            trace (w :: v :: weights) (w :: v :: weights).length =
                (w : ℝ) + trace (v :: weights)
                  ((w :: v :: weights).length - 1) := by
              rw [trace, if_neg hnot]
            _ = (w : ℝ) + trace (v :: weights) (v :: weights).length := by
              congr 2
              simp
            _ = (w : ℝ) + ((v :: weights).sum : ℝ) := by rw [ih]
            _ = ((w :: v :: weights).sum : ℝ) := by
              push_cast
              simp

/-- On the `i`th unit interval, the trace is the integral prefix plus the local affine term. -/
theorem trace_index_add (weights : List ℤ) (i : Fin weights.length)
    (t : unitInterval) :
    trace weights ((i : ℝ) + t) =
      ((weights.take i).sum : ℝ) + (weights.get i : ℝ) * (t : ℝ) := by
  induction weights with
  | nil => exact Fin.elim0 i
  | cons w weights ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.val_zero, Nat.cast_zero, zero_add, List.take_zero,
          List.sum_nil, Int.cast_zero, List.get_cons_zero]
        rw [trace, if_pos t.property.2]
      · by_cases hboundary :
          ((Fin.succ j : ℕ) : ℝ) + (t : ℝ) ≤ 1
        · have hjval : j.val = 0 := by
            have ht : (0 : ℝ) ≤ t := t.property.1
            have hjle : (j : ℝ) ≤ 0 := by
              change ((j.val + 1 : ℕ) : ℝ) + (t : ℝ) ≤ 1 at hboundary
              push_cast at hboundary
              linarith
            have hjleNat : j.val ≤ 0 := by exact_mod_cast hjle
            omega
          have ht0 : (t : ℝ) = 0 := by
            apply le_antisymm
            · simpa [Fin.succ, hjval] using hboundary
            · exact t.property.1
          rw [trace, if_pos hboundary]
          simp [List.take_succ_cons, hjval, ht0]
        · rw [trace, if_neg hboundary]
          have harg :
              (((Fin.succ j : ℕ) : ℝ) + (t : ℝ) - 1) =
                (j : ℝ) + t := by
            change ((j.val + 1 : ℕ) : ℝ) + (t : ℝ) - 1 =
              (j.val : ℝ) + t
            push_cast
            ring
          rw [harg, ih]
          simp [List.take_succ_cons]
          ring

/-- The unit circle included in the indexed polygon cell. -/
def circleInPolygon (m : ℕ) : C(Circle, PolygonCell m) :=
  PolygonCell.ofCircle m

theorem circleInPolygon_isClosedEmbedding (m : ℕ) :
    _root_.Topology.IsClosedEmbedding (circleInPolygon m) := by
  apply (circleInPolygon m).continuous.isClosedEmbedding
  intro z w h
  exact Subtype.ext (congrArg PolygonCell.val h)

/-- A zero-total trace descends continuously to the boundary circle. -/
noncomputable def boundaryTrace (weights : List ℤ) (hne : weights ≠ [])
    (hsum : weights.sum = 0) : C(Circle, ℝ) := by
  have hlength : (weights.length : ℝ) ≠ 0 := by
    exact_mod_cast (List.length_pos_of_ne_nil hne).ne'
  let _ : Fact (0 < (weights.length : ℝ)) :=
    ⟨by exact_mod_cast List.length_pos_of_ne_nil hne⟩
  let f : AddCircle (weights.length : ℝ) → ℝ :=
    AddCircle.liftIco (weights.length : ℝ) 0 (trace weights)
  have hend : trace weights 0 = trace weights weights.length := by
    rw [trace_zero, trace_length, hsum]
    norm_num
  have hf : Continuous f :=
    AddCircle.liftIco_zero_continuous hend (continuous_trace weights).continuousOn
  exact ⟨fun z => f ((AddCircle.homeomorphCircle hlength).symm z),
    hf.comp (AddCircle.homeomorphCircle hlength).symm.continuous⟩

/-- Tietze-extend the balanced boundary trace over the polygon disk. -/
noncomputable def diskTrace (weights : List ℤ) (hne : weights ≠ [])
    (hsum : weights.sum = 0) : C(PolygonCell weights.length, ℝ) :=
  Classical.choose
    ((boundaryTrace weights hne hsum).exists_extension
      (circleInPolygon_isClosedEmbedding weights.length))

theorem diskTrace_circle (weights : List ℤ) (hne : weights ≠ [])
    (hsum : weights.sum = 0) (z : Circle) :
    diskTrace weights hne hsum (circleInPolygon weights.length z) =
      boundaryTrace weights hne hsum z := by
  have hspec := Classical.choose_spec
    ((boundaryTrace weights hne hsum).exists_extension
      (circleInPolygon_isClosedEmbedding weights.length))
  exact ContinuousMap.congr_fun hspec z

theorem circleInPolygon_homeomorphCircle_index_add
    (weights : List ℤ) (hne : weights ≠ [])
    (i : Fin weights.length) (t : unitInterval) :
    circleInPolygon weights.length
        (AddCircle.homeomorphCircle
          (by exact_mod_cast (List.length_pos_of_ne_nil hne).ne')
          (((i : ℝ) + (t : ℝ) : ℝ) :
            AddCircle (weights.length : ℝ))) =
      PolygonCell.side i t := by
  apply PolygonCell.ext
  change
    ((AddCircle.homeomorphCircle
      (by exact_mod_cast (List.length_pos_of_ne_nil hne).ne')
      ((((i : ℝ) + (t : ℝ)) : ℝ) :
        AddCircle (weights.length : ℝ))) : Circle) =
      (Circle.exp (PolygonCell.sideAngle i t) : ℂ)
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  apply congrArg (fun z : Circle => (z : ℂ))
  congr 1
  unfold PolygonCell.sideAngle
  ring

/-- The disk extension has the prescribed affine value on every marked side. -/
theorem diskTrace_side (weights : List ℤ) (hne : weights ≠ [])
    (hsum : weights.sum = 0) (i : Fin weights.length)
    (t : unitInterval) :
    diskTrace weights hne hsum (PolygonCell.side i t) =
      ((weights.take i).sum : ℝ) + (weights.get i : ℝ) * (t : ℝ) := by
  let _ : Fact (0 < (weights.length : ℝ)) :=
    ⟨by exact_mod_cast List.length_pos_of_ne_nil hne⟩
  rw [← circleInPolygon_homeomorphCircle_index_add weights hne i t,
    diskTrace_circle]
  change
    AddCircle.liftIco (weights.length : ℝ) 0 (trace weights)
        ((AddCircle.homeomorphCircle
          (by exact_mod_cast (List.length_pos_of_ne_nil hne).ne')).symm
          (AddCircle.homeomorphCircle
            (by exact_mod_cast (List.length_pos_of_ne_nil hne).ne')
            ((((i : ℝ) + (t : ℝ)) : ℝ) :
              AddCircle (weights.length : ℝ)))) = _
  rw [Homeomorph.symm_apply_apply]
  by_cases hlt : ((i : ℝ) + (t : ℝ)) < weights.length
  · rw [AddCircle.liftIco_zero_coe_apply]
    · exact trace_index_add weights i t
    · exact ⟨add_nonneg (Nat.cast_nonneg _) t.property.1, hlt⟩
  · have hle : ((i : ℝ) + (t : ℝ)) ≤ weights.length := by
      have hi : ((i : ℝ) + 1) ≤ weights.length := by
        exact_mod_cast i.isLt
      linarith [t.property.2]
    have hend : ((i : ℝ) + (t : ℝ)) = weights.length :=
      le_antisymm hle (le_of_not_gt hlt)
    have hrhs :
        ((weights.take i).sum : ℝ) +
            (weights.get i : ℝ) * (t : ℝ) = 0 := by
      rw [← trace_index_add weights i t, hend, trace_length, hsum]
      norm_num
    rw [hend, AddCircle.coe_period]
    have hpos : (0 : ℝ) < (weights.length : ℝ) := by
      exact_mod_cast List.length_pos_of_ne_nil hne
    change
      AddCircle.liftIco (weights.length : ℝ) 0 (trace weights)
          ((0 : ℝ) : AddCircle (weights.length : ℝ)) = _
    rw [AddCircle.liftIco_zero_coe_apply
      (p := (weights.length : ℝ)) (x := (0 : ℝ))
      ⟨le_rfl, hpos⟩, trace_zero, hrhs]

theorem addCircle_one_int_add (k : ℤ) (x : ℝ) :
    (((k : ℝ) + x : ℝ) : AddCircle (1 : ℝ)) =
      (x : AddCircle (1 : ℝ)) := by
  rw [AddCircle.coe_add]
  have hk : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [show (k : ℝ) = k • (1 : ℝ) by simp]
    rw [AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [hk, zero_add]

/-- The slope list attached to a signed boundary word. -/
def slopeList {Edge : Type} (word : List (SignedDart Edge))
    (weight : Edge → ℤ) : List ℤ :=
  word.map (dartWeight weight)

theorem slopeList_ne_nil {Edge : Type} {word : List (SignedDart Edge)}
    (weight : Edge → ℤ) (hne : word ≠ []) :
    slopeList word weight ≠ [] := by
  simp [slopeList, hne]

@[simp]
theorem slopeList_get {Edge : Type} (word : List (SignedDart Edge))
    (weight : Edge → ℤ) (i : Fin word.length) :
    (slopeList word weight).get
        (Fin.cast (by simp [slopeList]) i) =
      dartWeight weight (word.get i) := by
  unfold slopeList
  simp only [List.get_eq_getElem, List.getElem_map]
  congr 2

/-- The disk trace, reduced modulo one, on a one-face polygonal pre-realization. -/
noncomputable def preMap {Edge : Type} [Fintype Edge]
    (word : List (SignedDart Edge)) (weight : Edge → ℤ)
    (hne : word ≠ []) (hsum : (slopeList word weight).sum = 0) :
    C((oneFacePresentation Edge word).PolygonalPreRealization,
      AddCircle (1 : ℝ)) where
  toFun z :=
    (diskTrace (slopeList word weight) (slopeList_ne_nil weight hne) hsum
      (PolygonCell.castHomeomorph (by simp [slopeList]) z.2) :
      AddCircle (1 : ℝ))
  continuous_toFun := by
    apply continuous_sigma
    intro face
    cases face
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp
      ((diskTrace (slopeList word weight) (slopeList_ne_nil weight hne) hsum).continuous.comp
        (PolygonCell.castHomeomorph (by simp [slopeList])).continuous)

theorem preMap_side {Edge : Type} [Fintype Edge]
    (word : List (SignedDart Edge)) (weight : Edge → ℤ)
    (hne : word ≠ []) (hsum : (slopeList word weight).sum = 0)
    (i : Fin word.length) (t : unitInterval) :
    preMap word weight hne hsum
        ((oneFacePresentation Edge word).occurrenceSide
          (oneFaceOccurrence word i) |>.point t) =
      (((dartWeight weight (word.get i) : ℤ) : ℝ) * (t : ℝ) :
        AddCircle (1 : ℝ)) := by
  let i' : Fin (slopeList word weight).length :=
    Fin.cast (by simp [slopeList]) i
  change
    (diskTrace (slopeList word weight) (slopeList_ne_nil weight hne) hsum
        (PolygonCell.castHomeomorph (by simp [slopeList])
          (PolygonCell.side i t)) : AddCircle (1 : ℝ)) = _
  rw [PolygonCell.castHomeomorph_side]
  change
    (diskTrace (slopeList word weight) (slopeList_ne_nil weight hne) hsum
        (PolygonCell.side i' t) : AddCircle (1 : ℝ)) = _
  rw [diskTrace_side]
  rw [addCircle_one_int_add]
  congr 2
  exact_mod_cast slopeList_get word weight i

theorem preMap_generator {Edge : Type} [Fintype Edge]
    (word : List (SignedDart Edge))
    (valid : (oneFacePresentation Edge word).OccurrencePairingValid)
    (weight : Edge → ℤ) (hne : word ≠ [])
    (hsum : (slopeList word weight).sum = 0)
    {x y : (oneFacePresentation Edge word).PolygonalPreRealization}
    (hxy : PolygonGluing.Generator
      ((oneFacePresentation Edge word).polygonalIdentifications valid) x y) :
    preMap word weight hne hsum x = preMap word weight hne hsum y := by
  cases hxy with
  | glue identification hi t =>
      rw [oneFace_mem_polygonalIdentifications_iff word valid] at hi
      rcases hi with ⟨i, j, hsource, htarget, _hij,
        _hsourceBoundary, _htargetBoundary, hcompatible⟩
      rw [hsource, htarget]
      cases hdirection : identification.direction with
      | same =>
          simp only [hdirection] at hcompatible
          simp only [PolygonGluing.Identification.parameter, hdirection,
            PolygonGluing.ParameterDirection.homeomorph_same_apply]
          rw [preMap_side, preMap_side, hcompatible]
      | opposite =>
          simp only [hdirection] at hcompatible
          simp only [PolygonGluing.Identification.parameter, hdirection,
            PolygonGluing.ParameterDirection.homeomorph_opposite_apply]
          rw [preMap_side, preMap_side, hcompatible,
            show SignedDart.flipEquiv Edge (word.get i) =
                SignedDart.flip (word.get i) by rfl,
            dartWeight_flip]
          simp only [unitInterval.coe_symm_eq, Int.cast_neg]
          let d := dartWeight weight (word.get i)
          change
            (((d : ℝ) * (t : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
              ((-(d : ℝ) * (1 - (t : ℝ)) : ℝ) :
                AddCircle (1 : ℝ))
          rw [show -(d : ℝ) * (1 - (t : ℝ)) =
              ((-d : ℤ) : ℝ) + (d : ℝ) * (t : ℝ) by
            push_cast
            ring,
            addCircle_one_int_add]

theorem preMap_respects {Edge : Type} [Fintype Edge]
    (word : List (SignedDart Edge))
    (valid : (oneFacePresentation Edge word).OccurrencePairingValid)
    (weight : Edge → ℤ) (hne : word ≠ [])
    (hsum : (slopeList word weight).sum = 0)
    {x y : (oneFacePresentation Edge word).PolygonalPreRealization}
    (hxy : (oneFacePresentation Edge word).PolygonalGluingRel valid x y) :
    preMap word weight hne hsum x = preMap word weight hne hsum y := by
  change Relation.EqvGen
    (PolygonGluing.Generator
      ((oneFacePresentation Edge word).polygonalIdentifications valid)) x y at hxy
  induction hxy with
  | rel _ _ h => exact preMap_generator word valid weight hne hsum h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The balanced integral trace descends to the faithful polygonal quotient. -/
noncomputable def realizationMap {Edge : Type} [Fintype Edge]
    (word : List (SignedDart Edge))
    (valid : (oneFacePresentation Edge word).OccurrencePairingValid)
    (weight : Edge → ℤ) (hne : word ≠ [])
    (hsum : (slopeList word weight).sum = 0) :
    C((oneFacePresentation Edge word).PolygonalRealization valid,
      AddCircle (1 : ℝ)) where
  toFun := Quotient.lift (preMap word weight hne hsum)
    (fun _ _ h => preMap_respects word valid weight hne hsum h)
  continuous_toFun :=
    (preMap word weight hne hsum).continuous.quotient_lift
      (fun _ _ h => preMap_respects word valid weight hne hsum h)

@[simp]
theorem realizationMap_polygonalMk_side {Edge : Type} [Fintype Edge]
    (word : List (SignedDart Edge))
    (valid : (oneFacePresentation Edge word).OccurrencePairingValid)
    (weight : Edge → ℤ) (hne : word ≠ [])
    (hsum : (slopeList word weight).sum = 0)
    (i : Fin word.length) (t : unitInterval) :
    realizationMap word valid weight hne hsum
        ((oneFacePresentation Edge word).polygonalMk valid
          ((oneFacePresentation Edge word).occurrenceSide
            (oneFaceOccurrence word i) |>.point t)) =
      (((dartWeight weight (word.get i) : ℤ) : ℝ) * (t : ℝ) :
        AddCircle (1 : ℝ)) :=
  preMap_side word weight hne hsum i t

/-- A side occurrence whose integral weight is one detects a nontrivial fundamental-group
element whenever its endpoints agree in the polygonal quotient. -/
theorem not_subsingleton_fundamentalGroup_of_weight_one
    {Edge : Type} [Fintype Edge]
    (word : List (SignedDart Edge))
    (valid : (oneFacePresentation Edge word).OccurrencePairingValid)
    (weight : Edge → ℤ) (hne : word ≠ [])
    (hsum : (slopeList word weight).sum = 0)
    (i : Fin word.length)
    (hweight : dartWeight weight (word.get i) = 1)
    (hend :
      (oneFacePresentation Edge word).polygonalMk valid
          ((oneFacePresentation Edge word).occurrenceSide
            (oneFaceOccurrence word i) |>.point 0) =
        (oneFacePresentation Edge word).polygonalMk valid
          ((oneFacePresentation Edge word).occurrenceSide
            (oneFaceOccurrence word i) |>.point 1)) :
    ¬ Subsingleton
      (_root_.FundamentalGroup
        ((oneFacePresentation Edge word).PolygonalRealization valid)
        ((oneFacePresentation Edge word).polygonalMk valid
          ((oneFacePresentation Edge word).occurrenceSide
            (oneFaceOccurrence word i) |>.point 0))) := by
  let K := oneFacePresentation Edge word
  let q : K.PolygonalRealization valid :=
    K.polygonalMk valid (K.occurrenceSide (oneFaceOccurrence word i) |>.point 0)
  let loop : Path q q := {
    toFun := fun t =>
      K.polygonalMk valid
        (K.occurrenceSide (oneFaceOccurrence word i) |>.point t)
    continuous_toFun := by
      exact (K.continuous_polygonalMk valid).comp
        (continuous_sigmaMk.comp (PolygonCell.side i).continuous)
    source' := rfl
    target' := hend.symm }
  let f := realizationMap word valid weight hne hsum
  have hfbase : f q = 0 := by
    change
      realizationMap word valid weight hne hsum
          (K.polygonalMk valid
            (K.occurrenceSide (oneFaceOccurrence word i) |>.point 0)) = 0
    rw [realizationMap_polygonalMk_side, hweight]
    norm_num
  have hmap :
      _root_.FundamentalGroup.mapOfEq f hfbase
          (_root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop)) =
        _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          Submission.CompactSurfaceDiskAux.unitAddCircleLoop) := by
    rw [_root_.FundamentalGroup.mapOfEq_apply]
    apply congrArg CategoryTheory.End.of
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    change
      realizationMap word valid weight hne hsum
          (K.polygonalMk valid
            (K.occurrenceSide (oneFaceOccurrence word i) |>.point t)) =
        ((t : ℝ) : AddCircle (1 : ℝ))
    rw [realizationMap_polygonalMk_side, hweight]
    norm_num
  intro hsub
  have htrivial :
      _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop) =
        (1 : _root_.FundamentalGroup (K.PolygonalRealization valid) q) :=
    hsub.elim _ _
  have himage := congrArg
    (_root_.FundamentalGroup.mapOfEq f hfbase) htrivial
  rw [hmap, map_one] at himage
  exact Submission.CompactSurfaceDiskAux.unitAddCircleLoop_ne_one himage

end LeanEval.Topology.ClassificationOfSurfaces.WordCircleMap

namespace LeanEval.Topology.ClassificationOfSurfaces.NormalForm

open SurfaceCellComplex
open WordCircleMap

theorem polygonCell_side_one_eq_side_zero_of_succ
    {m : ℕ} (i j : Fin m) (hval : j.val = i.val + 1) :
    PolygonCell.side i 1 = PolygonCell.side j 0 := by
  apply PolygonCell.ext
  change (Circle.exp (PolygonCell.sideAngle i 1) : ℂ) =
    (Circle.exp (PolygonCell.sideAngle j 0) : ℂ)
  congr 1
  unfold PolygonCell.sideAngle
  simp only [hval]
  norm_num
  rfl

theorem oneFace_polygonalMk_side_one_eq_side_zero_of_succ
    {Edge : Type} [Fintype Edge] (word : List (SignedDart Edge))
    (valid : (oneFacePresentation Edge word).OccurrencePairingValid)
    (i j : Fin word.length) (hval : j.val = i.val + 1) :
    (oneFacePresentation Edge word).polygonalMk valid
        ((oneFacePresentation Edge word).occurrenceSide
          (oneFaceOccurrence word i) |>.point 1) =
      (oneFacePresentation Edge word).polygonalMk valid
        ((oneFacePresentation Edge word).occurrenceSide
          (oneFaceOccurrence word j) |>.point 0) := by
  apply congrArg ((oneFacePresentation Edge word).polygonalMk valid)
  change (⟨PUnit.unit, PolygonCell.side i 1⟩ :
      PolygonGluing.PreRealization PUnit (fun _ => word.length)) =
    ⟨PUnit.unit, PolygonCell.side j 0⟩
  congr 1
  exact polygonCell_side_one_eq_side_zero_of_succ i j hval

def orientableHandleWeight {p n : ℕ} : OrientableEdge p n → ℤ
  | .a _ => 1
  | .b _ => 0
  | .c _ => 0
  | .h _ => 0

theorem orientableHandleWeight_sum (p n : ℕ) :
    (slopeList (orientableBoundaryWord p n)
      orientableHandleWeight).sum = 0 := by
  simp [slopeList, orientableBoundaryWord, orientableHandleBlock,
    orientableBoundaryBlock, dartWeight, orientableHandleWeight,
    List.sum_flatten, List.sum_ofFn]

def orientableTwoBoundaryWeight {n : ℕ} : OrientableEdge 0 n → ℤ
  | .a i => Fin.elim0 i
  | .b i => Fin.elim0 i
  | .c _ => 0
  | .h j => if j.val = 0 then 1 else if j.val = 1 then -1 else 0

theorem orientableTwoBoundaryWeight_sum {n : ℕ} (hn : 2 ≤ n) :
    (slopeList (orientableBoundaryWord 0 n)
      orientableTwoBoundaryWeight).sum = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp [slopeList, orientableBoundaryWord, orientableHandleBlock,
    orientableBoundaryBlock, dartWeight, orientableTwoBoundaryWeight,
    List.sum_flatten, List.sum_ofFn]
  let z : Fin (2 + k) := ⟨0, by omega⟩
  let o : Fin (2 + k) := ⟨1, by omega⟩
  have hfun :
      (fun x : Fin (2 + k) =>
        if x = 0 then (1 : ℤ) else if x.val = 1 then -1 else 0) =
      (fun x => (if x = z then 1 else 0) + (if x = o then -1 else 0)) := by
    funext x
    by_cases hxz : x = z
    · subst x
      simp [z, o]
    by_cases hxo : x = o
    · subst x
      simp [z, o]
    have hx0 : x.val ≠ 0 := by
      intro hx
      apply hxz
      exact Fin.ext (by simpa [z] using hx)
    have hx1 : x.val ≠ 1 := by
      intro hx
      apply hxo
      exact Fin.ext (by simpa [o] using hx)
    simp [z, o, hxo, hx0, hx1, Fin.ext_iff]
  rw [hfun, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ z (fun _ => (1 : ℤ)),
    Finset.sum_ite_eq' Finset.univ o (fun _ => (-1 : ℤ))]
  simp

def nonOrientableBoundaryWeight {p n : ℕ} : NonOrientableEdge p n → ℤ
  | .a i => if i.val = 0 then 1 else 0
  | .c _ => 0
  | .h j => if j.val = 0 then -2 else 0

theorem nonOrientableBoundaryWeight_sum {p n : ℕ}
    (hp : 0 < p) (hn : 0 < n) :
    (slopeList (nonOrientableBoundaryWord p n)
      nonOrientableBoundaryWeight).sum = 0 := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [slopeList, nonOrientableBoundaryWord, nonOrientableCrosscapBlock,
    nonOrientableBoundaryBlock, dartWeight, nonOrientableBoundaryWeight,
    List.sum_flatten, List.sum_ofFn]

theorem orientableHandle_endpoints_eq {p n : ℕ}
    (hvalid : 1 ≤ p ∨ 1 ≤ n) (i : Fin p) :
    let valid := orientableCellComplex_occurrencePairingValid hvalid
    (orientableCellComplex p n).polygonalMk valid
        ((orientableCellComplex p n).occurrenceSide
          (oneFaceOccurrence (orientableBoundaryWord p n)
            (orientableHandlePosition p n i 0)) |>.point 0) =
      (orientableCellComplex p n).polygonalMk valid
        ((orientableCellComplex p n).occurrenceSide
          (oneFaceOccurrence (orientableBoundaryWord p n)
            (orientableHandlePosition p n i 0)) |>.point 1) := by
  dsimp only
  let valid := orientableCellComplex_occurrencePairingValid hvalid
  have hA0 := PolygonGluing.mk_source_eq_mk_target
    (orientableHandleAIdentification (n := n) i)
    (orientableHandleAIdentification_mem hvalid i) (0 : unitInterval)
  have hA1 := PolygonGluing.mk_source_eq_mk_target
    (orientableHandleAIdentification (n := n) i)
    (orientableHandleAIdentification_mem hvalid i) (1 : unitInterval)
  have hB1 := PolygonGluing.mk_source_eq_mk_target
    (orientableHandleBIdentification (n := n) i)
    (orientableHandleBIdentification_mem hvalid i) (1 : unitInterval)
  have hsymm0 : unitInterval.symmHomeomorph (0 : unitInterval) = 1 :=
    unitInterval.symm_zero
  have hsymm1 : unitInterval.symmHomeomorph (1 : unitInterval) = 0 :=
    unitInterval.symm_one
  simp only [orientableHandleAIdentification,
    orientableHandleBIdentification,
    PolygonGluing.Identification.parameter_oppositeDirection] at hA0 hA1 hB1
  rw [hsymm0] at hA0
  rw [hsymm1] at hA1 hB1
  have h23 := oneFace_polygonalMk_side_one_eq_side_zero_of_succ
    (orientableBoundaryWord p n) valid
    (orientableHandlePosition p n i 2)
    (orientableHandlePosition p n i 3) (by
      simp only [orientableHandlePosition_val]
      omega)
  have h12 := oneFace_polygonalMk_side_one_eq_side_zero_of_succ
    (orientableBoundaryWord p n) valid
    (orientableHandlePosition p n i 1)
    (orientableHandlePosition p n i 2) (by
      simp only [orientableHandlePosition_val]
      omega)
  calc
    _ = (orientableCellComplex p n).polygonalMk valid
        ((orientableCellComplex p n).occurrenceSide
          (oneFaceOccurrence (orientableBoundaryWord p n)
            (orientableHandlePosition p n i 2)) |>.point 1) := by
      exact hA0
    _ = (orientableCellComplex p n).polygonalMk valid
        ((orientableCellComplex p n).occurrenceSide
          (oneFaceOccurrence (orientableBoundaryWord p n)
            (orientableHandlePosition p n i 3)) |>.point 0) := h23
    _ = (orientableCellComplex p n).polygonalMk valid
        ((orientableCellComplex p n).occurrenceSide
          (oneFaceOccurrence (orientableBoundaryWord p n)
            (orientableHandlePosition p n i 1)) |>.point 1) := by
      exact hB1.symm
    _ = (orientableCellComplex p n).polygonalMk valid
        ((orientableCellComplex p n).occurrenceSide
          (oneFaceOccurrence (orientableBoundaryWord p n)
            (orientableHandlePosition p n i 2)) |>.point 0) := h12
    _ = _ := by
      exact hA1.symm

theorem orientableBoundary_endpoints_eq {p n : ℕ}
    (hvalid : 1 ≤ p ∨ 1 ≤ n) (j : Fin n) :
    let valid := orientableCellComplex_occurrencePairingValid hvalid
    (orientableCellComplex p n).polygonalMk valid
        ((orientableCellComplex p n).occurrenceSide
          (oneFaceOccurrence (orientableBoundaryWord p n)
            (orientableBoundaryPosition p n j 1)) |>.point 0) =
      (orientableCellComplex p n).polygonalMk valid
        ((orientableCellComplex p n).occurrenceSide
          (oneFaceOccurrence (orientableBoundaryWord p n)
            (orientableBoundaryPosition p n j 1)) |>.point 1) := by
  dsimp only
  let valid := orientableCellComplex_occurrencePairingValid hvalid
  have hC1 := PolygonGluing.mk_source_eq_mk_target
    (orientableBoundaryIdentification (p := p) j)
    (orientableBoundaryIdentification_mem hvalid j) (1 : unitInterval)
  have hsymm1 : unitInterval.symmHomeomorph (1 : unitInterval) = 0 :=
    unitInterval.symm_one
  simp only [orientableBoundaryIdentification,
    PolygonGluing.Identification.parameter_oppositeDirection] at hC1
  rw [hsymm1] at hC1
  have h01 := oneFace_polygonalMk_side_one_eq_side_zero_of_succ
    (orientableBoundaryWord p n) valid
    (orientableBoundaryPosition p n j 0)
    (orientableBoundaryPosition p n j 1) (by
      simp only [orientableBoundaryPosition_val]
      omega)
  have h12 := oneFace_polygonalMk_side_one_eq_side_zero_of_succ
    (orientableBoundaryWord p n) valid
    (orientableBoundaryPosition p n j 1)
    (orientableBoundaryPosition p n j 2) (by
      simp only [orientableBoundaryPosition_val]
      omega)
  calc
    _ = (orientableCellComplex p n).polygonalMk valid
        ((orientableCellComplex p n).occurrenceSide
          (oneFaceOccurrence (orientableBoundaryWord p n)
            (orientableBoundaryPosition p n j 0)) |>.point 1) := h01.symm
    _ = (orientableCellComplex p n).polygonalMk valid
        ((orientableCellComplex p n).occurrenceSide
          (oneFaceOccurrence (orientableBoundaryWord p n)
            (orientableBoundaryPosition p n j 2)) |>.point 0) := by
      exact hC1
    _ = _ := h12.symm

theorem nonOrientableCrosscap_endpoints_eq {p n : ℕ}
    (hp : 1 ≤ p) (i : Fin p) :
    let valid := nonOrientableCellComplex_occurrencePairingValid (n := n) hp
    (nonOrientableCellComplex p n).polygonalMk valid
        ((nonOrientableCellComplex p n).occurrenceSide
          (oneFaceOccurrence (nonOrientableBoundaryWord p n)
            (nonOrientableCrosscapPosition p n i 0)) |>.point 0) =
      (nonOrientableCellComplex p n).polygonalMk valid
        ((nonOrientableCellComplex p n).occurrenceSide
          (oneFaceOccurrence (nonOrientableBoundaryWord p n)
            (nonOrientableCrosscapPosition p n i 0)) |>.point 1) := by
  dsimp only
  let valid := nonOrientableCellComplex_occurrencePairingValid (n := n) hp
  have hA0 := PolygonGluing.mk_source_eq_mk_target
    (nonOrientableCrosscapIdentification (n := n) i)
    (nonOrientableCrosscapIdentification_mem hp i) (0 : unitInterval)
  have h01 := oneFace_polygonalMk_side_one_eq_side_zero_of_succ
    (nonOrientableBoundaryWord p n) valid
    (nonOrientableCrosscapPosition p n i 0)
    (nonOrientableCrosscapPosition p n i 1) (by
      simp only [nonOrientableCrosscapPosition_val]
      omega)
  have hA0' := hA0
  simp only [nonOrientableCrosscapIdentification,
    PolygonGluing.Identification.parameter_sameDirection] at hA0'
  exact hA0'.trans h01.symm

/-- A positive-genus orientable normal form has a detected nontrivial loop. -/
theorem orientable_exists_not_subsingleton_of_genus_pos {p n : ℕ}
    (hvalid : 1 ≤ p ∨ 1 ≤ n) (hp : 0 < p) :
    ∃ q : (orientableCellComplex p n).PolygonalRealization
        (orientableCellComplex_occurrencePairingValid hvalid),
      ¬ Subsingleton (_root_.FundamentalGroup
        ((orientableCellComplex p n).PolygonalRealization
          (orientableCellComplex_occurrencePairingValid hvalid)) q) := by
  let i : Fin p := ⟨0, hp⟩
  let valid := orientableCellComplex_occurrencePairingValid hvalid
  let q := (orientableCellComplex p n).polygonalMk valid
    ((orientableCellComplex p n).occurrenceSide
      (oneFaceOccurrence (orientableBoundaryWord p n)
        (orientableHandlePosition p n i 0)) |>.point 0)
  refine ⟨q, ?_⟩
  exact not_subsingleton_fundamentalGroup_of_weight_one
    (orientableBoundaryWord p n) valid orientableHandleWeight
    (orientableBoundaryWord_ne_nil hvalid)
    (orientableHandleWeight_sum p n)
    (orientableHandlePosition p n i 0)
    (by
      rw [orientableBoundaryWord_get_handle_a_pos]
      rfl)
    (orientableHandle_endpoints_eq hvalid i)

/-- An orientable genus-zero normal form with at least two boundary components has a detected
nontrivial loop. -/
theorem orientable_zero_genus_exists_not_subsingleton_of_two_le_boundary
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ q : (orientableCellComplex 0 n).PolygonalRealization
        (orientableCellComplex_occurrencePairingValid (Or.inr (by omega))),
      ¬ Subsingleton (_root_.FundamentalGroup
        ((orientableCellComplex 0 n).PolygonalRealization
          (orientableCellComplex_occurrencePairingValid (Or.inr (by omega)))) q) := by
  have hnpos : 0 < n := by omega
  let j : Fin n := ⟨0, hnpos⟩
  have hvalid : 1 ≤ (0 : ℕ) ∨ 1 ≤ n := Or.inr (by omega)
  let valid := orientableCellComplex_occurrencePairingValid hvalid
  let q := (orientableCellComplex 0 n).polygonalMk valid
    ((orientableCellComplex 0 n).occurrenceSide
      (oneFaceOccurrence (orientableBoundaryWord 0 n)
        (orientableBoundaryPosition 0 n j 1)) |>.point 0)
  refine ⟨q, ?_⟩
  exact not_subsingleton_fundamentalGroup_of_weight_one
    (orientableBoundaryWord 0 n) valid orientableTwoBoundaryWeight
    (orientableBoundaryWord_ne_nil hvalid)
    (orientableTwoBoundaryWeight_sum hn)
    (orientableBoundaryPosition 0 n j 1)
    (by
      rw [orientableBoundaryWord_get_boundary_h_pos]
      simp [dartWeight, orientableTwoBoundaryWeight, j])
    (orientableBoundary_endpoints_eq hvalid j)

/-- A nonorientable normal form with nonempty boundary has a detected nontrivial loop. -/
theorem nonOrientable_exists_not_subsingleton_of_boundary_pos {p n : ℕ}
    (hp : 0 < p) (hn : 0 < n) :
    ∃ q : (nonOrientableCellComplex p n).PolygonalRealization
        (nonOrientableCellComplex_occurrencePairingValid (by omega)),
      ¬ Subsingleton (_root_.FundamentalGroup
        ((nonOrientableCellComplex p n).PolygonalRealization
          (nonOrientableCellComplex_occurrencePairingValid (by omega))) q) := by
  let i : Fin p := ⟨0, hp⟩
  have hvalid : 1 ≤ p := by omega
  let valid := nonOrientableCellComplex_occurrencePairingValid (n := n) hvalid
  let q := (nonOrientableCellComplex p n).polygonalMk valid
    ((nonOrientableCellComplex p n).occurrenceSide
      (oneFaceOccurrence (nonOrientableBoundaryWord p n)
        (nonOrientableCrosscapPosition p n i 0)) |>.point 0)
  refine ⟨q, ?_⟩
  exact not_subsingleton_fundamentalGroup_of_weight_one
    (nonOrientableBoundaryWord p n) valid nonOrientableBoundaryWeight
    (nonOrientableBoundaryWord_ne_nil hvalid)
    (nonOrientableBoundaryWeight_sum hp hn)
    (nonOrientableCrosscapPosition p n i 0)
    (by
      rw [nonOrientableBoundaryWord_get_crosscap_a_first]
      simp [dartWeight, nonOrientableBoundaryWeight, i])
    (nonOrientableCrosscap_endpoints_eq hvalid i)

end LeanEval.Topology.ClassificationOfSurfaces.NormalForm

namespace LeanEval.Topology.ClassificationOfSurfaces.DiskEndpoint

open SurfaceCellComplex
open FiniteCyclicPresentation

/-- A one-dart typed presentation has no polygonal side identifications. -/
theorem singleton_polygonalIdentifications_eq_empty
    {Edge : Type} [Fintype Edge] (d : SignedDart Edge)
    (valid : (oneFacePresentation Edge [d]).OccurrencePairingValid) :
    (oneFacePresentation Edge [d]).polygonalIdentifications valid = ∅ := by
  ext identification
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  rw [oneFace_mem_polygonalIdentifications_iff] at h
  rcases h with ⟨i, j, _hsource, _htarget, hij, _⟩
  apply hij
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at hi hj
  omega

/-- The unique-dart one-face cell complex has valid occurrence pairing data. -/
theorem singletonOccurrencePairingValid (d : SignedDart (Fin 1)) :
    (oneFacePresentation (Fin 1) [d]).OccurrencePairingValid := by
  apply oneFacePresentation_occurrencePairingValid
  · simp
  · intro e
    have he : e = 0 := Subsingleton.elim _ _
    subst e
    cases d with
    | pos a =>
        have ha : a = 0 := Subsingleton.elim _ _
        subst a
        simp [wordEdgeOccurrences, SignedDart.edgeName]
    | neg a =>
        have ha : a = 0 := Subsingleton.elim _ _
        subst a
        simp [wordEdgeOccurrences, SignedDart.edgeName]

/-- A typed one-dart polygonal realization is just its polygon, hence a closed disk. -/
noncomputable def typedSingletonRealizationHomeomorph
    (d : SignedDart (Fin 1)) :
    (oneFacePresentation (Fin 1) [d]).PolygonalRealization
        (singletonOccurrencePairingValid d) ≃ₜ
      Metric.closedBall (0 : ℂ) 1 := by
  let hids := singleton_polygonalIdentifications_eq_empty d
    (singletonOccurrencePairingValid d)
  let eQuot :
      Quotient (PolygonGluing.setoid
        ((oneFacePresentation (Fin 1) [d]).polygonalIdentifications
          (singletonOccurrencePairingValid d))) ≃ₜ
        Quotient (⊥ : Setoid
          (oneFacePresentation (Fin 1) [d]).PolygonalPreRealization) :=
    Homeomorph.Quotient.congrRight (by
      rw [hids, PolygonGluing.setoid_empty]
      simp)
  exact eQuot.trans (Homeomorph.quotientBot.trans
    (oneFacePolygonalPreRealizationHomeomorph [d]))

/-- The finite-cyclic one-dart realization is a closed disk. -/
noncomputable def finiteSingletonRealizationHomeomorph
    (d : SignedDart (Fin 1))
    (valid : (FiniteCyclicPresentation.Dyck.oneFace [d]).IsSurfaceValid) :
    (FiniteCyclicPresentation.Dyck.oneFace [d]).PolygonalRealization valid ≃ₜ
      Metric.closedBall (0 : ℂ) 1 := by
  let iso := FiniteCyclicPresentation.WordReduction.oneFaceSignedIsoToOfOneFaceWord
    [d] [d] (Equiv.refl (Fin 1)) (by
      simp)
  let validTyped := singletonOccurrencePairingValid d
  let validFinite : (FiniteCyclicPresentation.ofOneFaceWord [d]).IsSurfaceValid :=
    iso.isSurfaceValid valid
  exact (iso.realizationHomeomorph valid validFinite).trans
    ((FiniteCyclicPresentation.ofOneFaceWordRealizationHomeomorph
      [d] validFinite validTyped).trans
      (typedSingletonRealizationHomeomorph d))

theorem lowerTail_positive_singleton_of_ne
    (c h : Fin 2) (hch : c ≠ h) :
    FiniteCyclicPresentation.Cancellation.lowerTail c [.pos h] =
      [.pos (0 : Fin 1)] := by
  have hselected :
      FiniteCyclicPresentation.Cancellation.moveToLast c c =
        Fin.last 1 := by
    simp [FiniteCyclicPresentation.Cancellation.moveToLast]
  have hnotLast :
      FiniteCyclicPresentation.Cancellation.moveToLast c h ≠
        Fin.last 1 := by
    intro hlast
    apply hch
    apply (FiniteCyclicPresentation.Cancellation.moveToLast c).injective
    rw [hlast, hselected]
  have hcast :
      FiniteCyclicPresentation.Cancellation.moveToLast c h =
        (0 : Fin 1).castSucc := by
    let q := FiniteCyclicPresentation.Cancellation.moveToLast c h
    have hle : q.val ≤ 1 := Nat.le_of_lt_succ q.isLt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hzero | hone
    · exact Fin.ext hzero
    · exact (hnotLast (Fin.ext (by simpa [q] using hone))).elim
  have hcontract :
      FiniteCyclicPresentation.P1.contractDart
          (.pos (FiniteCyclicPresentation.Cancellation.moveToLast c h)) =
        some (.pos (0 : Fin 1)) := by
    rw [hcast]
    exact FiniteCyclicPresentation.P1.contractDart_pos_castSucc 0
  simp [FiniteCyclicPresentation.Cancellation.lowerTail,
    FiniteCyclicPresentation.Cancellation.renamedTail, hcontract,
    FiniteCyclicPresentation.P1.contractWord]

/-- The orientable genus-zero normal form with one boundary component is a closed disk. -/
noncomputable def orientableZeroOneRealizationHomeomorph :
    (NormalForm.canonicalPresentation (.orientable 0 1)).PolygonalRealization
        (NormalForm.canonicalPresentation_isSurfaceValid (.orientable 0 1)
          (Or.inr (by omega))) ≃ₜ
      Metric.closedBall (0 : ℂ) 1 := by
  let Edge := NormalForm.OrientableEdge 0 1
  have hcard : Fintype.card Edge = 2 := by
    decide
  let enum : Edge ≃ Fin 2 :=
    (Fintype.equivFin Edge).trans (finCongr hcard)
  let c : Fin 2 := enum (.c 0)
  let h : Fin 2 := enum (.h 0)
  have hch : c ≠ h := by
    intro hEq
    have := enum.injective hEq
    cases this
  let word : List (SignedDart (Fin 2)) := [.pos c, .pos h, .neg c]
  have hword :
      (word.map (SignedDart.mapEquiv enum.symm)) =
        NormalForm.orientableBoundaryWord 0 1 := by
    simp [word, c, h, NormalForm.orientableBoundaryWord,
      NormalForm.orientableBoundaryBlock]
  let iso := FiniteCyclicPresentation.WordReduction.oneFaceSignedIsoToOfOneFaceWord
    word (NormalForm.orientableBoundaryWord 0 1) enum.symm
      (hword ▸ List.IsRotated.refl
        (NormalForm.orientableBoundaryWord 0 1))
  let validCanonical :=
    NormalForm.canonicalPresentation_isSurfaceValid (.orientable 0 1)
      (Or.inr (by omega))
  let validSource : (FiniteCyclicPresentation.Dyck.oneFace word).IsSurfaceValid :=
    iso.symm.isSurfaceValid validCanonical
  have hrotated :
      word.IsRotated ([.neg c, .pos c] ++ [.pos h]) := by
    change [SignedDart.pos c, .pos h, .neg c].IsRotated
      [.neg c, .pos c, .pos h]
    simpa only [List.cons_append, List.singleton_append, List.nil_append] using
      (List.IsRotated.cons_append_singleton
        (a := SignedDart.neg c) (l := [.pos c, .pos h])).symm
  have hcTail : c ∉ ([.pos h] : List (SignedDart (Fin 2))).map edgeOfDart := by
    simp [hch]
  have hlower :
      FiniteCyclicPresentation.Cancellation.lowerTail c [.pos h] =
        [.pos (0 : Fin 1)] :=
    lowerTail_positive_singleton_of_ne c h hch
  have hlowerNe :
      FiniteCyclicPresentation.Cancellation.lowerTail c [.pos h] ≠ [] := by
    rw [hlower]
    simp
  let equivalent :=
    FiniteCyclicPresentation.Cancellation.negativeNormalizationEquivalentOfIsRotated
      word c [.pos h] hrotated hcTail hlowerNe validSource
  let eCancel := Classical.choice equivalent.polygonallyEquivalent
  have htargetValid :
      (FiniteCyclicPresentation.Cancellation.target
        (FiniteCyclicPresentation.Cancellation.lowerTail c [.pos h])).IsSurfaceValid :=
    FiniteCyclicPresentation.Cancellation.target_isSurfaceValid
      _ hlowerNe
      ((FiniteCyclicPresentation.Cancellation.namedSourceSignedIso c [.pos h]
        hcTail).isSurfaceValid
        ((FiniteCyclicPresentation.Cancellation.negativeNamedSourceSignedIso c [.pos h]
          hcTail).isSurfaceValid
          ((FiniteCyclicPresentation.Dyck.oneFaceSignedIsoOfIsRotated hrotated).isSurfaceValid
            validSource)))
  have eTarget :
      (FiniteCyclicPresentation.Cancellation.target
          (FiniteCyclicPresentation.Cancellation.lowerTail c [.pos h])).PolygonalRealization
          htargetValid ≃ₜ Metric.closedBall (0 : ℂ) 1 := by
    let validSingleton :
        (FiniteCyclicPresentation.Cancellation.target
          [.pos (0 : Fin 1)]).IsSurfaceValid :=
      hlower ▸ htargetValid
    let sourceNode : FiniteCyclicPresentation.ValidPresentation :=
      ⟨FiniteCyclicPresentation.Cancellation.target
        (FiniteCyclicPresentation.Cancellation.lowerTail c [.pos h]),
        htargetValid⟩
    let singletonNode : FiniteCyclicPresentation.ValidPresentation :=
      ⟨FiniteCyclicPresentation.Cancellation.target [.pos (0 : Fin 1)],
        validSingleton⟩
    have hnode : sourceNode = singletonNode := by
      apply FiniteCyclicPresentation.ValidPresentation.ext
      exact congrArg FiniteCyclicPresentation.Cancellation.target hlower
    let diskType (V : FiniteCyclicPresentation.ValidPresentation) : Type :=
      V.presentation.PolygonalRealization V.valid ≃ₜ
        Metric.closedBall (0 : ℂ) 1
    have hsingleton : diskType singletonNode :=
      finiteSingletonRealizationHomeomorph (.pos 0) validSingleton
    have hsource : diskType sourceNode := hnode.symm ▸ hsingleton
    exact hsource
  exact (iso.realizationHomeomorph validSource validCanonical).symm.trans
    (eCancel.trans eTarget)

end LeanEval.Topology.ClassificationOfSurfaces.DiskEndpoint

namespace LeanEval.Topology.ClassificationOfSurfaces

/-- Nontriviality of a fundamental group transports backward through a homeomorphism. -/
theorem exists_not_subsingleton_fundamentalGroup_homeomorph_source
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B)
    (hB : ∃ y : B, ¬ Subsingleton (_root_.FundamentalGroup B y)) :
    ∃ x : A, ¬ Subsingleton (_root_.FundamentalGroup A x) := by
  obtain ⟨y, hy⟩ := hB
  let x : A := e.symm y
  let φ := Submission.FundamentalGroup.homeomorphMulEquiv e x
  refine ⟨x, ?_⟩
  intro hA
  have hB' : Subsingleton (_root_.FundamentalGroup B (e x)) :=
    ⟨fun a b => φ.symm.injective (hA.elim (φ.symm a) (φ.symm b))⟩
  have : Subsingleton (_root_.FundamentalGroup B y) := by
    simpa [x] using hB'
  exact hy this

/-- A space homeomorphic to a path-connected space with trivial fundamental group cannot have a
nontrivial fundamental group at any basepoint. -/
theorem not_exists_not_subsingleton_fundamentalGroup_of_homeomorph
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [PathConnectedSpace B] (e : A ≃ₜ B) (x : B)
    [Subsingleton (_root_.FundamentalGroup B x)] :
    ¬ ∃ q : A, ¬ Subsingleton (_root_.FundamentalGroup A q) := by
  rintro ⟨q, hq⟩
  let baseChange :=
    _root_.FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x (e q)
  have hBq : Subsingleton (_root_.FundamentalGroup B (e q)) :=
    ⟨fun a b => baseChange.symm.injective
      (Subsingleton.elim (baseChange.symm a) (baseChange.symm b))⟩
  let induced := Submission.FundamentalGroup.homeomorphMulEquiv e q
  have hAq : Subsingleton (_root_.FundamentalGroup A q) :=
    ⟨fun a b => induced.injective (hBq.elim (induced a) (induced b))⟩
  exact hq hAq

namespace NormalForm

/-- A positive-genus canonical orientable finite-cyclic realization has nontrivial fundamental
group at some basepoint. -/
theorem canonicalOrientable_exists_not_subsingleton_of_genus_pos
    {p n : ℕ} (hvalid : 1 ≤ p ∨ 1 ≤ n) (hp : 0 < p) :
    ∃ q : (canonicalPresentation (.orientable p n)).PolygonalRealization
        (canonicalPresentation_isSurfaceValid (.orientable p n) hvalid),
      ¬ Subsingleton (_root_.FundamentalGroup
        ((canonicalPresentation (.orientable p n)).PolygonalRealization
          (canonicalPresentation_isSurfaceValid (.orientable p n) hvalid)) q) := by
  let e := FiniteCyclicPresentation.ofOneFaceWordRealizationHomeomorph
    (orientableBoundaryWord p n)
    (canonicalPresentation_isSurfaceValid (.orientable p n) hvalid)
    (orientableCellComplex_occurrencePairingValid hvalid)
  exact exists_not_subsingleton_fundamentalGroup_homeomorph_source e
    (orientable_exists_not_subsingleton_of_genus_pos hvalid hp)

/-- A canonical orientable genus-zero realization with at least two boundary components has
nontrivial fundamental group at some basepoint. -/
theorem canonicalOrientable_zero_genus_exists_not_subsingleton_of_two_le_boundary
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ q : (canonicalPresentation (.orientable 0 n)).PolygonalRealization
        (canonicalPresentation_isSurfaceValid (.orientable 0 n) (Or.inr (by omega))),
      ¬ Subsingleton (_root_.FundamentalGroup
        ((canonicalPresentation (.orientable 0 n)).PolygonalRealization
          (canonicalPresentation_isSurfaceValid (.orientable 0 n)
            (Or.inr (by omega)))) q) := by
  have hvalid : 1 ≤ (0 : ℕ) ∨ 1 ≤ n := Or.inr (by omega)
  let e := FiniteCyclicPresentation.ofOneFaceWordRealizationHomeomorph
    (orientableBoundaryWord 0 n)
    (canonicalPresentation_isSurfaceValid (.orientable 0 n) hvalid)
    (orientableCellComplex_occurrencePairingValid hvalid)
  exact exists_not_subsingleton_fundamentalGroup_homeomorph_source e
    (orientable_zero_genus_exists_not_subsingleton_of_two_le_boundary hn)

/-- A canonical nonorientable realization with boundary has nontrivial fundamental group at some
basepoint. -/
theorem canonicalNonOrientable_exists_not_subsingleton_of_boundary_pos
    {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    ∃ q : (canonicalPresentation (.nonOrientable p n)).PolygonalRealization
        (canonicalPresentation_isSurfaceValid (.nonOrientable p n)
          (Nat.one_le_iff_ne_zero.mpr hp.ne')),
      ¬ Subsingleton (_root_.FundamentalGroup
        ((canonicalPresentation (.nonOrientable p n)).PolygonalRealization
          (canonicalPresentation_isSurfaceValid (.nonOrientable p n)
            (Nat.one_le_iff_ne_zero.mpr hp.ne'))) q) := by
  have hvalid : 1 ≤ p := by omega
  let e := FiniteCyclicPresentation.ofOneFaceWordRealizationHomeomorph
    (nonOrientableBoundaryWord p n)
    (canonicalPresentation_isSurfaceValid (.nonOrientable p n) hvalid)
    (nonOrientableCellComplex_occurrencePairingValid hvalid)
  exact exists_not_subsingleton_fundamentalGroup_homeomorph_source e
    (nonOrientable_exists_not_subsingleton_of_boundary_pos hp hn)

/-- Among admissible canonical surface realizations with boundary, only the orientable
genus-zero one-boundary normal form can map to a path-connected space with trivial fundamental
group; its explicit cancellation realization supplies the disk homeomorphism. -/
theorem disk_of_canonical_homeomorph_of_boundary_of_subsingleton
    {S : Type*} [TopologicalSpace S] [PathConnectedSpace S]
    (N : NormalForm) (hN : N.IsEvalAdmissible)
    (hboundary : FiniteCyclicPresentation.HasBoundary N.canonicalPresentation)
    (e : N.canonicalPresentation.PolygonalRealization
        (N.canonicalPresentation_isSurfaceValid hN) ≃ₜ S)
    (x : S) [Subsingleton (_root_.FundamentalGroup S x)] :
    Nonempty (S ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  cases N with
  | sphere =>
      exfalso
      rw [canonicalPresentation_sphere] at hboundary
      rcases hboundary with ⟨a, ha⟩
      unfold FiniteCyclicPresentation.IsBoundaryEdge at ha
      rw [FiniteCyclicPresentation.twoMonogonSphere_edgeMultiplicity] at ha
      omega
  | orientable p n =>
      have hn : 0 < n :=
        (canonicalOrientable_hasBoundary_iff p n).mp hboundary
      have hpzero : p = 0 := by
        by_contra hpne
        have hp : 0 < p := Nat.pos_of_ne_zero hpne
        exact (not_exists_not_subsingleton_fundamentalGroup_of_homeomorph e x
          (canonicalOrientable_exists_not_subsingleton_of_genus_pos hN hp)).elim
      subst p
      have hnOne : n = 1 := by
        by_contra hnne
        have hntwo : 2 ≤ n := by omega
        exact (not_exists_not_subsingleton_fundamentalGroup_of_homeomorph e x
          (canonicalOrientable_zero_genus_exists_not_subsingleton_of_two_le_boundary
            hntwo)).elim
      subst n
      exact ⟨e.symm.trans
        DiskEndpoint.orientableZeroOneRealizationHomeomorph⟩
  | nonOrientable p n =>
      have hone : 1 ≤ p := hN
      have hp : 0 < p := Nat.zero_lt_of_lt hone
      have hn : 0 < n :=
        (canonicalNonOrientable_hasBoundary_iff p n).mp hboundary
      exact (not_exists_not_subsingleton_fundamentalGroup_of_homeomorph e x
        (canonicalNonOrientable_exists_not_subsingleton_of_boundary_pos hp hn)).elim

end NormalForm
end LeanEval.Topology.ClassificationOfSurfaces

namespace Submission.AmbientC1CompactSurface

open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.FiniteCyclicPresentation
open LeanEval.Topology.ClassificationOfSurfaces.TriangleFamily

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace ℂ X] [IsManifold LeanEval.Geometry.mℂ 1 X]

/-- The geometric triangulation underlying the boundary-regular compact-surface triangulation
satisfies the incidence hypotheses required by finite-cyclic normalization. -/
theorem boundaryRegularGeometricTriangulation_surfaceIncidence
    (K : AmbientC1CompactSurface X)
    (hfrontier : (frontier K.carrier).Nonempty) :
    let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
      K.chartedSpaceCarrierC1
    K.boundaryRegularGeometricTriangulation.SurfaceIncidence := by
  dsimp only
  let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
    K.chartedSpaceCarrierC1
  let D := K.boundaryRegularTriangulation
  let T := K.boundaryRegularGeometricTriangulation
  obtain ⟨t, ht, _e, _heSubset, _heCard, _heUnique⟩ :=
    K.exists_boundary_root_edge hfrontier
  exact {
    faces_nonempty := ⟨t, ht⟩
    edge_valence_le_two := D.edge_valence_le_two
    dual_connected := D.dual_connected }

/-- A compact connected ambient C¹ surface with nonempty boundary and trivial fundamental group
is homeomorphic to the closed unit disk. -/
theorem compactSurfaceDiskCriterion
    (K : AmbientC1CompactSurface X)
    (hfrontier : (frontier K.carrier).Nonempty) (x : K.carrier)
    [Subsingleton (_root_.FundamentalGroup K.carrier x)] :
    Nonempty (K.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
    K.chartedSpaceCarrierC1
  let _ : IsManifold (modelWithCornersEuclideanHalfSpace 2) 1 K.carrier :=
    K.isManifold_one_carrierC1
  let _ : ConnectedSpace K.carrier :=
    Subtype.connectedSpace K.isConnected_carrier
  let _ : LocallyPathConnectedSpace K.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) K.carrier
  let _ : PathConnectedSpace K.carrier :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  let T := K.boundaryRegularGeometricTriangulation
  let hinc := K.boundaryRegularGeometricTriangulation_surfaceIncidence hfrontier
  let P := T.toFiniteCyclicPresentation
  let validP := T.toFiniteCyclicPresentation_isSurfaceValid hinc
  let connectedP := T.toFiniteCyclicPresentation_isConnected hinc
  let result := normalizeConnectedToCanonical ⟨P, validP⟩ connectedP
  let N := result.normalForm
  let admissible : N.IsEvalAdmissible := result.admissible
  have hboundaryP : HasBoundary P :=
    K.boundaryRegularPresentation_hasBoundary hfrontier
  have hboundaryCanonical :
      HasBoundary N.canonicalPresentation :=
    result.equivalent.hasBoundary_iff.mp hboundaryP
  let eInitial : P.PolygonalRealization validP ≃ₜ K.carrier :=
    (T.polygonalRealizationHomeomorph validP
      T.faces_isStrongVertexStarConnected).trans T.homeo
  let eCanonicalToK :
      N.canonicalPresentation.PolygonalRealization
          (N.canonicalPresentation_isSurfaceValid admissible) ≃ₜ
        K.carrier :=
    result.realizationHomeomorph.symm.trans eInitial
  exact NormalForm.disk_of_canonical_homeomorph_of_boundary_of_subsingleton
    N admissible hboundaryCanonical eCanonicalToK x

end Submission.AmbientC1CompactSurface
