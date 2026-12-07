import Submission.LocalIdentity
import Submission.ContourRotation
import Submission.Reflection

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.StripIdentity

open Submission.Helpers Submission.MidEdge Submission.Geometry Submission.Observable
  Submission.LocalCancellation Submission.LocalIdentity Submission.Strip
  Submission.BoundaryWinding Submission.ContourRotation Submission.Reflection
  Submission.EmbeddedArc Submission.Phase

private noncomputable def incidenceContribution (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (entry : HoneycombVertex × Fin 3) : ℂ :=
  localDisplacement entry.1 entry.2 *
    parafermionicObservable domain startEdge (incidentEdge entry.1 entry.2)

private theorem incidentEdge_step_same (vertex : HoneycombVertex) (direction : Fin 3) :
    incidentEdge (step vertex direction) direction = incidentEdge vertex direction := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;> simp [incidentEdge, step]

private theorem localDisplacement_step_add (vertex : HoneycombVertex) (direction : Fin 3) :
    localDisplacement vertex direction + localDisplacement (step vertex direction) direction = 0 := by
  unfold localDisplacement
  rw [incidentEdge_step_same]
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;>
    simp [edgeEmbedding, incidentEdge, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, step] <;> ring

private theorem internalIncidence_sum_eq_zero (domain : FiniteDomain)
    (startEdge : HoneycombEdge) :
    ∑ entry ∈ (domain.vertices ×ˢ (Finset.univ : Finset (Fin 3))).filter
        (fun entry ↦ step entry.1 entry.2 ∈ domain.vertices),
      incidenceContribution domain startEdge entry = 0 := by
  let internal := (domain.vertices ×ˢ (Finset.univ : Finset (Fin 3))).filter
    (fun entry ↦ step entry.1 entry.2 ∈ domain.vertices)
  apply Finset.sum_involution
    (fun entry _ ↦ (step entry.1 entry.2, entry.2))
  · intro entry entryMem
    rw [show incidenceContribution domain startEdge entry +
        incidenceContribution domain startEdge (step entry.1 entry.2, entry.2) =
      (localDisplacement entry.1 entry.2 +
          localDisplacement (step entry.1 entry.2) entry.2) *
        parafermionicObservable domain startEdge
          (incidentEdge entry.1 entry.2) by
      rw [incidenceContribution, incidenceContribution, incidentEdge_step_same]
      ring]
    rw [localDisplacement_step_add]
    simp
  · intro entry entryMem contribution_ne fixed
    have sideFixed := congrArg (fun pair : HoneycombVertex × Fin 3 ↦ pair.1.side) fixed
    simp only at sideFixed
    rw [Submission.CycleTopology.step_side] at sideFixed
    cases entry.1.side <;> simp at sideFixed
  · intro entry entryMem
    rw [Finset.mem_filter] at entryMem ⊢
    rcases entryMem with ⟨entryMem, neighborMem⟩
    rw [Finset.mem_product] at entryMem ⊢
    exact ⟨⟨neighborMem, Finset.mem_univ _⟩, by
      simpa [step_same_direction] using entryMem.1⟩
  · intro entry entryMem
    simp only
    rw [step_same_direction]

private noncomputable def boundaryEdgeContribution (domain : FiniteDomain)
    (startEdge edge : HoneycombEdge) : ℂ :=
  (if edge.falseEndpoint ∈ domain.vertices then
      edgeEmbedding edge - vertexEmbedding edge.falseEndpoint
    else edgeEmbedding edge - vertexEmbedding edge.trueEndpoint) *
    parafermionicObservable domain startEdge edge

private theorem boundaryIncidence_sum_eq_boundaryEdge_sum (domain : FiniteDomain)
    (startEdge : HoneycombEdge) :
    ∑ entry ∈ (domain.vertices ×ˢ (Finset.univ : Finset (Fin 3))).filter
        (fun entry ↦ step entry.1 entry.2 ∉ domain.vertices),
      incidenceContribution domain startEdge entry =
    ∑ edge ∈ domainBoundaryEdges domain,
      boundaryEdgeContribution domain startEdge edge := by
  let boundaryIncidences :=
    (domain.vertices ×ˢ (Finset.univ : Finset (Fin 3))).filter
      (fun entry ↦ step entry.1 entry.2 ∉ domain.vertices)
  apply Finset.sum_bij (fun entry _ ↦ incidentEdge entry.1 entry.2)
  · intro entry entryMem
    rw [Finset.mem_filter] at entryMem
    rcases entryMem with ⟨entryMem, neighborNotMem⟩
    rw [Finset.mem_product] at entryMem
    rw [mem_domainBoundaryEdges]
    constructor
    · apply Finset.mem_image.mpr
      exact ⟨entry, by simpa using entryMem, rfl⟩
    · rw [FiniteDomain.IsBoundaryEdge]
      rcases entry with ⟨⟨x, y, side⟩, direction⟩
      fin_cases direction <;> cases side <;>
        simp [incidentEdge, HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step]
          at entryMem neighborNotMem ⊢ <;> tauto
  · intro first firstMem second secondMem edgesEqual
    rw [Finset.mem_filter, Finset.mem_product] at firstMem secondMem
    rcases firstMem with ⟨⟨firstMem, _⟩, firstNeighborNotMem⟩
    rcases secondMem with ⟨⟨secondMem, _⟩, secondNeighborNotMem⟩
    have directionsEqual : first.2 = second.2 := by
      simpa using congrArg HoneycombEdge.direction edgesEqual
    have endpointFirst := incidentEdge_endpoint_at_vertex_side first.1 first.2
    have endpointSecond := incidentEdge_endpoint_at_vertex_side second.1 second.2
    by_cases sidesEqual : first.1.side = second.1.side
    · apply Prod.ext
      · calc
          first.1 = (incidentEdge first.1 first.2).endpoint first.1.side := endpointFirst.symm
          _ = (incidentEdge second.1 second.2).endpoint second.1.side := by
            rw [edgesEqual, sidesEqual]
          _ = second.1 := endpointSecond
      · exact directionsEqual
    · have sidesOpposite : second.1.side = !first.1.side := by
        by_contra notOpposite
        have sameSide : second.1.side = first.1.side := Bool.not_eq_not.mp notOpposite
        exact sidesEqual sameSide.symm
      have second_eq_neighbor : second.1 = step first.1 first.2 := by
        calc
          second.1 = (incidentEdge second.1 second.2).endpoint second.1.side := endpointSecond.symm
          _ = (incidentEdge first.1 first.2).endpoint (!first.1.side) := by
            rw [← edgesEqual, sidesOpposite]
          _ = step first.1 first.2 := incidentEdge_endpoint_not_side first.1 first.2
      exact False.elim (firstNeighborNotMem (second_eq_neighbor ▸ secondMem))
  · intro edge edgeMem
    rw [mem_domainBoundaryEdges, FiniteDomain.IsBoundaryEdge] at edgeMem
    rcases edgeMem with ⟨edgeIncident, endpointMemNe⟩
    by_cases falseMem : edge.falseEndpoint ∈ domain.vertices
    · have trueNotMem : edge.trueEndpoint ∉ domain.vertices := by
        intro trueMem
        exact endpointMemNe (propext ⟨fun _ ↦ trueMem, fun _ ↦ falseMem⟩)
      refine ⟨(edge.falseEndpoint, edge.direction), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨falseMem, Finset.mem_univ _⟩, by
          simpa [HoneycombEdge.trueEndpoint] using trueNotMem⟩
      · exact incidentEdge_falseEndpoint edge
    · have trueMem : edge.trueEndpoint ∈ domain.vertices := by
        by_contra trueNotMem
        apply endpointMemNe
        apply propext
        constructor
        · intro falseMembership
          exact False.elim (falseMem falseMembership)
        · intro trueMembership
          exact False.elim (trueNotMem trueMembership)
      refine ⟨(edge.trueEndpoint, edge.direction), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨trueMem, Finset.mem_univ _⟩, by
          simpa [step_same_direction, HoneycombEdge.trueEndpoint] using falseMem⟩
      · exact incidentEdge_trueEndpoint edge
  · intro entry entryMem
    rw [Finset.mem_filter, Finset.mem_product] at entryMem
    rcases entryMem with ⟨⟨vertexMem, _⟩, neighborNotMem⟩
    rw [incidenceContribution, boundaryEdgeContribution, localDisplacement]
    rcases entry with ⟨vertex, direction⟩
    cases side : vertex.side
    · have endpointEq := incidentEdge_endpoint_at_vertex_side vertex direction
      simp only [side, HoneycombEdge.endpoint, Bool.false_eq_true, ↓reduceIte] at endpointEq
      rw [if_pos (endpointEq ▸ vertexMem), endpointEq]
    · have endpointEq := incidentEdge_endpoint_at_vertex_side vertex direction
      have otherEndpointEq := incidentEdge_endpoint_not_side vertex direction
      simp only [side, HoneycombEdge.endpoint, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at endpointEq otherEndpointEq
      have falseNotMem : (incidentEdge vertex direction).falseEndpoint ∉ domain.vertices := by
        rw [otherEndpointEq]
        exact neighborNotMem
      rw [if_neg falseNotMem, endpointEq]

theorem localObservableSum_sum_eq_boundary (domain : FiniteDomain)
    (startEdge : HoneycombEdge) :
    ∑ vertex ∈ domain.vertices, localObservableSum domain startEdge vertex =
      ∑ edge ∈ domainBoundaryEdges domain,
        boundaryEdgeContribution domain startEdge edge := by
  let incidences := domain.vertices ×ˢ (Finset.univ : Finset (Fin 3))
  let contribution := incidenceContribution domain startEdge
  have partition := Finset.sum_filter_add_sum_filter_not incidences
    (fun entry ↦ step entry.1 entry.2 ∈ domain.vertices) contribution
  have internalZero := internalIncidence_sum_eq_zero domain startEdge
  have boundaryEq := boundaryIncidence_sum_eq_boundaryEdge_sum domain startEdge
  rw [internalZero, zero_add] at partition
  calc
    (∑ vertex ∈ domain.vertices, localObservableSum domain startEdge vertex) =
        ∑ entry ∈ incidences, contribution entry := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro vertex vertexMem
      simp only [localObservableSum, incidenceContribution, localDisplacement,
        contribution]
    _ = ∑ entry ∈ (domain.vertices ×ˢ (Finset.univ : Finset (Fin 3))).filter
          (fun entry ↦ step entry.1 entry.2 ∉ domain.vertices),
        incidenceContribution domain startEdge entry := by
      exact partition.symm
    _ = ∑ edge ∈ domainBoundaryEdges domain,
          boundaryEdgeContribution domain startEdge edge := boundaryEq

private theorem edgeEmbedding_sub_falseEndpoint (edge : HoneycombEdge) :
    edgeEmbedding edge - vertexEmbedding edge.falseEndpoint = edgeVector edge.direction / 2 := by
  rw [edgeEmbedding_eq_falseEndpoint_add]
  ring

private theorem edgeEmbedding_sub_trueEndpoint (edge : HoneycombEdge) :
    edgeEmbedding edge - vertexEmbedding edge.trueEndpoint = -edgeVector edge.direction / 2 := by
  have embedding := edgeEmbedding_incident edge.trueEndpoint edge.direction
  rw [incidentEdge_trueEndpoint] at embedding
  have trueSide : edge.trueEndpoint.side = true := by
    rcases edge with ⟨x, y, direction⟩
    fin_cases direction <;>
      simp [HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint, step]
  rw [trueSide] at embedding
  simp only [↓reduceIte] at embedding
  rw [embedding]
  ring

private theorem falseEndpoint_not_mem_of_true_mem_boundary {domain : FiniteDomain}
    {edge : HoneycombEdge} (edgeBoundary : domain.IsBoundaryEdge edge)
    (trueMem : edge.trueEndpoint ∈ domain.vertices) :
    edge.falseEndpoint ∉ domain.vertices := by
  intro falseMem
  apply edgeBoundary
  exact propext ⟨fun _ ↦ trueMem, fun _ ↦ falseMem⟩

private theorem trueEndpoint_not_mem_of_false_mem_boundary {domain : FiniteDomain}
    {edge : HoneycombEdge} (edgeBoundary : domain.IsBoundaryEdge edge)
    (falseMem : edge.falseEndpoint ∈ domain.vertices) :
    edge.trueEndpoint ∉ domain.vertices := by
  intro trueMem
  apply edgeBoundary
  exact propext ⟨fun _ ↦ trueMem, fun _ ↦ falseMem⟩

private theorem observable_multiplier_re_eq_targetWalkPartition
    (domain : FiniteDomain) (startEdge targetEdge : HoneycombEdge)
    (multiplier : ℂ) (coefficient : ℝ) (target_ne : targetEdge ≠ startEdge)
    (term_re : ∀ (n : ℕ) (walk : MidEdgeWalkData n),
      walk ∈ domainMidEdgeWalksTo domain startEdge targetEdge n →
      (multiplier * walkWeight startEdge walk).re =
        coefficient * criticalFugacity ^ (n + 1)) :
    (multiplier * parafermionicObservable domain startEdge targetEdge).re =
      coefficient * targetWalkPartition domain startEdge targetEdge criticalFugacity := by
  rw [parafermionicObservable, if_neg target_ne, zero_add]
  unfold nontrivialObservable targetWalkPartition
  rw [Finset.mul_sum]
  change Complex.reCLM
      (∑ n ∈ Finset.range domain.vertices.card,
        multiplier * ∑ walk ∈ domainMidEdgeWalksTo domain startEdge targetEdge n,
          walkWeight startEdge walk) = _
  rw [map_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n nMem
  rw [Finset.mul_sum]
  change Complex.reCLM
      (∑ walk ∈ domainMidEdgeWalksTo domain startEdge targetEdge n,
        multiplier * walkWeight startEdge walk) = _
  rw [map_sum]
  simp only [Complex.reCLM_apply]
  rw [show coefficient *
      ((domainMidEdgeWalksTo domain startEdge targetEdge n).card *
        criticalFugacity ^ (n + 1)) =
      ∑ _walk ∈ domainMidEdgeWalksTo domain startEdge targetEdge n,
        coefficient * criticalFugacity ^ (n + 1) by simp; ring]
  exact Finset.sum_congr rfl fun walk walkMem ↦ term_re n walk walkMem

private theorem cis_re (angle : ℝ) : (cis angle).re = Real.cos angle := by
  rw [cis_eq_cos_add_sin_mul_I]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

private theorem cis_im (angle : ℝ) : (cis angle).im = Real.sin angle := by
  rw [cis_eq_cos_add_sin_mul_I]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]

private theorem left_weighted_re {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkMem : walk ∈ domainMidEdgeWalksTo (finiteStrip width height)
      distinguishedStartEdge (walk.endEdge distinguishedStartEdge) n)
    (endEdgeLeft : IsLeftBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    ((-(1 : ℂ) / 2) * walkWeight distinguishedStartEdge walk).re =
      (Real.cos (3 * Real.pi / 8) / 2) * criticalFugacity ^ (n + 1) := by
  rw [mem_domainMidEdgeWalksTo_iff] at walkMem
  rcases walkMem with ⟨walkValid, walkContained, _⟩
  rcases leftBoundaryWinding_exact walkValid walkContained endEdgeLeft with winding | winding
  · rw [walkWeight, winding]
    have angleEq : -(5 / 8 : ℝ) * Real.pi = -(5 * Real.pi / 8) := by ring
    rw [angleEq]
    have cosineEq : Real.cos (5 * Real.pi / 8) = -Real.cos (3 * Real.pi / 8) := by
      rw [show (5 : ℝ) * Real.pi / 8 = Real.pi - 3 * Real.pi / 8 by ring,
        Real.cos_pi_sub]
    have scalar_re : ((criticalFugacity : ℂ) ^ (n + 1)).re =
        criticalFugacity ^ (n + 1) := by
      rw [← Complex.ofReal_pow]
      exact Complex.ofReal_re _
    have scalar_im : ((criticalFugacity : ℂ) ^ (n + 1)).im = 0 := by
      rw [← Complex.ofReal_pow]
      exact Complex.ofReal_im _
    simp [Complex.mul_re, cis_re, cis_im, Real.cos_neg, cosineEq]
    rw [scalar_re, scalar_im]
    ring
  · rw [walkWeight, winding]
    have angleEq : -(5 / 8 : ℝ) * -Real.pi = 5 * Real.pi / 8 := by ring
    rw [angleEq]
    have cosineEq : Real.cos (5 * Real.pi / 8) = -Real.cos (3 * Real.pi / 8) := by
      rw [show (5 : ℝ) * Real.pi / 8 = Real.pi - 3 * Real.pi / 8 by ring,
        Real.cos_pi_sub]
    have scalar_re : ((criticalFugacity : ℂ) ^ (n + 1)).re =
        criticalFugacity ^ (n + 1) := by
      rw [← Complex.ofReal_pow]
      exact Complex.ofReal_re _
    have scalar_im : ((criticalFugacity : ℂ) ^ (n + 1)).im = 0 := by
      rw [← Complex.ofReal_pow]
      exact Complex.ofReal_im _
    simp [Complex.mul_re, cis_re, cis_im, cosineEq]
    rw [scalar_re, scalar_im]
    ring

set_option maxHeartbeats 800000 in
private theorem leftBoundaryEdgeContribution_re {width height : ℕ} {edge : HoneycombEdge}
    (edgeMem : edge ∈ leftBoundaryEdges width height) :
    (boundaryEdgeContribution (finiteStrip width height) distinguishedStartEdge edge).re =
      (Real.cos (3 * Real.pi / 8) / 2) *
        targetWalkPartition (finiteStrip width height) distinguishedStartEdge edge
          criticalFugacity := by
  have edgeLeft := (mem_leftBoundaryEdges.mp edgeMem).2.1
  have edgeBoundary := edgeLeft.1
  have trueMem := isLeftBoundaryEdge_trueEndpoint_mem edgeLeft
  have falseNotMem := falseEndpoint_not_mem_of_true_mem_boundary edgeBoundary trueMem
  have directionEq := isLeftBoundaryEdge_direction edgeLeft
  have edge_ne : edge ≠ distinguishedStartEdge := by
    intro edgeEq
    subst edge
    exact distinguishedStartEdge_not_mem_leftBoundaryEdges width height edgeMem
  rw [boundaryEdgeContribution, if_neg falseNotMem, edgeEmbedding_sub_trueEndpoint,
    directionEq]
  change ((-(1 : ℂ) / 2) *
      parafermionicObservable (finiteStrip width height) distinguishedStartEdge edge).re = _
  apply observable_multiplier_re_eq_targetWalkPartition
      (finiteStrip width height) distinguishedStartEdge edge (-(1 : ℂ) / 2)
      (Real.cos (3 * Real.pi / 8) / 2) edge_ne
  intro n walk walkMem
  have endEdgeEq := (mem_domainMidEdgeWalksTo_iff.mp walkMem).2.2
  apply left_weighted_re
  · rw [endEdgeEq]
    exact walkMem
  · rw [endEdgeEq]
    exact edgeLeft

private theorem criticalFugacity_power_re (power : ℕ) :
    ((criticalFugacity : ℂ) ^ power).re = criticalFugacity ^ power := by
  rw [← Complex.ofReal_pow]
  exact Complex.ofReal_re _

private theorem criticalFugacity_power_im (power : ℕ) :
    ((criticalFugacity : ℂ) ^ power).im = 0 := by
  rw [← Complex.ofReal_pow]
  exact Complex.ofReal_im _

private theorem criticalFugacity_succ_product_re (power : ℕ) :
    ((criticalFugacity : ℂ) * (criticalFugacity : ℂ) ^ power).re =
      criticalFugacity * criticalFugacity ^ power := by
  have coeEq : (criticalFugacity : ℂ) * (criticalFugacity : ℂ) ^ power =
      ((criticalFugacity * criticalFugacity ^ power : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow]
  rw [coeEq]
  exact Complex.ofReal_re _

private theorem criticalFugacity_succ_product_im (power : ℕ) :
    ((criticalFugacity : ℂ) * (criticalFugacity : ℂ) ^ power).im = 0 := by
  have coeEq : (criticalFugacity : ℂ) * (criticalFugacity : ℂ) ^ power =
      ((criticalFugacity * criticalFugacity ^ power : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow]
  rw [coeEq]
  exact Complex.ofReal_im _

private theorem right_weighted_re {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkMem : walk ∈ domainMidEdgeWalksTo (finiteStrip width height)
      distinguishedStartEdge (walk.endEdge distinguishedStartEdge) n)
    (endEdgeRight : IsRightBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    (((1 : ℂ) / 2) * walkWeight distinguishedStartEdge walk).re =
      (1 / 2 : ℝ) * criticalFugacity ^ (n + 1) := by
  rw [mem_domainMidEdgeWalksTo_iff] at walkMem
  rcases walkMem with ⟨walkValid, walkContained, _⟩
  rw [walkWeight, rightBoundaryWinding_exact walkValid walkContained endEdgeRight]
  norm_num [Complex.mul_re, cis_re, cis_im, criticalFugacity_power_re,
    criticalFugacity_power_im]

private theorem top_weighted_re {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkMem : walk ∈ domainMidEdgeWalksTo (finiteStrip width height)
      distinguishedStartEdge (walk.endEdge distinguishedStartEdge) n)
    (endEdgeTop : IsTopBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    ((hexRotation / 2) * walkWeight distinguishedStartEdge walk).re =
      (Real.cos (Real.pi / 4) / 2) * criticalFugacity ^ (n + 1) := by
  rw [mem_domainMidEdgeWalksTo_iff] at walkMem
  rcases walkMem with ⟨walkValid, walkContained, _⟩
  rw [walkWeight, topBoundaryWinding_exact walkValid walkContained endEdgeTop]
  have phaseAngle : -(5 / 8 : ℝ) * (2 * Real.pi / 3) = -(5 * Real.pi / 12) := by
    ring
  rw [phaseAngle]
  rw [show (hexRotation / 2) *
      ((criticalFugacity ^ (n + 1) : ℝ) * cis (-(5 * Real.pi / 12))) =
      ((criticalFugacity ^ (n + 1) / 2 : ℝ) : ℂ) *
        (hexRotation * cis (-(5 * Real.pi / 12))) by push_cast; ring]
  rw [hexRotation, ← cis_add]
  have totalAngle : 2 * Real.pi / 3 + -(5 * Real.pi / 12) = Real.pi / 4 := by ring
  rw [totalAngle]
  simp [Complex.mul_re, cis_re, cis_im]
  rw [criticalFugacity_power_re, criticalFugacity_power_im]
  ring

private theorem bottom_weighted_re {n width height : ℕ} {walk : MidEdgeWalkData n}
    (walkMem : walk ∈ domainMidEdgeWalksTo (finiteStrip width height)
      distinguishedStartEdge (walk.endEdge distinguishedStartEdge) n)
    (endEdgeBottom : IsBottomBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    ((starRingEnd ℂ hexRotation / 2) * walkWeight distinguishedStartEdge walk).re =
      (Real.cos (Real.pi / 4) / 2) * criticalFugacity ^ (n + 1) := by
  rw [mem_domainMidEdgeWalksTo_iff] at walkMem
  rcases walkMem with ⟨walkValid, walkContained, _⟩
  rw [walkWeight, bottomBoundaryWinding_exact walkValid walkContained endEdgeBottom]
  have phaseAngle : -(5 / 8 : ℝ) * -(2 * Real.pi / 3) = 5 * Real.pi / 12 := by
    ring
  rw [phaseAngle]
  rw [show (starRingEnd ℂ hexRotation / 2) *
      ((criticalFugacity ^ (n + 1) : ℝ) * cis (5 * Real.pi / 12)) =
      ((criticalFugacity ^ (n + 1) / 2 : ℝ) : ℂ) *
        (starRingEnd ℂ hexRotation * cis (5 * Real.pi / 12)) by push_cast; ring]
  rw [hexRotation, cis_neg, ← cis_add]
  have totalAngle : -(2 * Real.pi / 3) + 5 * Real.pi / 12 = -(Real.pi / 4) := by ring
  rw [totalAngle]
  simp [Complex.mul_re, cis_re, cis_im, Real.cos_neg]
  rw [criticalFugacity_power_re, criticalFugacity_power_im]
  ring

set_option maxHeartbeats 800000 in
private theorem rightBoundaryEdgeContribution_re {width height : ℕ} {edge : HoneycombEdge}
    (edgeMem : edge ∈ rightBoundaryEdges width height) :
    (boundaryEdgeContribution (finiteStrip width height) distinguishedStartEdge edge).re =
      (1 / 2 : ℝ) *
        targetWalkPartition (finiteStrip width height) distinguishedStartEdge edge
          criticalFugacity := by
  have edgeRight := (mem_rightBoundaryEdges.mp edgeMem).2
  have falseMem := isRightBoundaryEdge_falseEndpoint_mem edgeRight
  have directionEq := isRightBoundaryEdge_direction edgeRight
  have edge_ne : edge ≠ distinguishedStartEdge := by
    intro edgeEq
    subst edge
    exact distinguishedStartEdge_not_mem_rightBoundaryEdges width height edgeMem
  rw [boundaryEdgeContribution, if_pos falseMem, edgeEmbedding_sub_falseEndpoint,
    directionEq]
  change (((1 : ℂ) / 2) *
      parafermionicObservable (finiteStrip width height) distinguishedStartEdge edge).re = _
  apply observable_multiplier_re_eq_targetWalkPartition
      (finiteStrip width height) distinguishedStartEdge edge ((1 : ℂ) / 2)
      (1 / 2 : ℝ) edge_ne
  intro n walk walkMem
  have endEdgeEq := (mem_domainMidEdgeWalksTo_iff.mp walkMem).2.2
  apply right_weighted_re
  · rw [endEdgeEq]
    exact walkMem
  · rw [endEdgeEq]
    exact edgeRight

set_option maxHeartbeats 800000 in
private theorem topBoundaryEdgeContribution_re {width height : ℕ} {edge : HoneycombEdge}
    (edgeMem : edge ∈ topBoundaryEdges width height) :
    (boundaryEdgeContribution (finiteStrip width height) distinguishedStartEdge edge).re =
      (Real.cos (Real.pi / 4) / 2) *
        targetWalkPartition (finiteStrip width height) distinguishedStartEdge edge
          criticalFugacity := by
  have edgeTop := (mem_topBoundaryEdges.mp edgeMem).2.1
  have falseMem := isTopBoundaryEdge_falseEndpoint_mem edgeTop
  have directionEq := isTopBoundaryEdge_direction edgeTop
  have edge_ne : edge ≠ distinguishedStartEdge := by
    intro edgeEq
    subst edge
    exact distinguishedStartEdge_not_mem_topBoundaryEdges width height edgeMem
  rw [boundaryEdgeContribution, if_pos falseMem, edgeEmbedding_sub_falseEndpoint,
    directionEq]
  change ((hexRotation / 2) *
      parafermionicObservable (finiteStrip width height) distinguishedStartEdge edge).re = _
  apply observable_multiplier_re_eq_targetWalkPartition
      (finiteStrip width height) distinguishedStartEdge edge (hexRotation / 2)
      (Real.cos (Real.pi / 4) / 2) edge_ne
  intro n walk walkMem
  have endEdgeEq := (mem_domainMidEdgeWalksTo_iff.mp walkMem).2.2
  apply top_weighted_re
  · rw [endEdgeEq]
    exact walkMem
  · rw [endEdgeEq]
    exact edgeTop

set_option maxHeartbeats 800000 in
private theorem bottomBoundaryEdgeContribution_re {width height : ℕ} {edge : HoneycombEdge}
    (edgeMem : edge ∈ bottomBoundaryEdges width height) :
    (boundaryEdgeContribution (finiteStrip width height) distinguishedStartEdge edge).re =
      (Real.cos (Real.pi / 4) / 2) *
        targetWalkPartition (finiteStrip width height) distinguishedStartEdge edge
          criticalFugacity := by
  have edgeBottom := (mem_bottomBoundaryEdges.mp edgeMem).2.1
  have falseMem := isBottomBoundaryEdge_falseEndpoint_mem edgeBottom
  have directionEq := isBottomBoundaryEdge_direction edgeBottom
  have edge_ne : edge ≠ distinguishedStartEdge := by
    intro edgeEq
    subst edge
    exact distinguishedStartEdge_not_mem_bottomBoundaryEdges width height edgeMem
  rw [boundaryEdgeContribution, if_pos falseMem, edgeEmbedding_sub_falseEndpoint,
    directionEq]
  change ((starRingEnd ℂ hexRotation / 2) *
      parafermionicObservable (finiteStrip width height) distinguishedStartEdge edge).re = _
  apply observable_multiplier_re_eq_targetWalkPartition
      (finiteStrip width height) distinguishedStartEdge edge
      (starRingEnd ℂ hexRotation / 2) (Real.cos (Real.pi / 4) / 2) edge_ne
  intro n walk walkMem
  have endEdgeEq := (mem_domainMidEdgeWalksTo_iff.mp walkMem).2.2
  apply bottom_weighted_re
  · rw [endEdgeEq]
    exact walkMem
  · rw [endEdgeEq]
    exact edgeBottom

private theorem nontrivialObservable_self_eq_zero (domain : FiniteDomain)
    (startEdge : HoneycombEdge) :
    nontrivialObservable domain startEdge startEdge = 0 := by
  unfold nontrivialObservable
  apply Finset.sum_eq_zero
  intro n nMem
  apply Finset.sum_eq_zero
  intro walk walkMem
  rw [mem_domainMidEdgeWalksTo_iff] at walkMem
  exact False.elim (walkMem.1.2.2.2 walkMem.2.2)

private theorem distinguishedStart_boundaryEdgeContribution {width height : ℕ} :
    boundaryEdgeContribution (finiteStrip width height) distinguishedStartEdge
      distinguishedStartEdge = -(1 : ℂ) / 2 := by
  have falseNotMem : distinguishedStartEdge.falseEndpoint ∉
      (finiteStrip width height).vertices := by
    apply not_mem_finiteStrip_of_horizontal_lt
    norm_num [distinguishedStartEdge, originEdge, origin, HoneycombEdge.falseEndpoint,
      horizontalCoordinate, boolInt]
  rw [boundaryEdgeContribution, if_neg falseNotMem, edgeEmbedding_sub_trueEndpoint]
  rw [parafermionicObservable, if_pos rfl, nontrivialObservable_self_eq_zero]
  norm_num [distinguishedStartEdge, originEdge, edgeVector]

private theorem leftBoundaryContribution_sum_re (width height : ℕ) :
    (∑ edge ∈ leftBoundaryEdges width height,
      boundaryEdgeContribution (finiteStrip width height) distinguishedStartEdge edge).re =
    (Real.cos (3 * Real.pi / 8) / 2) *
      finiteArchPartition width height criticalFugacity := by
  unfold finiteArchPartition boundaryWalkPartition
  rw [Finset.mul_sum]
  change Complex.reCLM
      (∑ edge ∈ leftBoundaryEdges width height,
        boundaryEdgeContribution (finiteStrip width height) distinguishedStartEdge edge) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro edge edgeMem
  exact leftBoundaryEdgeContribution_re edgeMem

private theorem rightBoundaryContribution_sum_re (width height : ℕ) :
    (∑ edge ∈ rightBoundaryEdges width height,
      boundaryEdgeContribution (finiteStrip width height) distinguishedStartEdge edge).re =
    (1 / 2 : ℝ) * finiteBridgePartition width height criticalFugacity := by
  unfold finiteBridgePartition boundaryWalkPartition
  rw [Finset.mul_sum]
  change Complex.reCLM
      (∑ edge ∈ rightBoundaryEdges width height,
        boundaryEdgeContribution (finiteStrip width height) distinguishedStartEdge edge) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro edge edgeMem
  exact rightBoundaryEdgeContribution_re edgeMem

private theorem exitBoundaryContribution_sum_re (width height : ℕ) :
    (∑ edge ∈ topBoundaryEdges width height ∪ bottomBoundaryEdges width height,
      boundaryEdgeContribution (finiteStrip width height) distinguishedStartEdge edge).re =
    (Real.cos (Real.pi / 4) / 2) *
      finiteExitPartition width height criticalFugacity := by
  unfold finiteExitPartition boundaryWalkPartition
  rw [Finset.mul_sum]
  change Complex.reCLM
      (∑ edge ∈ topBoundaryEdges width height ∪ bottomBoundaryEdges width height,
        boundaryEdgeContribution (finiteStrip width height) distinguishedStartEdge edge) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro edge edgeMem
  rw [Finset.mem_union] at edgeMem
  rcases edgeMem with edgeTop | edgeBottom
  · exact topBoundaryEdgeContribution_re edgeTop
  · exact bottomBoundaryEdgeContribution_re edgeBottom

set_option maxHeartbeats 800000 in
theorem finite_strip_identity (width height : ℕ) (height_pos : 1 ≤ height) :
    1 = Real.cos (3 * Real.pi / 8) *
        finiteArchPartition width height criticalFugacity +
      finiteBridgePartition width height criticalFugacity +
      Real.cos (Real.pi / 4) *
        finiteExitPartition width height criticalFugacity := by
  have localZero :
      ∑ vertex ∈ (finiteStrip width height).vertices,
        localObservableSum (finiteStrip width height) distinguishedStartEdge vertex = 0 := by
    apply Finset.sum_eq_zero
    intro vertex vertexMem
    exact finiteStrip_localObservableSum_eq_zero width height height_pos vertex vertexMem
  have boundaryZero :
      ∑ edge ∈ domainBoundaryEdges (finiteStrip width height),
        boundaryEdgeContribution (finiteStrip width height) distinguishedStartEdge edge = 0 := by
    rw [← localObservableSum_sum_eq_boundary]
    exact localZero
  rw [domainBoundaryEdges_eq_assigned width height height_pos] at boundaryZero
  have startNotAssigned : distinguishedStartEdge ∉
      leftBoundaryEdges width height ∪ rightBoundaryEdges width height ∪
        topBoundaryEdges width height ∪ bottomBoundaryEdges width height := by
    simpa [Finset.mem_union] using
      distinguishedStartEdge_disjoint_assignedBoundaryEdges width height
  rw [Finset.sum_insert startNotAssigned] at boundaryZero
  have assignedEq :
      leftBoundaryEdges width height ∪ rightBoundaryEdges width height ∪
          topBoundaryEdges width height ∪ bottomBoundaryEdges width height =
        (leftBoundaryEdges width height ∪ rightBoundaryEdges width height) ∪
          (topBoundaryEdges width height ∪ bottomBoundaryEdges width height) := by
    exact Finset.union_assoc _ _ _
  rw [assignedEq] at boundaryZero
  have leftRightDisjoint : Disjoint (leftBoundaryEdges width height)
      (rightBoundaryEdges width height) := leftBoundaryEdges_disjoint_rightBoundaryEdges _ _
  have sidesExitDisjoint :
      Disjoint (leftBoundaryEdges width height ∪ rightBoundaryEdges width height)
        (topBoundaryEdges width height ∪ bottomBoundaryEdges width height) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨leftBoundaryEdges_disjoint_topBoundaryEdges _ _,
      leftBoundaryEdges_disjoint_bottomBoundaryEdges _ _⟩,
      rightBoundaryEdges_disjoint_topBoundaryEdges _ _,
      rightBoundaryEdges_disjoint_bottomBoundaryEdges _ _⟩
  rw [Finset.sum_union sidesExitDisjoint, Finset.sum_union leftRightDisjoint] at boundaryZero
  have boundaryRealZero := congrArg Complex.re boundaryZero
  simp only [Complex.add_re, Complex.zero_re] at boundaryRealZero
  rw [distinguishedStart_boundaryEdgeContribution,
    leftBoundaryContribution_sum_re, rightBoundaryContribution_sum_re,
    exitBoundaryContribution_sum_re] at boundaryRealZero
  norm_num [Complex.div_re] at boundaryRealZero
  rw [Real.cos_pi_div_four]
  linarith

end Submission.StripIdentity
