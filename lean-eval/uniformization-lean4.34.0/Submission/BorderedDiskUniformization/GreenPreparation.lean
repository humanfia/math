import Submission.BorderedDiskUniformization.GreenPerron

/-!
# Quantitative preparation of the Green caps

The normalized harmonic measure of the annulus between a small coordinate
circle and the bordered surface supplies a global positive factor.  Compactness
of a larger coordinate circle supplies the uniform gap needed to order the two
overlapping harmonic majorants.
-/

open LeanEval.Geometry Set Topology Metric Filter
open scoped Manifold Topology

namespace Submission.BorderedDiskUniformization

open Submission ComplexCoordinateDisk Rado

noncomputable section

/-- The harmonic measure and numerical constants needed by the two Green caps.
The strengthened positivity clause includes the inner circle, where the
harmonic measure has boundary value one. -/
theorem exists_greenCap_preparation
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    (K : AmbientC1CompactSurface X)
    (H : K.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (a : X) (ha : a ∈ interior K.carrier) :
    ∃ Dplus : ComplexCoordinateDisk X, ∃ v : X → ℝ, ∃ C T : ℝ,
      Dplus.center = a ∧
      Dplus.carrier ⊆ interior K.carrier ∧
      let D := halfCoordinateDisk Dplus
      let s := coordinateAnnulus K D
      SurfaceHarmonicOn v s ∧
      ContinuousOn v (closure s) ∧
      (∀ q ∈ frontier K.carrier, v q = 0) ∧
      (∀ x ∈ interior K.carrier, x ∉ D.openCarrier → 0 < v x) ∧
      (∀ x ∈ s, v x < 1) ∧
      0 < C ∧ 0 < T ∧ Real.log 2 < C ∧
      (∀ x ∈ D.boundaryCarrier, poleLog Dplus C x < T * v x) ∧
      ∀ x ∈ Dplus.boundaryCarrier, T * v x < poleLog Dplus C x := by
  classical
  obtain ⟨Dplus, hcenter, hDplusK, hpath, hsne, hfront⟩ :=
    exists_buffered_coordinateDisk_with_regular_annulus_data K H a ha
  let D := halfCoordinateDisk Dplus
  let s := coordinateAnnulus K D
  have hDK : D.carrier ⊆ interior K.carrier :=
    (halfCoordinateDisk_carrier_subset_interior Dplus).trans
      (interior_subset.trans hDplusK)
  have hpre : IsPreconnected s := by
    simpa [s, D] using hpath.isConnected.isPreconnected
  have hsne' : s.Nonempty := by simpa [s, D] using hsne
  have hfront' : (frontier s).Nonempty := by simpa [s, D] using hfront
  let R : RegularTwoBoundaryDomain s (frontier K.carrier) :=
    regularTwoBoundaryDomain_coordinateAnnulus K D hDK hpre hsne' hfront'
  let v : X → ℝ := zeroBoundarySolution s (frontier K.carrier)
  have hvharm : SurfaceHarmonicOn v s := by
    simpa [v] using R.normalized_dirichlet_solution.1
  have hvcont : ContinuousOn v (closure s) := by
    simpa [v] using R.normalized_dirichlet_solution.2.1
  have hvzeroOuter : ∀ q ∈ frontier K.carrier, v q = 0 := by
    intro q hq
    have hqfront : q ∈ frontier s := by
      rw [frontier_coordinateAnnulus_eq K D hDK]
      exact Or.inl hq
    exact zeroBoundarySolution_eq_zero (frontier_subset_closure hqfront) hq
  have houterNonempty : (frontier K.carrier).Nonempty :=
    frontier_carrier_nonempty_of_closedDisk_homeomorph K H
  have hinnerNonempty : D.boundaryCarrier.Nonempty := boundaryCarrier_nonempty D
  have hinnerFrontierMinus : (frontier s \ frontier K.carrier).Nonempty := by
    obtain ⟨q, hqD⟩ := hinnerNonempty
    have hqDcarrier : q ∈ D.carrier := by
      rw [D.carrier_eq_openCarrier_union_boundaryCarrier]
      exact Or.inr hqD
    have hqinner : q ∈ frontier s := by
      rw [frontier_coordinateAnnulus_eq K D hDK]
      exact Or.inr hqD
    have hqnotouter : q ∉ frontier K.carrier :=
      (mem_interior_iff_notMem_frontier
        (interior_subset (hDK hqDcarrier))).mp (hDK hqDcarrier)
    exact ⟨q, hqinner, hqnotouter⟩
  have hvposAnn : ∀ x ∈ s, 0 < v x := by
    intro x hx
    exact R.zeroBoundarySolution_pos hinnerFrontierMinus hx
  have hvltAnn : ∀ x ∈ s, v x < 1 := by
    intro x hx
    exact R.zeroBoundarySolution_lt_one houterNonempty hx
  have hvoneInner : ∀ x ∈ D.boundaryCarrier, v x = 1 := by
    intro x hx
    have hxfront : x ∈ frontier s := by
      rw [frontier_coordinateAnnulus_eq K D hDK]
      exact Or.inr hx
    have hxcarrier : x ∈ D.carrier := by
      rw [D.carrier_eq_openCarrier_union_boundaryCarrier]
      exact Or.inr hx
    have hxnotouter : x ∉ frontier K.carrier :=
      (mem_interior_iff_notMem_frontier
        (interior_subset (hDK hxcarrier))).mp (hDK hxcarrier)
    have := R.zeroBoundarySolution_frontier_values hxfront
    simpa [v, hxnotouter] using this
  have hvposExtended : ∀ x ∈ interior K.carrier,
      x ∉ D.openCarrier → 0 < v x := by
    intro x hxU hxnotopen
    by_cases hxcarrier : x ∈ D.carrier
    · have hxboundary : x ∈ D.boundaryCarrier := by
        rw [D.carrier_eq_openCarrier_union_boundaryCarrier] at hxcarrier
        exact hxcarrier.resolve_left hxnotopen
      rw [hvoneInner x hxboundary]
      exact zero_lt_one
    · exact hvposAnn x ⟨hxU, hxcarrier⟩
  have hplusBoundaryAnn : Dplus.boundaryCarrier ⊆ s := by
    simpa [s, D] using
      boundaryCarrier_subset_coordinateAnnulus_half K Dplus hDplusK
  have hgapCont : ContinuousOn (fun x ↦ 1 - v x) Dplus.boundaryCarrier :=
    continuousOn_const.sub (hvcont.mono (hplusBoundaryAnn.trans subset_closure))
  have hgapPos : ∀ x ∈ Dplus.boundaryCarrier, 0 < 1 - v x := by
    intro x hx
    linarith [hvltAnn x (hplusBoundaryAnn hx)]
  obtain ⟨δ, hδpos, hδ⟩ := exists_pos_lowerBound_of_compact
    Dplus.isCompact_boundaryCarrier hgapCont hgapPos
  have hδle : δ ≤ 1 := by
    obtain ⟨q, hq⟩ := boundaryCarrier_nonempty Dplus
    have hqann := hplusBoundaryAnn hq
    have hvnonneg : 0 ≤ v q :=
      (zeroBoundarySolution_mem_Icc (b := frontier K.carrier)
        (subset_closure hqann)).1
    exact (hδ q hq).trans (by linarith)
  let C : ℝ := (2 + Real.log 2) / δ
  let T : ℝ := C + 1
  have hlogpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hCpos : 0 < C := div_pos (by linarith) hδpos
  have hTpos : 0 < T := by dsimp [T]; linarith
  have hClog : Real.log 2 < C := by
    rw [show C = (2 + Real.log 2) / δ by rfl, lt_div_iff₀ hδpos]
    nlinarith [mul_le_mul_of_nonneg_right hδle hlogpos.le]
  have hCδ : C * δ = 2 + Real.log 2 := by
    dsimp [C]
    exact div_mul_cancel₀ _ hδpos.ne'
  have hinnerOrder : ∀ x ∈ D.boundaryCarrier,
      poleLog Dplus C x < T * v x := by
    intro x hx
    have hx' : x ∈ (halfCoordinateDisk Dplus).boundaryCarrier := by
      simpa [D] using hx
    rw [poleLog_eq_on_half_boundary Dplus C hx', hvoneInner x hx]
    dsimp [T]
    linarith
  have houterOrder : ∀ x ∈ Dplus.boundaryCarrier,
      T * v x < poleLog Dplus C x := by
    intro x hx
    have hvle : v x ≤ 1 - δ := by linarith [hδ x hx]
    have hTvle : T * v x ≤ T * (1 - δ) :=
      mul_le_mul_of_nonneg_left hvle hTpos.le
    rw [poleLog_eq_on_outer_boundary Dplus C hx]
    dsimp [T] at hTvle ⊢
    nlinarith [hCδ, hδpos]
  refine ⟨Dplus, v, C, T, hcenter, hDplusK, ?_⟩
  dsimp only
  exact ⟨hvharm, hvcont, hvzeroOuter, hvposExtended, hvltAnn, hCpos, hTpos,
    hClog, hinnerOrder, houterOrder⟩

end

end Submission.BorderedDiskUniformization
