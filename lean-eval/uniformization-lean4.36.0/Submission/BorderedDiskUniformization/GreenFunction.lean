import Submission.BorderedDiskUniformization.GreenPreparation

/-!
# The harmonic Green envelope

This file applies the locally bounded Perron principle to the quantitative
caps and records the estimates needed both at the logarithmic pole and at the
outer boundary.
-/

open LeanEval.Geometry Set Topology Metric Filter
open scoped Manifold Topology

namespace Submission.BorderedDiskUniformization

open Submission ComplexCoordinateDisk Rado

noncomputable section

/-- The Perron envelope associated to a pair of prepared Green caps. -/
def greenEnvelope
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (K : AmbientC1CompactSurface X) (Dplus : ComplexCoordinateDisk X)
    (C T : ℝ) (v : X → ℝ) : X → ℝ :=
  perronSup (greenFamily (interior K.carrier \ {Dplus.center})
    (greenLowerCap Dplus) (greenUpperCap Dplus C T v))

/-- Existence of a positive harmonic Green envelope, together with the exact
local logarithmic sandwich and the outer harmonic-measure estimate. -/
theorem exists_positive_greenEnvelope
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    (K : AmbientC1CompactSurface X)
    (H : K.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (a : X) (ha : a ∈ interior K.carrier) :
    ∃ Dplus : ComplexCoordinateDisk X, ∃ v : X → ℝ, ∃ C T : ℝ,
      ∃ G : X → ℝ,
      Dplus.center = a ∧
      Dplus.carrier ⊆ interior K.carrier ∧
      0 < C ∧ 0 < T ∧
      SurfaceHarmonicOn v
        (coordinateAnnulus K (halfCoordinateDisk Dplus)) ∧
      ContinuousOn v
        (closure (coordinateAnnulus K (halfCoordinateDisk Dplus))) ∧
      (∀ q ∈ frontier K.carrier, v q = 0) ∧
      SurfaceHarmonicOn G (interior K.carrier \ {a}) ∧
      (∀ x ∈ interior K.carrier \ {a}, 0 < G x) ∧
      (∀ x ∈ (halfCoordinateDisk Dplus).openCarrier,
        x ≠ a → poleLog Dplus 0 x ≤ G x ∧ G x ≤ poleLog Dplus C x) ∧
      ∀ x ∈ interior K.carrier \ {a}, x ∉ Dplus.openCarrier →
        G x ≤ T * v x := by
  classical
  obtain ⟨Dplus, v, C, T, hcenter, hDplusK, hvharm, hvcont,
      hvzero, hvpos, hvlt, hCpos, hTpos, hClog, hinner, houter⟩ :=
    exists_greenCap_preparation K H a ha
  let D := halfCoordinateDisk Dplus
  let s := interior K.carrier \ {Dplus.center}
  let lower : X → ℝ := greenLowerCap Dplus
  let upper : X → ℝ := greenUpperCap Dplus C T v
  let G : X → ℝ := greenEnvelope K Dplus C T v
  have hsopen : IsOpen s := isOpen_interior.sdiff isClosed_singleton
  have hDcarrierPlus : D.carrier ⊆ Dplus.carrier := by
    intro x hx
    exact interior_subset (halfCoordinateDisk_carrier_subset_interior Dplus hx)
  have hDplusOpen : D.openCarrier ⊆ Dplus.openCarrier := by
    intro x hx
    rw [← Dplus.interior_carrier_eq]
    exact halfCoordinateDisk_carrier_subset_interior Dplus
      (D.openCarrier_subset_carrier hx)
  have hlower : SurfaceSubharmonicOn lower s := by
    simpa [lower, s] using greenLowerCap_surfaceSubharmonicOn Dplus
      (interior K.carrier) isOpen_interior hDplusK
  have hupper : SurfaceSuperharmonicOn upper s := by
    simpa [upper, s, D] using greenUpperCap_surfaceSuperharmonicOn
      K Dplus hDplusK C T hTpos.le v hvharm hvcont hinner houter
  have hupperPos : ∀ x ∈ s, 0 < upper x := by
    intro x hx
    by_cases hxD : x ∈ D.openCarrier
    · have hxplus := hDplusOpen hxD
      have hpole := poleLog_pos_of_mem_openCarrier Dplus hClog hxplus hx.2
      simpa [upper, greenUpperCap, D, hxD] using hpole
    · have hvx : 0 < v x := hvpos x hx.1 hxD
      by_cases hxplus : x ∈ Dplus.openCarrier
      · have hpole := poleLog_pos_of_mem_openCarrier Dplus hClog hxplus hx.2
        have hscaled : 0 < T * v x := mul_pos hTpos hvx
        simpa [upper, greenUpperCap, D, hxD, hxplus] using
          (lt_min hpole hscaled)
      · have hscaled : 0 < T * v x := mul_pos hTpos hvx
        simpa [upper, greenUpperCap, D, hxD, hxplus] using hscaled
  have hlowerUpper : ∀ x ∈ s, lower x ≤ upper x := by
    intro x hx
    by_cases hxplus : x ∈ Dplus.openCarrier
    · by_cases hpole : 0 < poleLog Dplus 0 x
      · have hxD : x ∈ D.openCarrier :=
          mem_halfCoordinateDisk_openCarrier_of_poleLog_pos Dplus hxplus hx.2 hpole
        have htranslate := poleLog_eq_poleLog_zero_add Dplus C x
        have hxD' : x ∈ (halfCoordinateDisk Dplus).openCarrier := by
          simpa [D] using hxD
        have hlowerEq : lower x = poleLog Dplus 0 x := by
          simp only [lower, greenLowerCap, if_pos hxplus, max_eq_left hpole.le]
        have hupperEq : upper x = poleLog Dplus C x := by
          simp only [upper, greenUpperCap, if_pos hxD']
        rw [hlowerEq, hupperEq, htranslate]
        linarith
      · have hlowerZero : lower x = 0 := by
          simp only [lower, greenLowerCap, if_pos hxplus,
            max_eq_right (le_of_not_gt hpole)]
        rw [hlowerZero]
        exact (hupperPos x hx).le
    · have hlowerZero : lower x = 0 := by
        simp only [lower, greenLowerCap, if_neg hxplus]
      rw [hlowerZero]
      exact (hupperPos x hx).le
  have hspec := greenEnvelope_spec hsopen hlower hupper hlowerUpper
  have hGharm : SurfaceHarmonicOn G s := by
    simpa [G, greenEnvelope, lower, upper, s] using hspec.1
  have hGbounds : ∀ x ∈ s, lower x ≤ G x ∧ G x ≤ upper x := by
    simpa [G, greenEnvelope, lower, upper, s] using hspec.2
  have hlowerNonneg : ∀ x : X, 0 ≤ lower x := by
    intro x
    by_cases hxplus : x ∈ Dplus.openCarrier
    · simp [lower, greenLowerCap, hxplus]
    · simp [lower, greenLowerCap, hxplus]
  have hGnonneg : ∀ x ∈ s, 0 ≤ G x := by
    intro x hx
    exact (hlowerNonneg x).trans (hGbounds x hx).1
  let E := halfCoordinateDisk D
  obtain ⟨q, hqE⟩ := boundaryCarrier_nonempty E
  have hqEcarrier : q ∈ E.carrier := by
    rw [E.carrier_eq_openCarrier_union_boundaryCarrier]
    exact Or.inr hqE
  have hqDopen : q ∈ D.openCarrier := by
    rw [← D.interior_carrier_eq]
    exact halfCoordinateDisk_carrier_subset_interior D hqEcarrier
  have hqne : q ≠ Dplus.center := by
    obtain ⟨z, hz, hzq⟩ := hqE
    intro hq
    have hzt : z ∈ E.chart.target := E.sphere_subset_target hz
    have heq := congrArg E.chart (hzq.trans hq)
    have hcenters : E.center = Dplus.center := by rfl
    rw [E.chart.right_inv hzt] at heq
    have heq' : z = E.chart E.center := by
      rw [hcenters]
      exact heq
    have hdist := mem_sphere.mp hz
    rw [heq', dist_self] at hdist
    exact E.radius_pos.ne' hdist.symm
  have hqU : q ∈ interior K.carrier :=
    hDplusK (hDcarrierPlus (D.openCarrier_subset_carrier hqDopen))
  have hqs : q ∈ s := ⟨hqU, hqne⟩
  have hqPole : 0 < poleLog Dplus 0 q :=
    poleLog_zero_pos_of_mem_half_openCarrier Dplus hqDopen hqne
  have hqLower : lower q = poleLog Dplus 0 q := by
    simp only [lower, greenLowerCap, if_pos (hDplusOpen hqDopen),
      max_eq_left hqPole.le]
  have hGqpos : 0 < G q := by
    calc
      0 < poleLog Dplus 0 q := hqPole
      _ = lower q := hqLower.symm
      _ ≤ G q := (hGbounds q hqs).1
  have hspath : IsPathConnected s := by
    simpa [s] using isPathConnected_interior_sdiff_singleton K H
      Dplus.center (by simpa [hcenter] using ha)
  have hGpos : ∀ x ∈ s, 0 < G x := by
    intro x hx
    by_contra hnot
    have hGx : G x = 0 := le_antisymm (le_of_not_gt hnot) (hGnonneg x hx)
    have hmax : IsMaxOn (-G) s x := by
      intro y hy
      change -G y ≤ -G x
      rw [hGx, neg_zero]
      exact neg_nonpos.mpr (hGnonneg y hy)
    have heq := SurfaceSubharmonicOn.eqOn_const_of_isMaxOn
      hGharm.neg.surfaceSubharmonicOn hsopen hspath.isConnected.isPreconnected hx hmax hqs
    change -G q = -G x at heq
    rw [hGx] at heq
    linarith
  have hlocal : ∀ x ∈ D.openCarrier, x ≠ Dplus.center →
      poleLog Dplus 0 x ≤ G x ∧ G x ≤ poleLog Dplus C x := by
    intro x hxD hxne
    have hxplus := hDplusOpen hxD
    have hxU := hDplusK (hDcarrierPlus (D.openCarrier_subset_carrier hxD))
    have hxs : x ∈ s := ⟨hxU, hxne⟩
    have hpole := poleLog_zero_pos_of_mem_half_openCarrier Dplus hxD hxne
    have hb := hGbounds x hxs
    constructor
    · simpa [lower, greenLowerCap, hxplus, max_eq_left hpole.le] using hb.1
    · simpa [upper, greenUpperCap, D, hxD] using hb.2
  have houterEstimate : ∀ x ∈ s, x ∉ Dplus.openCarrier → G x ≤ T * v x := by
    intro x hx hxplus
    have hxD : x ∉ D.openCarrier := fun h ↦ hxplus (hDplusOpen h)
    simpa [upper, greenUpperCap, D, hxD, hxplus] using (hGbounds x hx).2
  refine ⟨Dplus, v, C, T, G, hcenter, hDplusK, hCpos, hTpos,
    hvharm, hvcont, hvzero, ?_, ?_, ?_, ?_⟩
  · simpa [s, hcenter] using hGharm
  · intro x hx
    exact hGpos x (by simpa [s, hcenter] using hx)
  · intro x hx hxne
    exact hlocal x (by simpa [D] using hx) (by simpa [hcenter] using hxne)
  · intro x hx hxplus
    exact houterEstimate x (by simpa [s, hcenter] using hx) hxplus

end

end Submission.BorderedDiskUniformization
