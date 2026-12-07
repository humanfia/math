import Mathlib
import Submission.BridgeSouthDelta
import Submission.CompactSaddleConfiguration
import Submission.PTTwoSheetSplice

/-!
# Regular-slab adapters for PT endpoint connectors

The endpoint connector used by the patched PT lane is a composition of a
fixed-fiber defining-map homotopy and a sign interpolation cylinder.  This
file records that both pieces, and their standard collar gluing, are regular
slabs.  It also extracts the elementary southern-sheet exclusion enjoyed by
an all-positive endpoint patch.
-/

set_option autoImplicit false

noncomputable section

namespace Submission

open Set Function
open scoped Topology RealInnerProductSpace ContDiff

variable {n : ℕ}

namespace FramedLevelCobordism

variable {X₀ X₁ X₂ : FramedLevelSet n}

/-- The product framed cobordism has no spatially critical zero on any time
slice. -/
theorem regularSlab_refl (X : FramedLevelSet n) :
    regularSlab (FramedLevelCobordism.refl X).G 0 1 := by
  rw [regularSlab]
  intro t _ htcrit
  obtain ⟨v, hvcrit, hvt⟩ := htcrit
  apply hvcrit.2
  let x : EuclideanSpace ℝ (Fin (n + 1)) := spacePart v
  have hvrepr : cobSpaceTime x t = v := by
    rw [← hvt]
    exact spaceTime_spacePart v
  rw [← hvrepr]
  change Function.Surjective
    (spatialDeriv (FramedLevelCobordism.refl X).G (cobSpaceTime x t))
  rw [← fderiv_sliceMap (FramedLevelCobordism.refl X).smooth t x]
  have hslice : sliceMap (FramedLevelCobordism.refl X).G t = X.g := by
    funext y
    change X.g (initCLM (n + 1) (cobSpaceTime y t)) = X.g y
    have hspace : cobSpaceTime y t = spaceTime y t := rfl
    rw [hspace, initCLM_spaceTime]
  rw [hslice]
  apply X.regular x
  have hz := hvcrit.1
  rw [← hvrepr] at hz
  change X.g (initCLM (n + 1) (cobSpaceTime x t)) = 0 at hz
  have hspace : cobSpaceTime x t = spaceTime x t := rfl
  rwa [hspace, initCLM_spaceTime] at hz

/-- Collar gluing preserves absence of spatial critical points on `[0,1]`.
The triple-speed pieces outside their own `[0,1]` intervals lie in the
constant endpoint collars, whose regularity is part of the endpoint framed
level sets. -/
theorem regularSlab_trans
    (C₁ : FramedLevelCobordism n) (C₂ : FramedLevelCobordism n)
    (h : C₁.X₁ = C₂.X₀)
    (h₁ : regularSlab C₁.G 0 1) (h₂ : regularSlab C₂.G 0 1) :
    regularSlab (C₁.trans C₂ h).G 0 1 := by
  rw [regularSlab]
  intro t ht htcrit
  obtain ⟨v, hvcrit, hvt⟩ := htcrit
  apply hvcrit.2
  let x : EuclideanSpace ℝ (Fin (n + 1)) := spacePart v
  have hvrepr : cobSpaceTime x t = v := by
    rw [← hvt]
    exact spaceTime_spacePart v
  rw [← hvrepr]
  rw [← fderiv_sliceMap (C₁.trans C₂ h).smooth t x]
  by_cases hleft : t < 1 / 2
  · let s : ℝ := 3 * t - 1 / 2
    have hslice : sliceMap (C₁.trans C₂ h).G t = sliceMap C₁.G s := by
      funext y
      change Submission.transFun C₁ C₂ (cobSpaceTime y t) =
        C₁.G (cobSpaceTime y s)
      have htspace : cobSpaceTime y t = spaceTime y t := rfl
      have hsspace : cobSpaceTime y s = spaceTime y s := rfl
      rw [htspace, hsspace]
      rw [Submission.transFun, vertC_spaceTime, ite_eq_left hleft, reparamMap,
        initCLM_spaceTime, vertC_spaceTime]
      rfl
    rw [hslice, fderiv_sliceMap C₁.smooth s x]
    have hsreg : sliceRegular C₁.G s := by
      by_cases hs : s ≤ 1 / 4
      · exact C₁.sliceRegular_of_le_quarter hs
      · apply h₁.sliceRegular
        constructor
        · have hs' : 1 / 4 < s := lt_of_not_ge hs
          linarith
        · dsimp [s]
          linarith
    apply hsreg (cobSpaceTime x s)
    · have hz := hvcrit.1
      rw [← hvrepr] at hz
      change sliceMap (C₁.trans C₂ h).G t x = 0 at hz
      rwa [hslice] at hz
    · exact tcoord_spaceTime x s
  · let s : ℝ := 3 * t - 3 / 2
    have hright : ¬ t < 1 / 2 := hleft
    have hslice : sliceMap (C₁.trans C₂ h).G t = sliceMap C₂.G s := by
      funext y
      change Submission.transFun C₁ C₂ (cobSpaceTime y t) =
        C₂.G (cobSpaceTime y s)
      have htspace : cobSpaceTime y t = spaceTime y t := rfl
      have hsspace : cobSpaceTime y s = spaceTime y s := rfl
      rw [htspace, hsspace]
      rw [Submission.transFun, vertC_spaceTime, ite_eq_right hright, reparamMap,
        initCLM_spaceTime, vertC_spaceTime]
      rfl
    rw [hslice, fderiv_sliceMap C₂.smooth s x]
    have hsreg : sliceRegular C₂.G s := by
      by_cases hs : 3 / 4 ≤ s
      · exact C₂.sliceRegular_of_three_quarter_le hs
      · apply h₂.sliceRegular
        constructor
        · dsimp [s]
          linarith
        · have hs' : s < 3 / 4 := lt_of_not_ge hs
          linarith
    apply hsreg (cobSpaceTime x s)
    · have hz := hvcrit.1
      rw [← hvrepr] at hz
      change sliceMap (C₁.trans C₂ h).G t x = 0 at hz
      rwa [hslice] at hz
    · exact tcoord_spaceTime x s

end FramedLevelCobordism

namespace SignedFramedLevelCobordism

variable {X₀ X₁ X₂ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {S₂ : FiberSign X₂}

/-- Signed gluing has a regular slab whenever both underlying pieces do. -/
theorem regularSlab_trans
    (C₁ : SignedFramedLevelCobordism S₀ S₁)
    (C₂ : SignedFramedLevelCobordism S₁ S₂)
    (h₁ : regularSlab C₁.cobordism.G 0 1)
    (h₂ : regularSlab C₂.cobordism.G 0 1) :
    regularSlab (SignedFramedLevelCobordism.trans C₁ C₂).cobordism.G 0 1 :=
  FramedLevelCobordism.regularSlab_trans C₁.cobordism C₂.cobordism
    (C₁.target_eq.trans C₂.source_eq.symm) h₁ h₂

end SignedFramedLevelCobordism

/-- A sign interpolation cylinder is spatially regular independently of the
interpolated scalar label. -/
theorem signInterpolationCobordism_regularSlab
    {X : FramedLevelSet n} (S T : FiberSign X)
    (h : ∀ x ∈ X.fiber, (0 < S x ↔ 0 < T x)) :
    regularSlab (signInterpolationCobordism S T h).cobordism.G 0 1 :=
  FramedLevelCobordism.regularSlab_refl X

/-- The equality-of-presentations endpoint connector is a regular slab. -/
theorem signedEndpointConnector_regularSlab
    {X Y : FramedLevelSet n} (S : FiberSign X) (T : FiberSign Y)
    (hXY : X = Y)
    (hpos : ∀ x ∈ Y.fiber,
      (0 < S.transport hXY x ↔ 0 < T x)) :
    regularSlab (signedEndpointConnector S T hXY hpos).cobordism.G 0 1 := by
  subst Y
  exact signInterpolationCobordism_regularSlab S T hpos

/-- The connector generated by a fixed-fiber defining-map homotopy is a
regular slab; this is the direct API needed by
`ConnectedPatchedTransverseLane.ofDefiningMapHomotopies`. -/
theorem signedEndpointConnectorOfDefiningMapHomotopy_regularSlab
    {X Y : FramedLevelSet n} (D : DefiningMapHomotopy X Y)
    (S : FiberSign X) (T : FiberSign Y)
    (hpos : ∀ x ∈ Y.fiber,
      (0 < S.restrict D.fiber_subset x ↔ 0 < T x)) :
    regularSlab
      (signedEndpointConnectorOfDefiningMapHomotopy D S T hpos).cobordism.G
      0 1 := by
  exact SignedFramedLevelCobordism.regularSlab_trans
    (D.signedCobordism S)
    (signInterpolationCobordism (S.restrict D.fiber_subset) T hpos)
    (CompactSaddle.homotopy_regularSlab D)
    (signInterpolationCobordism_regularSlab _ _ hpos)

namespace FiberSign.PTCutoff

variable {X : FramedLevelSet n}

/-- If the old endpoint label is everywhere positive on its fiber, the
patched nonzero level contains no southern-sheet points. -/
theorem patchTargetSign_positive_of_allPositive
    (κ : PTCutoff (FiberSign.allPositive X))
    (P : EndpointPatchLocalizer (FiberSign.allPositive X) κ)
    (y : EuclideanSpace ℝ (Fin n))
    (hreg : IsRegularValueOn
      (patchQuotient (FiberSign.allPositive X) κ P)
      (patchTransition (FiberSign.allPositive X) κ P) y) :
    ∀ x ∈
        (patchTargetLevelSet (FiberSign.allPositive X) κ P y hreg).fiber,
      0 < patchTargetSign (FiberSign.allPositive X) κ P y hreg x := by
  intro x hx
  change 0 < endpointVertical (FiberSign.allPositive X) κ x
  change patchTargetMap (FiberSign.allPositive X) κ P y x = 0 at hx
  by_cases hP : P x = 0
  · have hb : (1 + κ x) • X.g x = 0 := by
      simpa [patchTargetMap, hP] using hx
    have hscale : (1 + κ x : ℝ) ≠ 0 := by
      have hκ := (κ.range x).1
      positivity
    have hg : x ∈ X.fiber :=
      (smul_eq_zero.mp hb).resolve_left hscale
    exact (fiber_subset_signAgreement (FiberSign.allPositive X) κ hg).elim
      (fun hp => hp.2) (fun hn => by
        exfalso
        rw [FiberSign.allPositive_apply] at hn
        linarith [hn.1])
  · have hagree := P.nonzero_agrees x hP
    exact hagree.elim (fun hp => hp.2)
      (fun hn => by
        exfalso
        rw [FiberSign.allPositive_apply] at hn
        linarith [hn.1])

end FiberSign.PTCutoff

end Submission
