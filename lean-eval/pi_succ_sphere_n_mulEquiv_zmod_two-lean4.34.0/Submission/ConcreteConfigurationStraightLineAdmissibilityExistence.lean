import Mathlib
import Submission.ConcreteConfigurationFirstHeadPlacedGaugeStraightLine

/-!
# Sharp existence interface for straight-line admissibility

`ConcreteConfigurationFirstHeadPlacedGaugeStraightLine` reduced the bridge
entry to one analytic check, `StraightLineAdmissibility`, for the literal
affine family between the finite discrepancy-gauge endpoint and the canonical
placement of the first compact head.  This file discharges everything in that
check that is formal, and isolates its exact analytic content.

* `SameFiberSegmentComparison.Data` is the sharp version of the existing
  `SameFiberStraightLineComparison.Data`: instead of global nonnegative
  pairing it only forbids strictly antiparallel values off the common fiber,
  and instead of first-jet equality it only requires surjectivity of the
  interior convex combinations of the two endpoint derivatives.  Both
  weakenings are proper (`Data.ofStraightLineComparison`, `Data.refl`).

* For the concrete pair, `StraightLineSegmentData` instantiates the two sharp
  fields.  The equivalence `straightLineAdmissibility_iff_segmentData` shows
  it is *exactly* the remaining analytic check: both endpoint slices, the
  common-fiber identification, smoothness, both endpoint equations, and the
  reduction of the interval-wise zero-set condition to a parameter-free
  antiparallelism statement are all discharged here.

* The data flows on to the previously abstract interfaces:
  `StraightLineSegmentData.toPlacedGaugeHomotopy` fills the bridge-entry
  contract, and `ofStraightLineSegmentDataAndTrace` produces the complete
  bridge cobordism-trace data.

* Finally, the chain constructors (`nonempty_toFirstSource_of_chain`,
  `ofChainedHomotopiesAndTrace`, `ofSegmentChainAndTrace`) allow the
  straight-line criterion to be applied legwise through any intermediate
  same-fiber presentation, so a further normal form can be interposed between
  the gauge endpoint and the placed head without touching the existing entry
  modules.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission

/-! ## The sharp same-fiber straight-line comparison -/

namespace SameFiberSegmentComparison

variable {n : ℕ}

/-- Literal affine interpolation between two defining maps. -/
def segMap (X Y : FramedLevelSet n) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  (1 - s) • X.g x + s • Y.g x

theorem segMap_smooth (X Y : FramedLevelSet n) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
      segMap X Y p.1 p.2) := by
  exact ((contDiff_const.sub contDiff_fst).smul
      (X.smooth.comp contDiff_snd)).add
    (contDiff_fst.smul (Y.smooth.comp contDiff_snd))

@[simp] theorem segMap_zero (X Y : FramedLevelSet n) :
    segMap X Y 0 = X.g := by
  funext x
  simp [segMap]

@[simp] theorem segMap_one (X Y : FramedLevelSet n) :
    segMap X Y 1 = Y.g := by
  funext x
  simp [segMap]

/-- The derivative of the affine family is the same affine combination of the
endpoint derivatives, at every point of the ambient space. -/
theorem fderiv_segMap (X Y : FramedLevelSet n) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (segMap X Y s) x =
      (1 - s) • fderiv ℝ X.g x + s • fderiv ℝ Y.g x := by
  have hX : HasFDerivAt X.g (fderiv ℝ X.g x) x :=
    (X.smooth.differentiable (by simp) x).hasFDerivAt
  have hY : HasFDerivAt Y.g (fderiv ℝ Y.g x) x :=
    (Y.smooth.differentiable (by simp) x).hasFDerivAt
  exact ((hX.const_smul (1 - s)).add (hY.const_smul s)).fderiv

/-- The exact hypotheses under which the affine interpolation of two
same-fiber defining maps is a defining-map homotopy: the values are never
strictly antiparallel away from the common fiber, and every interior convex
combination of the endpoint derivatives is surjective on the fiber. -/
structure Data (X Y : FramedLevelSet n) : Prop where
  fiber_eq : Y.fiber = X.fiber
  no_antiparallel : ∀ x ∉ X.fiber, ∀ c : ℝ, c < 0 → Y.g x ≠ c • X.g x
  convex_regular : ∀ s : ℝ, 0 < s → s < 1 → ∀ x ∈ X.fiber,
    Function.Surjective
      ((1 - s) • fderiv ℝ X.g x + s • fderiv ℝ Y.g x)

namespace Data

variable {X Y : FramedLevelSet n}

/-- No new zero appears at any interpolation time: away from the fiber a zero
of the affine family would force the two values to be strictly antiparallel. -/
theorem segMap_fiber_eq (D : Data X Y) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    {x | segMap X Y s x = 0} = X.fiber := by
  ext x
  constructor
  · intro hx
    have hx' : (1 - s) • X.g x + s • Y.g x = 0 := hx
    rcases eq_or_lt_of_le hs0 with hs0e | hs0p
    · rw [← hs0e] at hx'
      have hX : X.g x = 0 := by simpa using hx'
      exact hX
    · rcases eq_or_lt_of_le hs1 with hs1e | hs1p
      · rw [hs1e] at hx'
        have hY : Y.g x = 0 := by simpa using hx'
        have hmem : x ∈ Y.fiber := hY
        rwa [D.fiber_eq] at hmem
      · by_contra hxf
        have hsne : s ≠ 0 := ne_of_gt hs0p
        have h1 : s • Y.g x = (-(1 - s)) • X.g x := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_right hx'
        have h2 : Y.g x = (s⁻¹ * -(1 - s)) • X.g x := by
          rw [← inv_smul_smul₀ hsne (Y.g x), h1, smul_smul]
        exact D.no_antiparallel x hxf (s⁻¹ * -(1 - s))
          (mul_neg_of_pos_of_neg (inv_pos.mpr hs0p) (by linarith)) h2
  · intro hxf
    have hX0 : X.g x = 0 := hxf
    have hY0 : Y.g x = 0 := by
      have hmem : x ∈ Y.fiber := by
        rw [D.fiber_eq]
        exact hxf
      exact hmem
    have hzero : (1 - s) • X.g x + s • Y.g x = 0 := by
      rw [hX0, hY0]
      simp
    exact hzero

/-- Every interpolation time is regular on the common fiber. -/
theorem segMap_regular (D : Data X Y) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ X.fiber) :
    Function.Surjective (fderiv ℝ (segMap X Y s) x) := by
  rw [fderiv_segMap]
  rcases eq_or_lt_of_le hs0 with hs0e | hs0p
  · have hop : (1 - s) • fderiv ℝ X.g x + s • fderiv ℝ Y.g x =
        fderiv ℝ X.g x := by
      rw [← hs0e]
      module
    rw [hop]
    exact X.regular x hx
  · rcases eq_or_lt_of_le hs1 with hs1e | hs1p
    · have hmem : x ∈ Y.fiber := by
        rw [D.fiber_eq]
        exact hx
      have hop : (1 - s) • fderiv ℝ X.g x + s • fderiv ℝ Y.g x =
          fderiv ℝ Y.g x := by
        rw [hs1e]
        module
      rw [hop]
      exact Y.regular x hmem
    · exact D.convex_regular s hs0p hs1p x hx

/-- The affine interpolation is an actual exact defining-map homotopy. -/
def homotopy (D : Data X Y) : DefiningMapHomotopy X Y where
  H := segMap X Y
  smooth := segMap_smooth X Y
  H_zero := segMap_zero X Y
  H_one := segMap_one X Y
  fiber_eq := fun s hs0 hs1 => D.segMap_fiber_eq s hs0 hs1
  regular := fun s hs0 hs1 _x hx => D.segMap_regular s hs0 hs1 hx

/-- The previous pairing/first-jet certificate is strictly stronger: it
implies the sharp segment certificate. -/
theorem ofStraightLineComparison
    (D : SameFiberStraightLineComparison.Data X Y) : Data X Y where
  fiber_eq := D.fiber_eq
  no_antiparallel := by
    intro x hxf c hc heq
    have hpair := D.pairing_nonneg x
    rw [heq, real_inner_smul_right, real_inner_self_eq_norm_sq] at hpair
    have hXne : X.g x ≠ 0 := fun h0 => hxf h0
    have hpos : 0 < ‖X.g x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hXne) 2
    nlinarith
  convex_regular := by
    intro s hs0 hs1 x hx
    have hjet := D.firstJet_eq x hx
    rw [hjet]
    have hcomb : (1 - s) • fderiv ℝ X.g x + s • fderiv ℝ X.g x =
        fderiv ℝ X.g x := by
      module
    rw [hcomb]
    exact X.regular x hx

/-- The sharp certificate is reflexive; the pairing certificate is not
obviously so away from the fiber, since a defining map may take any nonzero
values there. -/
theorem refl (X : FramedLevelSet n) : Data X X where
  fiber_eq := rfl
  no_antiparallel := by
    intro x hxf c hc heq
    have hXne : X.g x ≠ 0 := fun h0 => hxf h0
    have h1 : (1 - c) • X.g x = 0 := by
      rw [sub_smul, one_smul, ← heq, sub_self]
    have h2 : (1 : ℝ) - c ≠ 0 := ne_of_gt (by linarith)
    rcases smul_eq_zero.mp h1 with h | h
    · exact h2 h
    · exact hXne h
  convex_regular := by
    intro s hs0 hs1 x hx
    have hcomb : (1 - s) • fderiv ℝ X.g x + s • fderiv ℝ X.g x =
        fderiv ℝ X.g x := by
      module
    rw [hcomb]
    exact X.regular x hx

end Data

end SameFiberSegmentComparison

/-! ## The concrete pair: gauge endpoint versus placed first head -/

namespace ConcreteConfigurationStraightLineAdmissibilityExistence

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationBridgeExactReduction
open ConcreteConfigurationBridgeCobordismTrace
open ConcreteConfigurationSignedFramedActualGaugeBridgeEntry
open ConcreteConfigurationFirstHeadPlacedGaugeEntry
open ConcreteConfigurationFirstHeadPlacedGaugeStraightLine

variable {m : ℕ} {z : StableSpherePi (m + 2)}
variable {B : BridgeData (m + 2) z}
variable {Z : ZeroPairSaddleModel m}
variable {kind : CompactMoveKind}
variable {tail : FlatSignedConfiguration (m + 2) (compactBackground m)}

/-- **The residual analytic hypothesis.**  Two parameter-free fields: the
finite discrepancy-gauge endpoint value and the placed first-head value are
never strictly antiparallel off their common canonical fiber, and on the
fiber every interior convex combination of their derivatives is surjective.
Everything else in `StraightLineAdmissibility` is proved below, and the
equivalence theorem shows nothing has been given away. -/
structure StraightLineSegmentData
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch) : Prop where
  no_antiparallel : ∀ x ∉ (discrepancyHomotopy hm M F).toCobordism.X₁.fiber,
    ∀ c : ℝ, c < 0 →
      (firstSourcePlacement hm Z kind tail).endpointX.g x ≠
        c • (discrepancyHomotopy hm M F).toCobordism.X₁.g x
  convex_regular : ∀ s : ℝ, 0 < s → s < 1 →
    ∀ x ∈ (discrepancyHomotopy hm M F).toCobordism.X₁.fiber,
      Function.Surjective
        ((1 - s) •
            fderiv ℝ (discrepancyHomotopy hm M F).toCobordism.X₁.g x +
          s • fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g x)

namespace StraightLineSegmentData

variable {hm : 0 < m}
variable {M : SignedFramedOrbitEquiv
  (ConcreteConfigurationConfigure.field m : TamedField B.fls)
  (firstSourceField Z kind tail)
  B.fiberSign (firstSourceFlat Z kind tail).sign}
variable {F : M.ActualFrameLoopMatch}

/-- The residual hypothesis is a sharp segment certificate for the concrete
pair; the common-fiber equation is already a theorem here. -/
theorem toComparisonData (D : StraightLineSegmentData hm M F) :
    SameFiberSegmentComparison.Data
      (discrepancyHomotopy hm M F).toCobordism.X₁
      (firstSourcePlacement hm Z kind tail).endpointX where
  fiber_eq :=
    ConcreteConfigurationFirstHeadPlacedGaugeStraightLine.AlignedData.placed_fiber_eq_gauge_fiber
      (hm := hm) (M := M) (F := F)
  no_antiparallel := D.no_antiparallel
  convex_regular := D.convex_regular

/-- The residual hypothesis discharges the named analytic check. -/
theorem toStraightLineAdmissibility (D : StraightLineSegmentData hm M F) :
    StraightLineAdmissibility hm M F :=
  ⟨fun s hs0 hs1 =>
    ⟨D.toComparisonData.segMap_fiber_eq s hs0 hs1,
      fun _x hx => D.toComparisonData.segMap_regular s hs0 hs1 hx⟩⟩

/-- The old pairing/first-jet certificate for the concrete pair also implies
the residual hypothesis. -/
theorem ofAlignedData (D : AlignedData hm M F) :
    StraightLineSegmentData hm M F :=
  let D' := SameFiberSegmentComparison.Data.ofStraightLineComparison
    D.toComparisonData
  ⟨D'.no_antiparallel, D'.convex_regular⟩

/-- The direct common-fiber homotopy produced by the residual hypothesis. -/
def homotopy (D : StraightLineSegmentData hm M F) :
    DefiningMapHomotopy
      (discrepancyHomotopy hm M F).toCobordism.X₁
      (firstSourcePlacement hm Z kind tail).endpointX :=
  D.toComparisonData.homotopy

/-- Fill the sole field of the first-head placed-gauge bridge entry. -/
def toPlacedGaugeHomotopy (D : StraightLineSegmentData hm M F) :
    ConcreteConfigurationFirstHeadPlacedGaugeEntry.PlacedGaugeHomotopy
      hm M F :=
  ⟨D.homotopy⟩

theorem nonempty_placedGaugeHomotopy (D : StraightLineSegmentData hm M F) :
    Nonempty
      (ConcreteConfigurationFirstHeadPlacedGaugeEntry.PlacedGaugeHomotopy
        hm M F) :=
  ⟨D.toPlacedGaugeHomotopy⟩

end StraightLineSegmentData

/-! ## Sharpness: nothing has been given away -/

/-- The named analytic check conversely implies the residual hypothesis, so
the two are equivalent: `StraightLineSegmentData` is the exact remaining
content of `StraightLineAdmissibility`. -/
theorem straightLineSegmentData_of_admissibility
    {hm : 0 < m}
    {M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign}
    {F : M.ActualFrameLoopMatch}
    (D : StraightLineAdmissibility hm M F) :
    StraightLineSegmentData hm M F := by
  refine ⟨?_, ?_⟩
  · intro x hxf c hc heq
    have hc1 : (0 : ℝ) < 1 - c := by linarith
    have hcne : (1 : ℝ) - c ≠ 0 := ne_of_gt hc1
    set s : ℝ := (1 - c)⁻¹ with hsdef
    have hs0 : 0 < s := inv_pos.mpr hc1
    have hprod : ((1 : ℝ) - c) * s = 1 := by
      rw [hsdef]
      exact mul_inv_cancel₀ hcne
    have hgt : (1 : ℝ) < 1 - c := by linarith
    have hs1 : s < 1 := by nlinarith [hprod, hgt, hs0]
    have hcoef : (1 - s) + s * c = 0 := by
      linear_combination (-1 : ℝ) * hprod
    have hzero : (1 - s) •
          (discrepancyHomotopy hm M F).toCobordism.X₁.g x +
        s • (firstSourcePlacement hm Z kind tail).endpointX.g x = 0 := by
      rw [heq, smul_smul, ← add_smul, hcoef, zero_smul]
    have hfiber := (D.zeroFiber_regular s hs0.le hs1.le).1
    have hmem : x ∈ (discrepancyHomotopy hm M F).toCobordism.X₁.fiber := by
      rw [← hfiber]
      exact hzero
    exact hxf hmem
  · intro s hs0 hs1 x hx
    have h := (D.zeroFiber_regular s hs0.le hs1.le).2 x hx
    have h' : Function.Surjective
        (fderiv ℝ
          (SameFiberSegmentComparison.segMap
            (discrepancyHomotopy hm M F).toCobordism.X₁
            (firstSourcePlacement hm Z kind tail).endpointX s) x) := h
    rw [SameFiberSegmentComparison.fderiv_segMap] at h'
    exact h'

/-- **Equivalence.**  The residual hypothesis is exactly the named analytic
check: all formal content of `StraightLineAdmissibility` is discharged in
this module. -/
theorem straightLineAdmissibility_iff_segmentData
    {hm : 0 < m}
    {M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign}
    {F : M.ActualFrameLoopMatch} :
    StraightLineAdmissibility hm M F ↔ StraightLineSegmentData hm M F :=
  ⟨straightLineSegmentData_of_admissibility,
    StraightLineSegmentData.toStraightLineAdmissibility⟩

/-! ## Complete bridge entry from the residual hypothesis -/

/-- Complete bridge entry: the residual segment certificate supplies the
placed common-fiber homotopy, and the compact trace starts at the literal
first head. -/
def ofStraightLineSegmentDataAndTrace
    (hm : 0 < m)
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (D : StraightLineSegmentData hm M F)
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    ConcreteConfigurationBridgeCobordismTrace.Data m B :=
  ConcreteConfigurationFirstHeadPlacedGaugeEntry.ofPlacedGaugeHomotopyAndTrace
    hm Z kind tail M F D.toPlacedGaugeHomotopy trace

/-! ## Legwise entry through an intermediate presentation -/

/-- The bridge-entry connector also follows from a two-leg chain of
common-fiber homotopies through any intermediate presentation `C`.  This lets
the straight-line criterion be applied after interposing a further normal
form between the gauge endpoint and the placed head. -/
theorem nonempty_toFirstSource_of_chain
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (C : FramedLevelSet (m + 2))
    (h₁ : DefiningMapHomotopy
      (discrepancyHomotopy hm M F).toCobordism.X₁ C)
    (h₂ : DefiningMapHomotopy C
      (firstSourcePlacement hm Z kind tail).endpointX) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) := by
  refine SignedFramedLevelCobordism.nonempty_trans
    ⟨h₁.signedCobordism (gaugeEndpointSign hm M F)⟩
    (SignedFramedLevelCobordism.nonempty_trans
      ⟨h₂.signedCobordism
        ((gaugeEndpointSign hm M F).restrict h₁.fiber_subset)⟩
      (SignedFramedLevelCobordism.nonempty_trans
        ⟨signInterpolationCobordism
          (((gaugeEndpointSign hm M F).restrict h₁.fiber_subset).restrict
            h₂.fiber_subset)
          ((firstSourcePlacement hm Z kind tail).endpointSign
            (firstSourceFlat Z kind tail).sign)
          ?_⟩
        (SignedFramedLevelCobordism.nonempty_symm
          ⟨(firstSourcePlacement hm Z kind tail).signedCobordism
            (firstSourceFlat Z kind tail).sign⟩)))
  intro x hx
  rw [(firstSourcePlacement hm Z kind tail).endpoint_fiber] at hx
  obtain ⟨P, hxP⟩ := Set.mem_iUnion.mp hx
  change 0 < gaugeEndpointSign hm M F x ↔ _
  exact
    ConcreteConfigurationFirstHeadPlacedGaugeEntry.PlacedGaugeHomotopy.gaugeEndpointSign_pos_iff_firstPlacement
      (B := B) (hm := hm) (M := M) (F := F) P hxP

/-- Complete bridge entry from a two-leg chain of common-fiber homotopies. -/
def ofChainedHomotopiesAndTrace
    (hm : 0 < m)
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (C : FramedLevelSet (m + 2))
    (h₁ : DefiningMapHomotopy
      (discrepancyHomotopy hm M F).toCobordism.X₁ C)
    (h₂ : DefiningMapHomotopy C
      (firstSourcePlacement hm Z kind tail).endpointX)
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    ConcreteConfigurationBridgeCobordismTrace.Data m B := by
  let P : ConcreteConfigurationBridgeCobordismTrace.Plan m Z
      (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
      (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign) :=
    ConcreteConfigurationBridgeCobordismTrace.Plan.ofLocalHeadTrace
      kind tail trace
  refine
    { zeroPairSaddle := Z
      plan := P
      initial := ?_ }
  exact SignedFramedLevelCobordism.nonempty_trans
    (nonempty_toGaugeEndpoint hm M F)
    (nonempty_toFirstSource_of_chain hm M F C h₁ h₂)

/-- Complete bridge entry when each leg of the chain carries the sharp
segment certificate. -/
def ofSegmentChainAndTrace
    (hm : 0 < m)
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (C : FramedLevelSet (m + 2))
    (D₁ : SameFiberSegmentComparison.Data
      (discrepancyHomotopy hm M F).toCobordism.X₁ C)
    (D₂ : SameFiberSegmentComparison.Data C
      (firstSourcePlacement hm Z kind tail).endpointX)
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    ConcreteConfigurationBridgeCobordismTrace.Data m B :=
  ofChainedHomotopiesAndTrace hm Z kind tail M F C
    D₁.homotopy D₂.homotopy trace

end ConcreteConfigurationStraightLineAdmissibilityExistence
end Submission
