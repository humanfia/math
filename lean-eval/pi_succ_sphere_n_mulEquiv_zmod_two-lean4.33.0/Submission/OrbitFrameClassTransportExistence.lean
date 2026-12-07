import Mathlib
import Submission.SOBlockStable
import Submission.BridgeEntryStandardTarget
import Submission.OrbitFrameClassTransportAudit

/-!
# The gauge half of the orbit frame class transport

`BridgeEntryStandardTarget.OrbitFrameClassTransport` has two fields.  Its
`gauge` field, as literally written, quantifies over the `SO(m+2)` loop `L`
*independently* of the gauge `Q`, and is therefore false
(`OrbitFrameClassTransportAudit.not_orbitFrameClassTransport`).

This file proves the intended statement.  For a smooth `SO(m+2)`-valued
codomain gauge `G`, every orbit `O` of a framed presentation `X` has a
canonical counterpart in the gauged presentation, and

`orbitFrameClass O' = orbitFrameClass O + loopClassZ2 (loop traced by G along O)`

(`orbitFrameClass_gaugeTransform`).  The shifting loop is
`G.orbitGaugeLoop V O : C(I, SO(m+2))`, the restriction of the gauge to the
orbit run once over its fundamental period — exactly the datum that the
`ActualFrameLoopMatch` discrepancy records.

`gauge_of_orbitGaugeLoop` states this in the shape of the `gauge` field, with
the loop `L` constrained to be the loop the gauge actually traces.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open scoped unitInterval

namespace Submission

namespace SmoothSOGauge

variable {n : ℕ} (G : SmoothSOGauge n)

theorem orbitBlockGaugeLoop_eq_blockLoop {X : FramedLevelSet n}
    (V : TamedField X) (O : V.OrbitIndex) :
    G.orbitBlockGaugeLoop V O = blockLoop (G.orbitGaugeLoop V O) := rfl

/-- **The gauge shift of the orbit frame class.**

A smooth `SO(n)`-valued codomain gauge shifts the `ZMod 2` frame class of every
orbit component by the stable class of the `SO(n)` loop it traces along that
component. -/
theorem orbitFrameClass_transform_normal (hn : 3 ≤ n) {X : FramedLevelSet n}
    (V : TamedField X) (U : TamedField (G.transform X)) (O : V.OrbitIndex) :
    U.orbitFrameClass (G.orbitIndexTransport V U O) =
      V.orbitFrameClass O +
        loopClassZ2 (G.orbitGaugeLoop V O) (G.orbitGaugeLoop_closed V O) := by
  rw [G.orbitFrameClass_transform V U O]
  congr 1
  rw [loopClassZ2_congr_fun (G.orbitBlockGaugeLoop_closed V O)
    (blockLoop_closed (G.orbitGaugeLoop_closed V O))
    (G.orbitBlockGaugeLoop_eq_blockLoop V O)]
  exact loopClassZ2_blockLoop hn (G.orbitGaugeLoop V O)
    (G.orbitGaugeLoop_closed V O)

end SmoothSOGauge

namespace BridgeEntryStandardTarget

open ConcreteConfigurationConfigure

/-- **The corrected `gauge` field.**

For a smooth `SO(m+2)`-valued codomain gauge `G` and any orbit `O` of `X`,
there is an orbit of the gauged presentation whose frame class is shifted by
the class of the loop `G` traces along `O`.  This is the statement the `gauge`
field of `OrbitFrameClassTransport` was meant to make; the literal field
quantifies `L` independently of the gauge and is refuted in
`Submission.OrbitFrameClassTransportAudit`. -/
theorem orbitFrameClass_gaugeTransform (m : ℕ) (hm : 0 < m)
    (X : FramedLevelSet (m + 2)) (G : SmoothSOGauge (m + 2))
    (O : (field m : TamedField X).OrbitIndex) :
    ∃ O' : (field m : TamedField (G.transform X)).OrbitIndex,
      (field m : TamedField (G.transform X)).orbitFrameClass O' =
        (field m : TamedField X).orbitFrameClass O +
          loopClassZ2 (G.orbitGaugeLoop (field m) O)
            (G.orbitGaugeLoop_closed (field m) O) :=
  ⟨G.orbitIndexTransport (field m) (field m) O,
    G.orbitFrameClass_transform_normal (by omega) (field m) (field m) O⟩

/-- The same statement in the shape of the `gauge` field of
`OrbitFrameClassTransport`, with the `SO(m+2)` loop `L` tied to the gauge as it
must be. -/
theorem gauge_of_orbitGaugeLoop (m : ℕ) (hm : 0 < m)
    (X : FramedLevelSet (m + 2)) (G : SmoothSOGauge (m + 2))
    (L : LocallySmoothCartesianSOLoop (m + 2))
    (O : (field m : TamedField X).OrbitIndex)
    (hL : L.loop = G.orbitGaugeLoop (field m) O) :
    ∃ O' : (field m :
        TamedField (X.gaugeTransform G.clm G.contDiff_clm G.bijective_clm)).OrbitIndex,
      (field m : TamedField
            (X.gaugeTransform G.clm G.contDiff_clm G.bijective_clm)).orbitFrameClass O' =
        (field m : TamedField X).orbitFrameClass O +
          loopClassZ2 L.loop L.closed := by
  obtain ⟨O', hO'⟩ := orbitFrameClass_gaugeTransform m hm X G O
  refine ⟨O', hO'.trans ?_⟩
  congr 1
  exact (loopClassZ2_congr_fun L.closed
    (G.orbitGaugeLoop_closed (field m) O) hL).symm

/-! ## The corrected transport statement -/

/-- **The corrected form of `OrbitFrameClassTransport`.**

The `isotopy` field is verbatim the one of
`BridgeEntryStandardTarget.OrbitFrameClassTransport` (which is true).  The
`gauge` field is the repaired one: the shifting loop `L` is required to be the
loop the gauge actually traces along the orbit, and the gauge is presented as a
smooth `SO(m+2)`-valued field (`SmoothSOGauge`), which is what
`SOFrameGauge`/`DefiningMapHomotopy.ofGauge` produce anyway.  Without that
constraint the statement is false — see
`OrbitFrameClassTransportAudit.not_orbitFrameClassTransport`. -/
structure OrbitFrameClassTransportCorrected (m : ℕ) : Prop where
  /-- Pullback along an ambient isotopy preserves the orbit frame class. -/
  isotopy : ∀ (X : FramedLevelSet (m + 2)) (Phi : SmoothAmbientIsotopy (m + 2))
    (O : (field m : TamedField X).OrbitIndex),
    ∃ O' : (field m : TamedField (Phi.pullback X)).OrbitIndex,
      (field m : TamedField (Phi.pullback X)).orbitFrameClass O' =
        (field m : TamedField X).orbitFrameClass O
  /-- An `SO(m+2)` codomain gauge shifts the orbit frame class by the class of
  the loop it traces along that orbit. -/
  gauge : ∀ (X : FramedLevelSet (m + 2)) (G : SmoothSOGauge (m + 2))
    (L : LocallySmoothCartesianSOLoop (m + 2))
    (O : (field m : TamedField X).OrbitIndex),
    L.loop = G.orbitGaugeLoop (field m) O →
    ∃ O' : (field m : TamedField (G.transform X)).OrbitIndex,
      (field m : TamedField (G.transform X)).orbitFrameClass O' =
        (field m : TamedField X).orbitFrameClass O +
          loopClassZ2 L.loop L.closed

/-- **The gauge half is proved; the isotopy half is the single residual.**

Supplying the ambient-isotopy invariance of the orbit frame class discharges
the whole corrected transport statement. -/
theorem orbitFrameClassTransportCorrected_of_isotopy (m : ℕ) (hm : 0 < m)
    (hiso : ∀ (X : FramedLevelSet (m + 2))
      (Phi : SmoothAmbientIsotopy (m + 2))
      (O : (field m : TamedField X).OrbitIndex),
      ∃ O' : (field m : TamedField (Phi.pullback X)).OrbitIndex,
        (field m : TamedField (Phi.pullback X)).orbitFrameClass O' =
          (field m : TamedField X).orbitFrameClass O) :
    OrbitFrameClassTransportCorrected m where
  isotopy := hiso
  gauge X G L O hL := gauge_of_orbitGaugeLoop m hm X G L O hL

end BridgeEntryStandardTarget

end Submission
