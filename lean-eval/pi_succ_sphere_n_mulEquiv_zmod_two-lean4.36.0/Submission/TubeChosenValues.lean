import Mathlib
import Submission.MorseLedgerNormalization
import Submission.TubeExplicitValues

/-!
# Transporting the explicit tube values to the chosen bridges

The coordinate calculation is performed on `tubeExplicitBridgeInDim`, whereas
the final invariant uses the globally selected `chosenBridge`.  The repository
already constructs a signed framed cobordism between those presentations.  This
file isolates the one genuinely Morse-theoretic input needed to transport the
computed value: positive `delta` is invariant under a signed cobordism.
-/

noncomputable section

namespace Submission

variable {n : ℕ}

/-- Global signed-cobordism invariance of the positive framed delta.  The Morse
position/event pipeline is intended to construct this datum. -/
structure SignedCobordismDeltaInvariant (n : ℕ) where
  eq_of_nonempty : ∀ {X Y : FramedLevelSet n}
    (S : FiberSign X) (T : FiberSign Y),
    Nonempty (SignedFramedLevelCobordism S T) →
      S.positiveDelta = T.positiveDelta

namespace SignedCobordismDeltaInvariant

/-- The global invariant transports the northern bridge value along any signed
bridge cobordism. -/
theorem northDelta_eq_of_nonempty (I : SignedCobordismDeltaInvariant n)
    {z z' : StableSpherePi n} (B : BridgeData n z) (B' : BridgeData n z')
    (h : Nonempty (SignedFramedLevelCobordism B.fiberSign B'.fiberSign)) :
    B.northDelta = B'.northDelta := by
  rw [B.northDelta_eq_positiveDelta, B'.northDelta_eq_positiveDelta]
  exact I.eq_of_nonempty B.fiberSign B'.fiberSign h

/-- The chosen bridge of the untwisted tube has ledger value zero. -/
theorem tubeDeltaZeroLedger_value (I : SignedCobordismDeltaInvariant n)
    (hn : 0 < n) (h2 : 2 ≤ n) :
    (tubeDeltaZeroLedger n hn h2).delta = 0 := by
  let B := tubeExplicitDeltaZeroBridge n h2
  have hcob : Nonempty (SignedFramedLevelCobordism B.fiberSign
      (tubeDeltaZeroBridge n hn h2).fiberSign) :=
    exists_signedCobordism_to_tubeDeltaZeroBridge n hn h2 B
  calc
    (tubeDeltaZeroLedger n hn h2).delta =
        (tubeDeltaZeroBridge n hn h2).northDelta :=
      tubeDeltaZeroLedger_delta_eq_northDelta n hn h2
    _ = B.northDelta := (I.northDelta_eq_of_nonempty B
      (tubeDeltaZeroBridge n hn h2) hcob).symm
    _ = 0 := tubeExplicitBridgeInDim_northDelta n h2 0

/-- The chosen bridge of the once-twisted tube has ledger value one. -/
theorem tubeDeltaOneLedger_value (I : SignedCobordismDeltaInvariant n)
    (hn : 0 < n) (h2 : 2 ≤ n) :
    (tubeDeltaOneLedger n hn h2).delta = 1 := by
  let B := tubeExplicitDeltaOneBridge n h2
  have hcob : Nonempty (SignedFramedLevelCobordism B.fiberSign
      (tubeDeltaOneBridge n hn h2).fiberSign) :=
    exists_signedCobordism_to_tubeDeltaOneBridge n hn h2 B
  calc
    (tubeDeltaOneLedger n hn h2).delta =
        (tubeDeltaOneBridge n hn h2).northDelta :=
      tubeDeltaOneLedger_delta_eq_northDelta n hn h2
    _ = B.northDelta := (I.northDelta_eq_of_nonempty B
      (tubeDeltaOneBridge n hn h2) hcob).symm
    _ = 1 := tubeExplicitBridgeInDim_northDelta n h2 1

/-- The actual chosen-bridge ledger fields required by final normalization are
therefore supplied by the two explicit tube models. -/
theorem tubeBridgeLedgerValues (I : SignedCobordismDeltaInvariant n)
    (hn : 0 < n) (h2 : 2 ≤ n) :
    ((chosenBridge hn (tubeDeltaZeroClass n h2)).northFrameLedger
        (chosenBridge hn (tubeDeltaZeroClass n h2)).canonicalTamedField).delta = 0 ∧
      ((chosenBridge hn (tubeDeltaOneClass n h2)).northFrameLedger
        (chosenBridge hn (tubeDeltaOneClass n h2)).canonicalTamedField).delta = 1 :=
  ⟨I.tubeDeltaZeroLedger_value hn h2, I.tubeDeltaOneLedger_value hn h2⟩

/-- Final assembly with the tube computations discharged.  The remaining
inputs are precisely signed delta normalization, southern-sheet matching, and
the global Morse invariance datum. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_geometric_kernels
    (I : SignedCobordismDeltaInvariant n)
    (G : SignedDeltaNormalizationData n)
    (south_matches : ∀ {z z' : StableSpherePi n}
      (B : BridgeData n z) (B' : BridgeData n z'),
      B.northDelta = B'.northDelta → B.southDelta = B'.southDelta)
    (hn : 0 < n) (h2 : 2 ≤ n)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (n + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (n + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) := by
  obtain ⟨hzero, hone⟩ := I.tubeBridgeLedgerValues hn h2
  exact G.pi_succ_sphere_n_mulEquiv_zmod_two_of_normalization south_matches
    (tubeDeltaZeroClass n h2) (tubeDeltaOneClass n h2) hzero hone x

end SignedCobordismDeltaInvariant

end Submission
