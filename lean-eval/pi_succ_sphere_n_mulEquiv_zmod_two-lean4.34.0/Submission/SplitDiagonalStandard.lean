import Mathlib
import Submission.StandardCircleMoveKit
import Submission.PieceKillInput

/-!
# An unconditional diagonal normal form for the ledger reduction

`StandardCircleMoveKit.nonempty_standard_to_diagonal` normalizes the standard
circle configuration of a ledger pair onto
`DiagonalStandardConfiguration.standard`.  Its only remaining input is the
`splitToOne` field of `StandardCircleMoveKit.PieceKillInput`: a signed
cobordism from the split compact Hopf pair
`StandardCircleLedgerConfiguration.zeroSplit` to the harmonized once-twisted
explicit bridge `DiagonalStandardConfiguration.one`.  That connector is a
genuinely new framed-cobordism theorem (the Pontryagin--Thom class of the
Hopf pair) and is not available in this development.

The observation exploited here is that the terminal object of the reduction is
only a *normal form*: the classification argument uses nothing about it beyond

* it depends on the ledger pair through the single invariant `P.delta`;
* its two signed sheets realize that invariant.

`DiagonalStandardConfiguration.one` is not the only presentation with those
properties.  The split Hopf pair `zeroSplit` has positive ledger `[0]` and
negative ledger `[0]` *unconditionally* (`zeroSplit_positiveLedger`,
`zeroSplit_negativeLedger`), hence both of its deltas are `1`; whereas the
matching statement for `DiagonalStandardConfiguration.one` on the negative
sheet (`one_negativeDelta`) still needs a `SignedCobordismDeltaInvariant`.

So we keep the standard circle configuration exactly as it is — its class-zero
odd piece stays `zeroSplit`, which is what makes its ledger computation work —
and change the *diagonal standard* instead: `standardSucc k 1` is declared to
be `zeroSplit k`.  The terminal step of the reduction then becomes a reflexive
connector, and the whole standard-to-diagonal normalization becomes
unconditional: the only geometric inputs left are the two *proved* kills
`PieceKill.exists_oneKill` and `PieceKill.exists_saddleTargetKill`.

Main results:

* `killable_onePos`, `killable_oneNeg`, `killable_zeroPairPos`,
  `killable_zeroPairNeg` — the four reducible standard pieces are killable with
  no hypothesis at all (the `PieceKillInput` argument of their
  `StandardCircleMoveKit` counterparts is discharged);
* `standard_positiveDelta`, `standard_negativeDelta` — the new normal form
  realizes its index on both sheets, with no invariance datum;
* `nonempty_standard_to_diagonal` — the unconditional analogue of
  `StandardCircleMoveKit.nonempty_standard_to_diagonal`;
* `finish_connector` — the unconditional analogue of
  `StandardCircleMoveKit.finish_connector`;
* `nonempty_normalize` — a bridge fiber with an entry connector is signed
  cobordant to the normal form of its northern delta;
* `nonempty_comparison` — two bridge fibers with entry connectors and equal
  northern delta are signed cobordant.  This is the conclusion the final
  classification consumes, now free of `splitToOne`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

namespace Submission
namespace SplitDiagonalStandard

open Set Function Metric
open ConcreteConfigurationMorseReduction

/-! ## The four reducible pieces are killable unconditionally -/

theorem killable_onePos (k : ℕ) (hm : 0 < k + 1) :
    StandardCircleMoveKit.Killable (CompactBirth.background_ne_zero (k + 2))
      (StandardCircleLedgerConfiguration.onePos (k + 1)) := by
  apply StandardCircleMoveKit.killable_of_chain (k + 1) rfl rfl
  exact PieceKill.exists_oneKill (k + 1) hm

theorem killable_oneNeg (k : ℕ) (hm : 0 < k + 1) :
    StandardCircleMoveKit.Killable (CompactBirth.background_ne_zero (k + 2))
      (StandardCircleLedgerConfiguration.oneNeg (k + 1)) := by
  apply StandardCircleMoveKit.killable_of_chain_neg (k + 1) rfl rfl
  obtain ⟨C, hC⟩ := PieceKill.exists_oneKill (k + 1) hm
  exact ⟨StandardCircleMoveKit.retype C.neg
    (StandardCircleLedgerConfiguration.oneNeg (k + 1)).sign
    (CompactBirth.targetSign (k + 2)).neg rfl rfl (fun _ => rfl)
    (fun _ => rfl),
    StandardCircleMoveKit.retype_flat
      (StandardCircleMoveKit.spatialFlatOutside_neg hC)⟩

theorem killable_zeroPairPos (k : ℕ) (hm : 0 < k + 1) :
    StandardCircleMoveKit.Killable (CompactBirth.background_ne_zero (k + 2))
      (StandardCircleLedgerConfiguration.zeroPairPos k) := by
  apply StandardCircleMoveKit.killable_of_chain (k + 1) rfl rfl
  obtain ⟨C', hC'⟩ := PieceKill.exists_saddleTargetKill (k + 1) hm
  set Cz := StandardCircleMoveKit.retype
    (CompactHopfPairPantsFrameLedger.zeroPairSaddleModel (k + 1) hm).cobordism
    (StandardCircleLedgerConfiguration.zeroPairPos k).sign
    (CompactHopfPairPantsFrameLedger.zeroPairSaddleModel
      (k + 1) hm).target.sign
    rfl rfl (fun _ => rfl) (fun _ => rfl) with hCzdef
  refine ⟨Cz.trans C', ?_⟩
  have hZflat : (CompactHopfPairPantsFrameLedger.zeroPairSaddleModel
      (k + 1) hm).cobordism.SpatialFlatOutside
      (ConcreteConfigurationMorseReduction.compactBackground (k + 1)) 0 2 :=
    (CompactHopfPairPantsFrameLedger.zeroPairSaddleModel (k + 1) hm).flatOutside
  have hCzflat : Cz.SpatialFlatOutside
      (ConcreteConfigurationMorseReduction.compactBackground (k + 1)) 0 2 :=
    StandardCircleMoveKit.retype_flat hZflat
  have h := StandardCircleMoveKit.spatialFlatOutside_trans hCzflat hC'
  apply StandardCircleMoveKit.spatialFlatOutside_mono_radius h
  apply max_le <;> norm_num

theorem killable_zeroPairNeg (k : ℕ) (hm : 0 < k + 1) :
    StandardCircleMoveKit.Killable (CompactBirth.background_ne_zero (k + 2))
      (StandardCircleLedgerConfiguration.zeroPairNeg k) := by
  apply StandardCircleMoveKit.killable_of_chain_neg (k + 1) rfl rfl
  obtain ⟨C', hC'⟩ := PieceKill.exists_saddleTargetKill (k + 1) hm
  set Cz := StandardCircleMoveKit.retype
    ((CompactHopfPairPantsFrameLedger.zeroPairSaddleModel
      (k + 1) hm).cobordism.trans C').neg
    (StandardCircleLedgerConfiguration.zeroPairNeg k).sign
    (CompactBirth.targetSign (k + 2)).neg
    rfl rfl (fun _ => rfl) (fun _ => rfl) with hCzdef
  refine ⟨Cz, ?_⟩
  have hZflat : (CompactHopfPairPantsFrameLedger.zeroPairSaddleModel
      (k + 1) hm).cobordism.SpatialFlatOutside
      (ConcreteConfigurationMorseReduction.compactBackground (k + 1)) 0 2 :=
    (CompactHopfPairPantsFrameLedger.zeroPairSaddleModel (k + 1) hm).flatOutside
  have h := StandardCircleMoveKit.spatialFlatOutside_trans hZflat hC'
  have h' := StandardCircleMoveKit.spatialFlatOutside_mono_radius h
    (by apply max_le <;> norm_num :
      max 2 (5 / 2) ≤ (5 / 2 : ℝ))
  have hCzflat : Cz.SpatialFlatOutside
      (ConcreteConfigurationMorseReduction.compactBackground (k + 1)) 0
      (5 / 2) :=
    StandardCircleMoveKit.retype_flat
      (StandardCircleMoveKit.spatialFlatOutside_neg h')
  exact hCzflat

/-! ## The split diagonal normal form -/

/-- The diagonal normal form in codimension `k + 3`: the empty presentation
for invariant `0`, the split compact Hopf pair for invariant `1`. -/
def standardSucc (k : ℕ) (d : ZMod 2) :
    FlatSignedConfiguration (k + 3) (compactBackground (k + 1)) :=
  if d = 0 then DiagonalStandardConfiguration.zero (k + 1)
  else StandardCircleLedgerConfiguration.zeroSplit k

theorem standardSucc_zero (k : ℕ) :
    standardSucc k 0 = DiagonalStandardConfiguration.zero (k + 1) := by
  unfold standardSucc
  rw [ite_eq_left rfl]

theorem standardSucc_one (k : ℕ) :
    standardSucc k 1 = StandardCircleLedgerConfiguration.zeroSplit k := by
  unfold standardSucc
  rw [ite_eq_right (by decide : ¬((1 : ZMod 2) = 0))]

/-- The dimension-generic wrapper. -/
def standard (m : ℕ) (hm : 0 < m) (d : ZMod 2) :
    FlatSignedConfiguration (m + 2) (compactBackground m) :=
  match m, hm with
  | (k + 1), _ => standardSucc k d

theorem standard_succ (k : ℕ) (hm : 0 < k + 1) (d : ZMod 2) :
    standard (k + 1) hm d = standardSucc k d := rfl

/-! ## Both sheets realize the index, with no invariance datum -/

theorem zeroSplit_positiveDelta (k : ℕ) :
    (StandardCircleLedgerConfiguration.zeroSplit k).sign.positiveDelta = 1 := by
  rw [ConcreteConfigurationConfigure.positiveDelta_eq_positiveLedger_delta,
    ← FlatSignedConfiguration.positiveLedger_eq_configure,
    StandardCircleLedgerConfiguration.zeroSplit_positiveLedger]
  decide

theorem zeroSplit_negativeDelta (k : ℕ) :
    (StandardCircleLedgerConfiguration.zeroSplit k).sign.negativeDelta = 1 := by
  rw [ConcreteConfigurationConfigure.negativeDelta_eq_negativeLedger_delta,
    ← FlatSignedConfiguration.negativeLedger_eq_configure,
    StandardCircleLedgerConfiguration.zeroSplit_negativeLedger]
  decide

theorem standardSucc_positiveDelta (k : ℕ) (d : ZMod 2) :
    (standardSucc k d).sign.positiveDelta = d := by
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) d with rfl | rfl
  · rw [standardSucc_zero]
    exact DiagonalStandardConfiguration.zero_positiveDelta (k + 1)
  · rw [standardSucc_one]
    exact zeroSplit_positiveDelta k

theorem standardSucc_negativeDelta (k : ℕ) (d : ZMod 2) :
    (standardSucc k d).sign.negativeDelta = d := by
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) d with rfl | rfl
  · rw [standardSucc_zero]
    exact DiagonalStandardConfiguration.zero_negativeDelta (k + 1)
  · rw [standardSucc_one]
    exact zeroSplit_negativeDelta k

/-- **The normal form realizes its index on the positive sheet.** -/
theorem standard_positiveDelta (m : ℕ) (hm : 0 < m) (d : ZMod 2) :
    (standard m hm d).sign.positiveDelta = d := by
  match m, hm with
  | (k + 1), _ => exact standardSucc_positiveDelta k d

/-- **The normal form realizes its index on the negative sheet.**  Unlike
`DiagonalStandardConfiguration.standard_negativeDelta` this needs no
`SignedCobordismDeltaInvariant`. -/
theorem standard_negativeDelta (m : ℕ) (hm : 0 < m) (d : ZMod 2) :
    (standard m hm d).sign.negativeDelta = d := by
  match m, hm with
  | (k + 1), _ => exact standardSucc_negativeDelta k d

/-! ## The unconditional standard-to-diagonal reduction -/

theorem standardSucc_to_diagonal (k : ℕ) (hm : 0 < k + 1) (P N : MorseLedger) :
    SignedConnector
      (StandardCircleLedgerConfiguration.flatConfigOfLedgersSucc k P N).sign
      (standardSucc k P.delta).sign := by
  classical
  have hkill : ∀ q ∈ (List.replicate (P.count 1)
        (StandardCircleLedgerConfiguration.onePos (k + 1)) ++
      List.replicate (N.count 1)
        (StandardCircleLedgerConfiguration.oneNeg (k + 1)) ++
      List.replicate (P.count 0 / 2)
        (StandardCircleLedgerConfiguration.zeroPairPos k) ++
      List.replicate (N.count 0 / 2)
        (StandardCircleLedgerConfiguration.zeroPairNeg k)),
      StandardCircleMoveKit.Killable
        (CompactBirth.background_ne_zero (k + 2)) q := by
    intro q hq
    simp only [List.mem_append, List.mem_replicate] at hq
    rcases hq with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩
    · exact killable_onePos k hm
    · exact killable_oneNeg k hm
    · exact killable_zeroPairPos k hm
    · exact killable_zeroPairNeg k hm
  have hdelta : P.delta = ((P.count (0 : ZMod 2) % 2 : ℕ) : ZMod 2) :=
    (StandardCircleLedgerConfiguration.delta_eq_count_zero P).trans
      (ZMod.natCast_mod _ 2).symm
  rcases Nat.mod_two_eq_zero_or_one (P.count (0 : ZMod 2)) with he | he
  · -- delta zero: everything is killable
    have hd0 : P.delta = 0 := by
      rw [hdelta, he]
      simp
    have hstd : standardSucc k P.delta =
        DiagonalStandardConfiguration.zero (k + 1) := by
      rw [hd0, standardSucc_zero]
    rw [hstd]
    have hlist : StandardCircleLedgerConfiguration.pieces k P N =
        List.replicate (P.count 1)
          (StandardCircleLedgerConfiguration.onePos (k + 1)) ++
        List.replicate (N.count 1)
          (StandardCircleLedgerConfiguration.oneNeg (k + 1)) ++
        List.replicate (P.count 0 / 2)
          (StandardCircleLedgerConfiguration.zeroPairPos k) ++
        List.replicate (N.count 0 / 2)
          (StandardCircleLedgerConfiguration.zeroPairNeg k) := by
      show _ ++ List.replicate (P.count 0 % 2)
        (StandardCircleLedgerConfiguration.zeroSplit k) = _
      rw [he]
      simp
    show SignedConnector
      (FlatSignedConfiguration.assemble _
        (CompactBirth.background_ne_zero (k + 2))
        (StandardCircleLedgerConfiguration.pieces k P N)).sign
      (DiagonalStandardConfiguration.zero (k + 1)).sign
    rw [hlist]
    cases hL : List.replicate (P.count 1)
        (StandardCircleLedgerConfiguration.onePos (k + 1)) ++
      List.replicate (N.count 1)
        (StandardCircleLedgerConfiguration.oneNeg (k + 1)) ++
      List.replicate (P.count 0 / 2)
        (StandardCircleLedgerConfiguration.zeroPairPos k) ++
      List.replicate (N.count 0 / 2)
        (StandardCircleLedgerConfiguration.zeroPairNeg k) with
      | nil => exact SignedConnector.refl _
      | cons Ahead t =>
        have hK := StandardCircleMoveKit.killable_assembleFrom
          (CompactBirth.background_ne_zero (k + 2)) Ahead t
          (hkill Ahead (by rw [hL]; simp))
          (fun r hr => hkill r (by rw [hL]; exact List.mem_cons_of_mem _ hr))
        obtain ⟨C, -⟩ := hK
        exact ⟨C⟩
  · -- delta one: the split survives at the end of the list, and it *is* the
    -- normal form
    have hd1 : P.delta = 1 := by
      rw [hdelta, he]
      simp
    have hstd : standardSucc k P.delta =
        StandardCircleLedgerConfiguration.zeroSplit k := by
      rw [hd1, standardSucc_one]
    rw [hstd]
    have hsplit : SignedConnector
        (StandardCircleLedgerConfiguration.zeroSplit k).sign
        (StandardCircleLedgerConfiguration.zeroSplit k).sign :=
      SignedConnector.refl _
    have hlist : StandardCircleLedgerConfiguration.pieces k P N =
        (List.replicate (P.count 1)
          (StandardCircleLedgerConfiguration.onePos (k + 1)) ++
        List.replicate (N.count 1)
          (StandardCircleLedgerConfiguration.oneNeg (k + 1)) ++
        List.replicate (P.count 0 / 2)
          (StandardCircleLedgerConfiguration.zeroPairPos k) ++
        List.replicate (N.count 0 / 2)
          (StandardCircleLedgerConfiguration.zeroPairNeg k)) ++
        [StandardCircleLedgerConfiguration.zeroSplit k] := by
      show _ ++ List.replicate (P.count 0 % 2)
        (StandardCircleLedgerConfiguration.zeroSplit k) = _
      rw [he]
      simp
    show SignedConnector
      (FlatSignedConfiguration.assemble _
        (CompactBirth.background_ne_zero (k + 2))
        (StandardCircleLedgerConfiguration.pieces k P N)).sign
      (StandardCircleLedgerConfiguration.zeroSplit k).sign
    rw [hlist]
    cases hL : List.replicate (P.count 1)
        (StandardCircleLedgerConfiguration.onePos (k + 1)) ++
      List.replicate (N.count 1)
        (StandardCircleLedgerConfiguration.oneNeg (k + 1)) ++
      List.replicate (P.count 0 / 2)
        (StandardCircleLedgerConfiguration.zeroPairPos k) ++
      List.replicate (N.count 0 / 2)
        (StandardCircleLedgerConfiguration.zeroPairNeg k) with
      | nil =>
        simp only [List.nil_append]
        exact hsplit
      | cons Ahead t =>
        have hfold : FlatSignedConfiguration.assemble _
            (CompactBirth.background_ne_zero (k + 2))
            ((Ahead :: t) ++ [StandardCircleLedgerConfiguration.zeroSplit k]) =
            FlatSignedConfiguration.cons
              (CompactBirth.background_ne_zero (k + 2))
              (FlatSignedConfiguration.assembleFrom
                (CompactBirth.background_ne_zero (k + 2)) Ahead t)
              (StandardCircleLedgerConfiguration.zeroSplit k) := by
          show FlatSignedConfiguration.assembleFrom _ Ahead
            (t ++ [StandardCircleLedgerConfiguration.zeroSplit k]) = _
          rw [FlatSignedConfiguration.assembleFrom, List.foldl_append]
          rfl
        rw [hfold]
        have hKF := StandardCircleMoveKit.killable_assembleFrom
          (CompactBirth.background_ne_zero (k + 2)) Ahead t
          (hkill Ahead (by rw [hL]; simp))
          (fun r hr => hkill r (by rw [hL]; exact List.mem_cons_of_mem _ hr))
        exact SignedConnector.trans
          (StandardCircleMoveKit.connector_cons_of_killable
            (CompactBirth.background_ne_zero (k + 2)) hKF)
          hsplit

/-- **The unconditional standard-to-diagonal connector.**  From the standard
circle configuration of any ledger pair to the split diagonal normal form of
its positive invariant.  No `PieceKillInput`, hence no `splitToOne`. -/
theorem nonempty_standard_to_diagonal (m : ℕ) (hm : 0 < m) (P N : MorseLedger) :
    SignedConnector
      (StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm P N).sign
      (standard m hm P.delta).sign := by
  match m, hm with
  | (k + 1), hm => exact standardSucc_to_diagonal k hm P N

/-- **The finish connector** of the ledger trace recursion, for the split
normal form. -/
theorem finish_connector (m : ℕ) (hm : 0 < m) (P N : MorseLedger) :
    SignedConnector
      (ConcreteConfigurationBridgeCobordismTrace.standardState m hm
        (MorseLedger.canonical P.delta) (MorseLedger.canonical N.delta)).sign
      (standard m hm P.delta).sign := by
  have h := nonempty_standard_to_diagonal m hm
    (MorseLedger.canonical P.delta) (MorseLedger.canonical N.delta)
  rw [MorseLedger.delta_canonical] at h
  exact h

/-! ## Bridge normalization and comparison -/

/-- A bridge fiber with an entry connector to the standard circle
configuration of its own ledgers is signed cobordant to the split normal form
of its northern delta. -/
theorem nonempty_normalize {m : ℕ} {z : StableSpherePi (m + 2)}
    {B : BridgeData (m + 2) z} (hm : 0 < m)
    (entry : SignedConnector B.fiberSign
      (StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm
        (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
        (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign)).sign) :
    Nonempty (SignedFramedLevelCobordism B.fiberSign
      (standard m hm B.northDelta).sign) := by
  have hindex :
      (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign).delta =
        B.northDelta := by
    calc
      (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign).delta =
          B.fiberSign.positiveDelta :=
        (ConcreteConfigurationConfigure.positiveDelta_eq_positiveLedger_delta
          m B.fiberSign).symm
      _ = B.northDelta := B.northDelta_eq_positiveDelta.symm
  have h := SignedConnector.trans entry
    (nonempty_standard_to_diagonal m hm
      (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
      (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign))
  rw [hindex] at h
  exact h

/-- **The comparison theorem.**  Two bridge fibers with entry connectors and
equal northern delta are signed cobordant.  This is exactly what the final
classification consumes from the configuration calculus, and it no longer
mentions `splitToOne`. -/
theorem nonempty_comparison {m : ℕ}
    {z₁ z₂ : StableSpherePi (m + 2)}
    {B₁ : BridgeData (m + 2) z₁} {B₂ : BridgeData (m + 2) z₂} (hm : 0 < m)
    (entry₁ : SignedConnector B₁.fiberSign
      (StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm
        (ConcreteConfigurationConfigure.positiveLedger m B₁.fiberSign)
        (ConcreteConfigurationConfigure.negativeLedger m B₁.fiberSign)).sign)
    (entry₂ : SignedConnector B₂.fiberSign
      (StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm
        (ConcreteConfigurationConfigure.positiveLedger m B₂.fiberSign)
        (ConcreteConfigurationConfigure.negativeLedger m B₂.fiberSign)).sign)
    (hdelta : B₁.northDelta = B₂.northDelta) :
    Nonempty (SignedFramedLevelCobordism B₁.fiberSign B₂.fiberSign) := by
  have h₁ := nonempty_normalize hm entry₁
  have h₂ := nonempty_normalize hm entry₂
  rw [hdelta] at h₁
  exact SignedConnector.trans h₁ (SignedConnector.symm h₂)

end SplitDiagonalStandard
end Submission
