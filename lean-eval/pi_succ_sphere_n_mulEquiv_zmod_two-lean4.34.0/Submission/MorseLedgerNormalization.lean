import Mathlib
import Submission.BridgeLedgerPTAssembly
import Submission.SignedCobordismCategory
import Submission.EndpointDelta

/-!
# Normalization and geometric realization of Morse ledgers

The abstract ledger calculus is useful only after its entries have been tied to
actual signed framed level sets.  This file packages that tie without assuming
the final equality of stable homotopy classes.

For each ledger we choose a standard signed geometric presentation.  There are
then two genuinely local geometric tasks:

* normalize an arbitrary presentation with that ledger to the standard one;
* realize one elementary Morse step between standard presentations.

Identity, reversal and composition of signed cobordisms turn those local data
into a cobordism between arbitrary endpoints of every finite ledger trace.  In
particular this supplies the geometric field of `BridgeLedgerCobordismData`.

## Status audit and corrected contract (normalization wave)

The ledger-indexed contract in the first half of this file
(`MorseLedgerGeometricGenerators`, `ForwardMorseLedgerGeometricGenerators`)
turns out to be **unsatisfiable as stated**, for two independent reasons.

**(A) The `normalize` field is mathematically false.**  A
`SignedLedgerState n L` constrains only the ledger of the *positively*
labelled fiber components; its negative components are arbitrary.  But a
`SignedFramedLevelCobordism` keeps its sign label nonvanishing on the whole
cobordism surface, so every surface component has one constant sign and the
negatively labelled sheets form a framed cobordism of their own (formally:
`SignedFramedLevelCobordism.neg` below turns any signed cobordism into one
between the negated labels, so the positive-part delta machinery of
`Delta`/`DeltaFrameTransport` applies verbatim to the negative parts).  The
negative framed invariant `FiberSign.negativeDelta` is therefore preserved,
while two states with the same positive ledger `L` can have different
negative invariants (adjoin one negatively labelled circle of frame class `0`
or of frame class `1`).  No single choice of `standard L` can be a cobordism
target for both, so no term of `MorseLedgerGeometricGenerators n` exists.

**(B) The `standard` field is formally unbuildable for `L.length ≥ 2`.**
`FiberSign.positiveFrameLedger` enumerates orbit components through
`Fintype.equivFin`, a classical choice with no computational content, so the
exact `List` equality `sign.positiveFrameLedger field = L` demanded by
`SignedLedgerState` cannot be established for a prescribed list with two
distinct entries — only the multiset of entries is determined.  (No
downstream consumer ever uses the `ledger_eq` field of a standard state, so
this generality was never needed: traces only feed the endpoints' `delta`.)

The second half of this file replaces the ledger-indexed contract by the
satisfiable, parity-indexed contract `SignedDeltaNormalizationData`:

* standard states are indexed by the **pair** of invariants
  `(dpos, dneg) : ZMod 2 × ZMod 2` — at most one positive and one negative
  standard circle — instead of by raw ledgers;
* `normalize` sends an arbitrary signed presentation to the standard state of
  *its own* invariant pair.  This is exactly the (true) content of
  Pontryagin's Theorem 20 applied to each sign sheet.

Consuming the corrected contract requires one genuinely new bridge-level
fact, isolated as the hypothesis `south_matches` of
`SignedDeltaNormalizationData.toBridgeLedgerCobordismData`: bridges with equal
northern deltas have equal southern deltas.  (Classically both sheets are
Pontryagin fibers of the same plateaued sphere map, over `northPoint y` and
`southPointOf y`; the expected sharp statement is
`B.southDelta = B.northDelta` for every bridge.)  This obligation was
previously hidden — irrecoverably — inside the false `normalize` field.

## Attack plan for the remaining fields (multi-session)

1. `standardX/standardSign dpos dneg` (session ≥ 2): explicit two-circle
   states.  Class-`1` positive circle: `StandardBirth.targetFLS` (built, in
   `MorseLedgerCobordism`).  Class-`0` circle: once-twisted tube presentation
   via the `wCoord`/`rotP` machinery of `TubeCircle`/`TubeCollapse`; its
   `orbitFrameClass` computation is shared with the in-flight
   `TubeBridgeValues` frame identification.  Negative circles: same models
   with negated `FiberSign` (use `FiberSign.neg`).
2. Juxtaposition (session ≥ 2, foundational): no disjoint-union/spatial
   translation machinery exists anywhere in the repository.  Needed both to
   assemble multi-circle standard states and to adjoin unchanged tails to the
   local birth (`StandardBirth`) and saddle (`StandardSaddle`) models.
3. `normalize` (sessions ≥ 3): per orbit component, isotope to a standard
   round circle (flow/orbit machinery of `LevelOrbit`, tubular data of
   `TubeCircle`), normalize the frame through `π₁(SO(n+1)) ≅ ZMod 2`
   (`SOStable`), then reduce the circle count by standard saddle merges and
   kill the residue by standard deaths, tracking both sign sheets.
4. `south_matches` (unassigned): transport of the bridge fiber between the
   two regular values `northPoint y` and `southPointOf y` of `nprep`.
-/

noncomputable section

namespace Submission

variable {n : ℕ} {hn : 0 < n}

/-- A signed framed level set together with a tamed field whose positive
component ledger is the specified abstract ledger. -/
structure SignedLedgerState (n : ℕ) (L : MorseLedger) where
  X : FramedLevelSet n
  sign : FiberSign X
  field : TamedField X
  ledger_eq : sign.positiveFrameLedger field = L

namespace SignedLedgerState

/-- The actual geometric relation between two ledger states. -/
abbrev Cobordism {L R : MorseLedger}
    (A : SignedLedgerState n L) (B : SignedLedgerState n R) :=
  SignedFramedLevelCobordism A.sign B.sign

/-- Every bridge endpoint, with any tamed field, is a signed ledger state. -/
def ofBridge {z : StableSpherePi n} (B : BridgeData n z)
    (V : TamedField B.fls) : SignedLedgerState n (B.northFrameLedger V) where
  X := B.fls
  sign := B.fiberSign
  field := V
  ledger_eq := rfl

end SignedLedgerState

/-- Local geometric generators sufficient to realize all finite ledger traces.

This is strictly more local than the final bridge contract: `realizeStep` sees
only one birth/death/saddle/permutation at a time, while `normalize` is
independent of a chronological event schedule.

**Warning (normalization wave audit): this structure is uninhabited.**  Its
`normalize` field ignores the negatively labelled fiber components, whose
framed invariant is also preserved by signed cobordisms, and its `standard`
field demands an unprovable exact `List` equality; see the module docstring.
It is kept (with its splicing theorems) as documentation of the intended
architecture.  Use `SignedDeltaNormalizationData` below instead. -/
structure MorseLedgerGeometricGenerators (n : ℕ) where
  standard : (L : MorseLedger) → SignedLedgerState n L
  normalize : ∀ {L : MorseLedger} (A : SignedLedgerState n L),
    Nonempty (A.Cobordism (standard L))
  realizeStep : ∀ {L R : MorseLedger} (step : MorseLedgerStep L R),
    Nonempty ((standard L).Cobordism (standard R))

/-- A minimal directed set of local models.  Deaths and saddle splits are not
fields: they are obtained by reversing births and saddle merges.

**Warning: uninhabited for the same reasons as
`MorseLedgerGeometricGenerators`; see the module docstring.** -/
structure ForwardMorseLedgerGeometricGenerators (n : ℕ) where
  standard : (L : MorseLedger) → SignedLedgerState n L
  normalize : ∀ {L : MorseLedger} (A : SignedLedgerState n L),
    Nonempty (A.Cobordism (standard L))
  realizePerm : ∀ {L R : MorseLedger} (perm : L.Perm R),
    Nonempty ((standard L).Cobordism (standard R))
  realizeBirth : ∀ (tail : MorseLedger),
    Nonempty ((standard tail).Cobordism (standard (1 :: tail)))
  realizeSaddleMerge : ∀ (beta1 beta2 betahat : ZMod 2)
      (tail : MorseLedger) (hbeta : betahat = beta1 + beta2 + 1),
    Nonempty ((standard (beta1 :: beta2 :: tail)).Cobordism
      (standard (betahat :: tail)))

namespace ForwardMorseLedgerGeometricGenerators

/-- Add the reverse elementary moves to the directed local models. -/
def toGeometricGenerators (G : ForwardMorseLedgerGeometricGenerators n) :
    MorseLedgerGeometricGenerators n where
  standard := G.standard
  normalize := G.normalize
  realizeStep := by
    intro L R step
    cases step with
    | perm perm => exact G.realizePerm perm
    | birth _ => exact G.realizeBirth _
    | death _ =>
        exact SignedFramedLevelCobordism.nonempty_symm (G.realizeBirth _)
    | saddleMerge beta1 beta2 betahat tail hbeta =>
        exact G.realizeSaddleMerge beta1 beta2 betahat tail hbeta
    | saddleSplit beta1 beta2 betahat tail hbeta =>
        exact SignedFramedLevelCobordism.nonempty_symm
          (G.realizeSaddleMerge beta1 beta2 betahat tail hbeta)

end ForwardMorseLedgerGeometricGenerators

namespace MorseLedgerGeometricGenerators

/-- Chronologically splice the local standard-model cobordisms along an
arbitrary finite trace. -/
theorem realizeTrace (G : MorseLedgerGeometricGenerators n) :
    ∀ {L R : MorseLedger} (trace : MorseLedgerTrace L R),
      Nonempty ((G.standard L).Cobordism (G.standard R)) := by
  intro L R trace
  induction trace with
  | refl L =>
      exact SignedFramedLevelCobordism.nonempty_refl (G.standard L).sign
  | @cons L M R step tail ih =>
      exact SignedFramedLevelCobordism.nonempty_trans
        (G.realizeStep step) ih

/-- Normalize both endpoints, realize the trace between the standard models,
and reverse the normalization of the target. -/
theorem realizeBetween (G : MorseLedgerGeometricGenerators n)
    {L R : MorseLedger} (A : SignedLedgerState n L)
    (B : SignedLedgerState n R) (trace : MorseLedgerTrace L R) :
    Nonempty (A.Cobordism B) :=
  SignedFramedLevelCobordism.nonempty_trans (G.normalize A)
    (SignedFramedLevelCobordism.nonempty_trans (G.realizeTrace trace)
      (SignedFramedLevelCobordism.nonempty_symm (G.normalize B)))

/-- Specialization of `realizeBetween` to the two bridge presentations occurring
in the final inverse PT argument. -/
theorem realizeBridgeTrace (G : MorseLedgerGeometricGenerators n)
    {z z' : StableSpherePi n} (B : BridgeData n z) (B' : BridgeData n z')
    (V : TamedField B.fls) (V' : TamedField B'.fls)
    (trace : MorseLedgerTrace (B.northFrameLedger V)
      (B'.northFrameLedger V')) :
    Nonempty (SignedFramedLevelCobordism B.fiberSign B'.fiberSign) :=
  G.realizeBetween (SignedLedgerState.ofBridge B V)
    (SignedLedgerState.ofBridge B' V') trace

/-- Add the two explicit tube-value computations to the local geometric
generators and obtain the sharpened final bridge contract. -/
def toBridgeLedgerCobordismData (G : MorseLedgerGeometricGenerators n)
    (zeroClass oneClass : StableSpherePi n)
    (zero_ledger_value :
      ((chosenBridge hn zeroClass).northFrameLedger
        (chosenBridge hn zeroClass).canonicalTamedField).delta = 0)
    (one_ledger_value :
      ((chosenBridge hn oneClass).northFrameLedger
        (chosenBridge hn oneClass).canonicalTamedField).delta = 1) :
    BridgeLedgerCobordismData n hn where
  realizeCobordism := by
    intro z z' B B' V V' trace
    exact G.realizeBridgeTrace B B' V V' trace
  zeroClass := zeroClass
  oneClass := oneClass
  zero_ledger_value := zero_ledger_value
  one_ledger_value := one_ledger_value

/-- Final benchmark assembly directly from the local geometric generators and
the two explicit ledger values. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_generators
    (G : MorseLedgerGeometricGenerators n)
    (zeroClass oneClass : StableSpherePi n)
    (zero_ledger_value :
      ((chosenBridge hn zeroClass).northFrameLedger
        (chosenBridge hn zeroClass).canonicalTamedField).delta = 0)
    (one_ledger_value :
      ((chosenBridge hn oneClass).northFrameLedger
        (chosenBridge hn oneClass).canonicalTamedField).delta = 1)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (n + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (n + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  BridgeLedgerCobordismData.pi_succ_sphere_n_mulEquiv_zmod_two_of_bridgeLedgerCobordism
    (G.toBridgeLedgerCobordismData zeroClass oneClass
      zero_ledger_value one_ledger_value) x

end MorseLedgerGeometricGenerators

/-! ## Sign negation

Negating a fiber label exchanges the roles of the positive and negative
sheets.  This is the formal device that transfers every positive-sheet
statement to the negative sheets, and in particular makes the negative framed
invariant visible to the delta machinery without any new geometry. -/

namespace FiberSign

variable {X : FramedLevelSet n}

/-- Pointwise negation of a fiber sign label. -/
def neg (S : FiberSign X) : FiberSign X where
  toFun x := -S x
  continuous := S.continuous.neg
  nonzero x hx := neg_ne_zero.mpr (S.nonzero x hx)

@[simp] theorem neg_apply (S : FiberSign X)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : S.neg x = -S x :=
  rfl

@[simp] theorem neg_neg (S : FiberSign X) : S.neg.neg = S :=
  FiberSign.eq_of_toFun_eq (funext fun x => _root_.neg_neg (S x))

/-- The positive part of the negated label is the negative part. -/
theorem neg_positivePart (S : FiberSign X) :
    S.neg.positivePart = S.negativePart := by
  ext x
  constructor
  · rintro ⟨hx, hpos⟩
    rw [neg_apply] at hpos
    exact ⟨hx, neg_pos.mp hpos⟩
  · rintro ⟨hx, hneg⟩
    exact ⟨hx, neg_pos.mpr hneg⟩

/-- The framed invariant of the negatively labelled fiber components, with the
tamed-field choice fixed canonically.  By `SignedFramedLevelCobordism.neg` it
obeys the same cobordism calculus as `positiveDelta`. -/
def negativeDelta (S : FiberSign X) : ZMod 2 :=
  S.neg.positiveDelta

/-- Any tamed extension computes the canonical negative invariant. -/
theorem negativeDelta_eq (S : FiberSign X) (V : TamedField X) :
    S.negativeDelta = S.neg.positiveFramedDelta V :=
  S.neg.positiveDelta_eq V

end FiberSign

namespace SignedFramedLevelCobordism

variable {X₀ X₁ : FramedLevelSet n} {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}

/-- Negating the sign label of a signed cobordism.  The underlying framed
cobordism is unchanged; only the two sheets swap roles. -/
def neg (C : SignedFramedLevelCobordism S₀ S₁) :
    SignedFramedLevelCobordism S₀.neg S₁.neg where
  cobordism := C.cobordism
  source_eq := C.source_eq
  target_eq := C.target_eq
  toFun v := -C v
  continuous := C.continuous.neg
  nonzero := by
    intro v hv
    exact neg_ne_zero.mpr (C.nonzero v hv)
  collar_zero := by
    intro x t ht
    show -C (spaceTime x t) = -(S₀ x)
    exact congrArg Neg.neg (C.collar_zero x t ht)
  collar_one := by
    intro x t ht
    show -C (spaceTime x t) = -(S₁ x)
    exact congrArg Neg.neg (C.collar_one x t ht)

/-- Sheet exchange preserves the existence of signed cobordisms. -/
theorem nonempty_neg
    (h : Nonempty (SignedFramedLevelCobordism S₀ S₁)) :
    Nonempty (SignedFramedLevelCobordism S₀.neg S₁.neg) := by
  obtain ⟨C⟩ := h
  exact ⟨C.neg⟩

end SignedFramedLevelCobordism

/-! ## The corrected normalization contract

Standard states are indexed by the pair of framed invariants rather than by
raw component ledgers, and normalization matches **both** invariants.  This is
the satisfiable formulation of the Pontryagin normalization step; see the
module docstring for why the ledger-indexed contract above cannot hold. -/

/-- Geometric normalization data for signed framed level sets.

`standardSign dpos dneg` is one chosen signed presentation for each pair of
framed invariants — geometrically, at most one positively and one negatively
labelled standard circle.  `normalize` asserts that every signed presentation
admits a signed framed cobordism onto the standard state of its own invariant
pair: this is Pontryagin's Theorem 20 applied to the two sign sheets. -/
structure SignedDeltaNormalizationData (n : ℕ) where
  /-- The underlying standard framed level set for each invariant pair. -/
  standardX : ZMod 2 → ZMod 2 → FramedLevelSet n
  /-- The standard sign label. -/
  standardSign : (dpos dneg : ZMod 2) → FiberSign (standardX dpos dneg)
  /-- Every signed presentation is signed-cobordant to the standard state of
  its own positive and negative framed invariants. -/
  normalize : ∀ {X : FramedLevelSet n} (S : FiberSign X) (dpos dneg : ZMod 2),
    S.positiveDelta = dpos → S.negativeDelta = dneg →
    Nonempty (SignedFramedLevelCobordism S (standardSign dpos dneg))

namespace SignedDeltaNormalizationData

/-- Two signed presentations with equal positive and equal negative framed
invariants are signed-cobordant: normalize both to the common standard state. -/
theorem nonempty_cobordism_of_delta_eq (G : SignedDeltaNormalizationData n)
    {X Y : FramedLevelSet n} (S : FiberSign X) (T : FiberSign Y)
    (hpos : S.positiveDelta = T.positiveDelta)
    (hneg : S.negativeDelta = T.negativeDelta) :
    Nonempty (SignedFramedLevelCobordism S T) :=
  SignedFramedLevelCobordism.nonempty_trans
    (G.normalize S S.positiveDelta S.negativeDelta rfl rfl)
    (SignedFramedLevelCobordism.nonempty_symm
      (G.normalize T S.positiveDelta S.negativeDelta hpos.symm hneg.symm))

end SignedDeltaNormalizationData

/-! ## The configuration reduction kit

`SignedDeltaNormalizationData.normalize` is discharged in two stages.  The
geometric stage (`configure`) brings an arbitrary signed presentation onto a
standard configuration: finitely many standard circles with recorded frame
classes, positively labelled ones listed in `P`, negatively labelled ones in
`N`.  The combinatorial stage — realized here once and for all — reduces any
standard configuration to the canonical configuration of its invariant pair by
head saddle merges and deaths on each sign sheet separately, mirroring
`MorseLedger.trace_to_canonical` at the level of actual signed cobordisms.

The kit fields are exactly the still-missing geometric inputs: the standard
configurations and their invariants (explicit circle models + the
juxtaposition operator), the head merge and death moves (local Cassini saddle
and definite birth models + juxtaposition of the unchanged tail), and
`configure` (Pontryagin's Theorem 20 core: per-orbit isotopy and frame
normalization, via `NormalizeMoves`). -/

/-- Missing geometric inputs for the two-sheet normalization, packaged so that
the reduction induction can be discharged now. -/
structure ConfigurationReductionKit (n : ℕ) where
  /-- Underlying presentation of the standard configuration with positive
  circle classes `P` and negative circle classes `N`. -/
  configX : MorseLedger → MorseLedger → FramedLevelSet n
  /-- The sign label of a standard configuration. -/
  configSign : (P N : MorseLedger) → FiberSign (configX P N)
  /-- Every signed presentation lands on some standard configuration with its
  invariants recorded by the configuration ledgers. -/
  configure : ∀ {X : FramedLevelSet n} (S : FiberSign X),
    ∃ P N : MorseLedger,
      S.positiveDelta = P.delta ∧ S.negativeDelta = N.delta ∧
      Nonempty (SignedFramedLevelCobordism S (configSign P N))
  /-- Saddle merge of the two leading positive circles. -/
  mergePos : ∀ (beta1 beta2 : ZMod 2) (P N : MorseLedger),
    Nonempty (SignedFramedLevelCobordism (configSign (beta1 :: beta2 :: P) N)
      (configSign ((beta1 + beta2 + 1) :: P) N))
  /-- Death of a leading class-one positive circle. -/
  deathPos : ∀ (P N : MorseLedger),
    Nonempty (SignedFramedLevelCobordism (configSign (1 :: P) N)
      (configSign P N))
  /-- Saddle merge of the two leading negative circles. -/
  mergeNeg : ∀ (beta1 beta2 : ZMod 2) (P N : MorseLedger),
    Nonempty (SignedFramedLevelCobordism (configSign P (beta1 :: beta2 :: N))
      (configSign P ((beta1 + beta2 + 1) :: N)))
  /-- Death of a leading class-one negative circle. -/
  deathNeg : ∀ (P N : MorseLedger),
    Nonempty (SignedFramedLevelCobordism (configSign P (1 :: N))
      (configSign P N))

namespace ConfigurationReductionKit

variable (K : ConfigurationReductionKit n)

/-- Reduce the positive sheet of a standard configuration to canonical form by
head merges and one final death, exactly as in
`MorseLedger.trace_to_canonical`. -/
theorem reducePos (K : ConfigurationReductionKit n) :
    ∀ (P N : MorseLedger),
      Nonempty (SignedFramedLevelCobordism (K.configSign P N)
        (K.configSign (MorseLedger.canonical P.delta) N))
  | [], N => by
      rw [MorseLedger.delta_nil, MorseLedger.canonical_zero]
      exact SignedFramedLevelCobordism.nonempty_refl _
  | [beta], N => by
      rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) beta with hb | hb
      · subst hb
        have h : MorseLedger.canonical (MorseLedger.delta [(0 : ZMod 2)]) =
            [0] := by decide
        rw [h]
        exact SignedFramedLevelCobordism.nonempty_refl _
      · subst hb
        have h : MorseLedger.canonical (MorseLedger.delta [(1 : ZMod 2)]) =
            [] := by decide
        rw [h]
        exact K.deathPos [] N
  | beta1 :: beta2 :: P, N => by
      have hstep := K.mergePos beta1 beta2 P N
      have hdelta : MorseLedger.delta ((beta1 + beta2 + 1) :: P) =
          MorseLedger.delta (beta1 :: beta2 :: P) :=
        (MorseLedgerStep.saddleMerge beta1 beta2 _ P rfl).delta_eq.symm
      have htail := reducePos K ((beta1 + beta2 + 1) :: P) N
      rw [hdelta] at htail
      exact SignedFramedLevelCobordism.nonempty_trans hstep htail
  termination_by P _ => P.length
  decreasing_by simp_wf

/-- Reduce the negative sheet of a standard configuration to canonical form. -/
theorem reduceNeg (K : ConfigurationReductionKit n) :
    ∀ (P N : MorseLedger),
      Nonempty (SignedFramedLevelCobordism (K.configSign P N)
        (K.configSign P (MorseLedger.canonical N.delta)))
  | P, [] => by
      rw [MorseLedger.delta_nil, MorseLedger.canonical_zero]
      exact SignedFramedLevelCobordism.nonempty_refl _
  | P, [beta] => by
      rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) beta with hb | hb
      · subst hb
        have h : MorseLedger.canonical (MorseLedger.delta [(0 : ZMod 2)]) =
            [0] := by decide
        rw [h]
        exact SignedFramedLevelCobordism.nonempty_refl _
      · subst hb
        have h : MorseLedger.canonical (MorseLedger.delta [(1 : ZMod 2)]) =
            [] := by decide
        rw [h]
        exact K.deathNeg P []
  | P, beta1 :: beta2 :: N => by
      have hstep := K.mergeNeg beta1 beta2 P N
      have hdelta : MorseLedger.delta ((beta1 + beta2 + 1) :: N) =
          MorseLedger.delta (beta1 :: beta2 :: N) :=
        (MorseLedgerStep.saddleMerge beta1 beta2 _ N rfl).delta_eq.symm
      have htail := reduceNeg K P ((beta1 + beta2 + 1) :: N)
      rw [hdelta] at htail
      exact SignedFramedLevelCobordism.nonempty_trans hstep htail
  termination_by _ N => N.length
  decreasing_by simp_wf

/-- The kit discharges the corrected normalization contract: configure, then
reduce both sheets to canonical form. -/
def toSignedDeltaNormalizationData (K : ConfigurationReductionKit n) :
    SignedDeltaNormalizationData n where
  standardX dpos dneg :=
    K.configX (MorseLedger.canonical dpos) (MorseLedger.canonical dneg)
  standardSign dpos dneg :=
    K.configSign (MorseLedger.canonical dpos) (MorseLedger.canonical dneg)
  normalize := by
    intro X S dpos dneg hdp hdm
    subst hdp
    subst hdm
    obtain ⟨P, N, hP, hN, hcob⟩ := K.configure S
    have h1 := K.reducePos P N
    have h2 := K.reduceNeg (MorseLedger.canonical P.delta) N
    have hall :=
      SignedFramedLevelCobordism.nonempty_trans hcob
        (SignedFramedLevelCobordism.nonempty_trans h1 h2)
    rw [hP, hN]
    exact hall

end ConfigurationReductionKit

/-! ## Standard state building blocks

The four standard states of `SignedDeltaNormalizationData` contain at most one
positively and one negatively labelled standard circle.  This section provides
the component with no circles at all: the empty presentation, which realizes
the invariant pair `(0, 0)`.  The circle components are deferred to the
explicit tube models (attack plan, step 1). -/

private lemma euclideanSingle_ne_zero (n : ℕ) (hn : 0 < n) :
    EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) ≠ 0 := by
  intro h
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin n) => q ⟨0, hn⟩) h
  simp at h0

/-- The empty framed level set: a nonzero constant defining map. -/
def emptyFLS (n : ℕ) (hn : 0 < n) : FramedLevelSet n where
  g _ := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
  smooth := contDiff_const
  fiber_bounded := by
    have hempty : {v : EuclideanSpace ℝ (Fin (n + 1)) |
        EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) = 0} = ∅ := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact euclideanSingle_ne_zero n hn
    rw [show {v : EuclideanSpace ℝ (Fin (n + 1)) |
        (fun _ => EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) v = 0} =
      {v : EuclideanSpace ℝ (Fin (n + 1)) |
        EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) = 0} from rfl, hempty]
    exact Bornology.isBounded_empty
  regular := fun v hv => absurd hv (euclideanSingle_ne_zero n hn)

/-- The zero fiber of the empty presentation is empty. -/
theorem emptyFLS_fiber (n : ℕ) (hn : 0 < n) : (emptyFLS n hn).fiber = ∅ := by
  ext v
  simp only [FramedLevelSet.fiber, Set.mem_setOf_eq, Set.mem_empty_iff_false,
    iff_false]
  exact euclideanSingle_ne_zero n hn

/-- The constant positive label on the empty presentation. -/
def emptyFLSSign (n : ℕ) (hn : 0 < n) : FiberSign (emptyFLS n hn) where
  toFun _ := 1
  continuous := continuous_const
  nonzero _ _ := one_ne_zero

/-- Every selected delta sum vanishes over an empty fiber: there are no orbit
components at all. -/
theorem TamedField.deltaOn_eq_zero_of_fiber_eq_empty {X : FramedLevelSet n}
    (V : TamedField X) (hX : X.fiber = ∅)
    (A : Set (Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    V.deltaOn A = 0 := by
  have hempty : IsEmpty V.OrbitIndex := by
    refine ⟨fun O => ?_⟩
    obtain ⟨p, hp, -⟩ := V.mem_orbitFinset.mp O.2
    rw [hX] at hp
    exact absurd hp (Set.notMem_empty p)
  unfold TamedField.deltaOn
  exact Fintype.sum_eq_zero _ fun O => (hempty.false O).elim

/-- The canonical positive invariant of any label over an empty fiber is zero. -/
theorem FiberSign.positiveDelta_eq_zero_of_fiber_eq_empty
    {X : FramedLevelSet n} (S : FiberSign X) (hX : X.fiber = ∅) :
    S.positiveDelta = 0 :=
  TamedField.deltaOn_eq_zero_of_fiber_eq_empty _ hX _

/-- The canonical negative invariant of any label over an empty fiber is zero. -/
theorem FiberSign.negativeDelta_eq_zero_of_fiber_eq_empty
    {X : FramedLevelSet n} (S : FiberSign X) (hX : X.fiber = ∅) :
    S.negativeDelta = 0 :=
  FiberSign.positiveDelta_eq_zero_of_fiber_eq_empty S.neg hX

/-- The empty state realizes the invariant pair `(0, 0)`: positive invariant. -/
theorem emptyFLSSign_positiveDelta (n : ℕ) (hn : 0 < n) :
    (emptyFLSSign n hn).positiveDelta = 0 :=
  FiberSign.positiveDelta_eq_zero_of_fiber_eq_empty _ (emptyFLS_fiber n hn)

/-- The empty state realizes the invariant pair `(0, 0)`: negative invariant. -/
theorem emptyFLSSign_negativeDelta (n : ℕ) (hn : 0 < n) :
    (emptyFLSSign n hn).negativeDelta = 0 :=
  FiberSign.negativeDelta_eq_zero_of_fiber_eq_empty _ (emptyFLS_fiber n hn)

/-! ## Southern invariant of a bridge and the final assembly -/

namespace BridgeData

variable {z : StableSpherePi n}

/-- The framed invariant of the southern sheet of a bridge presentation. -/
def southDelta (B : BridgeData n z) : ZMod 2 :=
  B.fiberSign.negativeDelta

/-- The canonical northern invariant is the canonical positive invariant of
the bridge fiber sign. -/
theorem northDelta_eq_positiveDelta (B : BridgeData n z) :
    B.northDelta = B.fiberSign.positiveDelta :=
  rfl

end BridgeData

namespace SignedDeltaNormalizationData

/-- Assemble the sharpened final bridge contract from the corrected
normalization data.

Besides the two explicit tube-value computations this consumes exactly one
new geometric fact, `south_matches`: bridge presentations with equal northern
invariants have equal southern invariants.  Classically both sheets are
Pontryagin fibers of the same plateaued sphere map over the two regular
values `northPoint y` and `southPointOf y`, so the expected sharp form is
`B.southDelta = B.northDelta` for every bridge. -/
def toBridgeLedgerCobordismData (G : SignedDeltaNormalizationData n)
    (south_matches : ∀ {z z' : StableSpherePi n}
      (B : BridgeData n z) (B' : BridgeData n z'),
      B.northDelta = B'.northDelta → B.southDelta = B'.southDelta)
    (zeroClass oneClass : StableSpherePi n)
    (zero_ledger_value :
      ((chosenBridge hn zeroClass).northFrameLedger
        (chosenBridge hn zeroClass).canonicalTamedField).delta = 0)
    (one_ledger_value :
      ((chosenBridge hn oneClass).northFrameLedger
        (chosenBridge hn oneClass).canonicalTamedField).delta = 1) :
    BridgeLedgerCobordismData n hn where
  realizeCobordism := by
    intro z z' B B' V V' trace
    have hframed : B.northFramedDelta V = B'.northFramedDelta V' :=
      (B.nonempty_northLedgerTrace_iff B' V V').mp ⟨trace⟩
    have hnorth : B.northDelta = B'.northDelta := by
      rw [B.northDelta_eq V, B'.northDelta_eq V']
      exact hframed
    have hpos : B.fiberSign.positiveDelta = B'.fiberSign.positiveDelta := by
      rw [← B.northDelta_eq_positiveDelta, ← B'.northDelta_eq_positiveDelta]
      exact hnorth
    have hneg : B.fiberSign.negativeDelta = B'.fiberSign.negativeDelta :=
      south_matches B B' hnorth
    exact G.nonempty_cobordism_of_delta_eq B.fiberSign B'.fiberSign hpos hneg
  zeroClass := zeroClass
  oneClass := oneClass
  zero_ledger_value := zero_ledger_value
  one_ledger_value := one_ledger_value

/-- Final benchmark assembly from the corrected normalization contract, the
southern matching fact, and the two explicit ledger values. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_normalization
    (G : SignedDeltaNormalizationData n)
    (south_matches : ∀ {z z' : StableSpherePi n}
      (B : BridgeData n z) (B' : BridgeData n z'),
      B.northDelta = B'.northDelta → B.southDelta = B'.southDelta)
    (zeroClass oneClass : StableSpherePi n)
    (zero_ledger_value :
      ((chosenBridge hn zeroClass).northFrameLedger
        (chosenBridge hn zeroClass).canonicalTamedField).delta = 0)
    (one_ledger_value :
      ((chosenBridge hn oneClass).northFrameLedger
        (chosenBridge hn oneClass).canonicalTamedField).delta = 1)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (n + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (n + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  BridgeLedgerCobordismData.pi_succ_sphere_n_mulEquiv_zmod_two_of_bridgeLedgerCobordism
    (G.toBridgeLedgerCobordismData south_matches zeroClass oneClass
      zero_ledger_value one_ledger_value) x

end SignedDeltaNormalizationData

end Submission
