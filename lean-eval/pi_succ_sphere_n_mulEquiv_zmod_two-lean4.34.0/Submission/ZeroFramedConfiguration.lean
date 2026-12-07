import Mathlib
import Submission.BridgeSouthDelta
import Submission.MorseLedgerCobordism

/-!
# A genuine configuration containing a class-zero framed circle

A single class-zero circle contributes `0 + 1 = 1` to the framed
one-manifold invariant.  It therefore cannot occur by itself in the spatially
flat, null-total presentation used by the configuration calculus.  The
explicit once-twisted tube bridge is the minimal already-constructed remedy:
its northern sheet is exactly one class-zero circle, while its southern sheet
is the compensating tail.

This file turns that observation into usable geometry.  It proves that the
northern ledger is literally `[0]` (not merely that its delta is one), that the
native bridge presentation is flat outside a ball, and, from the existing
signed-cobordism invariant, that the southern tail has delta one and hence is
nonempty.  No new assumption-bearing contract is introduced.
-/

noncomputable section

namespace Submission

open Set Function Metric

/-! ## Every bridge presentation is flat at spatial infinity -/

namespace BridgeData

variable {n : ℕ} {z : StableSpherePi n}

/-- The native nonzero background of a bridge presentation. -/
def flatBackground (B : BridgeData n z) : EuclideanSpace ℝ (Fin n) :=
  -B.y

theorem flatBackground_ne_zero (B : BridgeData n z) :
    B.flatBackground ≠ 0 :=
  neg_ne_zero.mpr B.y_ne_zero

/-- A bridge defining map is literally `-y` outside the ball of radius `n+2`.
This upgrades the boundedness argument built into `bridgeFLS` to the exact
flatness needed by the juxtaposition API. -/
theorem flatOutside_native (B : BridgeData n z) :
    B.fls.FlatOutside B.flatBackground 0 (n + 2 : ℝ) := by
  intro x hx
  have hcollar : WithLp.ofLp x ∈ closedAmbientCollar (Fin (n + 1)) := by
    by_contra hnc
    have hcoord : ∀ i, |x i| ≤ 1 := by
      intro i
      have hnot : ¬(x i ≤ 1 / 5 ∨ 4 / 5 ≤ x i) :=
        fun h => hnc ⟨i, h⟩
      rw [not_or, not_le, not_le] at hnot
      exact abs_le.mpr ⟨by linarith [hnot.1], by linarith [hnot.2]⟩
    have hnorm : ‖x‖ ≤ n + 1 := by
      have hsq : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := norm_sq_eq_sum x
      have hsum : (∑ i, x i ^ 2) ≤ ∑ _i : Fin (n + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hi := hcoord i
        nlinarith [abs_nonneg (x i), sq_abs (x i)]
      have hone : (∑ _i : Fin (n + 1), (1 : ℝ)) = n + 1 := by simp
      have hsq' : ‖x‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hn1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        calc
          ‖x‖ ^ 2 = ∑ i, x i ^ 2 := hsq
          _ ≤ n + 1 := hsum.trans_eq hone
          _ ≤ ((n : ℝ) + 1) ^ 2 := hn1
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith [norm_nonneg x]
    rw [dist_zero_right] at hx
    linarith
  change bridgeHMapE B.approx x - B.y = -B.y
  have hzero : bridgeHMapE B.approx x = 0 :=
    bridgeHMap_of_mem_collar B.approx hcollar
  rw [hzero, zero_sub]

end BridgeData

namespace FiberSign

/-- The invariant obstruction behind the compensating tail: a presentation
whose total framed delta vanishes cannot have total frame ledger `[0]`, since a
single class-zero circle contributes one. -/
theorem allPositiveFrameLedger_ne_single_zero_of_delta_eq_zero
    {n : ℕ} {Y : FramedLevelSet n} (V : TamedField Y)
    (htotal : (allPositive Y).positiveDelta = 0) :
    (allPositive Y).positiveFrameLedger V ≠ [(0 : ZMod 2)] := by
  intro hledger
  have hdelta := (allPositive Y).positiveFrameLedger_delta V
  have hframed : (allPositive Y).positiveFramedDelta V = 0 := by
    rw [← (allPositive Y).positiveDelta_eq V]
    exact htotal
  rw [hledger, hframed] at hdelta
  norm_num [MorseLedger.delta] at hdelta

end FiberSign

/-! ## The explicit class-zero component and its compensating tail -/

namespace ZeroFramedConfiguration

variable (m : ℕ)

/-- The once-twisted explicit bridge; its northern frame class is zero. -/
abbrev bridge : BridgeData (m + 2) (tubeThomStableClass (m := m) 1) :=
  tubeExplicitBridge (m := m) 1

/-- The actual signed framed level set used for the class-zero component. -/
abbrev X : FramedLevelSet (m + 2) := (bridge m).fls

/-- Northern points are positive and the compensating southern tail is
negative. -/
abbrev sign : FiberSign (X m) := (bridge m).fiberSign

/-- A fixed tamed field used to state the literal component ledger. -/
abbrev field : TamedField (X m) := (bridge m).canonicalTamedField

/-- The unique northern orbit. -/
abbrev zeroOrbit : (field m).OrbitIndex :=
  tubeExplicitBridgeNorthOrbitIndex 1 (field m)

/-- The distinguished orbit is selected by the positive sheet. -/
theorem zeroOrbit_mem_positiveCollection :
    ((zeroOrbit m : (field m).OrbitIndex) :
      Set (EuclideanSpace ℝ (Fin (m + 3)))) ∈
        (sign m).positiveOrbitCollection (field m) := by
  change ((zeroOrbit m : (field m).OrbitIndex) :
      Set (EuclideanSpace ℝ (Fin (m + 3)))) ∈
    (bridge m).northOrbitCollection (field m)
  rw [tubeExplicitBridge_mem_northOrbitCollection_iff 1 (field m)]

/-- The positive sheet contains no other orbit. -/
theorem mem_positiveCollection_iff (O : (field m).OrbitIndex) :
    ((O : (field m).OrbitIndex) : Set (EuclideanSpace ℝ (Fin (m + 3)))) ∈
        (sign m).positiveOrbitCollection (field m) ↔
      O = zeroOrbit m := by
  change ((O : (field m).OrbitIndex) :
      Set (EuclideanSpace ℝ (Fin (m + 3)))) ∈
      (bridge m).northOrbitCollection (field m) ↔ O = zeroOrbit m
  exact tubeExplicitBridge_mem_northOrbitCollection_iff 1 (field m) O

/-- The explicit once-twisted tube has northern framing class zero. -/
@[simp] theorem zeroOrbit_frameClass :
    (field m).orbitFrameClass (zeroOrbit m) = 0 := by
  change (field m).orbitFrameClass
      (tubeExplicitBridgeNorthOrbitIndex 1 (field m)) = 0
  rw [tubeExplicitBridge_north_orbitFrameClass]
  decide

/-- The northern ledger is definitionally enumerated through a classical
finite equivalence, but uniqueness makes the resulting list literally `[0]`. -/
theorem positiveFrameLedger_eq_single_zero :
    (sign m).positiveFrameLedger (field m) = [(0 : ZMod 2)] := by
  classical
  let A := (sign m).positiveOrbitCollection (field m)
  let O₀ := zeroOrbit m
  have hO₀ : ((O₀ : (field m).OrbitIndex) :
      Set (EuclideanSpace ℝ (Fin (m + 3)))) ∈ A := by
    exact zeroOrbit_mem_positiveCollection m
  have hcard : Fintype.card ((field m).SelectedOrbitIndex A) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨O₀, hO₀⟩, ?_⟩
    intro Q
    apply Subtype.ext
    exact (mem_positiveCollection_iff m Q.1).mp Q.2
  let L := (field m).selectedFrameLedger A
  have hlength : L.length = 1 := by
    simp [L, TamedField.selectedFrameLedger, hcard]
  have hall : ∀ beta ∈ L, beta = (0 : ZMod 2) := by
    intro beta hbeta
    simp only [L, TamedField.selectedFrameLedger, List.mem_ofFn] at hbeta
    obtain ⟨i, rfl⟩ := hbeta
    let Q := (Fintype.equivFin ((field m).SelectedOrbitIndex A)).symm i
    have hQ : Q.1 = O₀ := (mem_positiveCollection_iff m Q.1).mp Q.2
    simpa [Q, hQ, O₀] using zeroOrbit_frameClass m
  change L = [(0 : ZMod 2)]
  rw [L.eq_cons_of_length_one hlength]
  congr
  exact hall _ (by simp)

/-- The same statement in the bridge-ledger vocabulary consumed downstream. -/
theorem northFrameLedger_eq_single_zero :
    (bridge m).northFrameLedger (field m) = [(0 : ZMod 2)] :=
  positiveFrameLedger_eq_single_zero m

/-- Consequently the selected northern component has delta one. -/
@[simp] theorem positiveDelta_eq_one : (sign m).positiveDelta = 1 := by
  rw [(sign m).positiveDelta_eq (field m),
    ← (sign m).positiveFrameLedger_delta (field m),
    positiveFrameLedger_eq_single_zero]
  decide

/-- The class-zero model is already spatially flat, with its native nonzero
bridge background. -/
theorem flatOutside_native :
    (X m).FlatOutside (bridge m).flatBackground 0 (m + 4 : ℝ) := by
  convert (bridge m).flatOutside_native using 1
  norm_num [Nat.cast_add]
  ring

theorem flatBackground_ne_zero : (bridge m).flatBackground ≠ 0 :=
  (bridge m).flatBackground_ne_zero

/-- The whole flat presentation has vanishing unsigned framed invariant.  This
is the obstruction to retaining only its class-zero northern circle. -/
theorem totalDelta_eq_zero (I : SignedCobordismDeltaInvariant (m + 2)) :
    (FiberSign.allPositive (X m)).positiveDelta = 0 :=
  I.bridge_allPositive_delta_eq_zero (bridge m) (by omega)

/-- In particular, the total component ledger cannot be the singleton `[0]`:
the southern tail is forced already at the invariant level. -/
theorem totalFrameLedger_ne_single_zero
    (I : SignedCobordismDeltaInvariant (m + 2)) :
    (FiberSign.allPositive (X m)).positiveFrameLedger (field m) ≠
      [(0 : ZMod 2)] :=
  FiberSign.allPositiveFrameLedger_ne_single_zero_of_delta_eq_zero
    (field m) (totalDelta_eq_zero m I)

/-- The southern tail carries the compensating nonzero invariant. -/
@[simp] theorem negativeDelta_eq_one
    (I : SignedCobordismDeltaInvariant (m + 2)) :
    (sign m).negativeDelta = 1 := by
  change (bridge m).southDelta = 1
  rw [I.bridge_southDelta_eq_northDelta (bridge m) (by omega),
    tubeExplicitBridge_northDelta]
  norm_num

/-- If a sign has no negatively labelled points, its negative delta vanishes. -/
theorem negativeDelta_eq_zero_of_negativePart_eq_empty
    {n : ℕ} {Y : FramedLevelSet n} (S : FiberSign Y)
    (hS : S.negativePart = ∅) : S.negativeDelta = 0 := by
  let V : TamedField Y := Classical.choice Y.exists_tamedField
  rw [S.negativeDelta_eq V]
  unfold FiberSign.positiveFramedDelta TamedField.deltaOn
  apply Fintype.sum_eq_zero
  intro O
  rw [ite_eq_right]
  intro hO
  rw [S.neg.mem_positiveOrbitCollection_iff V O, S.neg_apply] at hO
  have hp := V.orbitPoint_mem_fiber O
  have hmem : V.orbitPoint O ∈ S.negativePart := ⟨hp, neg_pos.mp hO⟩
  rw [hS] at hmem
  exact hmem

/-- The compensating southern sheet is genuinely present; it is not merely an
algebraic placeholder. -/
theorem negativePart_nonempty
    (I : SignedCobordismDeltaInvariant (m + 2)) :
    (sign m).negativePart.Nonempty := by
  by_contra h
  have hempty : (sign m).negativePart = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp h
  have hzero := negativeDelta_eq_zero_of_negativePart_eq_empty (sign m) hempty
  have hone := negativeDelta_eq_one m I
  rw [hone] at hzero
  exact one_ne_zero hzero

end ZeroFramedConfiguration

end Submission
