import Mathlib
import Submission.CodomainEquivDelta
import Submission.ConcreteZeroPairCassiniTwist
import Submission.DeltaFrameTransport
import Submission.EndpointDelta
import Submission.MorseLedgerPermutation
import Submission.PTTransverseSpatialFlatness

/-!
# Exact endpoint-ledger stability on a regular PT lane

The transverse Pontryagin--Thom construction produces a spatially flat
cobordism, but its regular-value endpoints are new framed presentations.  To
identify a concrete Cassini endpoint one must control more than the sum of its
frame classes: the complete finite ledger has to remain `[0, 0]` on the
incoming side and `[1]` on the outgoing side.

This file records the reusable part of that argument.  On a regular slab, the
time flow gives a bijection of components and the moving-frame theorem
preserves the class of every component.  Consequently the *entire* positive
ledger is preserved up to permutation.  Since the two ledgers needed by the
zero-pair saddle are constant lists, this permutation ambiguity disappears.

No assertion is made here that an arbitrary small PT value gives a regular
endpoint lane.  For the Cassini application that is the remaining analytic
input: one must exclude southern-sheet components and exhibit a regular slab
from the explicit endpoint to the chosen joint regular value.
-/

set_option autoImplicit false

noncomputable section

namespace Submission

open Set

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n} {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}

namespace FiberSign

/-- Casting a tamed field across equality of presentations does not change the
enumerated positive ledger when the sign fields are heterogeneously equal. -/
theorem positiveFrameLedger_cast_eq_of_heq
    {X Y : FramedLevelSet n} (hXY : X = Y)
    {S : FiberSign X} {T : FiberSign Y} (hST : HEq S T)
    (V : TamedField Y) :
    S.positiveFrameLedger (V.cast hXY.symm) = T.positiveFrameLedger V := by
  subst Y
  have h : S = T := eq_of_heq hST
  subst T
  rfl

/-- If a sign is positive on its whole fiber, its selected ledger is literally
the all-positive ledger for the same tamed field. -/
theorem positiveFrameLedger_eq_allPositive_of_pos
    {X : FramedLevelSet n} (S : FiberSign X) (V : TamedField X)
    (hpos : ∀ x ∈ X.fiber, 0 < S x) :
    S.positiveFrameLedger V = (allPositive X).positiveFrameLedger V := by
  unfold positiveFrameLedger
  congr 1
  apply Set.ext
  intro O
  constructor
  · intro hO x hx
    exact ⟨hO hx |>.1, by simp⟩
  · intro hO x hx
    exact ⟨hO hx |>.1, hpos x (hO hx).1⟩

end FiberSign

namespace SignedFramedLevelCobordism

variable (C : SignedFramedLevelCobordism S₀ S₁)

/-- The complete positive component ledger is transported, up to its
irrelevant enumeration order, between any two slices of a regular slab. -/
theorem sliceSign_positiveFrameLedger_perm_of_regularSlab
    {a b t₀ t₁ : ℝ}
    (hreg : regularSlab C.cobordism.G a b)
    (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b)
    (V₀ : TamedField
      (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData t₀
        (hreg.sliceRegular ht₀)))
    (V₁ : TamedField
      (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData t₁
        (hreg.sliceRegular ht₁))) :
    ((C.sliceSign t₀ (hreg.sliceRegular ht₀)).positiveFrameLedger V₀).Perm
      ((C.sliceSign t₁ (hreg.sliceRegular ht₁)).positiveFrameLedger V₁) := by
  obtain ⟨W⟩ := exists_slabTamedField C.cobordism.toLevelCobordismData hreg
  let T : V₀.DeltaTransport V₁ :=
    (C.concreteRegularSlabFrameTransport W hreg ht₀ ht₁ V₀ V₁).toDeltaTransport
  let Tpos : V₀.SelectedDeltaTransport V₁
      ((C.sliceSign t₀ (hreg.sliceRegular ht₀)).positiveOrbitCollection V₀)
      ((C.sliceSign t₁ (hreg.sliceRegular ht₁)).positiveOrbitCollection V₁) :=
    TamedField.SelectedDeltaTransport.ofDeltaTransport T
      (C.sliceOrbitEquiv_mem_positive_iff W hreg ht₀ ht₁ V₀ V₁)
  exact TamedField.SelectedDeltaTransport.selectedFrameLedger_perm V₀ V₁ Tpos

/-- Endpoint form of the preceding theorem.  All proof-dependent collar slice
presentations are eliminated, so callers may use their original endpoint
tamed fields directly. -/
theorem positiveFrameLedger_perm_of_regularSlab
    (hreg : regularSlab C.cobordism.G 0 1)
    (V₀ : TamedField X₀) (V₁ : TamedField X₁) :
    (S₀.positiveFrameLedger V₀).Perm (S₁.positiveFrameLedger V₁) := by
  let ht₀ : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  let ht₁ : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  let Xzero := SlabTamedField.sliceFLSAt
    C.cobordism.toLevelCobordismData 0 (hreg.sliceRegular ht₀)
  let Xone := SlabTamedField.sliceFLSAt
    C.cobordism.toLevelCobordismData 1 (hreg.sliceRegular ht₁)
  have hXzero : Xzero = X₀ := C.sliceFLSAt_zero_eq
  have hXone : Xone = X₁ := C.sliceFLSAt_one_eq
  let W₀ : TamedField Xzero := V₀.cast hXzero.symm
  let W₁ : TamedField Xone := V₁.cast hXone.symm
  have hp := C.sliceSign_positiveFrameLedger_perm_of_regularSlab
    hreg ht₀ ht₁ W₀ W₁
  have hz :
      (C.sliceSign 0 (hreg.sliceRegular ht₀)).positiveFrameLedger W₀ =
        S₀.positiveFrameLedger V₀ :=
    FiberSign.positiveFrameLedger_cast_eq_of_heq hXzero
      C.sliceSign_zero_heq V₀
  have ho :
      (C.sliceSign 1 (hreg.sliceRegular ht₁)).positiveFrameLedger W₁ =
        S₁.positiveFrameLedger V₁ :=
    FiberSign.positiveFrameLedger_cast_eq_of_heq hXone
      C.sliceSign_one_heq V₁
  rwa [hz, ho] at hp

/-- A regular slab cannot change an exact two-component zero ledger.  This is
stronger than invariance of its total `delta`: it retains the component count
and the class of each component. -/
theorem sliceSign_positiveFrameLedger_eq_pair_zero_of_regularSlab
    {a b t₀ t₁ : ℝ}
    (hreg : regularSlab C.cobordism.G a b)
    (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b)
    (V₀ : TamedField
      (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData t₀
        (hreg.sliceRegular ht₀)))
    (V₁ : TamedField
      (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData t₁
        (hreg.sliceRegular ht₁)))
    (hledger :
      (C.sliceSign t₀ (hreg.sliceRegular ht₀)).positiveFrameLedger V₀ =
        [(0 : ZMod 2), 0]) :
    (C.sliceSign t₁ (hreg.sliceRegular ht₁)).positiveFrameLedger V₁ =
      [(0 : ZMod 2), 0] := by
  have hp := C.sliceSign_positiveFrameLedger_perm_of_regularSlab
    hreg ht₀ ht₁ V₀ V₁
  rw [hledger] at hp
  have hcount := hp.length_eq
  have hall : ∀ z ∈
      (C.sliceSign t₁ (hreg.sliceRegular ht₁)).positiveFrameLedger V₁,
      z = (0 : ZMod 2) := by
    intro z hz
    have hzsrc : z ∈ [(0 : ZMod 2), 0] := hp.mem_iff.mpr hz
    simpa using hzsrc
  calc
    (C.sliceSign t₁ (hreg.sliceRegular ht₁)).positiveFrameLedger V₁ =
        List.replicate
          ((C.sliceSign t₁
            (hreg.sliceRegular ht₁)).positiveFrameLedger V₁).length 0 :=
      List.eq_replicate_length.mpr hall
    _ = [(0 : ZMod 2), 0] := by rw [← hcount]; rfl

/-- Singleton class-one ledgers are likewise literally stable, not merely
permuted. -/
theorem sliceSign_positiveFrameLedger_eq_single_one_of_regularSlab
    {a b t₀ t₁ : ℝ}
    (hreg : regularSlab C.cobordism.G a b)
    (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b)
    (V₀ : TamedField
      (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData t₀
        (hreg.sliceRegular ht₀)))
    (V₁ : TamedField
      (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData t₁
        (hreg.sliceRegular ht₁)))
    (hledger :
      (C.sliceSign t₀ (hreg.sliceRegular ht₀)).positiveFrameLedger V₀ =
        [(1 : ZMod 2)]) :
    (C.sliceSign t₁ (hreg.sliceRegular ht₁)).positiveFrameLedger V₁ =
      [(1 : ZMod 2)] := by
  have hp := C.sliceSign_positiveFrameLedger_perm_of_regularSlab
    hreg ht₀ ht₁ V₀ V₁
  rw [hledger] at hp
  have hcount := hp.length_eq
  have hall : ∀ z ∈
      (C.sliceSign t₁ (hreg.sliceRegular ht₁)).positiveFrameLedger V₁,
      z = (1 : ZMod 2) := by
    intro z hz
    have hzsrc : z ∈ [(1 : ZMod 2)] := hp.mem_iff.mpr hz
    simpa using hzsrc
  calc
    (C.sliceSign t₁ (hreg.sliceRegular ht₁)).positiveFrameLedger V₁ =
        List.replicate
          ((C.sliceSign t₁
            (hreg.sliceRegular ht₁)).positiveFrameLedger V₁).length 1 :=
      List.eq_replicate_length.mpr hall
    _ = [(1 : ZMod 2)] := by rw [← hcount]; rfl

/-- Exact endpoint specialization for the incoming Cassini pair. -/
theorem target_positiveFrameLedger_eq_pair_zero_of_regularSlab
    (hreg : regularSlab C.cobordism.G 0 1)
    (V₀ : TamedField X₀) (V₁ : TamedField X₁)
    (hledger : S₀.positiveFrameLedger V₀ = [(0 : ZMod 2), 0]) :
    S₁.positiveFrameLedger V₁ = [(0 : ZMod 2), 0] := by
  have hp := C.positiveFrameLedger_perm_of_regularSlab hreg V₀ V₁
  rw [hledger] at hp
  have hcount := hp.length_eq
  have hall : ∀ z ∈ S₁.positiveFrameLedger V₁, z = (0 : ZMod 2) := by
    intro z hz
    have hzsrc : z ∈ [(0 : ZMod 2), 0] := hp.mem_iff.mpr hz
    simpa using hzsrc
  calc
    S₁.positiveFrameLedger V₁ =
        List.replicate (S₁.positiveFrameLedger V₁).length 0 :=
      List.eq_replicate_length.mpr hall
    _ = [(0 : ZMod 2), 0] := by rw [← hcount]; rfl

/-- Exact endpoint specialization for the outgoing class-one Cassini oval. -/
theorem target_positiveFrameLedger_eq_single_one_of_regularSlab
    (hreg : regularSlab C.cobordism.G 0 1)
    (V₀ : TamedField X₀) (V₁ : TamedField X₁)
    (hledger : S₀.positiveFrameLedger V₀ = [(1 : ZMod 2)]) :
    S₁.positiveFrameLedger V₁ = [(1 : ZMod 2)] := by
  have hp := C.positiveFrameLedger_perm_of_regularSlab hreg V₀ V₁
  rw [hledger] at hp
  have hcount := hp.length_eq
  have hall : ∀ z ∈ S₁.positiveFrameLedger V₁, z = (1 : ZMod 2) := by
    intro z hz
    have hzsrc : z ∈ [(1 : ZMod 2)] := hp.mem_iff.mpr hz
    simpa using hzsrc
  calc
    S₁.positiveFrameLedger V₁ =
        List.replicate (S₁.positiveFrameLedger V₁).length 1 :=
      List.eq_replicate_length.mpr hall
    _ = [(1 : ZMod 2)] := by rw [← hcount]; rfl

end SignedFramedLevelCobordism

/-! ## Cassini PT endpoint contract -/

/-- The exact endpoint data extracted from a PT lane after stability has been
verified.  This is precisely the ledger half of
`ConcreteConfigurationMorseReduction.UnsignedZeroPairSaddleCore`; spatial
flatness is already supplied independently by
`PTTransverseHomotopyData.exists_nonneg_spatialFlatOutside`. -/
structure PTStableZeroPairEndpoints (m : ℕ)
    (Y₀ Y₁ : FramedLevelSet (m + 2)) where
  sourceField : TamedField Y₀
  targetField : TamedField Y₁
  sourceLedger :
    (FiberSign.allPositive Y₀).positiveFrameLedger sourceField =
      [(0 : ZMod 2), 0]
  targetLedger :
    (FiberSign.allPositive Y₁).positiveFrameLedger targetField =
      [(1 : ZMod 2)]

/-- Minimal concrete endpoint-stability contract for the PT compactification
of the twisted Cassini saddle.

The two connectors compare the explicit polynomial endpoints with the two
regular-value endpoints of the transverse PT cobordism.  `regularSlab` rules
out births/deaths along those endpoint comparisons.  The positivity fields
are exactly the southern-sheet exclusion: they assert that the PT horizontal
fiber has no additional negatively labelled components. -/
structure CassiniPTEndpointStability (m : ℕ) (hm : 0 < m)
    {Y₀ Y₁ : FramedLevelSet (m + 2)}
    (T₀ : FiberSign Y₀) (T₁ : FiberSign Y₁)
    (D : PTTransverseHomotopyData T₀ T₁) where
  sourceConnector : SignedFramedLevelCobordism
    (FiberSign.allPositive (ConcreteZeroPairCassiniTwist.sourceFLS m hm)) T₀
  targetConnector : SignedFramedLevelCobordism
    (FiberSign.allPositive (ConcreteZeroPairCassiniTwist.targetFLS m hm)) T₁
  sourceRegular : regularSlab sourceConnector.cobordism.G 0 1
  targetRegular : regularSlab targetConnector.cobordism.G 0 1
  sourcePositive : ∀ x ∈ Y₀.fiber, 0 < T₀ x
  targetPositive : ∀ x ∈ Y₁.fiber, 0 < T₁ x

namespace CassiniPTEndpointStability

variable {m : ℕ} {hm : 0 < m}
variable {Y₀ Y₁ : FramedLevelSet (m + 2)}
variable {T₀ : FiberSign Y₀} {T₁ : FiberSign Y₁}
variable {D : PTTransverseHomotopyData T₀ T₁}

/-- Once the explicit twisted Cassini frame calculations are known, the
regular endpoint connectors and southern-sheet exclusion produce both exact
PT endpoint ledgers automatically. -/
def toStableZeroPairEndpoints
    (K : CassiniPTEndpointStability m hm T₀ T₁ D)
    (V₀ : TamedField (ConcreteZeroPairCassiniTwist.sourceFLS m hm))
    (V₁ : TamedField (ConcreteZeroPairCassiniTwist.targetFLS m hm))
    (hV₀ :
      (FiberSign.allPositive
        (ConcreteZeroPairCassiniTwist.sourceFLS m hm)).positiveFrameLedger V₀ =
          [(0 : ZMod 2), 0])
    (hV₁ :
      (FiberSign.allPositive
        (ConcreteZeroPairCassiniTwist.targetFLS m hm)).positiveFrameLedger V₁ =
          [(1 : ZMod 2)]) :
    PTStableZeroPairEndpoints m Y₀ Y₁ := by
  let W₀ : TamedField Y₀ := Y₀.exists_tamedField.some
  let W₁ : TamedField Y₁ := Y₁.exists_tamedField.some
  have hsourceT : T₀.positiveFrameLedger W₀ = [(0 : ZMod 2), 0] :=
    K.sourceConnector.target_positiveFrameLedger_eq_pair_zero_of_regularSlab
      K.sourceRegular V₀ W₀ hV₀
  have htargetT : T₁.positiveFrameLedger W₁ = [(1 : ZMod 2)] :=
    K.targetConnector.target_positiveFrameLedger_eq_single_one_of_regularSlab
      K.targetRegular V₁ W₁ hV₁
  refine ⟨W₀, W₁, ?_, ?_⟩
  · rw [← FiberSign.positiveFrameLedger_eq_allPositive_of_pos
      T₀ W₀ K.sourcePositive]
    exact hsourceT
  · rw [← FiberSign.positiveFrameLedger_eq_allPositive_of_pos
      T₁ W₁ K.targetPositive]
    exact htargetT

/-- The PT middle already supplies the matching unsigned spatially flat
cobordism; this lemma exposes that fact next to the endpoint ledger adapter. -/
theorem middle_spatialFlatOutside
    (_K : CassiniPTEndpointStability m hm T₀ T₁ D) :
    ∃ R : ℝ, 0 ≤ R ∧
      D.toFramedLevelCobordism.SpatialFlatOutside (-D.target) 0 R := by
  exact D.exists_nonneg_spatialFlatOutside

end CassiniPTEndpointStability

end Submission
