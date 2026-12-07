import Std

/-!
# Executable contracts from `master207A.tex` (first half)

This module formalizes a coherent, deliberately limited slice of revision 207A.
It has no dependency beyond Lean and `Std`.  The endpoint structures below are
parameterized by an audited semantic interface: this makes all imported
topological and geometric evidence visible, without pretending that this file
constructs Ricci flow or proves geometrization.  The metric part is an
executable natural-valued specialization of Chapter 3.  Natural-valued metrics
are useful here because all estimates and finite constructions are checked by
the kernel while no real-analysis library is available.

The endpoint layer is a typed schema over predicates supplied by
`EndpointSemantics`.  Its `EquivalenceData` values are bare bijections, not
smooth diffeomorphisms.  Consequently an inhabitant becomes the blueprint's
smooth endpoint only after a concrete semantics proves that its predicates and
maps have the required smooth meanings; this module does not provide that
instantiation.

There are no declarations in this file for the blueprint's later analytic
chapters.
-/

set_option autoImplicit false

namespace Poincare.Master207A

universe u v w

/-! ## The public endpoint contract -/

/-- The eight model geometries listed in `master207A.tex`, lines 308--313
(`sec:top-down-contract`). -/
inductive ThurstonGeometry where
  | spherical
  | euclidean
  | hyperbolic
  | sphere2TimesReal
  | hyperbolic2TimesReal
  | universalSL2
  | nil
  | sol
  deriving DecidableEq, Repr

/-- Only the hyperbolic tag carries the certificate's mandatory finite-volume
obligation; see lines 280--292 and 308--313. -/
def ThurstonGeometry.requiresFiniteVolume : ThurstonGeometry → Bool
  | .hyperbolic => true
  | _ => false

@[simp] theorem hyperbolic_requires_finite_volume :
    ThurstonGeometry.hyperbolic.requiresFiniteVolume = true := rfl

@[simp] theorem sol_does_not_require_finite_volume :
    ThurstonGeometry.sol.requiresFiniteVolume = false := rfl

/-- Explicit two-sided inverse data, used instead of importing a manifold
equivalence API. -/
structure EquivalenceData (A : Type u) (B : Type v) where
  forward : A → B
  inverse : B → A
  leftInverse : ∀ a, inverse (forward a) = a
  rightInverse : ∀ b, forward (inverse b) = b

namespace EquivalenceData

def refl (A : Type u) : EquivalenceData A A where
  forward := id
  inverse := id
  leftInverse := by intro a; rfl
  rightInverse := by intro a; rfl

def symm {A : Type u} {B : Type v} (e : EquivalenceData A B) :
    EquivalenceData B A where
  forward := e.inverse
  inverse := e.forward
  leftInverse := e.rightInverse
  rightInverse := e.leftInverse

def trans {A : Type u} {B : Type v} {C : Type w}
    (e : EquivalenceData A B) (f : EquivalenceData B C) :
    EquivalenceData A C where
  forward := fun a => f.forward (e.forward a)
  inverse := fun c => e.inverse (f.inverse c)
  leftInverse := by
    intro a
    rw [f.leftInverse, e.leftInverse]
  rightInverse := by
    intro c
    rw [e.rightInverse, f.rightInverse]

end EquivalenceData

/-- An embedding is represented by its actual map and injectivity proof. -/
structure EmbeddingData (A : Type u) (B : Type v) where
  toFun : A → B
  injective : Function.Injective toFun

/--
The semantics that a future manifold library must instantiate.  These are the
explicit audit boundaries requested at lines 349--364.  A certificate cannot
choose its own semantics: one fixed value of this structure is an input to all
endpoint declarations.
-/
structure EndpointSemantics where
  IsClosedConnectedOrientableSmoothThreeManifold : Type u → Prop
  IsPrime : Type u → Prop
  IsTorus : Type u → Prop
  IsOrientedBoundary : {P B : Type u} → EmbeddingData B P → Prop
  IsTwoSided : {P T : Type u} → EmbeddingData T P → Prop
  IsIncompressible : {P T : Type u} → EmbeddingData T P → Prop
  Disjoint : {P T U : Type u} → EmbeddingData T P → EmbeddingData U P → Prop
  IsConnectedSum : {n : Nat} → (Fin n → Type u) → Type u → Prop
  IsCutSpace : {P : Type u} → {n : Nat} →
    (T : Fin n → Type u) →
    ((i : Fin n) → EmbeddingData (T i) P) → Type u → Prop
  IsInterior : {P I : Type u} → EmbeddingData I P → Prop
  MetricObject : Type u → Type v
  IsComplete : {X : Type u} → MetricObject X → Prop
  IsLocallyModeled : {X : Type u} →
    ThurstonGeometry → MetricObject X → Prop
  HasFiniteVolume : {X : Type u} → MetricObject X → Prop
  HasCompatibleEndData : {X : Type u} →
    ThurstonGeometry → MetricObject X → Prop

/-- One prime summand and the audited evidence that it is prime. -/
structure PrimeFactor (S : EndpointSemantics.{u, v}) where
  Carrier : Type u
  isPrime : S.IsPrime Carrier

/--
A finite prime layer with an explicit reconstructed carrier and an actual
equivalence back to the original manifold.  This implements C1/T4 from lines
275 and 320--322, while leaving the meaning of connected sum to `S`.
-/
structure PrimeDecomposition (S : EndpointSemantics.{u, v}) (M : Type u) where
  count : Nat
  factor : Fin count → PrimeFactor S
  reconstructed : Type u
  isConnectedSum : S.IsConnectedSum (fun i => (factor i).Carrier) reconstructed
  recoversOriginal : EquivalenceData M reconstructed

/-- An embedded torus with its two-sidedness and incompressibility evidence;
compare C2/T3, lines 276--279 and 317--319. -/
structure EmbeddedIncompressibleTorus (S : EndpointSemantics.{u, v})
    (P : Type u) where
  Carrier : Type u
  isTorus : S.IsTorus Carrier
  embedding : EmbeddingData Carrier P
  twoSided : S.IsTwoSided embedding
  incompressible : S.IsIncompressible embedding

/-- A compact cut piece with explicit interior and finite oriented boundary;
compare T2, lines 314--316. -/
structure CutPiece (S : EndpointSemantics.{u, v}) (Cut : Type u) where
  Carrier : Type u
  inclusion : EmbeddingData Carrier Cut
  Interior : Type u
  interiorInclusion : EmbeddingData Interior Carrier
  isInterior : S.IsInterior interiorInclusion
  boundaryCount : Nat
  Boundary : Fin boundaryCount → Type u
  boundaryInclusion : (i : Fin boundaryCount) → EmbeddingData (Boundary i) Carrier
  orientedBoundary : ∀ i, S.IsOrientedBoundary (boundaryInclusion i)
  boundaryIsTorus : ∀ i, S.IsTorus (Boundary i)

/--
Finite disjoint torus data, its cut space, its pieces, and the assignment of
every boundary torus to a cut torus and a side.  This is the executable shape
of C2--C3/T2--T3 (lines 276--280 and 314--319).
-/
structure TorusCutSystem (S : EndpointSemantics.{u, v}) (P : Type u) where
  torusCount : Nat
  torus : Fin torusCount → EmbeddedIncompressibleTorus S P
  pairwiseDisjoint : ∀ i j, i ≠ j →
    S.Disjoint (torus i).embedding (torus j).embedding
  CutCarrier : Type u
  realizesCut : S.IsCutSpace
    (fun i => (torus i).Carrier) (fun i => (torus i).embedding) CutCarrier
  pieceCount : Nat
  piece : Fin pieceCount → CutPiece S CutCarrier
  boundarySide : (j : Fin pieceCount) →
    Fin (piece j).boundaryCount → Fin torusCount × Bool
  boundaryPartner : (j : Fin pieceCount) →
    Fin (piece j).boundaryCount →
      (k : Fin pieceCount) × Fin (piece k).boundaryCount
  boundaryGluing : (j : Fin pieceCount) → (b : Fin (piece j).boundaryCount) →
    EquivalenceData ((piece j).Boundary b)
      ((piece (boundaryPartner j b).1).Boundary (boundaryPartner j b).2)

/-- Geometry on the actual interior of one cut piece.  The Boolean-indexed
field exposes the conditional finite-volume obligation from C4/T1 (lines
280--282 and 308--313) without demanding it for the other seven tags. -/
structure GeometricPieceCertificate (S : EndpointSemantics.{u, v})
    {Cut : Type u} (P : CutPiece S Cut) where
  model : ThurstonGeometry
  metric : S.MetricObject P.Interior
  complete : S.IsComplete metric
  locallyModeled : S.IsLocallyModeled model metric
  compatibleEndData : S.HasCompatibleEndData model metric
  finiteVolume : model.requiresFiniteVolume = true → S.HasFiniteVolume metric

/--
The existential endpoint certificate proposed at lines 267--298
(`sec:endpoint-certificate`) and packaged at lines 323--325
(`sec:top-down-contract`).  This is a schema relative to `S`, not by itself a
proof that its carrier equivalences are smooth.  It contains no uniqueness or
canonicality field.
-/
structure GeometrizationCertificate (S : EndpointSemantics.{u, v})
    (M : Type u) where
  prime : PrimeDecomposition S M
  torusSystem : (i : Fin prime.count) →
    TorusCutSystem S (prime.factor i).Carrier
  geometry : (i : Fin prime.count) →
    (j : Fin (torusSystem i).pieceCount) →
    GeometricPieceCertificate S ((torusSystem i).piece j)

/-- `Geometrizes M` is nonemptiness of the certificate, exactly as specified
at lines 284--285 and 323--325. -/
def Geometrizes (S : EndpointSemantics.{u, v}) (M : Type u) : Prop :=
  Nonempty (GeometrizationCertificate S M)

theorem geometrizes_of_certificate {S : EndpointSemantics.{u, v}} {M : Type u}
    (c : GeometrizationCertificate S M) : Geometrizes S M := ⟨c⟩

/-- The stable public target's type (lines 239--265).  This module states the
target but does not manufacture an inhabitant. -/
def PublicGeometrizationTheorem (S : EndpointSemantics.{u, v}) : Prop :=
  ∀ M : Type u,
    S.IsClosedConnectedOrientableSmoothThreeManifold M → Geometrizes S M

/-- Topological input supplied by the audited Poincare adapter. -/
structure PoincareAdapter (S : EndpointSemantics.{u, v}) (M : Type u) where
  prime : PrimeDecomposition S M

/-- Local thick/thin output: cut systems and geometry for every produced piece.
It deliberately does not repeat the prime reconstruction. -/
structure ThickThinCollapsePackage (S : EndpointSemantics.{u, v})
    {M : Type u} (adapter : PoincareAdapter S M) where
  torusSystem : (i : Fin adapter.prime.count) →
    TorusCutSystem S (adapter.prime.factor i).Carrier
  geometry : (i : Fin adapter.prime.count) →
    (j : Fin (torusSystem i).pieceCount) →
    GeometricPieceCertificate S ((torusSystem i).piece j)

/--
The structural assembly arrow frozen at lines 328--345.  This is a genuine
constructor: the adapter contributes prime reconstruction and the collapse
package contributes the per-prime torus cuts and piece metrics.
-/
def assembleGeometrization {S : EndpointSemantics.{u, v}} {M : Type u}
    (adapter : PoincareAdapter S M)
    (collapse : ThickThinCollapsePackage S adapter) :
    GeometrizationCertificate S M where
  prime := adapter.prime
  torusSystem := collapse.torusSystem
  geometry := collapse.geometry

theorem assembled_geometrizes {S : EndpointSemantics.{u, v}} {M : Type u}
    (adapter : PoincareAdapter S M)
    (collapse : ThickThinCollapsePackage S adapter) : Geometrizes S M :=
  ⟨assembleGeometrization adapter collapse⟩

/-! ## Natural-valued metric core -/

/-- Finite-distance pseudometric conventions specialized to `Nat`; see MC01,
lines 657--676 (`sec:metric-basic`). -/
structure NatPseudoMetric (X : Type u) where
  dist : X → X → Nat
  self : ∀ x, dist x x = 0
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- A metric additionally separates points, matching lines 661--664. -/
structure NatMetric (X : Type u) extends NatPseudoMetric X where
  eq_of_dist_zero : ∀ {x y}, dist x y = 0 → x = y

namespace NatMetric

variable {X : Type u} (d : NatMetric X)

def openBall (p : X) (R : Nat) : X → Prop := fun x => d.dist p x < R

def closedBall (p : X) (R : Nat) : X → Prop := fun x => d.dist p x ≤ R

@[simp] theorem mem_closedBall_self (p : X) (R : Nat) :
    closedBall d p R p := by
  simp [closedBall, d.self]

theorem dist_reverse_triangle (x y z : X) :
    d.dist x z ≤ d.dist x y + d.dist y z := d.triangle x y z

/-- Sequential Cauchy condition, with all positive natural error scales. -/
def IsCauchy (s : Nat → X) : Prop :=
  ∀ ε : Nat, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → d.dist (s m) (s n) < ε

/-- Sequential convergence in the same metric. -/
def ConvergesTo (s : Nat → X) (x : X) : Prop :=
  ∀ ε : Nat, 0 < ε → ∃ N, ∀ n, N ≤ n → d.dist (s n) x < ε

/-- Every natural-valued metric is complete: the Cauchy condition at scale one
forces the sequence to be eventually constant.  This is an executable special
case of the completeness convention at lines 684--698. -/
theorem complete (s : Nat → X) (hs : d.IsCauchy s) :
    ∃ x, d.ConvergesTo s x := by
  obtain ⟨N, hN⟩ := hs 1 (by omega)
  refine ⟨s N, ?_⟩
  intro ε hε
  refine ⟨N, ?_⟩
  intro n hn
  have hlt : d.dist (s n) (s N) < 1 := hN n N hn (Nat.le_refl N)
  have hz : d.dist (s n) (s N) = 0 := by omega
  have heq : s n = s N := d.eq_of_dist_zero hz
  simpa [heq, d.self] using hε

end NatMetric

/-- A distance-preserving map (lines 673--675). -/
structure IsometricEmbedding {X : Type u} {Y : Type v}
    (dX : NatMetric X) (dY : NatMetric Y) (f : X → Y) : Prop where
  distance_eq : ∀ x x', dY.dist (f x) (f x') = dX.dist x x'

theorem IsometricEmbedding.injective {X : Type u} {Y : Type v}
    {dX : NatMetric X} {dY : NatMetric Y} {f : X → Y}
    (h : IsometricEmbedding dX dY f) : Function.Injective f := by
  intro x y hxy
  apply dX.eq_of_dist_zero
  rw [← h.distance_eq, hxy, dY.self]

/-- Natural-valued Lipschitz maps, following lines 824--825. -/
def LipschitzWith {X : Type u} {Y : Type v}
    (dX : NatMetric X) (dY : NatMetric Y) (C : Nat) (f : X → Y) : Prop :=
  ∀ x x', dY.dist (f x) (f x') ≤ C * dX.dist x x'

theorem LipschitzWith.comp {X : Type u} {Y : Type v} {Z : Type w}
    {dX : NatMetric X} {dY : NatMetric Y} {dZ : NatMetric Z}
    {C D : Nat} {f : X → Y} {g : Y → Z}
    (hf : LipschitzWith dX dY C f) (hg : LipschitzWith dY dZ D g) :
    LipschitzWith dX dZ (D * C) (g ∘ f) := by
  intro x x'
  calc
    dZ.dist (g (f x)) (g (f x')) ≤ D * dY.dist (f x) (f x') := hg _ _
    _ ≤ D * (C * dX.dist x x') := Nat.mul_le_mul_left D (hf _ _)
    _ = (D * C) * dX.dist x x' := by simp [Nat.mul_assoc]

/-! ## Witnessed finite nets and packing -/

/-- A finite witnessed `ε`-net in a predicate `A`; this is MC02 at lines
786--793 (`sec:metric-nets`).  Centers are indexed by `Fin count`, so
finiteness is data. -/
structure FiniteNet {X : Type u} (d : NatMetric X) (A : X → Prop) (ε : Nat) where
  count : Nat
  center : Fin count → X
  center_mem : ∀ i, A (center i)
  covers : ∀ x, A x → ∃ i, d.dist x (center i) ≤ ε

/-- A finite indexed separated family. -/
structure FinitePacking {X : Type u} (d : NatMetric X)
    (A : X → Prop) (ρ : Nat) where
  count : Nat
  point : Fin count → X
  point_mem : ∀ i, A (point i)
  separated : ∀ i j, i ≠ j → ρ ≤ d.dist (point i) (point j)

namespace FiniteNet

variable {X : Type u} {d : NatMetric X} {A : X → Prop} {ε : Nat}

/-- The empty set has the empty finite net (line 789). -/
def empty (d : NatMetric X) (ε : Nat) : FiniteNet d (fun _ => False) ε where
  count := 0
  center := fun i => Fin.elim0 i
  center_mem := by intro i; exact Fin.elim0 i
  covers := by intro _ hx; exact False.elim hx

/-- A net in a nonempty set necessarily has a center (lines 789--790). -/
theorem count_positive (net : FiniteNet d A ε) {x : X} (hx : A x) :
    0 < net.count := by
  obtain ⟨i, _⟩ := net.covers x hx
  exact Nat.zero_lt_of_lt i.isLt

/-- Enlarging the radius preserves a witnessed net. -/
def mono (net : FiniteNet d A ε) {η : Nat} (h : ε ≤ η) : FiniteNet d A η where
  count := net.count
  center := net.center
  center_mem := net.center_mem
  covers := by
    intro x hx
    obtain ⟨i, hi⟩ := net.covers x hx
    exact ⟨i, Nat.le_trans hi h⟩

/-- A one-point subset has a one-center net at every radius. -/
def singleton (d : NatMetric X) (x : X) (ε : Nat) :
    FiniteNet d (fun y => y = x) ε where
  count := 1
  center := fun _ => x
  center_mem := by intro _; rfl
  covers := by
    intro y hy
    subst y
    exact ⟨0, by simp [d.self]⟩

/-- A `C`-Lipschitz image of an `ε`-net is a `C ε`-net in the image.  This is
the finite-net form of the elementary estimate at lines 824--835. -/
def image {Y : Type v} (dY : NatMetric Y) (C : Nat) (f : X → Y)
    (hf : LipschitzWith d dY C f) (net : FiniteNet d A ε) :
    FiniteNet dY (fun y => ∃ x, A x ∧ f x = y) (C * ε) where
  count := net.count
  center := fun i => f (net.center i)
  center_mem := by
    intro i
    exact ⟨net.center i, net.center_mem i, rfl⟩
  covers := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨i, hi⟩ := net.covers x hx
    refine ⟨i, ?_⟩
    exact Nat.le_trans (hf x (net.center i)) (Nat.mul_le_mul_left C hi)

end FiniteNet

namespace FinitePacking

variable {X : Type u} {d : NatMetric X} {A : X → Prop}
  {ε ρ : Nat} (net : FiniteNet d A ε) (packing : FinitePacking d A ρ)

/-- Assign a separated point to a witnessed covering center. -/
noncomputable def assignedCenter (i : Fin packing.count) : Fin net.count :=
  Classical.choose (net.covers (packing.point i) (packing.point_mem i))

theorem assignedCenter_spec (i : Fin packing.count) :
    d.dist (packing.point i) (net.center (assignedCenter net packing i)) ≤ ε :=
  Classical.choose_spec (net.covers (packing.point i) (packing.point_mem i))

/--
Packing-to-net injection (lines 801--815): if `ρ > 2 ε`, choosing a covering
center embeds every finite `ρ`-separated family into the net's index type.
For finite ordinals this is the cardinality bound `packing.count ≤ net.count`,
represented without any external finite-cardinality library.
-/
theorem assignment_injective (hscale : ε + ε < ρ) :
    Function.Injective (assignedCenter net packing) := by
  intro i j hij
  apply Classical.byContradiction
  intro hne
  have hsep : ρ ≤ d.dist (packing.point i) (packing.point j) :=
    packing.separated i j hne
  have hi := assignedCenter_spec net packing i
  have hj0 := assignedCenter_spec net packing j
  have hj : d.dist (packing.point j)
      (net.center (assignedCenter net packing i)) ≤ ε := by
    simpa [hij] using hj0
  have htri := d.triangle (packing.point i)
    (net.center (assignedCenter net packing i)) (packing.point j)
  have hsymm : d.dist (net.center (assignedCenter net packing i))
      (packing.point j) =
      d.dist (packing.point j) (net.center (assignedCenter net packing i)) :=
    d.symm _ _
  have hbound : d.dist (packing.point i) (packing.point j) ≤ ε + ε := by
    calc
      d.dist (packing.point i) (packing.point j) ≤
          d.dist (packing.point i) (net.center (assignedCenter net packing i)) +
            d.dist (net.center (assignedCenter net packing i)) (packing.point j) := htri
      _ = d.dist (packing.point i) (net.center (assignedCenter net packing i)) +
            d.dist (packing.point j) (net.center (assignedCenter net packing i)) := by
              rw [hsymm]
      _ ≤ ε + ε := Nat.add_le_add hi hj
  omega

noncomputable def embedsInNet (hscale : ε + ε < ρ) :
    EmbeddingData (Fin packing.count) (Fin net.count) where
  toFun := assignedCenter net packing
  injective := assignment_injective net packing hscale

end FinitePacking

/-! ## A finite positive Lipschitz envelope -/

/-- Maximum over a finite ordinal.  The empty maximum is zero. -/
def finMax : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => max (f 0) (finMax (fun i => f i.succ))

theorem le_finMax : ∀ {n : Nat} (f : Fin n → Nat) (i : Fin n), f i ≤ finMax f
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_finMax (fun k => f k.succ) j) (Nat.le_max_right _ _)

theorem finMax_le : ∀ {n : Nat} (f : Fin n → Nat) {b : Nat},
    (∀ i, f i ≤ b) → finMax f ≤ b
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, f, b, h => by
      apply Nat.max_le.2
      constructor
      · exact h 0
      · apply finMax_le
        intro i
        exact h i.succ

/-- Nat form of the envelope compatibility condition at lines 849--855
(`sec:metric-envelope`).
`lower p ≤ upper q + C*d(p,q)` is equivalent to the displayed truncated
subtraction inequality in a nonnegative ordered additive setting. -/
def EnvelopeCondition {X : Type u} (d : NatMetric X) (C : Nat)
    (lower upper : X → Nat) : Prop :=
  ∀ p q, lower p ≤ upper q + C * d.dist p q

/-- The finite analogue of the requested positive Lipschitz scale. -/
structure EnvelopeCertificate {X : Type u} (d : NatMetric X) (C : Nat)
    (lower upper : X → Nat) where
  value : X → Nat
  positive : ∀ q, 0 < value q
  lower_le : ∀ q, lower q ≤ value q
  le_upper : ∀ q, value q ≤ upper q
  lipschitz : ∀ q q', value q ≤ value q' + C * d.dist q q'

/-- The finite maximum construction corresponding to the supremum at lines
857--870. -/
def finiteEnvelopeValue {n : Nat} (d : NatMetric (Fin n)) (C : Nat)
    (lower : Fin n → Nat) (q : Fin n) : Nat :=
  finMax (fun p => lower p - C * d.dist p q)

theorem finiteEnvelope_lower {n : Nat} (d : NatMetric (Fin n)) (C : Nat)
    (lower : Fin n → Nat) (q : Fin n) :
    lower q ≤ finiteEnvelopeValue d C lower q := by
  have h := le_finMax (fun p => lower p - C * d.dist p q) q
  simpa [finiteEnvelopeValue, d.self] using h

theorem finiteEnvelope_upper {n : Nat} (d : NatMetric (Fin n)) (C : Nat)
    (lower upper : Fin n → Nat) (condition : EnvelopeCondition d C lower upper)
    (q : Fin n) : finiteEnvelopeValue d C lower q ≤ upper q := by
  apply finMax_le
  intro p
  have h := condition p q
  omega

private theorem truncated_cone_shift {L a b k : Nat} (h : b ≤ a + k) :
    L - a ≤ (L - b) + k := by
  omega

theorem finiteEnvelope_lipschitz {n : Nat} (d : NatMetric (Fin n)) (C : Nat)
    (lower : Fin n → Nat) (q q' : Fin n) :
    finiteEnvelopeValue d C lower q ≤
      finiteEnvelopeValue d C lower q' + C * d.dist q q' := by
  apply finMax_le
  intro p
  have htri : d.dist p q' ≤ d.dist p q + d.dist q q' := d.triangle p q q'
  have hmul : C * d.dist p q' ≤
      C * d.dist p q + C * d.dist q q' := by
    simpa [Nat.mul_add] using Nat.mul_le_mul_left C htri
  have hcone : lower p - C * d.dist p q ≤
      (lower p - C * d.dist p q') + C * d.dist q q' :=
    truncated_cone_shift hmul
  exact Nat.le_trans hcone (Nat.add_le_add_right
    (le_finMax (fun x => lower x - C * d.dist x q') p) _)

/-- Constructive sufficiency of the envelope condition for a finite metric
space.  Positivity is supplied pointwise by the positive lower function. -/
def finiteEnvelopeCertificate {n : Nat} (d : NatMetric (Fin n)) (C : Nat)
    (lower upper : Fin n → Nat) (lowerPositive : ∀ q, 0 < lower q)
    (condition : EnvelopeCondition d C lower upper) :
    EnvelopeCertificate d C lower upper where
  value := finiteEnvelopeValue d C lower
  positive := by
    intro q
    exact Nat.lt_of_lt_of_le (lowerPositive q) (finiteEnvelope_lower d C lower q)
  lower_le := finiteEnvelope_lower d C lower
  le_upper := finiteEnvelope_upper d C lower upper condition
  lipschitz := finiteEnvelope_lipschitz d C lower

/-- Necessity is valid on arbitrary natural-valued metric spaces and is the
chain of inequalities at lines 856--857. -/
theorem envelope_condition_of_certificate {X : Type u} (d : NatMetric X)
    (C : Nat) (lower upper : X → Nat)
    (certificate : EnvelopeCertificate d C lower upper) :
    EnvelopeCondition d C lower upper := by
  intro p q
  calc
    lower p ≤ certificate.value p := certificate.lower_le p
    _ ≤ certificate.value q + C * d.dist p q := certificate.lipschitz p q
    _ ≤ upper q + C * d.dist p q :=
      Nat.add_le_add_right (certificate.le_upper q) _

/-- Finite MG02, in both directions.  This is an exact kernel-checked theorem
for the natural-valued specialization of lines 844--875. -/
theorem finite_envelope_iff {n : Nat} (d : NatMetric (Fin n)) (C : Nat)
    (lower upper : Fin n → Nat) (lowerPositive : ∀ q, 0 < lower q) :
    Nonempty (EnvelopeCertificate d C lower upper) ↔
      EnvelopeCondition d C lower upper := by
  constructor
  · intro h
    exact h.elim (envelope_condition_of_certificate d C lower upper)
  · intro h
    exact ⟨finiteEnvelopeCertificate d C lower upper lowerPositive h⟩

/-! ## Closed-ball pointed approximations -/

/-- A point of the closed metric ball, kept as a subtype so that the source
domain of an approximation is part of its type (MC06, lines 1015--1029). -/
def ClosedBallPoint {X : Type u} (d : NatMetric X) (p : X) (R : Nat) :=
  {x : X // d.dist p x ≤ R}

/--
The closed-ball approximation data of `def:metric-approx`, lines 1015--1029,
specialized to natural-valued metrics.  The two strict inequalities are the nonnegative
counterpart of the source's strict absolute distortion bound.  The target
coverage radius is explicitly `R - ε`, and the map is not assumed continuous.
-/
structure ClosedBallApproximation {X : Type u} {Y : Type v}
    (dX : NatMetric X) (dY : NatMetric Y) (p : X) (q : Y)
    (R ε : Nat) where
  errorPositive : 0 < ε
  errorLtRadius : ε < R
  map : ClosedBallPoint dX p R → Y
  mapBase : map ⟨p, by simp [dX.self]⟩ = q
  distortion : ∀ x x',
    dY.dist (map x) (map x') < dX.dist x.1 x'.1 + ε ∧
    dX.dist x.1 x'.1 < dY.dist (map x) (map x') + ε
  covers : ∀ y, dY.dist q y ≤ R - ε →
    ∃ x, dY.dist y (map x) < ε

namespace ClosedBallApproximation

variable {X : Type u} {Y : Type v} {dX : NatMetric X} {dY : NatMetric Y}
  {p : X} {q : Y} {R ε : Nat}
  (a : ClosedBallApproximation dX dY p q R ε)

/-- Basepoint distortion gives the radial estimate noted at lines 1031--1032.
-/
theorem radialEstimate (x : ClosedBallPoint dX p R) :
    dY.dist q (a.map x) < dX.dist p x.1 + ε := by
  have h := (a.distortion (⟨p, by simp [dX.self]⟩) x).1
  simpa [a.mapBase] using h

/-- Increasing the error strictly, while keeping it below the radius, retains
all witnesses and shrinks the required target ball (lines 1031--1032). -/
def enlargeError {η : Nat} (hεη : ε < η) (hηR : η < R) :
    ClosedBallApproximation dX dY p q R η where
  errorPositive := Nat.lt_trans a.errorPositive hεη
  errorLtRadius := hηR
  map := a.map
  mapBase := a.mapBase
  distortion := by
    intro x x'
    have h := a.distortion x x'
    constructor <;> omega
  covers := by
    intro y hy
    have hy' : dY.dist q y ≤ R - ε := by omega
    obtain ⟨x, hx⟩ := a.covers y hy'
    exact ⟨x, by omega⟩

/--
Restriction with slack, MC07 (`lem:metric-restrict`, lines 1036--1052).
The source map is restricted to the closed `s`-ball and the error is doubled.
The proof checks that every old coverage witness actually lies in that smaller
source ball; this is the step a naive restriction would miss.
-/
def restrictWithSlack {s : Nat} (hsmall : ε + ε < s) (hsR : s ≤ R) :
    ClosedBallApproximation dX dY p q s (ε + ε) where
  errorPositive := by
    have hε := a.errorPositive
    omega
  errorLtRadius := hsmall
  map := fun x => a.map ⟨x.1, Nat.le_trans x.2 hsR⟩
  mapBase := by simpa using a.mapBase
  distortion := by
    intro x x'
    have h := a.distortion
      ⟨x.1, Nat.le_trans x.2 hsR⟩ ⟨x'.1, Nat.le_trans x'.2 hsR⟩
    have hforward : dY.dist
        (a.map ⟨x.1, Nat.le_trans x.2 hsR⟩)
        (a.map ⟨x'.1, Nat.le_trans x'.2 hsR⟩) <
        dX.dist x.1 x'.1 + ε := by simpa using h.1
    have hreverse : dX.dist x.1 x'.1 < dY.dist
        (a.map ⟨x.1, Nat.le_trans x.2 hsR⟩)
        (a.map ⟨x'.1, Nat.le_trans x'.2 hsR⟩) + ε := by simpa using h.2
    constructor <;> omega
  covers := by
    intro y hy
    have hyR : dY.dist q y ≤ R - ε := by omega
    obtain ⟨x, hxy⟩ := a.covers y hyR
    have hrad := (a.distortion (⟨p, by simp [dX.self]⟩) x).2
    rw [a.mapBase] at hrad
    have hrad' : dX.dist p x.1 < dY.dist q (a.map x) + ε := by
      simpa using hrad
    have htri : dY.dist q (a.map x) ≤
        dY.dist q y + dY.dist y (a.map x) := dY.triangle q y (a.map x)
    have hxS : dX.dist p x.1 ≤ s := by omega
    refine ⟨⟨x.1, hxS⟩, ?_⟩
    have hxeq :
        (⟨x.1, Nat.le_trans hxS hsR⟩ : ClosedBallPoint dX p R) = x :=
      Subtype.ext (by rfl)
    rw [hxeq]
    omega

/--
Composition on a controlled domain, MC08 (`lem:metric-compose`, lines
1055--1075).  The intermediate mapped points carry proofs that they lie in the
second approximation's source ball; coverage chooses the second witness first
and then the first.
-/
def composeControlled {Z : Type w} {dZ : NatMetric Z} {r : Z}
    {S η s : Nat} (b : ClosedBallApproximation dY dZ q r S η)
    (hsmall : 2 * (ε + η) < s) (hsR : s ≤ R)
    (hsS : s + ε ≤ S) :
    ClosedBallApproximation dX dZ p r s (2 * (ε + η)) where
  errorPositive := by
    have := a.errorPositive
    omega
  errorLtRadius := hsmall
  map := fun x =>
    let xR : ClosedBallPoint dX p R := ⟨x.1, Nat.le_trans x.2 hsR⟩
    let fxS : ClosedBallPoint dY q S := ⟨a.map xR, by
      have hrad := a.radialEstimate xR
      change dY.dist q (a.map xR) < dX.dist p x.1 + ε at hrad
      have hxBound : dX.dist p x.1 ≤ s := x.2
      omega⟩
    b.map fxS
  mapBase := by
    have hxR :
        (⟨p, Nat.le_trans (by simp [dX.self] : dX.dist p p ≤ s) hsR⟩ :
          ClosedBallPoint dX p R) =
        ⟨p, by simp [dX.self]⟩ := Subtype.ext (by rfl)
    simp [hxR, a.mapBase, b.mapBase]
  distortion := by
    intro x x'
    let xR : ClosedBallPoint dX p R := ⟨x.1, Nat.le_trans x.2 hsR⟩
    let xR' : ClosedBallPoint dX p R := ⟨x'.1, Nat.le_trans x'.2 hsR⟩
    have hxS : dY.dist q (a.map xR) ≤ S := by
      have hrad := a.radialEstimate xR
      change dY.dist q (a.map xR) < dX.dist p x.1 + ε at hrad
      have hxBound : dX.dist p x.1 ≤ s := x.2
      omega
    have hxS' : dY.dist q (a.map xR') ≤ S := by
      have hrad := a.radialEstimate xR'
      change dY.dist q (a.map xR') < dX.dist p x'.1 + ε at hrad
      have hxBound : dX.dist p x'.1 ≤ s := x'.2
      omega
    let fxS : ClosedBallPoint dY q S := ⟨a.map xR, hxS⟩
    let fxS' : ClosedBallPoint dY q S := ⟨a.map xR', hxS'⟩
    have ha := a.distortion xR xR'
    have hb := b.distortion fxS fxS'
    change
      dY.dist (a.map xR) (a.map xR') < dX.dist x.1 x'.1 + ε ∧
      dX.dist x.1 x'.1 < dY.dist (a.map xR) (a.map xR') + ε at ha
    change
      dZ.dist (b.map fxS) (b.map fxS') <
          dY.dist (a.map xR) (a.map xR') + η ∧
      dY.dist (a.map xR) (a.map xR') <
          dZ.dist (b.map fxS) (b.map fxS') + η at hb
    change
      dZ.dist (b.map fxS) (b.map fxS') <
          dX.dist x.1 x'.1 + 2 * (ε + η) ∧
      dX.dist x.1 x'.1 <
          dZ.dist (b.map fxS) (b.map fxS') + 2 * (ε + η)
    omega
  covers := by
    intro w hw
    have hwNoSub : dZ.dist r w + 2 * (ε + η) ≤ s := by omega
    have hwS : dZ.dist r w ≤ S - η := by
      apply Nat.le_sub_of_add_le
      omega
    obtain ⟨yS, hwy⟩ := b.covers w hwS
    have hzy : dZ.dist r (b.map yS) ≤
        dZ.dist r w + dZ.dist w (b.map yS) := dZ.triangle r w (b.map yS)
    have hyReverse :=
      (b.distortion (⟨q, by simp [dY.self]⟩) yS).2
    rw [b.mapBase] at hyReverse
    change dY.dist q yS.1 < dZ.dist r (b.map yS) + η at hyReverse
    have hySmall : dY.dist q yS.1 + 2 * ε < s := by omega
    have hyR : dY.dist q yS.1 ≤ R - ε := by
      apply Nat.le_sub_of_add_le
      omega
    obtain ⟨xR, hyx⟩ := a.covers yS.1 hyR
    have hqx : dY.dist q (a.map xR) ≤
        dY.dist q yS.1 + dY.dist yS.1 (a.map xR) :=
      dY.triangle q yS.1 (a.map xR)
    have hxReverse :=
      (a.distortion (⟨p, by simp [dX.self]⟩) xR).2
    rw [a.mapBase] at hxReverse
    change dX.dist p xR.1 < dY.dist q (a.map xR) + ε at hxReverse
    have hxS : dX.dist p xR.1 ≤ s := by omega
    let xS : ClosedBallPoint dX p s := ⟨xR.1, hxS⟩
    have hfxS : dY.dist q (a.map xR) ≤ S := by
      have hrad := a.radialEstimate xR
      change dY.dist q (a.map xR) < dX.dist p xR.1 + ε at hrad
      omega
    let fxS : ClosedBallPoint dY q S := ⟨a.map xR, hfxS⟩
    have hmiddle := (b.distortion yS fxS).1
    change dZ.dist (b.map yS) (b.map fxS) <
      dY.dist yS.1 (a.map xR) + η at hmiddle
    have htotal : dZ.dist w (b.map fxS) ≤
        dZ.dist w (b.map yS) + dZ.dist (b.map yS) (b.map fxS) :=
      dZ.triangle w (b.map yS) (b.map fxS)
    refine ⟨xS, ?_⟩
    dsimp only
    have hfinal : dZ.dist w (b.map fxS) < 2 * (ε + η) :=
      Nat.lt_of_le_of_lt htotal (by omega)
    exact hfinal

end ClosedBallApproximation

/-! ## Global approximation calculus -/

/-- Pairwise additive distortion bound.  Its two inequalities are the
natural-valued form of an absolute distance error (MC04--MC05, lines 916--984).
-/
def DistortionAtMost {X : Type u} {Y : Type v}
    (dX : NatMetric X) (dY : NatMetric Y) (f : X → Y) (ε : Nat) : Prop :=
  ∀ x x',
    dY.dist (f x) (f x') ≤ dX.dist x x' + ε ∧
    dX.dist x x' ≤ dY.dist (f x) (f x') + ε

theorem distortion_id {X : Type u} (d : NatMetric X) :
    DistortionAtMost d d id 0 := by
  intro x x'
  simp

theorem distortion_comp {X : Type u} {Y : Type v} {Z : Type w}
    {dX : NatMetric X} {dY : NatMetric Y} {dZ : NatMetric Z}
    {f : X → Y} {g : Y → Z} {ε η : Nat}
    (hf : DistortionAtMost dX dY f ε)
    (hg : DistortionAtMost dY dZ g η) :
    DistortionAtMost dX dZ (g ∘ f) (ε + η) := by
  intro x x'
  have hf' := hf x x'
  have hg' := hg (f x) (f x')
  constructor
  · change dZ.dist (g (f x)) (g (f x')) ≤ dX.dist x x' + (ε + η)
    calc
      dZ.dist (g (f x)) (g (f x')) ≤ dY.dist (f x) (f x') + η := hg'.1
      _ ≤ (dX.dist x x' + ε) + η := Nat.add_le_add_right hf'.1 η
      _ = dX.dist x x' + (ε + η) := by omega
  · change dX.dist x x' ≤ dZ.dist (g (f x)) (g (f x')) + (ε + η)
    calc
      dX.dist x x' ≤ dY.dist (f x) (f x') + ε := hf'.2
      _ ≤ (dZ.dist (g (f x)) (g (f x')) + η) + ε :=
        Nat.add_le_add_right hg'.2 ε
      _ = dZ.dist (g (f x)) (g (f x')) + (ε + η) := by omega

/-- A map with bounded distortion and a witnessed covering image.  This is the
data used in MC05 at lines 959--984 (`lem:metric-global-approx`); continuity is
intentionally absent. -/
structure GlobalApproximation {X : Type u} {Y : Type v}
    (dX : NatMetric X) (dY : NatMetric Y) (ε : Nat) where
  map : X → Y
  distortion : DistortionAtMost dX dY map ε
  covers : ∀ y, ∃ x, dY.dist y (map x) ≤ ε

namespace GlobalApproximation

variable {X : Type u} {Y : Type v} {dX : NatMetric X} {dY : NatMetric Y}
  {ε : Nat} (a : GlobalApproximation dX dY ε)

/-- Choice of the explicit inverse witnesses from the covering property. -/
noncomputable def quasiInverse (y : Y) : X := Classical.choose (a.covers y)

theorem quasiInverse_spec (y : Y) :
    dY.dist y (a.map (a.quasiInverse y)) ≤ ε :=
  Classical.choose_spec (a.covers y)

/-- The selected inverse has distortion at most `3 ε`, matching the constant
in MC05 (lines 967--972). -/
theorem quasiInverse_distortion :
    DistortionAtMost dY dX a.quasiInverse (3 * ε) := by
  intro y y'
  have hy := a.quasiInverse_spec y
  have hy' := a.quasiInverse_spec y'
  have hmap := a.distortion (a.quasiInverse y) (a.quasiInverse y')
  have hleft1 := dY.triangle (a.map (a.quasiInverse y)) y y'
  have hleft2 := dY.triangle (a.map (a.quasiInverse y)) y'
    (a.map (a.quasiInverse y'))
  have hright1 := dY.triangle y (a.map (a.quasiInverse y))
    (a.map (a.quasiInverse y'))
  have hright2 := dY.triangle y (a.map (a.quasiInverse y')) y'
  have hysymm : dY.dist (a.map (a.quasiInverse y)) y =
      dY.dist y (a.map (a.quasiInverse y)) := dY.symm _ _
  have hy'symm : dY.dist (a.map (a.quasiInverse y')) y' =
      dY.dist y' (a.map (a.quasiInverse y')) := dY.symm _ _
  constructor <;> omega

/-- The forward-after-reverse error is the covering error. -/
theorem map_quasiInverse_close (y : Y) :
    dY.dist (a.map (a.quasiInverse y)) y ≤ ε := by
  rw [dY.symm]
  exact a.quasiInverse_spec y

/-- The reverse-after-forward error is at most `2 ε` (MC05, line 971). -/
theorem quasiInverse_map_close (x : X) :
    dX.dist (a.quasiInverse (a.map x)) x ≤ 2 * ε := by
  have hc := a.quasiInverse_spec (a.map x)
  have hc' : dY.dist (a.map (a.quasiInverse (a.map x))) (a.map x) ≤ ε := by
    rw [dY.symm]
    exact hc
  have hd := (a.distortion (a.quasiInverse (a.map x)) x).2
  calc
    dX.dist (a.quasiInverse (a.map x)) x ≤
        dY.dist (a.map (a.quasiInverse (a.map x))) (a.map x) + ε := hd
    _ ≤ ε + ε := Nat.add_le_add_right hc' ε
    _ = 2 * ε := by omega

end GlobalApproximation

end Poincare.Master207A
