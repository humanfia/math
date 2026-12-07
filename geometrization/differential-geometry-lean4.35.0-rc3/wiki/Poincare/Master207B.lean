import Std

/-!
# Executable contracts from `master207B.tex`

This module formalizes a deliberately bounded, self-contained slice of the
revision-207 blueprint.  It does **not** claim the differential-geometric or
topological producer theorems of the blueprint.  It gives kernel-checked
finite block maps, their forgetful projections, a discrete exact-marker
recovery theorem, paired-side algebra, and the non-circular certificate
composition layer used by Chapter 16.

Only `Init`/`Std` are imported.  Upstream geometric facts occur as visibly
named evidence fields; none is promoted to an axiom or to a theorem without
premises.
-/

namespace Poincare.Master207B

/-! ## Chapter 14: finite block maps and retained projections -/

/-- A finite coordinate block: `dim` vector coordinates and one scalar marker.

This is the combinatorial content of FC01, `master207B.tex` lines 81--116.
The analytic source uses real Euclidean blocks.  Natural coordinates here give
an executable finite-grid model of the marker mechanism. -/
structure BlockValue (dim : Nat) where
  vector : Fin dim → Nat
  marker : Nat

namespace BlockValue

/-- The zero block used by zero extension outside a cutoff support. -/
def zero (dim : Nat) : BlockValue dim where
  vector := fun _ => 0
  marker := 0

@[simp] theorem zero_vector (dim : Nat) (j : Fin dim) :
    (zero dim).vector j = 0 := rfl

@[simp] theorem zero_marker (dim : Nat) : (zero dim).marker = 0 := rfl

end BlockValue

/-- The four disjoint finite chart families of FC01. -/
structure BlockCounts where
  zero : Nat
  slim : Nat
  edge : Nat
  two : Nat

/-- Full `Q₁`: scale, the separate `E'` block, and all four chart families. -/
structure Q1 (n : BlockCounts) where
  scale : Nat
  ePrime : BlockValue 1
  zero : Fin n.zero → BlockValue 1
  slim : Fin n.slim → BlockValue 1
  edge : Fin n.edge → BlockValue 1
  two : Fin n.two → BlockValue 2

/-- `Q₂ = H₀ ⊕ Hₛ ⊕ Hₑ`. -/
structure Q2 (n : BlockCounts) where
  zero : Fin n.zero → BlockValue 1
  slim : Fin n.slim → BlockValue 1
  edge : Fin n.edge → BlockValue 1

/-- `Q₃ = H₀ ⊕ Hₛ`. -/
structure Q3 (n : BlockCounts) where
  zero : Fin n.zero → BlockValue 1
  slim : Fin n.slim → BlockValue 1

/-- `Q₄ = H₀`. -/
structure Q4 (n : BlockCounts) where
  zero : Fin n.zero → BlockValue 1

namespace Projection

/-- Forget the scale, `E'`, and two-stratum blocks. -/
def p12 {n : BlockCounts} (x : Q1 n) : Q2 n where
  zero := x.zero
  slim := x.slim
  edge := x.edge

/-- Forget edge blocks. -/
def p23 {n : BlockCounts} (x : Q2 n) : Q3 n where
  zero := x.zero
  slim := x.slim

/-- Forget slim blocks. -/
def p34 {n : BlockCounts} (x : Q3 n) : Q4 n where
  zero := x.zero

def p13 {n : BlockCounts} (x : Q1 n) : Q3 n := p23 (p12 x)
def p24 {n : BlockCounts} (x : Q2 n) : Q4 n := p34 (p23 x)
def p14 {n : BlockCounts} (x : Q1 n) : Q4 n := p34 (p13 x)

/-- FC01's projection identity `π₂,₃ π₁,₂ = π₁,₃`. -/
theorem p12_p23 {n : BlockCounts} (x : Q1 n) :
    p23 (p12 x) = p13 x := rfl

/-- The three-step and direct projections from `Q₁` to `Q₄` agree. -/
theorem p12_p23_p34 {n : BlockCounts} (x : Q1 n) :
    p34 (p23 (p12 x)) = p14 x := rfl

/-- The last two projection stages commute with the defined composite. -/
theorem p23_p34 {n : BlockCounts} (x : Q2 n) :
    p34 (p23 x) = p24 x := rfl

/-- Changing only the retained scale coordinate cannot be observed in `Q₂`.
This makes precise the warning after FC04 that later projections discard it. -/
def withScale {n : BlockCounts} (scale : Nat) (x : Q1 n) : Q1 n where
  scale := scale
  ePrime := x.ePrime
  zero := x.zero
  slim := x.slim
  edge := x.edge
  two := x.two

theorem p12_withScale {n : BlockCounts} (scale : Nat) (x : Q1 n) :
    p12 (withScale scale x) = p12 x := rfl

end Projection

/-- A buffered local chart specialized to a Boolean cutoff.

The source cutoff is `[0,1]`-valued.  This finite-grid specialization models
the exact inner region (`true`) and zero extension (`false`).  `supported`
is the executable analogue of “closed support contained in `Uᵢ`”. -/
structure BlockChart (M : Type) (dim : Nat) where
  radius : Nat
  radius_pos : 0 < radius
  domain : M → Prop
  coordinate : M → Fin dim → Nat
  cutoff : M → Bool
  supported : ∀ p, cutoff p = true → domain p

namespace BlockChart

/-- Denominator-`denom` evaluation of a constant-radius block.

Both vector and marker carry the same scale, exactly as
`(Rᵢ ηᵢ ζᵢ, Rᵢ ζᵢ)` in FC01. -/
def eval {M : Type} {dim : Nat} (c : BlockChart M dim)
    (denom : Nat) (p : M) : BlockValue dim :=
  if c.cutoff p then
    { vector := fun j => c.radius * (denom * c.coordinate p j)
      marker := c.radius * denom }
  else
    BlockValue.zero dim

@[simp] theorem eval_of_cutoff_true {M : Type} {dim : Nat}
    (c : BlockChart M dim) (denom : Nat) (p : M)
    (h : c.cutoff p = true) :
    c.eval denom p =
      { vector := fun j => c.radius * (denom * c.coordinate p j)
        marker := c.radius * denom } := by
  simp [eval, h]

@[simp] theorem eval_of_cutoff_false {M : Type} {dim : Nat}
    (c : BlockChart M dim) (denom : Nat) (p : M)
    (h : c.cutoff p = false) :
    c.eval denom p = BlockValue.zero dim := by
  simp [eval, h]

end BlockChart

/-- The distinguished `E'` chart from FC01.  Unlike the constant-radius chart
families, its radius is the pointwise scale `rho(p)` and therefore is supplied
at evaluation time.  Keeping a separate type prevents the constant-radius and
variable-radius formulas from being silently interchanged.

Traceability: `def:fibration-block-map`, `master207B.tex` lines 91--105. -/
structure VariableScaleBlockChart (M : Type) (dim : Nat) where
  domain : M → Prop
  coordinate : M → Fin dim → Nat
  cutoff : M → Bool
  supported : ∀ p, cutoff p = true → domain p

namespace VariableScaleBlockChart

/-- Grid evaluation of `(rho(p) eta(p) zeta(p), rho(p) zeta(p))`. -/
def eval {M : Type} {dim : Nat} (c : VariableScaleBlockChart M dim)
    (radius denom : Nat) (p : M) : BlockValue dim :=
  if c.cutoff p then
    { vector := fun j => radius * (denom * c.coordinate p j)
      marker := radius * denom }
  else
    BlockValue.zero dim

@[simp] theorem eval_of_cutoff_true {M : Type} {dim : Nat}
    (c : VariableScaleBlockChart M dim) (radius denom : Nat) (p : M)
    (h : c.cutoff p = true) :
    c.eval radius denom p =
      { vector := fun j => radius * (denom * c.coordinate p j)
        marker := radius * denom } := by
  simp [eval, h]

@[simp] theorem eval_of_cutoff_false {M : Type} {dim : Nat}
    (c : VariableScaleBlockChart M dim) (radius denom : Nat) (p : M)
    (h : c.cutoff p = false) :
    c.eval radius denom p = BlockValue.zero dim := by
  simp [eval, h]

end VariableScaleBlockChart

/-- Concrete finite data whose evaluation is the FC01 block map. -/
structure FiniteBlockMap (M : Type) (n : BlockCounts) where
  denom : Nat
  denom_pos : 0 < denom
  scale : M → Nat
  scale_pos : ∀ p, 0 < scale p
  ePrime : VariableScaleBlockChart M 1
  zero : Fin n.zero → BlockChart M 1
  slim : Fin n.slim → BlockChart M 1
  edge : Fin n.edge → BlockChart M 1
  two : Fin n.two → BlockChart M 2

namespace FiniteBlockMap

/-- Evaluate every member of each finite family. -/
def eval {M : Type} {n : BlockCounts} (F : FiniteBlockMap M n)
    (p : M) : Q1 n where
  scale := F.scale p
  ePrime := F.ePrime.eval (F.scale p) F.denom p
  zero := fun i => (F.zero i).eval F.denom p
  slim := fun i => (F.slim i).eval F.denom p
  edge := fun i => (F.edge i).eval F.denom p
  two := fun i => (F.two i).eval F.denom p

/-- Projecting an evaluated map to `Q₂` retains exactly zero/slim/edge blocks. -/
theorem p12_eval {M : Type} {n : BlockCounts} (F : FiniteBlockMap M n)
    (p : M) :
    Projection.p12 (F.eval p) =
      { zero := fun i => (F.zero i).eval F.denom p
        slim := fun i => (F.slim i).eval F.denom p
        edge := fun i => (F.edge i).eval F.denom p } := rfl

/-- Projecting an evaluated map to `Q₄` retains exactly the zero blocks. -/
theorem p14_eval {M : Type} {n : BlockCounts} (F : FiniteBlockMap M n)
    (p : M) :
    Projection.p14 (F.eval p) =
      { zero := fun i => (F.zero i).eval F.denom p } := rfl

/-- FC04's first-image scale is literally the retained scale coordinate. -/
@[simp] theorem eval_scale {M : Type} {n : BlockCounts}
    (F : FiniteBlockMap M n) (p : M) : (F.eval p).scale = F.scale p := rfl

theorem eval_scale_pos {M : Type} {n : BlockCounts}
    (F : FiniteBlockMap M n) (p : M) : 0 < (F.eval p).scale :=
  F.scale_pos p

/-- The `E'` marker uses the pointwise scale rather than a chart constant.
This is the executable FC01 distinction missed by the initial model. -/
@[simp] theorem eval_ePrime_marker_of_cutoff_true {M : Type}
    {n : BlockCounts} (F : FiniteBlockMap M n) (p : M)
    (h : F.ePrime.cutoff p = true) :
    (F.eval p).ePrime.marker = F.scale p * F.denom := by
  simp [eval, VariableScaleBlockChart.eval, h]

/-- Hence the image scale is independent of the chosen preimage, the algebraic
core of FC04 (`master207B.tex` lines 212--237). -/
theorem scale_eq_of_same_image {M : Type} {n : BlockCounts}
    (F : FiniteBlockMap M n) {p q : M} (h : F.eval p = F.eval q) :
    F.scale p = F.scale q := by
  exact congrArg Q1.scale h

end FiniteBlockMap

/-! ### Finite retained-projection adjustment histories (FC32) -/

/-- A discrete postcomposition stage that may alter discarded coordinates but
retains the whole `Q2` projection.  This is the exact algebraic premise used by
FC32; it makes no analytic claim about derivatives or fibers. -/
structure RetainedQ2Adjustment (n : BlockCounts) where
  toFun : Q1 n → Q1 n
  preservesQ2 : ∀ x, Projection.p12 (toFun x) = Projection.p12 x

namespace RetainedQ2Adjustment

/-- Apply a finite adjustment history in list order. -/
def applyHistory {n : BlockCounts} :
    List (RetainedQ2Adjustment n) → Q1 n → Q1 n
  | [], x => x
  | stage :: rest, x => applyHistory rest (stage.toFun x)

/-- Every finite history still factors over the retained projection by the
identity map on `Q2`.  This is the discrete retained-projection clause of
FC32, `lem:fibration-postcomposition`, lines 2847--2865. -/
theorem p12_applyHistory {n : BlockCounts}
    (history : List (RetainedQ2Adjustment n)) (x : Q1 n) :
    Projection.p12 (applyHistory history x) = Projection.p12 x := by
  induction history generalizing x with
  | nil => rfl
  | cons stage rest ih =>
      rw [applyHistory, ih, stage.preservesQ2]

/-- Postcomposition cannot separate a fiber already identified by the
original map.  As in FC32, the converse would require injectivity and is not
asserted. -/
theorem fiber_inclusion {M : Type} {n : BlockCounts}
    (history : List (RetainedQ2Adjustment n)) (f : M → Q1 n)
    {p q : M} (h : f p = f q) :
    applyHistory history (f p) = applyHistory history (f q) := by
  simp [h]

/-- Each zero block, including its marker, is preserved exactly. -/
theorem zeroBlock_applyHistory {n : BlockCounts}
    (history : List (RetainedQ2Adjustment n)) (x : Q1 n)
    (i : Fin n.zero) :
    (Projection.p12 (applyHistory history x)).zero i =
      (Projection.p12 x).zero i := by
  rw [p12_applyHistory]

/-- Each slim block, including its marker, is preserved exactly. -/
theorem slimBlock_applyHistory {n : BlockCounts}
    (history : List (RetainedQ2Adjustment n)) (x : Q1 n)
    (i : Fin n.slim) :
    (Projection.p12 (applyHistory history x)).slim i =
      (Projection.p12 x).slim i := by
  rw [p12_applyHistory]

/-- Each edge block, including its marker, is preserved exactly. -/
theorem edgeBlock_applyHistory {n : BlockCounts}
    (history : List (RetainedQ2Adjustment n)) (x : Q1 n)
    (i : Fin n.edge) :
    (Projection.p12 (applyHistory history x)).edge i =
      (Projection.p12 x).edge i := by
  rw [p12_applyHistory]

end RetainedQ2Adjustment

/-! FC02's analytic derivative estimate needs a normed smooth category, which
is intentionally outside this module.  The finite-support counting step used
by that estimate is nevertheless completely discrete and is proved here. -/

/-- A list of at most `N` active block contributions, each at most `B`, has
total scalar budget at most `N*B`.

Traceability: FC02, `master207B.tex` lines 139--176. -/
theorem activeBlockBudgetBound (active : List Nat) (B N : Nat)
    (each : ∀ x, x ∈ active → x ≤ B) (count : active.length ≤ N) :
    active.sum ≤ N * B := by
  have hlocal : active.sum ≤ active.length * B := by
    clear count N
    induction active with
    | nil => simp
    | cons x xs ih =>
        simp only [List.sum_cons, List.length_cons]
        have hx : x ≤ B := each x (by simp)
        have hxs : ∀ y, y ∈ xs → y ≤ B := by
          intro y hy
          exact each y (by simp [hy])
        have htail := ih hxs
        simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          Nat.add_le_add hx htail
  exact Nat.le_trans hlocal (Nat.mul_le_mul_right B count)

/-! ### Marker recovery (FC03, lines 181--209) -/

/-- Coordinatewise strict closeness, including the marker coordinate.

This is the `ℓ∞` consequence of the Euclidean ball hypothesis in FC03. -/
structure BlockClose {dim : Nat} (x y : BlockValue dim) (epsilon : Nat) : Prop where
  marker_lt : x.marker < y.marker + epsilon
  marker_gt : y.marker < x.marker + epsilon
  vector_lt : ∀ j, x.vector j < y.vector j + epsilon
  vector_gt : ∀ j, y.vector j < x.vector j + epsilon

/-- A denominator-free statement that two grid coordinates differ by less
than `epsilon / denom` in both directions. -/
def GridClose (denom x y epsilon : Nat) : Prop :=
  denom * x < denom * y + epsilon ∧
  denom * y < denom * x + epsilon

/-- **FC03 finite-grid specialization.**  A ball smaller than one marker unit
cannot contain a point from outside the chart.  Moreover every raw coordinate
is recovered at the corresponding denominator-scaled precision.

Traceability: `master207B.tex` lines 181--209,
label `lem:fibration-marker-recovery`.
-/
theorem marker_recovers_coordinate {M : Type} {dim : Nat}
    (c : BlockChart M dim) (denom epsilon : Nat)
    (hdenom : epsilon < denom) (p q : M)
    (hp : c.cutoff p = true)
    (hclose : BlockClose (c.eval denom q) (c.eval denom p)
      (c.radius * epsilon)) :
    c.cutoff q = true ∧ c.domain q ∧
      ∀ j, GridClose denom (c.coordinate q j) (c.coordinate p j) epsilon := by
  have hq : c.cutoff q = true := by
    cases hcut : c.cutoff q with
    | false =>
        have hmarker := hclose.marker_gt
        simp [BlockChart.eval, hp, hcut, BlockValue.zero] at hmarker
        have : denom < epsilon :=
          (Nat.mul_lt_mul_left c.radius_pos).mp (by
            simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmarker)
        exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_lt hdenom)) this)
    | true => rfl
  refine ⟨hq, c.supported q hq, ?_⟩
  intro j
  have hv₁ := hclose.vector_lt j
  have hv₂ := hclose.vector_gt j
  simp [BlockChart.eval, hp, hq] at hv₁ hv₂
  constructor
  · apply (Nat.mul_lt_mul_left c.radius_pos).mp
    simpa [Nat.mul_add, Nat.mul_assoc] using hv₁
  · apply (Nat.mul_lt_mul_left c.radius_pos).mp
    simpa [Nat.mul_add, Nat.mul_assoc] using hv₂

/-- A retained projection gives the same recovery theorem because the entire
block, including its marker, remains available.  This is the explicit logical
form of the final paragraph of FC03. -/
theorem marker_recovery_from_retained_block {M : Type} {dim : Nat}
    (c : BlockChart M dim) (denom epsilon : Nat)
    (hdenom : epsilon < denom) (p q : M)
    (hp : c.cutoff p = true)
    (retained : M → BlockValue dim)
    (hretained : ∀ x, retained x = c.eval denom x)
    (hclose : BlockClose (retained q) (retained p) (c.radius * epsilon)) :
    c.cutoff q = true ∧ c.domain q := by
  have hc : BlockClose (c.eval denom q) (c.eval denom p)
      (c.radius * epsilon) := by
    rw [hretained q, hretained p] at hclose
    exact hclose
  have recovered := marker_recovers_coordinate c denom epsilon hdenom p q hp hc
  exact ⟨recovered.1, recovered.2.1⟩

/-! ## Chapter 16: finite marked assembly and certificate composition -/

/-- Eight geometry tags used by the Geometrization endpoint. -/
inductive GeometryTag where
  | spherical
  | sphereTimesLine
  | euclidean
  | hyperbolic
  | nil
  | sol
  | hyperbolicPlaneTimesLine
  | universalCoverSL2
  deriving DecidableEq, Repr

/-- A dependent cut label `(i,j)`.  Both bounds are data, so the family is
manifestly finite without identifying equal-looking carriers.

Traceability: GA02, `master207B.tex` lines 13503--13521. -/
structure TaggedCut (primeCount : Nat) (cutCount : Fin primeCount → Nat) where
  prime : Fin primeCount
  cut : Fin (cutCount prime)

namespace TaggedCut

/-- An explicit finite enumeration of all dependent cut labels. -/
def enumerate (primeCount : Nat) (cutCount : Fin primeCount → Nat) :
    List (TaggedCut primeCount cutCount) :=
  (List.ofFn fun i : Fin primeCount => i).flatMap fun i =>
    List.ofFn fun j : Fin (cutCount i) => TaggedCut.mk i j

/-- Every dependent cut label occurs in the explicit finite enumeration. -/
theorem mem_enumerate (primeCount : Nat) (cutCount : Fin primeCount → Nat)
    (x : TaggedCut primeCount cutCount) :
    x ∈ enumerate primeCount cutCount := by
  rcases x with ⟨i, j⟩
  simp [enumerate]

/-- Equality of tagged cuts forces equality of their outer prime labels. -/
theorem prime_eq_of_eq {primeCount : Nat} {cutCount : Fin primeCount → Nat}
    {x y : TaggedCut primeCount cutCount} (h : x = y) :
    x.prime = y.prime := congrArg TaggedCut.prime h

/-- Two cuts carried by distinct prime slots remain distinct even when their
topological or geometric descriptions happen to agree. -/
theorem ne_of_prime_ne {primeCount : Nat} {cutCount : Fin primeCount → Nat}
    {x y : TaggedCut primeCount cutCount} (h : x.prime ≠ y.prime) : x ≠ y := by
  intro hxy
  exact h (prime_eq_of_eq hxy)

end TaggedCut

/-- A finite boundary-side pairing.  `mate` is a fixed-point-free involution,
the algebraic content of GA03 (`master207B.tex` lines 13527--13544). -/
structure SidePairing (sideCount : Nat) where
  mate : Fin sideCount → Fin sideCount
  mate_mate : ∀ s, mate (mate s) = s
  mate_ne : ∀ s, mate s ≠ s

namespace SidePairing

/-- Two side labels describe the same seam exactly when they are equal or
paired by `mate`.  Loop edges are allowed: this relation says nothing about
which cut carrier owns either side. -/
def SameSeam {sideCount : Nat} (P : SidePairing sideCount)
    (s t : Fin sideCount) : Prop := t = s ∨ t = P.mate s

theorem mate_injective {sideCount : Nat} (P : SidePairing sideCount) :
    ∀ {s t}, P.mate s = P.mate t → s = t := by
  intro s t h
  calc
    s = P.mate (P.mate s) := (P.mate_mate s).symm
    _ = P.mate (P.mate t) := congrArg P.mate h
    _ = t := P.mate_mate t

theorem sameSeam_refl {sideCount : Nat} (P : SidePairing sideCount)
    (s : Fin sideCount) : P.SameSeam s s := Or.inl rfl

theorem sameSeam_symm {sideCount : Nat} (P : SidePairing sideCount)
    {s t : Fin sideCount} : P.SameSeam s t → P.SameSeam t s := by
  intro h
  rcases h with h | h
  · exact Or.inl h.symm
  · right
    rw [h, P.mate_mate]

theorem sameSeam_trans {sideCount : Nat} (P : SidePairing sideCount)
    {r s t : Fin sideCount} :
    P.SameSeam r s → P.SameSeam s t → P.SameSeam r t := by
  intro hrs hst
  rcases hrs with hrs | hrs
  · simpa [hrs] using hst
  · rcases hst with hst | hst
    · exact Or.inr (hst.trans hrs)
    · left
      calc
        t = P.mate s := hst
        _ = P.mate (P.mate r) := congrArg P.mate hrs
        _ = r := P.mate_mate r

/-- The seam orbit of `s` consists of the two distinct labels `s` and
`mate s`; this is GA03's “every orbit has two sides”. -/
theorem seam_has_exactly_two_sides {sideCount : Nat}
    (P : SidePairing sideCount) (s t : Fin sideCount) :
    P.SameSeam s t ↔ t = s ∨ t = P.mate s := Iff.rfl

theorem seam_sides_distinct {sideCount : Nat} (P : SidePairing sideCount)
    (s : Fin sideCount) : s ≠ P.mate s := by
  intro h
  exact P.mate_ne s h.symm

end SidePairing

/-! ## Conditional assembly schema

The declarations below package evidence supplied by topology and geometry
producers.  They are intentionally namespaced as a schema: they do not prove
that the source's smooth carriers, diffeomorphisms, metrics, or producers
exist. -/

namespace ConditionalAssemblySchema

/-- The predicates deliberately left to topology producers.  Keeping them in
one language record makes every upstream obligation visible in the types used
below. -/
structure TopologyLanguage (Carrier : Type) where
  closedOriented : Carrier → Prop
  prime : Carrier → Prop
  incompressibleSeam : Carrier → Nat → Prop
  cutComponents : Carrier → List Carrier → Prop
  primeReconstruction : Carrier → List Carrier → Prop
  connectedSumReconstruction : List Carrier → Carrier → Prop

/-- The predicates deliberately left to metric/model producers.  Every
predicate mentions the same carrier and metric value, preventing evidence for
one metric from being attached to another. -/
structure GeometryLanguage (Carrier Metric : Type) where
  wholeInterior : Carrier → Metric → Prop
  complete : Carrier → Metric → Prop
  locallyModeled : Carrier → Metric → GeometryTag → Prop
  finiteVolume : Carrier → Metric → Prop
  markedEndsCompatible : Carrier → Metric → Prop

/-- A concrete witness for the geometry of one actual cut carrier (GA08,
`master207B.tex` lines 13648--13664). -/
structure GeometricWitness {Carrier Metric : Type}
    (G : GeometryLanguage Carrier Metric) (carrier : Carrier) where
  tag : GeometryTag
  metric : Metric
  wholeInterior : G.wholeInterior carrier metric
  complete : G.complete carrier metric
  localCharts : G.locallyModeled carrier metric tag
  markedEnds : G.markedEndsCompatible carrier metric
  hyperbolicFiniteVolume : tag = .hyperbolic → G.finiteVolume carrier metric

/-- GA01's pure marked data, with no endpoint certificate field.

The finite `Fin` indices preserve multiplicities.  Reconstruction and
incompressibility are honest upstream evidence fields, as the TeX explicitly
requires; the assembly theorems below only package and compose them.

Traceability: `def:assembly-marked-input`, lines 13480--13501. -/
structure PureMarkedAssemblyData (Carrier : Type)
    (T : TopologyLanguage Carrier) (initial : Carrier) where
  primeCount : Nat
  cutCount : Fin primeCount → Nat
  sideCount : Nat
  primes : Fin primeCount → Carrier
  cuts : (i : Fin primeCount) → Fin (cutCount i) → Carrier
  sideOwner : Fin sideCount → TaggedCut primeCount cutCount
  pairing : SidePairing sideCount
  primesClosedOriented : ∀ i, T.closedOriented (primes i)
  primesPrime : ∀ i, T.prime (primes i)
  seamsIncompressible : ∀ s,
    T.incompressibleSeam (primes (sideOwner s).prime) s.val
  cutComponentsExact : ∀ i,
    T.cutComponents (primes i) (List.ofFn (cuts i))
  primesReconstructed : ∀ i,
    T.primeReconstruction (primes i) (List.ofFn (cuts i))
  initialReconstructed :
    T.connectedSumReconstruction (List.ofFn primes) initial

namespace PureMarkedAssemblyData

/-- The actual cut carrier selected by a tagged dependent index. -/
def cutAt {Carrier : Type} {T : TopologyLanguage Carrier} {initial : Carrier}
    (D : PureMarkedAssemblyData Carrier T initial)
    (x : TaggedCut D.primeCount D.cutCount) : Carrier :=
  D.cuts x.prime x.cut

/-- GA02's complete finite dependent indexing, now as an executable list with
a coverage proof. -/
theorem every_cut_is_enumerated {Carrier : Type}
    {T : TopologyLanguage Carrier} {initial : Carrier}
    (D : PureMarkedAssemblyData Carrier T initial)
    (x : TaggedCut D.primeCount D.cutCount) :
    x ∈ TaggedCut.enumerate D.primeCount D.cutCount :=
  TaggedCut.mem_enumerate D.primeCount D.cutCount x

end PureMarkedAssemblyData

/-- A GA08 witness for every cut index of the *same* marked data record. -/
abbrev GeometryFamily {Carrier Metric : Type}
    {T : TopologyLanguage Carrier} (G : GeometryLanguage Carrier Metric)
    {initial : Carrier} (D : PureMarkedAssemblyData Carrier T initial) :=
  (x : TaggedCut D.primeCount D.cutCount) → GeometricWitness G (D.cutAt x)

/-- Explicit intermediate assembled data.  It is useful for branch adapters:
it contains GA01 plus GA08, not the endpoint certificate. -/
structure AssembledData (Carrier Metric : Type)
    (T : TopologyLanguage Carrier) (G : GeometryLanguage Carrier Metric)
    (initial : Carrier) where
  marked : PureMarkedAssemblyData Carrier T initial
  geometry : GeometryFamily G marked

/-- The endpoint certificate produced by GA14.  All of its fields name either
pure marked data or a geometric witness attached to one of that data's actual
cut carriers. -/
structure GeometrizationCertificate (Carrier Metric : Type)
    (T : TopologyLanguage Carrier) (G : GeometryLanguage Carrier Metric)
    (initial : Carrier) where
  marked : PureMarkedAssemblyData Carrier T initial
  geometry : GeometryFamily G marked

/-- GA14: construct the certificate from explicit assembled data.

Traceability: `thm:assembly-certificate`, lines 13746--13762. -/
def certificateOfAssembledData {Carrier Metric : Type}
    {T : TopologyLanguage Carrier} {G : GeometryLanguage Carrier Metric}
    {initial : Carrier} (A : AssembledData Carrier Metric T G initial) :
    GeometrizationCertificate Carrier Metric T G initial where
  marked := A.marked
  geometry := A.geometry

@[simp] theorem certificateOfAssembledData_marked {Carrier Metric : Type}
    {T : TopologyLanguage Carrier} {G : GeometryLanguage Carrier Metric}
    {initial : Carrier} (A : AssembledData Carrier Metric T G initial) :
    (certificateOfAssembledData A).marked = A.marked := rfl

/-- GA14 retains the exact witness associated to every tagged cut; it cannot
silently swap the carrier or metric. -/
theorem certificateOfAssembledData_geometry {Carrier Metric : Type}
    {T : TopologyLanguage Carrier} {G : GeometryLanguage Carrier Metric}
    {initial : Carrier} (A : AssembledData Carrier Metric T G initial)
    (x : TaggedCut A.marked.primeCount A.marked.cutCount) :
    (certificateOfAssembledData A).geometry x = A.geometry x := rfl

/-- A readily consumable projection of GA14: every certified cut metric is
complete on its recorded carrier. -/
theorem certificate_metric_complete {Carrier Metric : Type}
    {T : TopologyLanguage Carrier} {G : GeometryLanguage Carrier Metric}
    {initial : Carrier}
    (C : GeometrizationCertificate Carrier Metric T G initial)
    (x : TaggedCut C.marked.primeCount C.marked.cutCount) :
    G.complete (C.marked.cutAt x) (C.geometry x).metric :=
  (C.geometry x).complete

/-- Hyperbolic finite volume is conditional on the tag, exactly as in GA08;
no finite-volume claim is manufactured for the other seven geometries. -/
theorem certificate_hyperbolic_finiteVolume {Carrier Metric : Type}
    {T : TopologyLanguage Carrier} {G : GeometryLanguage Carrier Metric}
    {initial : Carrier}
    (C : GeometrizationCertificate Carrier Metric T G initial)
    (x : TaggedCut C.marked.primeCount C.marked.cutCount)
    (h : (C.geometry x).tag = .hyperbolic) :
    G.finiteVolume (C.marked.cutAt x) (C.geometry x).metric :=
  (C.geometry x).hyperbolicFiniteVolume h

/-- Public existential wrapper corresponding to `Geometrizes M`. -/
def Geometrizes (Carrier Metric : Type)
    (T : TopologyLanguage Carrier) (G : GeometryLanguage Carrier Metric)
    (initial : Carrier) : Prop :=
  Nonempty (GeometrizationCertificate Carrier Metric T G initial)

/-- GA15: no second decomposition choice is made. -/
theorem geometrizesOfAssembledData {Carrier Metric : Type}
    {T : TopologyLanguage Carrier} {G : GeometryLanguage Carrier Metric}
    {initial : Carrier} (A : AssembledData Carrier Metric T G initial) :
    Geometrizes Carrier Metric T G initial :=
  ⟨certificateOfAssembledData A⟩

/-- A visible GA17-style structural normalizer.  The only operation it exports
is the construction of the explicit intermediate record. -/
structure StructuralNormalizer (Package Carrier Metric : Type)
    (T : TopologyLanguage Carrier) (G : GeometryLanguage Carrier Metric)
    (initial : Carrier) where
  normalize : Package → AssembledData Carrier Metric T G initial

/-- GA18: composition of structural normalization and GA14. -/
def certificateOfPackage {Package Carrier Metric : Type}
    {T : TopologyLanguage Carrier} {G : GeometryLanguage Carrier Metric}
    {initial : Carrier}
    (N : StructuralNormalizer Package Carrier Metric T G initial)
    (P : Package) : GeometrizationCertificate Carrier Metric T G initial :=
  certificateOfAssembledData (N.normalize P)

theorem geometrizesOfPackage {Package Carrier Metric : Type}
    {T : TopologyLanguage Carrier} {G : GeometryLanguage Carrier Metric}
    {initial : Carrier}
    (N : StructuralNormalizer Package Carrier Metric T G initial)
    (P : Package) : Geometrizes Carrier Metric T G initial :=
  ⟨certificateOfPackage N P⟩

/-- The two mutually exclusive shapes consumed by GA21. -/
inductive LongTimeOutcome (Late Terminal : Type) where
  | late (value : Late)
  | terminal (value : Terminal)

/-- Explicit branch constructors.  A late value is first converted to the
package expected by GA18; a terminal value constructs assembled data directly,
matching GA19 and GA20 rather than fabricating a late slice. -/
structure OutcomeConstructors (Late Terminal Package Carrier Metric : Type)
    (T : TopologyLanguage Carrier) (G : GeometryLanguage Carrier Metric)
    (initial : Carrier) where
  lateToPackage : Late → Package
  packageNormalizer : StructuralNormalizer Package Carrier Metric T G initial
  terminalToAssembled : Terminal → AssembledData Carrier Metric T G initial

/-- GA21 outcome elimination.  Only the selected branch value is consumed;
the type contains functions for both cases, not evidence that both occur. -/
def certificateOfOutcome {Late Terminal Package Carrier Metric : Type}
    {T : TopologyLanguage Carrier} {G : GeometryLanguage Carrier Metric}
    {initial : Carrier}
    (C : OutcomeConstructors Late Terminal Package Carrier Metric T G initial)
    (outcome : LongTimeOutcome Late Terminal) :
    GeometrizationCertificate Carrier Metric T G initial :=
  match outcome with
  | .late value =>
      certificateOfPackage C.packageNormalizer (C.lateToPackage value)
  | .terminal value =>
      certificateOfAssembledData (C.terminalToAssembled value)

@[simp] theorem certificateOfOutcome_late
    {Late Terminal Package Carrier Metric : Type}
    {T : TopologyLanguage Carrier} {G : GeometryLanguage Carrier Metric}
    {initial : Carrier}
    (C : OutcomeConstructors Late Terminal Package Carrier Metric T G initial)
    (value : Late) :
    certificateOfOutcome C (.late value) =
      certificateOfPackage C.packageNormalizer (C.lateToPackage value) := rfl

@[simp] theorem certificateOfOutcome_terminal
    {Late Terminal Package Carrier Metric : Type}
    {T : TopologyLanguage Carrier} {G : GeometryLanguage Carrier Metric}
    {initial : Carrier}
    (C : OutcomeConstructors Late Terminal Package Carrier Metric T G initial)
    (value : Terminal) :
    certificateOfOutcome C (.terminal value) =
      certificateOfAssembledData (C.terminalToAssembled value) := rfl

theorem geometrizesOfOutcome {Late Terminal Package Carrier Metric : Type}
    {T : TopologyLanguage Carrier} {G : GeometryLanguage Carrier Metric}
    {initial : Carrier}
    (C : OutcomeConstructors Late Terminal Package Carrier Metric T G initial)
    (outcome : LongTimeOutcome Late Terminal) :
    Geometrizes Carrier Metric T G initial :=
  ⟨certificateOfOutcome C outcome⟩

end ConditionalAssemblySchema

end Poincare.Master207B
