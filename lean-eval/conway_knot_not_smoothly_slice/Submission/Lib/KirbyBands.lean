import Mathlib
import ChallengeDeps

/-! Rational polygon moves for a dotted red circle and two zero-framed circles. -/
namespace Submission.Lib.KirbyBands

open Set

abbrev Point := Fin 3 → ℚ
abbrev Loop := List Point
abbrev Edge := Point × Point
abbrev Triangle := Fin 3 → Point

def edges (p : Loop) : List Edge := p.zip (p.rotate 1)

def carrier (es : List Edge) : Set Point :=
  {x | ∃ e ∈ es, x ∈ segment ℚ e.1 e.2}

def locus (p : Loop) : Set Point := carrier (edges p)

/-- Injectivity on the half-open directed edges, including the closing edge. -/
def Simple (p : Loop) : Prop :=
  let es := edges p
  3 ≤ p.length ∧ ∀ (i j : Fin es.length) (u v : ℚ),
    u ∈ Ico 0 1 → v ∈ Ico 0 1 →
    (1 - u) • es[i].1 + u • es[i].2 = (1 - v) • es[j].1 + v • es[j].2 →
    i = j ∧ u = v

/-- Subdivisions and reversal do not change a polygon's locus. A genuine triangle
expansion moves an arc across a disk clear of the rest of the link. -/
def Expands (p q : Loop) (avoid : Set Point) : Prop :=
  ∃ (a b c : Point) (rest : List Edge),
    let disk := convexHull ℚ ({a, b, c} : Set Point)
    AffineIndependent ℚ ![a, b, c] ∧ Disjoint disk avoid ∧
    carrier rest ∩ disk ⊆ {a, b} ∧
    locus p = carrier rest ∪ segment ℚ a b ∧
    locus q = carrier rest ∪ segment ℚ a c ∪ segment ℚ c b

def IsotopyStep (p q : Loop) (avoid : Set Point) : Prop :=
  locus p = locus q ∨ Expands p q avoid ∨ Expands q p avoid

/-- A signed edge together with the negative of its reverse. This represents the
usual oriented simplicial chain using ordered pairs as keys. -/
noncomputable def orientedEdge (a b : Point) : Edge →₀ ℤ :=
  Finsupp.single (a, b) 1 - Finsupp.single (b, a) 1

noncomputable def triangleBoundary (t : Triangle) : Edge →₀ ℤ :=
  orientedEdge (t 0) (t 1) + orientedEdge (t 1) (t 2) + orientedEdge (t 2) (t 0)

/-- A rational integral two-chain in the complement with the specified boundary.
Reversing the vertex order changes the sign of a triangle. -/
def ZeroLink (p q : Loop) : Prop :=
  ∃ ts : List Triangle,
    (ts.map triangleBoundary).sum = ((edges p).map fun e => orientedEdge e.1 e.2).sum ∧
    ∀ t ∈ ts, Disjoint (convexHull ℚ (range t)) (locus q)

abbrev Plane := ℚ × ℚ
abbrev Patch := Fin 3 → Plane × Point

def rectangle (x₀ x₁ y₀ y₁ : ℚ) : Set Plane := Icc x₀ x₁ ×ˢ Icc y₀ y₁
def inside (x₀ x₁ y₀ y₁ : ℚ) : Set Plane := Ioo x₀ x₁ ×ˢ Ioo y₀ y₁
def rim (x₀ x₁ y₀ y₁ : ℚ) : Set Plane :=
  rectangle x₀ x₁ y₀ y₁ \ inside x₀ x₁ y₀ y₁

/-- A rectangular pair of pants, with two square holes strictly in its interior. -/
def pants : Set Plane := rectangle 0 5 0 3 \ (inside 1 2 1 2 ∪ inside 3 4 1 2)

/-- Each triangle in the graph records three parameter points and their spatial
images. Injectivity of both projections specifies an embedded PL surface. -/
def Slide (dot old fixed newKnot : Loop) : Prop :=
  ∃ patches : List Patch,
    let graph : Set (Plane × Point) := {z | ∃ t ∈ patches, z ∈ convexHull ℚ (range t)}
    let imageOf := fun s : Set Plane => Prod.snd '' (graph ∩ Prod.fst ⁻¹' s)
    Prod.fst '' graph = pants ∧ InjOn Prod.fst graph ∧ InjOn Prod.snd graph ∧
    Disjoint (Prod.snd '' graph) (locus dot) ∧
    imageOf (rim 1 2 1 2) = locus old ∧ imageOf (rim 3 4 1 2) = locus fixed ∧
    imageOf (rim 0 5 0 3) = locus newKnot ∧
    ZeroLink old fixed ∧ ZeroLink old newKnot ∧ ZeroLink fixed newKnot

structure Diagram where
  red : Loop
  blue : Loop
  green : Loop

def Diagram.Valid (d : Diagram) : Prop :=
  Simple d.red ∧ Simple d.blue ∧ Simple d.green ∧
    Disjoint (locus d.red) (locus d.blue) ∧ Disjoint (locus d.red) (locus d.green) ∧
    Disjoint (locus d.blue) (locus d.green)

/-- The dotted component participates in isotopy only. Both handles in a slide
carry framing zero, as recorded by the three cuff linkings. -/
inductive Move : Diagram → Diagram → Prop
  | red {r r' b g} : IsotopyStep r r' (locus b ∪ locus g) → Move ⟨r, b, g⟩ ⟨r', b, g⟩
  | blue {r b b' g} : IsotopyStep b b' (locus r ∪ locus g) → Move ⟨r, b, g⟩ ⟨r, b', g⟩
  | green {r b g g'} : IsotopyStep g g' (locus r ∪ locus b) → Move ⟨r, b, g⟩ ⟨r, b, g'⟩
  | slideBlue {r b b' g} : Slide r b g b' → Move ⟨r, b, g⟩ ⟨r, b', g⟩
  | slideGreen {r b g g'} : Slide r g b g' → Move ⟨r, b, g⟩ ⟨r, b, g'⟩

/-- A flat meridian disk misses the survivor. One edge of the cancelling circle
crosses the disk plane and meets the disk, and every other edge misses it. -/
def Cancels (dot killed survivor : Loop) : Prop :=
  ∃ (a b c : Point) (height : Point →ᵃ[ℚ] ℚ) (i : Fin (edges killed).length),
    let disk := convexHull ℚ ({a, b, c} : Set Point)
    let e := (edges killed)[i]
    AffineIndependent ℚ ![a, b, c] ∧
    locus dot = locus [a, b, c] ∧ height a = 0 ∧ height b = 0 ∧ height c = 0 ∧
    height e.1 * height e.2 < 0 ∧ (disk ∩ segment ℚ e.1 e.2).Nonempty ∧
    (∀ j : Fin (edges killed).length, j ≠ i →
      Disjoint disk (segment ℚ (edges killed)[j].1 (edges killed)[j].2)) ∧
    Disjoint disk (locus survivor)

noncomputable def realPoint (p : Point) : LeanEval.KnotTheory.R3 :=
  WithLp.toLp 2 (fun i => (p i : ℝ))

/-- After the cancelling pair is erased, the surviving knot may be isotoped in
all of three-space. The endpoint uses the exact vertex list of the specified knot. -/
def Reduces (d : Diagram) (P : LeanEval.KnotTheory.PLKnot) : Prop :=
  d.Valid ∧ ∃ (last : Diagram) (survivor finalKnot : Loop),
    Relation.ReflTransGen (fun u v => Move u v ∧ v.Valid) d last ∧
    ((Cancels last.red last.blue last.green ∧ survivor = last.green) ∨
     (Cancels last.red last.green last.blue ∧ survivor = last.blue)) ∧
    Relation.ReflTransGen (fun p q => IsotopyStep p q ∅ ∧ Simple q) survivor finalKnot ∧
    finalKnot.map realPoint = P.vertices

end Submission.Lib.KirbyBands
