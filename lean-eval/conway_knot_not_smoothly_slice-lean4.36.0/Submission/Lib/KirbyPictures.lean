import Submission.Lib.MarkedHandles

/-! Polygonal link motions, parameterized slide surfaces, and signed intersections of a cone. -/
namespace Submission.Lib.KirbyPictures

open Set LeanEval.KnotTheory KirbyBands

/-- The intersection number uses the oriented triangle from the cone point along
the directed polygon edge, followed by the directed edge piercing the triangle. -/
def triple (a b c : Point) : ℚ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

/-- Cramer's rule for an intersection interior to both an edge and a cone face.
At a proper piercing this returns its orientation sign. -/
def piercing (o : Point) (e f : Edge) : ℤ :=
  let a := e.1 - o
  let b := e.2 - o
  let c := f.1 - f.2
  let y := f.1 - o
  let d := triple a b c
  let u := triple y b c / d
  let v := triple a y c / d
  let t := triple a b y / d
  if d ≠ 0 ∧ 0 < u ∧ 0 < v ∧ u + v < 1 ∧ 0 < t ∧ t < 1 then
    if d < 0 then 1 else -1
  else 0

/-- Every hit is a transverse interior piercing, and the signed total is zero. -/
def BalancedCone (p q : Loop) : Prop :=
  Simple p ∧ Simple q ∧ Disjoint (locus p) (locus q) ∧ ∃ o : Point,
    (∀ e ∈ edges p, AffineIndependent ℚ ![o, e.1, e.2]) ∧
    (∀ e ∈ edges p, ∀ f ∈ edges q, piercing o e f ≠ 0 ∨
      Disjoint (convexHull ℚ ({o, e.1, e.2} : Set Point)) (segment ℚ f.1 f.2)) ∧
    ((edges p).map (fun e => ((edges q).map (piercing o e)).sum)).sum = 0

/-- A simultaneous motion keeps the colors and permits a choice of subdivision
at either end. Each component has a fixed number of moving vertices in a stage. -/
def Motion {n : ℕ} (start finish : Fin n → Loop) : Prop :=
  ∃ V : unitInterval → Fin n → PLKnot,
    (∀ i, (V 0 i).image = MarkedHandles.loopImage (start i) ∧
      (V 1 i).image = MarkedHandles.loopImage (finish i)) ∧
    (∀ t i, (V t i).IsSimple ∧ (V t i).vertices.length = (V 0 i).vertices.length) ∧
    (∀ t i j, i ≠ j → Disjoint (V t i).image (V t j).image) ∧
    ∀ i (k : Fin (V 0 i).vertices.length), Continuous (fun t => (V t i).vertices.getD k.val 0)

/-- An embedded, piecewise affine parameterization on the prescribed planar pants. -/
def PantsMap (dot old fixed outer : Loop) : Prop :=
  ∃ (f : Plane → Point) (faces : List (Fin 3 → Plane)),
    (⋃ t ∈ faces, convexHull ℚ (range t)) = pants ∧
    (∀ t ∈ faces, ∃ A : Plane →ᵃ[ℚ] Point, EqOn f A (convexHull ℚ (range t))) ∧
    InjOn f pants ∧ Disjoint (f '' pants) (locus dot) ∧
    f '' rim 1 2 1 2 = locus old ∧ f '' rim 3 4 1 2 = locus fixed ∧
    f '' rim 0 5 0 3 = locus outer

def colors (d : Diagram) : Fin 3 → Loop := ![d.red, d.blue, d.green]

/-- Z records how zero cuff linkings are certified. A previously proved
elementary Kirby move can also be entered directly. -/
inductive Step (Z : Loop → Loop → Prop) : Diagram → Diagram → Prop where
  | elementary {d e} : Move d e → Step Z d e
  | motion {d e} : Motion (colors d) (colors e) → Step Z d e
  | blue {r b g b'} : PantsMap r b g b' → Z b g → Z b b' → Z g b' →
      Step Z ⟨r,b,g⟩ ⟨r,b',g⟩
  | green {r b g g'} : PantsMap r g b g' → Z g b → Z g g' → Z b g' →
      Step Z ⟨r,b,g⟩ ⟨r,b,g'⟩

/-- Pictures retain rational key frames, the piercing data, and the ordered endpoint. -/
def Presents (Z : Loop → Loop → Prop) (d : Diagram) (P : PLKnot) : Prop :=
  d.Valid ∧ ∃ (last : Diagram) (survivor finalKnot : Loop),
    Relation.ReflTransGen (fun u v => Step Z u v ∧ v.Valid) d last ∧
    ((Cancels last.red last.blue last.green ∧ survivor = last.green) ∨
     (Cancels last.red last.green last.blue ∧ survivor = last.blue)) ∧
    Relation.ReflTransGen (fun p q =>
      (IsotopyStep p q ∅ ∨ Motion (fun _ : Fin 1 => p) (fun _ => q)) ∧ Simple q)
      survivor finalKnot ∧ finalKnot.map realPoint = P.vertices

end Submission.Lib.KirbyPictures
