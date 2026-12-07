import Submission.Lib.KirbyPictures

/-! Exchanging arcs of a parallel polygon in a zero-framed slide. -/
namespace Submission.Lib.KirbySplice

open Set KirbyBands KirbyPictures

/-- Go from x to y along the first path and return along the second path.
The two lists store interior vertices, in the direction from x to y. -/
def circuit (x y : Point) (first second : Loop) : Loop :=
  (x :: first) ++ (y :: second.reverse)

/-- The carrier of an open polygonal path, including both end points. -/
def arc (x y : Point) (middle : Loop) : Set Point :=
  let path := x :: (middle ++ [y])
  carrier (path.zip path.tail)

/-- Translation sweeps a polygonal annulus from k to its parallel. -/
def sweep (v : Point) (z : Point × ℚ) : Point := z.1 + z.2 • v

/-- The old and new knots have the same returning arc t. Their other arcs
are complementary on the far rim of a clear zero-framed strip about k. -/
def Detour (red k old newKnot : Loop) : Prop :=
  ∃ (v x y : Point) (a b t : Loop),
    let h := k.map (· + v)
    let dom := locus k ×ˢ Icc (0 : ℚ) 1
    let strip := sweep v '' dom
    InjOn (sweep v) dom ∧ Disjoint strip (locus red) ∧
    strip ∩ arc x y t ⊆ {x, y} ∧
    Simple (circuit x y a b) ∧ Simple (circuit x y a t) ∧ Simple (circuit x y b t) ∧
    locus (circuit x y a b) = locus h ∧
    locus (circuit x y a t) = locus old ∧ locus (circuit x y b t) = locus newKnot ∧
    BalancedCone k h ∧ BalancedCone old k

/-- Adjust just the moving cuff, with red and the stationary cuff held fixed. -/
def Adjust (red fixed p q : Loop) : Prop :=
  Relation.ReflTransGen (fun u v => IsotopyStep u v (locus red ∪ locus fixed) ∧
    (Diagram.mk red v fixed).Valid) p q

/-- Isotopies and arc exchanges in the colored diagram. -/
inductive Edit : Diagram → Diagram → Prop where
  | red {r s b g} : IsotopyStep r s (locus b ∪ locus g) → Edit ⟨r,b,g⟩ ⟨s,b,g⟩
  | blue {r p q k} : IsotopyStep p q (locus r ∪ locus k) → Edit ⟨r,p,k⟩ ⟨r,q,k⟩
  | green {r p q k} : IsotopyStep p q (locus r ∪ locus k) → Edit ⟨r,k,p⟩ ⟨r,k,q⟩
  | motion {d e} : Motion (colors d) (colors e) → Edit d e
  | exchangeBlue {r p q k} : Detour r k p q → Edit ⟨r,p,k⟩ ⟨r,q,k⟩
  | exchangeGreen {r p q k} : Detour r k p q → Edit ⟨r,k,p⟩ ⟨r,k,q⟩

/-- An immediate meridian cancellation, followed only by ordinary polygon edits. -/
def EndFrame (d : Diagram) (target : Loop) : Prop :=
  let reaches := fun p => Relation.ReflTransGen
    (fun u v => IsotopyStep u v ∅ ∧ Simple v) p target
  (Cancels d.red d.blue d.green ∧ reaches d.green) ∨
    (Cancels d.red d.green d.blue ∧ reaches d.blue)

end Submission.Lib.KirbySplice
