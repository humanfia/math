import Submission.Lib.KirbySplice

/-! Rational PL collars and the shared arc at which two polygonal annuli are sewn. -/

namespace Submission.Lib.SpliceCollar

open Set KirbyBands KirbySplice

def cylinder (p : Loop) : Set (Point × ℚ) := locus p ×ˢ Icc 0 1

/-- Geometric witnesses of an arc exchange, with the shared arc kept as data. -/
structure Site (r k p q : Loop) where
  v : Point
  x : Point
  y : Point
  shared : Loop
  other : Loop
  back : Loop
  embedded : InjOn (sweep v) (cylinder k)
  clearRed : Disjoint (sweep v '' cylinder k) (locus r)
  returnContact : (sweep v '' cylinder k) ∩ arc x y back ⊆ {x, y}
  simpleFar : Simple (circuit x y shared other)
  simpleOld : Simple (circuit x y shared back)
  simpleNew : Simple (circuit x y other back)
  farRim : locus (circuit x y shared other) = locus (k.map (· + v))
  oldRim : locus (circuit x y shared back) = locus p
  newRim : locus (circuit x y other back) = locus q

/-- A polygonal annulus based pointwise on p with a specified simple upper rim s. -/
structure Collar (p s : Loop) where
  map : Point × ℚ → Point
  faces : List (Fin 3 → Point × ℚ)
  cover : (⋃ t ∈ faces, convexHull ℚ (range t)) = cylinder p
  affineOn : ∀ t ∈ faces, ∃ A : (Point × ℚ) →ᵃ[ℚ] Point, EqOn map A (convexHull ℚ (range t))
  injective : InjOn map (cylinder p)
  base : ∀ x ∈ locus p, map (x, 0) = x
  upper : map '' (locus p ×ˢ ({1} : Set ℚ)) = locus s
  simple : Simple s

/-- The second annulus avoids both fixed colors and meets the first only on the seam. -/
def Site.Fits {r k p q : Loop} (D : Site r k p q) (f : Point × ℚ → Point) : Prop :=
  Disjoint (f '' cylinder p) (locus r ∪ locus k) ∧
  (f '' cylinder p) ∩ (sweep D.v '' cylinder k) ⊆ arc D.x D.y D.shared

/-- A finite family of closed rational triangles stays clear of the given set. -/
def Misses (ts : List Triangle) (S : Set Point) : Prop :=
  ∀ t ∈ ts, Disjoint (convexHull ℚ (range t)) S

end Submission.Lib.SpliceCollar
