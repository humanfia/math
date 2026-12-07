module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.Hurewicz.SecondHurewicz
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz1

/-!
# Coherent straightening in arbitrary dimension

We use the simplex extension and nullhomotopy constructions from
`LeanPool.HopfProblem.Hurewicz.SecondHurewicz` and
`LeanPool.HopfProblem.Hurewicz.HigherHurewicz1` by import.
A pair of adjacent coherent homotopies is enough to inductively straighten
all simplices below the first potentially nonzero homotopy group.
-/

noncomputable section

namespace Submission.Obl.hs304_first_nonzero_hurewicz

open Mathoverflow1973
open SecondHurewicz.SimplyConnected

variable {X : Type} [TopologicalSpace X]

abbrev SimplexHomotopies (X : Type) [TopologicalSpace X] (n : ℕ) :=
  FirstHurewicz.SingularSimplex X n →
    C(unitInterval × FirstHurewicz.Simplex n, X)

/-- Coherent homotopies in adjacent dimensions, with the lower endpoint constant. -/
structure Straightening (x : X) (n : ℕ) where
  lower : SimplexHomotopies X n
  upper : SimplexHomotopies X (n + 1)
  face : FaceCompatibleHomotopies n lower upper
  lower_zero : ∀ smp s, lower smp (0, s) = smp s
  upper_zero : ∀ smp s, upper smp (0, s) = smp s
  lower_one : ∀ smp s, lower smp (1, s) = x
  lower_const : lower (ContinuousMap.const _ x) = ContinuousMap.const _ x
  upper_const : upper (ContinuousMap.const _ x) = ContinuousMap.const _ x

namespace Straightening

variable {x : X} {n : ℕ}

/-- The endpoint of the upper homotopy is constant on its boundary. -/
theorem upper_boundary (D : Straightening x n)
    (smp : FirstHurewicz.SingularSimplex X (n + 1))
    (s : FirstHurewicz.Simplex (n + 1)) (hs : s ∈ simplexBoundary (n + 1)) :
    timeSlice (D.upper smp) 1 s = x :=
  HigherHurewicz.simplexEndpoint_boundary D.lower D.upper D.face x
    (fun smp => ContinuousMap.ext (D.lower_one smp)) smp s hs

/-- Extend the coherent pair by one dimension. -/
def extension (D : Straightening x n) : SimplexHomotopies X (n + 2) :=
  extendCoherentSimplexHomotopy D.lower D.upper D.face D.upper_zero

theorem extension_zero (D : Straightening x n)
    (smp : FirstHurewicz.SingularSimplex X (n + 2)) (s : FirstHurewicz.Simplex (n + 2)) :
    D.extension smp (0, s) = smp s :=
  extendCoherentSimplexHomotopy_zero D.lower D.upper D.face D.upper_zero smp s

theorem extension_face (D : Straightening x n) :
    FaceCompatibleHomotopies (n + 1) D.upper D.extension :=
  extendCoherentSimplexHomotopy_face D.lower D.upper D.face D.upper_zero

theorem extension_const (D : Straightening x n) :
    D.extension (ContinuousMap.const _ x) = ContinuousMap.const _ x :=
  ThirdHurewicz.extendCoherentSimplexHomotopy_const
    D.lower D.upper D.face D.upper_zero x D.upper_const

/-- Straighten vertices, retaining a coherent extension to edges. -/
def initial [SimplyConnectedSpace X] (x : X) : Straightening x 0 where
  lower := vertexStraighteningHomotopy x 0
  upper := vertexStraighteningHomotopy x 1
  face := vertexStraighteningHomotopy_face x 0
  lower_zero := vertexStraighteningHomotopy_zero x 0
  upper_zero := vertexStraighteningHomotopy_zero x 1
  lower_one := vertexHomotopy_one x
  lower_const := vertexStraighteningHomotopy_const x 0
  upper_const := vertexStraighteningHomotopy_const x 1

/-- The homotopy nullifying an already based simplex extends coherently upward. -/
def nullExtension (x : X) (n : ℕ) [Subsingleton (HomotopyGroup.Pi (n + 1) X x)] :
    SimplexHomotopies X (n + 2) :=
  extendCoherentSimplexHomotopy (stationarySimplexHomotopy n)
    (HigherHurewicz.simplexStraighteningHomotopy (n + 1) x)
    (HigherHurewicz.simplexStraighteningHomotopy_face n x)
    (HigherHurewicz.simplexStraighteningHomotopy_zero (n + 1) x)

theorem nullExtension_zero (x : X) (n : ℕ)
    [Subsingleton (HomotopyGroup.Pi (n + 1) X x)]
    (smp : FirstHurewicz.SingularSimplex X (n + 2)) (s : FirstHurewicz.Simplex (n + 2)) :
    nullExtension x n smp (0, s) = smp s :=
  extendCoherentSimplexHomotopy_zero _ _ _ _ smp s

theorem nullExtension_face (x : X) (n : ℕ)
    [Subsingleton (HomotopyGroup.Pi (n + 1) X x)] :
    FaceCompatibleHomotopies (n + 1)
      (HigherHurewicz.simplexStraighteningHomotopy (n + 1) x) (nullExtension x n) :=
  extendCoherentSimplexHomotopy_face _ _ _ _

theorem nullExtension_const (x : X) (n : ℕ)
    [Subsingleton (HomotopyGroup.Pi (n + 1) X x)] :
    nullExtension x n (ContinuousMap.const _ x) = ContinuousMap.const _ x :=
  ThirdHurewicz.extendCoherentSimplexHomotopy_const _ _ _ _ x
    (HigherHurewicz.simplexStraighteningHomotopy_const (n + 1) x)

/-- Killing the next homotopy group advances coherent straightening by one dimension. -/
def next (D : Straightening x n) [Subsingleton (HomotopyGroup.Pi (n + 1) X x)] :
    Straightening x (n + 1) where
  lower := ThirdHurewicz.composeSimplexHomotopies D.upper
    (HigherHurewicz.simplexStraighteningHomotopy (n + 1) x)
    D.upper_zero (HigherHurewicz.simplexStraighteningHomotopy_zero (n + 1) x)
  upper := ThirdHurewicz.composeSimplexHomotopies D.extension (nullExtension x n)
    D.extension_zero (nullExtension_zero x n)
  face := ThirdHurewicz.composeSimplexHomotopies_face _ _ _ _ _ _ _ _
    D.extension_face (nullExtension_face x n)
  lower_zero := ThirdHurewicz.composeSimplexHomotopies_zero _ _ _ _
  upper_zero := ThirdHurewicz.composeSimplexHomotopies_zero _ _ _ _
  lower_one smp s := by
    rw [ThirdHurewicz.composeSimplexHomotopies_one]
    exact HigherHurewicz.simplexStraighteningHomotopy_one (n + 1) x _
      (D.upper_boundary smp) s
  lower_const := ThirdHurewicz.composeSimplexHomotopies_const _ _ _ _ x
    D.upper_const (HigherHurewicz.simplexStraighteningHomotopy_const (n + 1) x)
  upper_const := ThirdHurewicz.composeSimplexHomotopies_const _ _ _ _ x
    D.extension_const (nullExtension_const x n)

/-- A space with vanishing positive homotopy groups through `n` admits straightening. -/
def ofVanishing [SimplyConnectedSpace X] (x : X) :
    (n : ℕ) →
    (∀ m : ℕ, 0 < m → m ≤ n → Subsingleton (HomotopyGroup.Pi m X x)) →
    Straightening x n
  | 0, _ => initial x
  | n + 1, h =>
      letI := h (n + 1) (by omega) le_rfl
      (ofVanishing x n (fun m hm hmn => h m hm (by omega))).next

end Straightening

end Submission.Obl.hs304_first_nonzero_hurewicz
