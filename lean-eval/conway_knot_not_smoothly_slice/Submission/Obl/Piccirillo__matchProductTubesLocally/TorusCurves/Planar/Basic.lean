-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Planar/Basic.lean.
import Mathlib
import LeanPool.Schoenflies.Accessible
import LeanPool.Schoenflies.ArcMonotone
import LeanPool.Schoenflies.Bounded
import LeanPool.Schoenflies.Direction
import LeanPool.Schoenflies.Graph.Component
import LeanPool.Schoenflies.Graph.Degree
import LeanPool.Schoenflies.Graph.Ear
import LeanPool.Schoenflies.Graph.TwoPaths
import LeanPool.Schoenflies.PolyLocal
import LeanPool.Schoenflies.Polygonal
import LeanPool.Schoenflies.SegmentMeet
import LeanPool.Schoenflies.SquareMover
import LeanPool.Schoenflies.Subdivide
import LeanPool.Schoenflies.Topology

/-! The compatible prebuilt parts of the planar Jordan–Schoenflies theorem.
Type aliases let the remaining modules give these types additional lemmas
inside the namespace of this obligation. -/

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar

universe u v

abbrev Graph (α : Type u) (β : Type v) := _root_.Graph α β

namespace Graph

variable {α : Type u} {β : Type v}

abbrev IsWalk (G : Graph α β) (u : α) (W : List β) (v : α) := _root_.Graph.IsWalk G u W v
abbrev IsPath (G : Graph α β) (u : α) (P : List β) (v : α) := _root_.Graph.IsPath G u P v
abbrev Reaches (G : Graph α β) (u v : α) := _root_.Graph.Reaches G u v
abbrev Connected (G : Graph α β) := _root_.Graph.Connected G
abbrev IsTwoConnected (G : Graph α β) := _root_.Graph.IsTwoConnected G
noncomputable abbrev deleteEdges (G : Graph α β) (F : Set β) : Graph α β :=
  _root_.Graph.deleteEdges G F
noncomputable abbrev deleteVerts (G : Graph α β) (X : Set α) : Graph α β :=
  _root_.Graph.deleteVerts G X
noncomputable abbrev induce (G : Graph α β) (X : Set α) : Graph α β :=
  _root_.Graph.induce G X

end Graph

namespace Schoenflies

abbrev Plane := _root_.Schoenflies.Plane
abbrev IsArc := _root_.Schoenflies.IsArc
abbrev IsArcBetween := _root_.Schoenflies.IsArcBetween
abbrev IsLoop := _root_.Schoenflies.IsLoop
abbrev IsJordanCurve := _root_.Schoenflies.IsJordanCurve
abbrev Piece := _root_.Schoenflies.Piece

end Schoenflies

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar
