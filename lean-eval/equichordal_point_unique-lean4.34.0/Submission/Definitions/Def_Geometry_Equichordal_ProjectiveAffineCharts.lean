import Submission.Definitions.Def_Geometry_Equichordal_ComplexProjective
import Mathlib.Topology.OpenPartialHomeomorph.Basic

namespace Geometry.Equichordal

def projectiveAffineSource (n : ℕ) (i : Fin (n + 1)) : Set (CP n) :=
  {p | ∀ v : UnitVector n,
    Quotient.mk (unitComplexOrbitRel n) v = p → v.val i ≠ 0}

noncomputable def projectiveAffineRawCoordinate (n : ℕ) (i : Fin (n + 1))
    (v : UnitVector n) : Fin n → ℂ :=
  fun j => v.val (i.succAbove j) / v.val i

def projectiveAffineInsert (n : ℕ) (i : Fin (n + 1))
    (z : Fin n → ℂ) : Fin (n + 1) → ℂ :=
  Fin.insertNth i 1 z

noncomputable def projectiveAffinePoint (n : ℕ) (i : Fin (n + 1))
    (z : Fin n → ℂ) : CP n :=
  projectivizeVector n (projectiveAffineInsert n i z) (by
    intro h
    have hi := congrFun h i
    simp [projectiveAffineInsert] at hi)

def ProjectiveAffineChartCharacterization (n : ℕ) (i : Fin (n + 1))
    (e : OpenPartialHomeomorph (CP n) (Fin n → ℂ)) : Prop :=
  e.source = projectiveAffineSource n i ∧ e.target = Set.univ ∧
  (∀ v : UnitVector n, Quotient.mk (unitComplexOrbitRel n) v ∈ e.source →
    e (Quotient.mk (unitComplexOrbitRel n) v) = projectiveAffineRawCoordinate n i v) ∧
  ∀ z : Fin n → ℂ, e.symm z = projectiveAffinePoint n i z

end Geometry.Equichordal
