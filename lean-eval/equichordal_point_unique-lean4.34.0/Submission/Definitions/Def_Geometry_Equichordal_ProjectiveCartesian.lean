import Submission.Definitions.Def_Geometry_Equichordal_ComplexProjective
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone

namespace Geometry.Equichordal

/-- The actual homogeneous Cartesian incidence relation on projective points. -/
def CartesianProjectiveRelation (b : ℂ) (p q : CP2) : Prop :=
  ∃ u v : UnitVector 2,
    Quotient.mk (unitComplexOrbitRel 2) u = p ∧
    Quotient.mk (unitComplexOrbitRel 2) v = q ∧
    CartesianHomogeneousEquationsOn b u.val v.val

/-- The entire projective incidence space, including its exceptional fibers. -/
def CartesianProjectiveArrow (b : ℂ) :=
  {pq : CP2 × CP2 // CartesianProjectiveRelation b pq.1 pq.2}

instance cartesianProjectiveArrowTopology (b : ℂ) :
    TopologicalSpace (CartesianProjectiveArrow b) :=
  inferInstanceAs (TopologicalSpace {pq : CP2 × CP2 |
    CartesianProjectiveRelation b pq.1 pq.2})

/-- Every phase is retained in a finite projective history. -/
def CartesianProjectiveHistory (b : ℂ) (n : ℕ) :=
  {h : Fin (n + 1) → CP2 //
    ∀ i : Fin n, CartesianProjectiveRelation b (h i.castSucc) (h i.succ)}

instance cartesianProjectiveHistoryTopology (b : ℂ) (n : ℕ) :
    TopologicalSpace (CartesianProjectiveHistory b n) :=
  inferInstanceAs (TopologicalSpace {h : Fin (n + 1) → CP2 |
    ∀ i : Fin n, CartesianProjectiveRelation b (h i.castSucc) (h i.succ)})

noncomputable def affineToCP2 (p : ℂ × ℂ) : CP2 :=
  projectivizeVector 2 ![p.1, p.2, 1] (by
    intro h
    have hh := congrFun h 2
    simpa using hh)

end Geometry.Equichordal
