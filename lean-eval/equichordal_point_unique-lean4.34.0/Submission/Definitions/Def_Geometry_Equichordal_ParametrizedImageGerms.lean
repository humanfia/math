import Mathlib.Topology.Constructions

namespace Geometry.Equichordal

open Topology Filter Set

/-- A parametrized image germ remembers both its value and its neighborhood image filter. -/
def pointedImageGerm {H E : Type*} [TopologicalSpace H]
    (f : H → E) (a : H) : E × Filter E :=
  (f a, Filter.map f (𝓝 a))

/-- Two representatives are equivalent exactly when their pointed image germs agree. -/
def imageGermSetoid {I H E : Type*} [TopologicalSpace H]
    (U : I → Set H) (f : I → H → E) : Setoid (Σ i, U i) :=
  Setoid.ker (fun p => pointedImageGerm (f p.1) p.2.1)

/-- The quotient carries the quotient topology of the disjoint union of the parameter domains. -/
abbrev ImageGermQuotient {I H E : Type*} [TopologicalSpace H]
    (U : I → Set H) (f : I → H → E) :=
  Quotient (imageGermSetoid U f)

/-- The map of one parameter domain into the quotient of image germs. -/
def imageGermChart {I H E : Type*} [TopologicalSpace H]
    (U : I → Set H) (f : I → H → E) (i : I) (z : U i) : ImageGermQuotient U f :=
  Quotient.mk (imageGermSetoid U f) ⟨i, z⟩

/-- The ambient value of a pointed image germ. -/
def imageGermProjection {I H E : Type*} [TopologicalSpace H]
    (U : I → Set H) (f : I → H → E) : ImageGermQuotient U f → E :=
  Quotient.lift (fun p => f p.1 p.2.1) (fun _ _ h => congrArg Prod.fst h)

end Geometry.Equichordal
