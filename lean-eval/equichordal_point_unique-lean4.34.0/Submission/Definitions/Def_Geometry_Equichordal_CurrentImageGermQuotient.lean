import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms

namespace Geometry.Equichordal

open Topology Filter

/-- The equivalence relation of equal pointed image-neighborhood germs of a single map. -/
def currentImageGermSetoid {X Y : Type*} [TopologicalSpace X]
    (f : X → Y) : Setoid X :=
  Setoid.ker (pointedImageGerm f)

/-- The current-image-germ quotient, with the actual quotient topology. -/
abbrev CurrentImageGermQuotient {X Y : Type*} [TopologicalSpace X]
    (f : X → Y) := Quotient (currentImageGermSetoid f)

/-- The canonical map from a source to its current-image-germ quotient. -/
def currentImageGermQuotientMap {X Y : Type*} [TopologicalSpace X]
    (f : X → Y) : X → CurrentImageGermQuotient f :=
  Quotient.mk (currentImageGermSetoid f)

/-- The ambient value of a current image germ. -/
def currentImageGermProjection {X Y : Type*} [TopologicalSpace X]
    (f : X → Y) : CurrentImageGermQuotient f → Y :=
  Quotient.lift f (fun _ _ h => congrArg Prod.fst h)

end Geometry.Equichordal
