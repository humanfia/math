-- Adapted from: here:o028
import Submission.Lib.HS304SimplicialLocalProducts
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Finite-dimensional locally constant coefficients on a simplicial fibre

A locally constant function on the fibre is determined by its values on the
finite family of face centres. Each source point is joined to the centre of
its own support face by a straight path in the literal fibre.
-/

namespace Submission.Lib.HS304SimplicialFibreGeometry.FibreNerve

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts
open Submission.Lib.HS304SimplicialLocalProducts.FibreNerve

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

local instance (f : I → J) (K : PreAbstractSimplicialComplex I) (s : Finset J) :
    Fintype (FacesOver f K s) := facesOverFinite f K s

/-- The actual fibre point represented by a chosen face centre. -/
def centrePoint {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (a : FacesOver f K s) : FaceFibre f (realization K) b :=
  ⟨centre f K b a, by
    change (centre f K b a).weights.support ∈ K.faces
    rw [centre_support]
    exact a.property.1,
    centre_map f K b a⟩

/-- The exact support of a source point is one of the finite face labels. -/
def supportLabel {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (x : FaceFibre f (realization K) b) : FacesOver f K s :=
  ⟨x.val.weights.support, x.property.1, by rw [← map_support, x.property.2, b.property]⟩

/-- A path from a support-face centre to the original point, entirely in
the actual fibre. -/
def centrePath {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (x : FaceFibre f (realization K) b) :
    Path (centrePoint f K b (supportLabel f K b x)) x where
  toFun t := ⟨blend (centrePoint f K b (supportLabel f K b x)).val x.val t
      (unitInterval.nonneg t) (unitInterval.le_one t),
    blend_fibre_mem f K b x (centrePoint f K b (supportLabel f K b x))
      (by simp only [centrePoint, centre_support, supportLabel]; exact Finset.Subset.refl _) t,
    map_blend f _ _ b.val (centrePoint f K b (supportLabel f K b x)).property.2
      x.property.2 t _ _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_blend (fun _ => (centrePoint f K b (supportLabel f K b x)).val)
      (fun _ => x.val) continuous_const continuous_const id continuous_id
  source' := by apply Subtype.ext; exact blend_zero _ _ (by norm_num) (by norm_num)
  target' := by apply Subtype.ext; exact blend_one _ _ (by norm_num) (by norm_num)

/-- Every locally constant function takes the centre's value on the whole
path component containing a source point. -/
theorem value_supportCentre {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) {V : Type*} (h : LocallyConstant (FaceFibre f (realization K) b) V)
    (x : FaceFibre f (realization K) b) :
    h (centrePoint f K b (supportLabel f K b x)) = h x := by
  have heq := (h.comap (centrePath f K b x).toContinuousMap).apply_eq_of_preconnectedSpace 0 1
  simpa only [LocallyConstant.coe_comap_apply, Path.coe_toContinuousMap, Path.source, Path.target] using heq

/-- Evaluation on the finite family of face centres is a linear map. -/
def evaluateCentres {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (R : Type*) [Semiring R] (V : Type*) [AddCommMonoid V] [Module R V] :
    LocallyConstant (FaceFibre f (realization K) b) V →ₗ[R] (FacesOver f K s → V) :=
  LinearMap.pi (fun a => LocallyConstant.evalₗ R (centrePoint f K b a))

/-- Those finitely many values determine the function. -/
theorem evaluateCentres_injective {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (R : Type*) [Semiring R] (V : Type*) [AddCommMonoid V] [Module R V] :
    Function.Injective (evaluateCentres f K b R V) := by
  intro h g hfg
  ext x
  rw [← value_supportCentre f K b h x, ← value_supportCentre f K b g x]
  exact congrFun hfg (supportLabel f K b x)

/-- Finite-dimensional coefficients give finite-dimensional locally
constant sections on every actual simplicial fibre. -/
theorem finite_locallyConstant {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (R : Type*) [DivisionRing R] (V : Type*)
    [AddCommGroup V] [Module R V] [Module.Finite R V] :
    Module.Finite R (LocallyConstant (FaceFibre f (realization K) b) V) :=
  Module.Finite.of_injective (evaluateCentres f K b R V)
    (evaluateCentres_injective f K b R V)

end

end Submission.Lib.HS304SimplicialFibreGeometry.FibreNerve
