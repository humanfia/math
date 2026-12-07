import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

open scoped ContDiff Manifold

namespace Submission.Lib.DiffeomorphismLoops

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A smooth loop of diffeomorphisms based at the identity, specified by joint evaluation. -/
structure BasedLoop (J : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  perm : unitInterval → Equiv.Perm M
  smooth : ContMDiff ((𝓡∂ 1).prod J) J ∞ (fun z : unitInterval × M ↦ perm z.1 z.2)
  smooth_inv : ContMDiff ((𝓡∂ 1).prod J) J ∞ (fun z : unitInterval × M ↦ (perm z.1).symm z.2)
  at_zero : perm 0 = Equiv.refl M
  at_one : perm 1 = Equiv.refl M

variable {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A jointly smooth deformation of a loop relative to its endpoints.
The first parameter runs around the loop, the second through the deformation. -/
structure Deformation (l : BasedLoop J M) where
  perm : unitInterval × unitInterval → Equiv.Perm M
  smooth : ContMDiff ((𝓡∂ 1).prod ((𝓡∂ 1).prod J)) J ∞
    (fun z : unitInterval × unitInterval × M ↦ perm (z.1, z.2.1) z.2.2)
  smooth_inv : ContMDiff ((𝓡∂ 1).prod ((𝓡∂ 1).prod J)) J ∞
    (fun z : unitInterval × unitInterval × M ↦ (perm (z.1, z.2.1)).symm z.2.2)
  initial : ∀ x, perm (x, 0) = l.perm x
  left : ∀ t, perm (0, t) = Equiv.refl M
  right : ∀ t, perm (1, t) = Equiv.refl M

/-- The final loop is constant at the identity. -/
def Deformation.IsContraction {l : BasedLoop J M} (h : Deformation l) : Prop :=
  ∀ x, h.perm (x, 1) = Equiv.refl M

/-- One compact set contains the supports of the entire family. -/
def HasCommonCompactSupport {P X : Type*} [TopologicalSpace X] (f : P → Equiv.Perm X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ b y, y ∉ K → f b y = y

/-- All members of the family agree with the identity on the same open neighbourhood. -/
def FixesNear {P X : Type*} [TopologicalSpace X] (a : X) (f : P → Equiv.Perm X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ a ∈ U ∧ ∀ b y, y ∈ U → f b y = y

abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
abbrev EuclideanLoop := BasedLoop (𝓡 4) (EuclideanSpace ℝ (Fin 4))
abbrev SphereLoop := BasedLoop (𝓡 4) Sphere

open scoped EuclideanSpace in
/-- Agreement of two families in the stereographic chart with pole `a`. -/
def StereographicExtension (a : Sphere) (f : EuclideanLoop) (g : SphereLoop) : Prop :=
  ∀ x v, g.perm x ((stereographic' 4 a).symm v) = (stereographic' 4 a).symm (f.perm x v)

/-- The value and tangent map at the pole agree with those of the identity. -/
def FixesFirstJet (a : Sphere) (f : Equiv.Perm Sphere) : Prop :=
  f a = a ∧ mfderiv (𝓡 4) (𝓡 4) f a = (tangentSpaceCast (𝓡 4) a (f a)).toContinuousLinearMap

end

end Submission.Lib.DiffeomorphismLoops
