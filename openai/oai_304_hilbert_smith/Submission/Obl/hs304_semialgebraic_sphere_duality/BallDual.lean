import Submission.Obl.hs304_semialgebraic_sphere_duality.ExtensionByZero
import Submission.Obl.hs304_semialgebraic_sphere_duality.SingleTriangles
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison
import Submission.Lib.HS304DerivedSheaves.ExactDerived
import Submission.Lib.HS304CoefficientSheaf.ExactDirectImage

/-!
# The compact-ball dual normal form

For every `Geometry j` and every `n`, the dual of the pinned constant ball
object lies in every triangulated, isomorphism-closed property of the actual
ambient derived category of the closed ball that contains the constant
complex of the ball and the pushed-forward constant complex of its boundary
sphere.

The proof uses only the three pinned ball fields of `Geometry`: the dual
object has cohomology in the single degree `2j+3-n`, so it is a shifted
single complex; that cohomology sheaf is the constant sheaf on the open ball
and has zero stalks on the sphere, so it is the kernel of the restriction of
locally constant functions to the sphere (`ExtensionByZero`).

`closed_injective_pushforward_exact` and `closedConstantDerivedIso` are
adapted from session x0610 of this LOT tree (obligation o165, branch x0610,
Submission/Lib/HS304PolyhedronCutoff/ClosedSubsetDerived.lean).
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_sphere_duality

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CoefficientSheaf

noncomputable section

local instance ballDualDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance ballDualTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

local instance ballDualPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).Additive where
  map_add := by intros; rfl

/-- Closed injective maps have exact direct image: each fiber has at most
one point, so the accepted compact zero-dimensional fiber theorem applies. -/
theorem closed_injective_pushforward_exact {X Y : TopCat.{0}} [T2Space X] (f : X ⟶ Y)
    (hf : IsClosedMap f) (hinj : Function.Injective f) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).PreservesHomology := by
  have hs (y : Y) : (f ⁻¹' {y}).Subsingleton := by
    intro x hx z hz
    apply hinj
    exact hx.trans hz.symm
  apply closed_zeroDimensional_pushforward_exact ℝ f hf
  · intro y
    exact (hs y).isCompact
  · intro y
    let : Subsingleton (f ⁻¹' {y}) := ⟨fun x z => Subtype.ext (hs y x.2 z.2)⟩
    infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The real constant sheaf is the sheaf of locally constant functions. -/
def realConstantLCIso (X : TopCat.{0}) : realConstant X ≅ LC X :=
  Submission.Lib.HS304SheafCharacters.constantSheafLocallyConstantIso ℝ X

/-- Exact closed direct image of a constant complex is the actual direct
image coefficient sheaf in degree zero. -/
def closedConstantDerivedIso {X Y : TopCat.{0}} [T2Space X]
    (f : X ⟶ Y) (hf : IsClosedMap f) (hinj : Function.Injective f) :
    (derivedPush f).obj (realConstantComplex X) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).obj
        (locallyConstantPushforward ℝ ℝ f) := by
  let := closed_injective_pushforward_exact f hf hinj
  exact Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f) 0 (realConstant X) ≪≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).mapIso
        ((TopCat.Sheaf.pushforward (ModuleCat ℝ) f).mapIso (realConstantLCIso X))

/-- The pushed-forward constant complex of a closed subspace is the degree-zero
complex of its subspace coefficient sheaf. -/
def closedSubsetConstantIso {X : TopCat.{0}} [T2Space X] (A : Set X) (hA : IsClosed A) :
    (derivedPush (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ X)).obj
        (realConstantComplex (TopCat.of A)) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj (subsetCoefficientSheaf A) :=
  closedConstantDerivedIso _ hA.isClosedMap_subtype_val Subtype.val_injective

section Ball

variable {j : ℕ} (T : Geometry j) (n : ℕ)

/-- The standard closed ball as a topological space. -/
abbrev ballTop (n : ℕ) : TopCat.{0} := (TestSpace.closedBall n).top

local instance ballTopT2 (n : ℕ) : T2Space (ballTop n) := by
  change T2Space ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  infer_instance

/-- Its boundary sphere, literally (definitionally equal to
`BallSimplexModel.ballBoundarySet`). -/
def ballSphereSet (n : ℕ) : Set (ballTop n) :=
  {x | x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}

lemma not_mem_ballInterior_iff (x : ballTop n) :
    x ∉ ballInteriorOpen n ↔ x ∈ ballSphereSet n := by
  have hx : ‖x.val‖ ≤ 1 := by simpa using x.2
  change ¬ (x.val ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ↔
    x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  simp only [Metric.mem_ball, dist_zero_right, Metric.mem_sphere, not_lt]
  constructor
  · intro h
    exact le_antisymm hx h
  · intro h
    exact h.ge

lemma ballInterior_compl : ((ballInteriorOpen n : Set (ballTop n))ᶜ) = ballSphereSet n := by
  ext x
  exact not_mem_ballInterior_iff n x

lemma ballSphereSet_isClosed : IsClosed (ballSphereSet n) := by
  rw [← ballInterior_compl]
  exact (ballInteriorOpen n).isOpen.isClosed_compl

/-- The cohomology sheaf of the dual ball object in its one nonzero degree. -/
abbrev ballDualSheaf : RealSheaf (ballTop n) :=
  dualCohomology (ballTop n) (T.duality (TestSpace.closedBall n)) (T.ballObject n)
    ((2 * j + 3 : ℤ) - n)

set_option backward.isDefEq.respectTransparency false in
/-- The pinned interior and boundary behaviour of that sheaf. -/
def ballIdentification :
    InteriorIdentification (ballTop n) (ballInteriorOpen n) (ballDualSheaf T n) where
  iso := (T.ballInteriorCohomology n).some ≪≫
    Functor.isoWhiskerLeft (Over.forget (ballInteriorOpen n)).op
      ((sheafToPresheaf _ _).mapIso (realConstantLCIso (ballTop n)))
  boundary x hx := T.ballBoundaryCohomology n x ((not_mem_ballInterior_iff n x).mp hx)

/-- The compact-ball dual normal form, with the boundary written as the
subspace coefficient complex of the sphere. -/
theorem ballDual_prop_of_coefficients (P : ObjectProperty (Ambient (ballTop n)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (h₁ : P (realConstantComplex (ballTop n)))
    (h₂ : P ((DerivedCategory.Plus.singleFunctor (RealSheaf (ballTop n)) 0).obj
      (subsetCoefficientSheaf (ballSphereSet n)))) :
    P ((T.duality (TestSpace.closedBall n)).obj (T.ballObject n)).obj := by
  obtain ⟨e⟩ := plus_iso_single_of_homology
    ((T.duality (TestSpace.closedBall n)).obj (T.ballObject n)).obj ((2 * j + 3 : ℤ) - n)
    (fun r hr => T.ballOtherCohomology n r hr)
  apply P.prop_of_iso e.symm
  apply prop_single_of_prop_single_zero
  have hS := (ballIdentification T n).shortExact
  have h₁' : P ((DerivedCategory.Plus.singleFunctor (RealSheaf (ballTop n)) 0).obj
      (LC (ballTop n))) :=
    P.prop_of_iso ((DerivedCategory.Plus.singleFunctor (RealSheaf (ballTop n)) 0).mapIso
      (realConstantLCIso (ballTop n))) h₁
  have h₂' : P ((DerivedCategory.Plus.singleFunctor (RealSheaf (ballTop n)) 0).obj
      (subsetCoefficientSheaf ((ballInteriorOpen n : Set (ballTop n))ᶜ))) := by
    rw [ballInterior_compl]
    exact h₂
  exact triangulated_property_of_shortExact P hS h₁' h₂'

/-- **The compact-ball dual normal form.** The dual of the pinned constant
ball object lies in every triangulated, isomorphism-closed property containing
the constant complex of the ball and the derived direct image of the constant
complex of its boundary sphere along the inclusion. -/
theorem ballDual_prop (P : ObjectProperty (Ambient (ballTop n)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (h₁ : P (realConstantComplex (ballTop n)))
    (h₂ : P ((derivedPush (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of (ballSphereSet n) ⟶ ballTop n)).obj
      (realConstantComplex (TopCat.of (ballSphereSet n))))) :
    P ((T.duality (TestSpace.closedBall n)).obj (T.ballObject n)).obj :=
  ballDual_prop_of_coefficients T n P h₁
    (P.prop_of_iso (closedSubsetConstantIso (ballSphereSet n) (ballSphereSet_isClosed n)) h₂)

/-- The two generating objects of the ball envelope. -/
def ballEnvelopeGenerators (n : ℕ) : ObjectProperty (Ambient (ballTop n)) := fun A =>
  A = realConstantComplex (ballTop n) ∨
    A = (derivedPush (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of (ballSphereSet n) ⟶ ballTop n)).obj
      (realConstantComplex (TopCat.of (ballSphereSet n)))

local instance ballEnvelopeGeneratorsNonempty (n : ℕ) : (ballEnvelopeGenerators n).Nonempty :=
  ⟨_, Or.inl rfl⟩

/-- The dual of the constant ball object lies in the ambient thick envelope of
the constant ball and the pushed-forward constant boundary sphere. -/
theorem ballDual_mem_envelope :
    (ballEnvelopeGenerators n).triangEnvelope
      ((T.duality (TestSpace.closedBall n)).obj (T.ballObject n)).obj :=
  ballDual_prop T n _ ((ballEnvelopeGenerators n).le_triangEnvelope _ (Or.inl rfl))
    ((ballEnvelopeGenerators n).le_triangEnvelope _ (Or.inr rfl))

end Ball

end
end Submission.Obl.hs304_semialgebraic_sphere_duality
