import Submission.Lib.HS304SheafWitt

/-!
# The geometric input of o201

`OriginLocalCohomology d` is the local cohomology of `ℝ^d` at the origin with real
coefficients, stated in the actual bounded-below derived category of real sheaves:
`Hom(Ri_* R_pt, R_{ℝ^d}[k])` vanishes for `k ≠ d` and is a real line for `k = d`.
Here `i` is the inclusion of the specified point `TestSpace.point` as the origin of
`TestSpace.euclideanOpen d ⊤`.

The categorical reduction of `Submission.hs304_local_point_normalization` to this input is
in `Glue.lean` and `PointAlgebra.lean`.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_normalization

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance interfaceDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance interfaceAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X

/-- The whole Euclidean space `ℝ^d`, as an open Euclidean test space. -/
abbrev euclid (d : ℕ) : TestSpace := TestSpace.euclideanOpen d ⊤

/-- The origin of `ℝ^d`, as a map from the specified point. -/
def origin (d : ℕ) : C(TestSpace.point.top, (euclid d).top) :=
  ContinuousMap.const _ ⟨0, trivial⟩

/-- The actual derived direct image of the point constant along the origin: the
skyscraper at the origin. -/
abbrev originSkyscraper (d : ℕ) : Ambient (euclid d).top :=
  (derivedPush (TopCat.ofHom (origin d))).obj (realConstantComplex TestSpace.point.top)

/-- The local cohomology of `ℝ^d` at the origin, as actual derived morphisms. -/
structure OriginLocalCohomology (d : ℕ) : Prop where
  vanish : ∀ k : ℤ, k ≠ (d : ℤ) →
    Subsingleton (originSkyscraper d ⟶ (realConstantComplex (euclid d).top)⟦k⟧)
  line : Module.finrank ℝ
    (originSkyscraper d ⟶ (realConstantComplex (euclid d).top)⟦(d : ℤ)⟧) = 1

end

end Submission.Obl.hs304_local_point_normalization
