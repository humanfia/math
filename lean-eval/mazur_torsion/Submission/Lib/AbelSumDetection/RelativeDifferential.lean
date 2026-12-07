import Submission.Lib.AbelSumDetection.Difference
namespace Submission.Lib.AbelSumDetection
open AlgebraicGeometry CategoryTheory MonObj IsLocalRing PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.CuspTangent Submission.Lib.CuspVelocity Submission.Lib.CuspCotangentMap
open scoped PowerSeries
noncomputable section
namespace DifferentialThickening
variable (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
local instance : Module Aᵐᵒᵖ Ω[A⁄k] :=
  Module.compHom _ (RingEquiv.toOpposite A).symm.toRingHom
local instance : IsCentralScalar A Ω[A⁄k] := ⟨fun _ _ ↦ rfl⟩
abbrev Thickening := TrivSqZeroExt A Ω[A⁄k]
/-- Use the symmetric bimodule structure on the module of differentials. -/
scoped instance thickeningCommRing : CommRing (Thickening k A) :=
  inferInstanceAs (CommRing (TrivSqZeroExt A Ω[A⁄k]))
abbrev constant : A →+* Thickening k A := TrivSqZeroExt.inlHom _ _
def moving : A →+* Thickening k A where
  toFun z := ⟨z, KaehlerDifferential.D k A z⟩
  map_zero' := TrivSqZeroExt.ext rfl (map_zero _)
  map_one' := TrivSqZeroExt.ext rfl (KaehlerDifferential.D k A).map_one_eq_zero
  map_add' x y := TrivSqZeroExt.ext rfl (map_add _ x y)
  map_mul' x y := TrivSqZeroExt.ext rfl (by
    change _ = x • KaehlerDifferential.D k A y + y • KaehlerDifferential.D k A x
    rw [Derivation.leibniz, add_comm]
    rfl)
def reduce : Thickening k A →+* A where
  toFun := TrivSqZeroExt.fst
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
scoped instance [IsLocalRing A] : IsLocalRing (Thickening k A) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ by
    simpa only [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one]
      using (IsLocalRing.isUnit_or_isUnit_one_sub_self x.fst)
scoped instance : IsLocalHom (reduce k A) where
  map_nonunit _ h := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h
theorem moving_scalars : (moving k A).comp (algebraMap k A) =
    (constant k A).comp (algebraMap k A) :=
  RingHom.ext fun r ↦ TrivSqZeroExt.ext rfl ((KaehlerDifferential.D k A).map_algebraMap r)
/-- A map on the base ring and a semilinear map on differentials evaluate a universal jet. -/
def eval {T : Type} [CommRing T] (h : A →+* T)
    (L : Ω[A⁄k] →ₛₗ[h] T) : Thickening k A →+* DualNumber T where
  toFun z := ⟨h z.fst, L z.snd⟩
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
  map_one' := TrivSqZeroExt.ext (map_one _) (map_zero _)
  map_add' x y := TrivSqZeroExt.ext (map_add ..) (map_add ..)
  map_mul' x y := TrivSqZeroExt.ext (map_mul ..) (by
    change L (x.fst • y.snd + y.fst • x.snd) = h x.fst * L y.snd + L x.snd * h y.fst
    rw [map_add, L.map_smulₛₗ, L.map_smulₛₗ, smul_eq_mul, smul_eq_mul, mul_comm (h y.fst)])
end DifferentialThickening
open scoped DifferentialThickening
variable {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X)
variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
variable (r : BaseRing →+* k) (f : chartAlgebra p →+* A)
variable (hf : f.comp (algebraMap BaseRing _) = (algebraMap k A).comp r)
private abbrev scalar := (algebraMap k A).comp r
abbrev infinitesimalBase := (DifferentialThickening.constant k A).comp (scalar (A := A) r)
include hf in
theorem moving_over_base : ((DifferentialThickening.moving k A).comp f).comp (algebraMap BaseRing _) =
    infinitesimalBase (A := A) r := by
  rw [RingHom.comp_assoc, hf, ← RingHom.comp_assoc, DifferentialThickening.moving_scalars]
  rfl
/-- Apply the chart map to its universal first-order point and translate to the identity. -/
def differentialPoint : testSpec (infinitesimalBase (A := A) r) ⟶ J.group.X :=
  difference a _ ((DifferentialThickening.moving k A).comp f) ((DifferentialThickening.constant k A).comp f)
    (moving_over_base r f hf) (congrArg ((DifferentialThickening.constant k A).comp ·) hf)
theorem differentialPoint_reduce :
    testMap (infinitesimalBase (A := A) r) (DifferentialThickening.reduce k A) ≫
        differentialPoint a r f hf = 1 := by
  rw [differentialPoint, testMap_difference]
  exact div_self' _
variable [IsLocalRing A] [IsLocalHom ((algebraMap k A).comp r)]
theorem differentialPoint_center :
    (differentialPoint a r f hf).left (closedPoint (DifferentialThickening.Thickening k A)) = origin J := by
  have h := congrArg (fun g : testSpec (scalar (A := A) r) ⟶ J.group.X ↦
      g.left (closedPoint A)) (differentialPoint_reduce a r f hf)
  change (differentialPoint a r f hf).left
      (PrimeSpectrum.comap (DifferentialThickening.reduce k A) (closedPoint A)) =
    η[J.group.X].left (PrimeSpectrum.comap (scalar (A := A) r) (closedPoint A)) at h
  simpa only [IsLocalRing.comap_closedPoint] using h
/-- The differential on a local piece of the chart obtained by translation of an identity germ. -/
def pulledDifferential (u : originStalk J) : Ω[A⁄k] :=
  (germValue (origin J) (differentialPoint a r f hf).left
    (differentialPoint_center a r f hf) u).snd
private def mapDual {S T : Type} [CommRing S] [CommRing T] (h : S →+* T) :
    DualNumber S →+* DualNumber T where
  toFun z := ⟨h z.fst, h z.snd⟩
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
  map_one' := TrivSqZeroExt.ext (map_one _) (map_zero _)
  map_add' x y := TrivSqZeroExt.ext (map_add ..) (map_add ..)
  map_mul' x y := TrivSqZeroExt.ext (map_mul ..) (by
    change h (x.fst * y.snd + x.snd * y.fst) = _ + _
    rw [map_add, map_mul, map_mul]
    rfl)
theorem compare_differences {T : Type} [CommRing T] {s₁ s₂ : BaseRing →+* T}
    {f₁ g₁ f₂ g₂ : chartAlgebra p →+* T} (hf₁ hg₁ hf₂ hg₂)
    (h₁ : f₁ = f₂) (h₂ : g₁ = g₂) :
    (difference a s₁ f₁ g₁ hf₁ hg₁).left = (difference a s₂ f₂ g₂ hf₂ hg₂).left := by
  subst f₂ g₂
  obtain rfl : s₁ = s₂ := hf₁.symm.trans hf₂
  rfl
/-- The algebraic pullback and the power-series logarithmic derivative agree when
two maps into a common test ring agree on chart functions and their derivatives. -/
theorem evaluate_pulledDifferential {T : Type} [CommRing T] (h : A →+* T)
    (L : Ω[A⁄k] →ₛₗ[h] T) (e : integralSeries →+* T)
    (he : h.comp f = e.comp (seriesValue p))
    (hd : ∀ x : chartAlgebra p, L (KaehlerDifferential.D k A (f x)) =
      e (derivative (x : integralSeries)))
    (u : originStalk J) :
    L (pulledDifferential a r f hf u) = e (velocityGerm a u).snd := by
  let φ := DifferentialThickening.eval k A h L
  let ψ := mapDual e
  let F := differentialPoint a r f hf
  let G := velocityPoint a
  let v := germValue (origin J) F.left (differentialPoint_center a r f hf)
  have hFG : Spec.map (CommRingCat.ofHom φ) ≫ F.left = Spec.map (CommRingCat.ofHom ψ) ≫ G.left := by
    change (testMap _ φ ≫ F).left = (testMap _ ψ ≫ G).left
    change (testMap _ φ ≫ differentialPoint a r f hf).left =
      (testMap integralBase ψ ≫ difference a _ (integralMoving p) (integralConstant p)
        (integralMoving_base p) rfl).left
    simp only [differentialPoint, testMap_difference]
    rw [testMap_difference a integralBase (integralMoving p) (integralConstant p) (integralMoving_base p) rfl ψ]
    refine compare_differences (T := DualNumber T) a _ _ _ _ ?_ ?_
    · exact RingHom.ext fun x ↦ TrivSqZeroExt.ext (RingHom.congr_fun he x) (hd x)
    · exact RingHom.ext fun x ↦ TrivSqZeroExt.ext (RingHom.congr_fun he x)
        ((L.map_zero).trans (e.map_zero).symm)
  have hv : φ.comp v = ψ.comp (velocityGerm a) := by
    apply eq_of_spec_germ
    change Spec.map (CommRingCat.ofHom v ≫ CommRingCat.ofHom φ) ≫ _ =
      Spec.map (CommRingCat.ofHom (velocityGerm a) ≫ CommRingCat.ofHom ψ) ≫ _
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
      show Spec.map (CommRingCat.ofHom v) ≫ _ = _ from
        spec_germValue _ F.left (differentialPoint_center a r f hf), spec_velocityGerm]
    exact hFG
  exact congrArg TrivSqZeroExt.snd (RingHom.congr_fun hv u)
end
end Submission.Lib.AbelSumDetection
