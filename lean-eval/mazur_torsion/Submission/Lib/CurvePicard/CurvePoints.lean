import Submission.Lib.SmoothCurveExtension.CurveStalk
import Submission.Lib.GeometricDivisors
import Submission.Lib.CurvePicard.Weil
namespace Submission.Lib.CurvePicard
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Order
open Submission.Lib.GeometricDivisors
noncomputable section
universe u
section Curve
variable {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} [IsIntegral Y]
variable (s : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 s]
include s
theorem dvr_curve_point (p : CurveDivisors.Point Y) :
    IsDiscreteValuationRing (Y.presheaf.stalk p.val) := by
  have := SmoothOfRelativeDimension.smooth 1 s
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have := Lib.SmoothCurveExtension.valuationRing_stalk_of_smooth_curve s p.val
  apply ((IsDiscreteValuationRing.TFAE (Y.presheaf.stalk p.val) ?_).out 2 1).mp ‹_›
  intro h
  have hdim : Ring.KrullDimLE 0 (Y.presheaf.stalk p.val) :=
    let := h.toField
    inferInstance
  have hle := Ring.krullDimLE_iff.mp hdim
  rw [ringKrullDim_stalk_eq_coheight] at hle
  have hzero : coheight p.val = 0 := by exact_mod_cast (le_antisymm hle (by simp))
  let := specializationOrder Y
  exact p.property <| (coheight_eq_zero.mp hzero).eq_of_le
    ((genericPoint_spec Y).specializes (Set.mem_univ p.val))
/-- In relative dimension one the generic point cannot be closed. Otherwise
a geometric section would be a surjective closed immersion into a reduced
scheme, contradicting the rank of the differentials. -/
theorem generic_not_closed : ¬IsClosed ({genericPoint Y} : Set Y) := by
  intro h
  have hs := SmoothOfRelativeDimension.smooth 1 s
  have hpt : Subsingleton Y := ⟨fun x y => by
    have H (z : Y) : z = genericPoint Y :=
      ((genericPoint_spec Y).specializes (Set.mem_univ z)).mem_closed h rfl
    exact (H x).trans (H y).symm⟩
  let a := pointOfClosedPoint s (genericPoint Y) h
  have ha : a ≫ s = 𝟙 _ := pointOfClosedPoint_comp .. 
  have : IsClosedImmersion a := isClosedImmersion_of_comp_eq_id s a ha
  have : Surjective a := ⟨Function.surjective_to_subsingleton a⟩
  have := isIso_of_isClosedImmersion_of_surjective a
  have : IsIso (a ≫ s) := ha ▸ inferInstanceAs (IsIso (𝟙 _))
  have := IsIso.of_isIso_comp_left a s
  obtain ⟨U, hU, V, hV, hx, e, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := 1) (f := s) (genericPoint Y)
  have : Nonempty V := ⟨_, hx⟩
  let := (s.appLE U V e).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 Γ(Spec (.of k), U) Γ(Y, V) := hstd
  have : Algebra.FormallyUnramified Γ(Spec (.of k), U) Γ(Y, V) := s.formallyUnramified_appLE hU hV e
  have := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := Γ(Spec (.of k), U)) (S := Γ(Y, V)) 1
  simp at this
def geometricCurvePoints :
    {p : Spec (.of k) ⟶ Y // p ≫ s = 𝟙 _} ≃ CurveDivisors.Point Y := by
  have := SmoothOfRelativeDimension.smooth 1 s
  exact (pointEquivClosedPoint s).trans (Equiv.subtypeEquivRight fun z => ⟨fun hz h =>
    generic_not_closed s (h ▸ hz), fun hz => CurveDivisors.closed_point (dvr_curve_point s) ⟨z, hz⟩⟩)
end Curve
section Fiber
open MonoidalCategory
variable {S : Scheme.{u}} (C : Over S) {k : Type u} [Field k] [IsAlgClosed k]
variable (t : Spec (.of k) ⟶ S)
def fiberPointEquiv :
    (Over.mk t ⟶ C) ≃ {p : Spec (.of k) ⟶ pullback C.hom t //
      p ≫ pullback.snd C.hom t = 𝟙 _} where
  toFun x := ⟨pullback.lift x.left (𝟙 _) (x.w.trans (Category.id_comp _).symm), pullback.lift_snd ..⟩
  invFun p := Over.homMk (p.val ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, p.property]
    exact Category.id_comp _)
  left_inv x := Over.OverMorphism.ext (pullback.lift_fst ..)
  right_inv p := Subtype.ext (pullback.hom_ext (pullback.lift_fst ..) ((pullback.lift_snd ..).trans p.property.symm))
variable [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
local instance fiberIntegral : IsIntegral (pullback C.hom t) :=
  pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := C.hom)) _ _
local instance fiberLocallyNoetherian : IsLocallyNoetherian (pullback C.hom t) := by
  have := SmoothOfRelativeDimension.smooth 1 (pullback.snd C.hom t)
  exact LocallyOfFiniteType.isLocallyNoetherian (pullback.snd C.hom t)
local instance fiberNoetherian : AlgebraicGeometry.IsNoetherian (pullback C.hom t) := by
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd C.hom t)
  exact {}
def pointsEquiv : (Over.mk t ⟶ C) ≃ CurveDivisors.Point (pullback C.hom t) :=
  (fiberPointEquiv C t).trans (geometricCurvePoints (pullback.snd C.hom t))
/-- Divisor classes on a geometric fiber, with the indices taken to be
geometric points of the original scheme. -/
def fiberClass : Multiplicative ((Over.mk t ⟶ C) →₀ ℤ) →* Picard.Group (pullback C.hom t) :=
  (CurveDivisors.lineClass (dvr_curve_point (pullback.snd C.hom t))).comp
    (Finsupp.domCongr (M := ℤ) (pointsEquiv C t)).toAddMonoidHom.toMultiplicative
theorem fiberClass_eq_iff (D E : (Over.mk t ⟶ C) →₀ ℤ) :
    fiberClass C t (.ofAdd D) = fiberClass C t (.ofAdd E) ↔
      ∃ f : (pullback C.hom t).functionFieldˣ, ∀ x : Over.mk t ⟶ C,
        D x - E x = (pullback C.hom t).ord f.val (pointsEquiv C t x).val := by
  change CurveDivisors.lineClass _ (.ofAdd ((Finsupp.domCongr _) D)) =
    CurveDivisors.lineClass _ (.ofAdd ((Finsupp.domCongr _) E)) ↔ _
  rw [CurveDivisors.lineClass_eq_iff]
  apply exists_congr
  intro f
  rw [← (pointsEquiv C t).forall_congr_right]
  simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
/-- The geometric fiber of a Picard functor may be tested for degree zero
without choosing a degree on all line bundle classes. -/
abbrev degreeZeroAt := (Finsupp.liftAddHom
  fun _ : Over.mk t ⟶ C => AddMonoidHom.id ℤ).ker
def degreeZeroClasses : Subgroup (Picard.Group (pullback C.hom t)) :=
  (degreeZeroAt C t).toSubgroup.map (fiberClass C t)
end Fiber
theorem fiberClass_eq_one_iff {K : Type u} [Field K] (X : Over (Spec (.of K)))
    [GeometricallyIntegral X.hom] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    (D : DivisorZero X) :
    fiberClass X (geometricPoint K) (.ofAdd D.val) = 1 ↔ IsPrincipal D := by
  rw [← (fiberClass X (geometricPoint K)).map_one]
  change fiberClass X (geometricPoint K) (.ofAdd D.val) =
    fiberClass X (geometricPoint K) (.ofAdd 0) ↔ _
  rw [fiberClass_eq_iff]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.val, f.ne_zero, fun x => (sub_zero (D.val x)).symm.trans (hf x)⟩
  · rintro ⟨f, hf, ho⟩
    exact ⟨Units.mk0 f hf, fun x => (sub_zero (D.val x)).trans (ho x)⟩
end
end Submission.Lib.CurvePicard
