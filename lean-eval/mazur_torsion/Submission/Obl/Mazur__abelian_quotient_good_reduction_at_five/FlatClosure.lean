import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.Flat.TorsionFree
import Submission.Lib.GroupHomExtension.Descent
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open AlgebraicGeometry CategoryTheory Limits
universe u
/-- The canonical map into a quasi-compact morphism's schematic image is
schematically dominant. This also applies when the source is nonreduced. -/
theorem schematicallyDominant_toImage {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage := by
  constructor
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : Y.affineOpens ↦ ⟨f.imageι ⁻¹ᵁ U, U.2.preimage f.imageι⟩)
    (f.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top _))
  intro U
  simpa only [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
    using (RingHom.injective_iff_ker_eq_bot _).mp (f.toImage_app_injective U)
private theorem flat_of_embedding_over_field
    {R B C K : Type u} [CommRing R] [IsDomain R] [IsBezout R] [CommRing B]
    [CommRing C] [Field K] (a : R →+* B) (b : B →+* C) (i : R →+* K) (c : K →+* C)
    (h : b.comp a = c.comp i) (hb : Function.Injective b) (hi : Function.Injective i) :
    a.Flat := by
  let := a.toAlgebra
  change Module.Flat R B
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r t hrt
  obtain rfl | hr := eq_or_ne r 0
  · exact Or.inl rfl
  right
  have hu : IsUnit (b (a r)) := by
    rw [← RingHom.comp_apply, h]
    exact (isUnit_iff_ne_zero.mpr (fun hr' ↦ hr (hi (hr'.trans (map_zero i).symm)))).map c
  apply hb
  change a r * t = 0 at hrt
  apply hu.mul_right_inj.mp
  simp [← map_mul, hrt]
set_option backward.isDefEq.respectTransparency false in
/-- A model over a Bézout domain is flat if it has a quasi-compact schematically
dense subscheme over the fraction field. On each affine chart its ring embeds
in a ring in which all nonzero scalars are invertible. -/
theorem flat_of_dense_generic_scheme {R K : Type u} [CommRing R] [IsDomain R]
    [IsBezout R] [Field K] [Algebra R K] [IsFractionRing R K]
    {Y U : Scheme.{u}} (f : Y ⟶ Spec (.of R)) (p : U ⟶ Y) (g : U ⟶ Spec (.of K))
    (h : p ≫ f = g ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)))
    [QuasiCompact p] [IsSchemeTheoreticallyDominant p] : Flat f := by
  apply HasRingHomProperty.of_iSup_eq_top (fun V : Y.affineOpens ↦ V) (iSup_affineOpens_eq_top Y)
  intro V
  let a := f.appLE ⊤ V le_top
  let b := p.app V
  let c := g.appLE ⊤ (p ⁻¹ᵁ V) le_top
  let i := CommRingCat.ofHom (algebraMap R K)
  have hab : ((Scheme.ΓSpecIso (.of R)).inv ≫ a) ≫ b =
      i ≫ (Scheme.ΓSpecIso (.of K)).inv ≫ c := by
    dsimp [a, b, c, i]
    rw [Category.assoc, p.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, h,
      Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact congrArg ((Scheme.ΓSpecIso (.of R)).inv ≫ ·)
      (Scheme.Hom.appLE_comp_appLE g (Spec.map i) ⊤ ⊤ (p ⁻¹ᵁ V) le_top le_top).symm
  have ha := flat_of_embedding_over_field
    ((Scheme.ΓSpecIso (.of R)).inv ≫ a).hom b.hom i.hom ((Scheme.ΓSpecIso (.of K)).inv ≫ c).hom
    (congrArg CommRingCat.Hom.hom hab) (p.app_injective V) (IsFractionRing.injective R K)
  exact (RingHom.Flat.respectsIso.cancel_left_isIso _ _).mp ha
section Closure
set_option backward.isDefEq.respectTransparency false
variable {S T : Scheme.{u}} (i : T ⟶ S) {X : Over S} {H : Over T}
    (j : H ⟶ (Over.pullback i).obj X)
end Closure
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
