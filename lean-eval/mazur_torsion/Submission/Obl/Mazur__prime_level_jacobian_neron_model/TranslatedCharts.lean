-- Adapted from o098/x0224 c9080fe, NeronByMultiplication/TranslatedCharts.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.Normalization
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.SmoothSections
import Submission.Lib.AbelianHomExtension
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model
open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory CartesianMonoidalCategory
open Submission.Lib.GroupHomExtension
open Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open scoped CategoryTheory.Obj
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
private theorem comp_translation {S : Scheme.{u}} {W G : Over S} [GrpObj G]
    (a : W ⟶ G) (c : 𝟙_ (Over S) ⟶ G) :
    a ≫ (GrpObj.mulRight c).hom = a * (toUnit W ≫ c) := by
  change a ≫ lift (𝟙 G) (toUnit G ≫ c) ≫ μ[G] = _
  rw [comp_lift_assoc, Category.comp_id, comp_toUnit_assoc]
  rfl
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {G Z : Over (Spec (.of R))} [GrpObj G] [IsCommMonObj G]
    [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom] [IsSeparated Z.hom]
/-- Every integral section of a relatively normal integral model of the power cover
is the center of a generically isomorphic open chart copied from the smooth group. -/
theorem translated_chart (n : ℕ) [LocallyQuasiFinite ((𝟙 G : G ⟶ G) ^ n).left]
    (v : Z ⟶ G) [IsIntegralHom v.left]
    [IsIso (pullback.fst Z.hom (genericPointMap R K)).fromNormalization]
    (e : (Over.pullback (genericPointMap R K)).obj G ≅ (Over.pullback (genericPointMap R K)).obj Z)
    (he : e.hom ≫ (Over.pullback (genericPointMap R K)).map v =
      (Over.pullback (genericPointMap R K)).map ((𝟙 G : G ⟶ G) ^ n))
    (s : 𝟙_ (Over (Spec (.of R))) ⟶ Z) :
    ∃ j : G ⟶ Z, IsOpenImmersion j.left ∧ IsIso ((Over.pullback (genericPointMap R K)).map j) ∧
      (1 : 𝟙_ (Over (Spec (.of R))) ⟶ G) ≫ j = s := by
  let i := genericPointMap R K
  let F := Over.pullback i
  let m := (𝟙 G : G ⟶ G) ^ n
  let t := Functor.LaxMonoidal.ε F ≫ F.map s ≫ e.inv
  let c := s ≫ v
  let b := m ≫ (GrpObj.mulRight c).hom
  let τ := (GrpObj.mulRight t).hom
  let g := τ ≫ e.hom
  have hm : F.map m = (𝟙 (F.obj G)) ^ n := by
    rw [show F.map m = F.map (𝟙 G) ^ n from map_pow F.homMonoidHom _ _, F.map_id]
  have ht : t ^ n = Functor.LaxMonoidal.ε F ≫ F.map c := by
    calc
      t ^ n = t ≫ F.map m := by rw [hm, comp_pow, Category.comp_id]
      _ = _ := by
        change (_ ≫ F.map s ≫ e.inv) ≫ (Over.pullback (genericPointMap R K)).map _ = _
        rw [← he, Category.assoc, Category.assoc, e.inv_hom_id_assoc, ← F.map_comp]
  have hτ : τ = (𝟙 (F.obj G)) * (toUnit (F.obj G) ≫ t) := rfl
  have hb : g ≫ F.map v = F.map b := by
    change (τ ≫ e.hom) ≫ F.map v = F.map (m ≫ (GrpObj.mulRight c).hom)
    rw [Category.assoc, he, hm, comp_pow, Category.comp_id, hτ, mul_pow, ← comp_pow,
      ht, Functor.Monoidal.toUnit_ε_assoc, ← F.map_comp, comp_translation, Functor.map_mul,
      hm]
  obtain ⟨j, hj, hv⟩ := extend_generic_lift v b g hb
  have : IsIso (F.map j) := hj ▸ inferInstanceAs (IsIso (τ ≫ e.hom))
  have : LocallyQuasiFinite (j.left ≫ v.left) := by
    change LocallyQuasiFinite (j ≫ v).left
    rw [hv]
    exact inferInstanceAs (LocallyQuasiFinite (m.left ≫ (GrpObj.mulRight c).hom.left))
  have := LocallyQuasiFinite.of_comp j.left v.left
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  have : IsSchemeTheoreticallyDominant i := generic_point_schematically_dense R K
  have : IsSeparated (j.left ≫ Z.hom) := j.w ▸ ‹IsSeparated G.hom›
  have : QuasiCompact (j.left ≫ Z.hom) := j.w ▸ ‹QuasiCompact G.hom›
  have : LocallyOfFiniteType (j.left ≫ Z.hom) := j.w ▸ inferInstanceAs (LocallyOfFiniteType G.hom)
  have := IsSeparated.of_comp j.left Z.hom
  have := QuasiCompact.of_comp j.left Z.hom
  have := locallyOfFiniteType_of_comp j.left Z.hom
  have := Lib.AbelianHomExtension.reduced_smooth_over_domain R G.hom
  refine ⟨j, openImmersion_of_generic_iso i j, ‹IsIso (F.map j)›, ?_⟩
  have : Flat (𝟙_ (Over (Spec (.of R)))).hom := inferInstanceAs (Flat (𝟙 _))
  apply base_change_hom_injective i
  change F.map (_ ≫ j) = F.map s
  rw [F.map_comp, hj]
  change F.map (1 : 𝟙_ _ ⟶ G) ≫ τ ≫ e.hom = F.map s
  rw [← Category.assoc, comp_translation, Functor.map_one, _root_.one_mul]
  simp only [t, Functor.Monoidal.toUnit_ε_assoc, toUnit_unit, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [F.map_id, Category.id_comp]
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model
