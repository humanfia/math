import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
import Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient.Descent
import Submission.Lib.GroupSchemePower
import Submission.Lib.PrimeChartGenericFiber
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.GeometricDivisors Submission.Lib.PrimeChartGenericFiber
open Submission.Lib.GroupHomExtension
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
private theorem surjective_before_finite {X Y Z : Scheme} [IrreducibleSpace Y]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsProper f] [LocallyQuasiFinite g] [Surjective (f ≫ g)] :
    Surjective f := by
  by_contra h
  have hs := Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient.range_comp_ssubset f g h
  rw [(f ≫ g).surjective.range_eq] at hs
  exact hs.not_ge (Set.subset_univ _)
private abbrev F := Over.pullback genericInclusion
/-- A cover isogenous to the generic fiber of an abelian scheme has
good reduction. The return map obtained by trace is surjective because
its composite with the finite forward map is a positive power. -/
theorem good_reduction_of_generic_isogeny (J : AbelianScheme base)
    (B : AbelianScheme (Spec (.of ℚ))) (m : B.group ⟶ (baseChange genericInclusion J).group)
    [IsFinite m.hom.hom.left] [Surjective m.hom.hom.left] :
    ∃ P : AbelianScheme base, Nonempty ((baseChange genericInclusion P).group ≅ B.group) := by
  let Jq := baseChange genericInclusion J
  have := B.proper
  have := Jq.proper
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme B
  have := GeometricallyIntegral.isIntegral_of_subsingleton B.group.X.hom
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme Jq
  have := GeometricallyIntegral.isIntegral_of_subsingleton Jq.group.X.hom
  obtain ⟨n,hn,s,hs⟩ := Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.positive_power_section B Jq m
  have : IsProper (s.hom.hom.left ≫ B.group.X.hom) := s.hom.hom.w ▸ Jq.proper
  have := IsProper.of_comp s.hom.hom.left B.group.X.hom
  have : Surjective (s.hom.hom.left ≫ m.hom.hom.left) := by
    change Surjective (s.hom.hom ≫ m.hom.hom).left
    rw [hs]
    exact Submission.Lib.GroupSchemePower.surjective_power_of_irreducible Jq.group.X n
      (Nat.cast_ne_zero.mpr hn.ne')
  exact Submission.Mazur.abelian_quotient_good_reduction_at_five J B s
    (surjective_before_finite s.hom.hom.left m.hom.hom.left)
/-- If the rational pointed curve map to an integral Albanese lifts to an
isogeny, that isogeny is an isomorphism. -/
theorem isIso_of_generic_abel_lift (C : Over base)
    [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] [GeometricallyIntegral C.hom]
    (c : Section C) (J : AbelianScheme base) (a : C ⟶ J.group.X) (ha : IsAlbanese c J a)
    (B : AbelianScheme (Spec (.of ℚ))) (m : B.group ⟶ (baseChange genericInclusion J).group)
    [IsFinite m.hom.hom.left] [Surjective m.hom.hom.left]
    (b : F.obj C ⟶ B.group.X) (hc : pullSection genericInclusion c ≫ b = η[B.group.X])
    (hb : b ≫ m.hom.hom = F.map a) : IsIso m.hom.hom := by
  obtain ⟨P, ⟨e⟩⟩ := good_reduction_of_generic_isogeny J B m
  have := Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  have := generic_point_schematically_dense BaseRing ℚ
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have := J.smooth
  have := J.proper
  have := P.proper
  have : Flat (Over.mk (𝟙 base)).hom := inferInstanceAs (Flat (𝟙 base))
  obtain ⟨g, hg⟩ := Submission.Mazur.abelian_scheme_neron_extension_for_curves_at_five C
    inferInstance inferInstance inferInstance P (b ≫ e.inv.hom.hom)
  change F.map g = b ≫ e.inv.hom.hom at hg
  have hpt : c ≫ g = η[P.group.X] := by
    apply base_change_hom_injective genericInclusion
    apply (cancel_epi (Functor.LaxMonoidal.ε F)).mp
    change _ ≫ F.map (c ≫ g) = η[(baseChange genericInclusion P).group.X]
    rw [Functor.map_comp, ← Category.assoc]
    change pullSection genericInclusion c ≫ F.map g = _
    rw [hg, ← Category.assoc, hc, IsMonHom.one_hom]
  obtain ⟨l, ⟨hmon, hl⟩, -⟩ := ha.2 P g hpt
  let t := (e.hom ≫ m).hom.hom
  have : IsMonHom t := (e.hom ≫ m).hom.isMonHom_hom
  obtain ⟨v, hv, he⟩ := Submission.Lib.AbelianHomExtension.extend_abelian_hom_over_dvr
    BaseRing ℚ P J t
  change F.map v = t at he
  have hgv : g ≫ v = a := by
    apply base_change_hom_injective genericInclusion
    change F.map (g ≫ v) = F.map a
    rw [Functor.map_comp, hg, he]
    have hinv : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ :=
      congrArg (fun h ↦ h.hom.hom) e.inv_hom_id
    change (b ≫ e.inv.hom.hom) ≫ e.hom.hom.hom ≫ m.hom.hom = _
    rwa [Category.assoc, ← Category.assoc e.inv.hom.hom, hinv, Category.id_comp]
  have hlv : l ≫ v = 𝟙 _ := (ha.2 J a ha.1).unique
    ⟨inferInstance, by rw [← Category.assoc, hl, hgv]⟩ ⟨inferInstance, Category.comp_id _⟩
  let s := F.map l ≫ e.hom.hom.hom
  have hsm : s ≫ m.hom.hom = 𝟙 _ := by
    change (F.map l ≫ e.hom.hom.hom) ≫ m.hom.hom = _
    rw [Category.assoc]
    change F.map l ≫ t = _
    rw [← he, ← F.map_comp, hlv, F.map_id]
  have := B.proper
  have := (baseChange genericInclusion J).proper
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme B
  have := GeometricallyIntegral.isIntegral_of_subsingleton B.group.X.hom
  have hs : s.left ≫ m.hom.hom.left = 𝟙 _ := congrArg Over.Hom.left hsm
  have : IsProper (s.left ≫ B.group.X.hom) := s.w ▸ (baseChange genericInclusion J).proper
  have := IsProper.of_comp s.left B.group.X.hom
  have : Surjective (s.left ≫ m.hom.hom.left) := hs ▸ inferInstanceAs (Surjective (𝟙 _))
  have := surjective_before_finite s.left m.hom.hom.left
  have : IsClosedImmersion (s.left ≫ m.hom.hom.left) := hs ▸ inferInstanceAs (IsClosedImmersion (𝟙 _))
  have := IsClosedImmersion.of_comp s.left m.hom.hom.left
  have := isIso_of_isClosedImmersion_of_surjective s.left
  have : IsIso ((Over.forget _).map s) := inferInstanceAs (IsIso s.left)
  have : IsIso s := isIso_of_reflects_iso s (Over.forget _)
  rw [IsIso.eq_inv_of_hom_inv_id hsm]
  infer_instance
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
