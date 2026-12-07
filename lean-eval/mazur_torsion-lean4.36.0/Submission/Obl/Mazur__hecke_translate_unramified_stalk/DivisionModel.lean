import Submission.Obl.Mazur__hecke_translate_unramified_stalk.GeometricCover
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.RationalStein
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.FrobeniusTorsor
import Submission.Obl.Mazur__prime_level_chart_compactification
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk.FrobeniusTorsor
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory CartesianMonoidalCategory Limits
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.PrimeChartGenericFiber Submission.Lib.GroupHomExtension
open Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
open Submission.Obl.Mazur__prime_level_chart_compactification
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Over base} (J : AbelianScheme base) (b : C ⟶ J.group.X)
theorem division_projection_properties :
    IsFinite (pullback.fst b (power J 5)).left ∧ Flat (pullback.fst b (power J 5)).left ∧
    Surjective (pullback.fst b (power J 5)).left := by
  obtain ⟨hf, hl, hs⟩ := finite_flat_five J
  have he : (mult J 5).hom.hom = power J 5 := by simp [power, mult]
  rw [he] at hf hl hs
  have sq := ((IsPullback.of_hasPullback b (power J 5)).map (Over.forget base)).flip
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) sq hf,
    MorphismProperty.of_isPullback (P := @Flat) sq hl,
    MorphismProperty.of_isPullback (P := @Surjective) sq hs⟩
private theorem integral_of_dense {U X : Scheme} [IsIntegral U] (j : U ⟶ X)
    [QuasiCompact j] [IsSchemeTheoreticallyDominant j] : IsIntegral X := by
  refine ⟨Nonempty.map j inferInstance, fun W hW => ?_⟩
  obtain ⟨x,hx⟩ := j.denseRange.exists_mem_open W.isOpen (Set.nonempty_coe_sort.mp hW)
  have : Nonempty (j ⁻¹ᵁ W) := ⟨⟨x,hx⟩⟩
  exact Function.Injective.isDomain (j.app W).hom (j.app_injective W)
variable [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] [GeometricallyIntegral C.hom]
    (c : Section C) (hb : IsAlbanese c J b)
include c hb
/-- The division cover of the integral Abel map has integral total space.
Its generic fiber is the connected étale cover supplied by the Stein sum. -/
theorem division_integral : IsIntegral (division J b 5).left := by
  let F := Over.pullback genericInclusion
  let Jq := baseChange genericInclusion J
  let X := F.obj C
  let m := F.map (power J 5)
  let a := F.map b
  let T := pullback a m
  let p := pullback.fst a m
  let Y := division J b 5
  have := J.smooth
  have := J.commutative
  have : Etale m.left := Submission.Lib.EtaleGroupPower.etale_power_on_field_fiber
    genericInclusion J.group.X 5 (by norm_num)
  have he : (mult J 5).hom.hom = power J 5 := by simp [power, mult]
  have : IsFinite m.left := by
    apply MorphismProperty.of_isPullback (P := @IsFinite) (base_change_square genericInclusion (power J 5)).flip
    rw [← he]
    exact (finite_flat_five J).1
  have : IsMonHom (power J 5) := he ▸ inferInstanceAs (IsMonHom (mult J 5).hom.hom)
  let : GrpObj (F.obj J.group.X) := Jq.group.grp
  have : IsMonHom m := inferInstanceAs (IsMonHom (F.map (power J 5)))
  have : GeometricallyIntegral X.hom := inferInstanceAs (GeometricallyIntegral (pullback.snd C.hom genericInclusion))
  have : GeometricallyConnected (F.obj C).hom :=
    ⟨fun K hK t Z f j sq => by
      have : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral t f j sq
      infer_instance⟩
  have : SmoothOfRelativeDimension 1 X.hom := inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd C.hom genericInclusion))
  have : IsProper X.hom := inferInstanceAs (IsProper (pullback.snd C.hom genericInclusion))
  obtain ⟨n,hn⟩ := rational_stein_sum C c J b hb
  have := hn.proper
  have hpoint : pullSection genericInclusion c ≫ a = (1 : CoverSheets.Pt Jq.group.X) := by
    change (Functor.LaxMonoidal.ε F ≫ F.map c) ≫ F.map b = _
    rw [Category.assoc, ← F.map_comp, hb.1]
    rfl
  have : GeometricallyConnected T.hom := CoverSheets.geometricallyConnected_of_stein_sum
    (A := Jq) (B := Jq) a m (pullSection genericInclusion c) hpoint n hn.sections
  have := GeometricallyConnected.connectedSpace_of_subsingleton T.hom
  have sq := ((IsPullback.of_hasPullback a m).map (Over.forget _)).flip
  have : Etale p.left := MorphismProperty.of_isPullback (P := @Etale) sq ‹_›
  have : IsFinite p.left := MorphismProperty.of_isPullback (P := @IsFinite) sq ‹_›
  have : IsProper T.hom := by rw [← p.w]; infer_instance
  have : SmoothOfRelativeDimension 1 T.hom := by
    rw [← p.w]
    exact smoothOfRelativeDimension_comp 0 1 p.left X.hom
  have hT : IsIntegral T.left := integral_of_connected_smooth_curve T.hom
  let e := ((IsPullback.of_hasPullback b (power J 5)).map F).isoPullback
  have : IsIntegral (F.obj Y).left := @IsIntegral.of_isIso T.left _ hT e.inv.left ((Over.forget _).map_isIso e.inv)
  obtain ⟨_, hl, _⟩ := division_projection_properties J b
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have : Flat Y.hom := by rw [← (pullback.fst b (power J 5)).w]; infer_instance
  have : IsDiscreteValuationRing BaseRing := Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  have : IsSchemeTheoreticallyDominant genericInclusion := generic_point_schematically_dense BaseRing ℚ
  have : QuasiCompact genericInclusion := inferInstanceAs (QuasiCompact (Spec.map _))
  exact integral_of_dense (U := (F.obj Y).left) (pullback.fst Y.hom genericInclusion)
/-- A marked integral division cover has only the constant global functions. -/
theorem division_constants : IsIso (division J b 5).hom.appTop := by
  have := division_integral J b c hb
  obtain ⟨hf, _, _⟩ := division_projection_properties J b
  have : UniversallyClosed (division J b 5).hom := by
    rw [← (pullback.fst b (power J 5)).w]
    infer_instance
  have he : (mult J 5).hom.hom = power J 5 := by simp [power, mult]
  have : IsMonHom (power J 5) := he ▸ inferInstanceAs (IsMonHom (mult J 5).hom.hom)
  have hpoint : c ≫ b = (1 : Section J.group.X) := hb.1.trans (MonObj.one_eq_one _)
  let s : Section (division J b 5) := pullback.lift c (1 : Section J.group.X)
    (hpoint.trans (one_comp (power J 5)).symm)
  exact isIso_appTop_of_section _ s
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk.FrobeniusTorsor
