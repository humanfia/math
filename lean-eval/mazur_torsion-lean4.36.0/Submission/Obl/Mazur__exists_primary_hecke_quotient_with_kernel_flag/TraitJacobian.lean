import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.IntegralAlbaneseSum
import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.Dominance
import Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.TraitJacobian
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open FrameSections HilbertChart
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] EtaleChart.Chart.scalars EtaleChart.Chart.finiteType
attribute [local instance] PicardBaseChange.pbIntegral PicardBaseChange.pbProper PicardBaseChange.pbSmooth
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {C : Over (Spec (.of R))} [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
    [GeometricallyIntegral C.hom] (c : Over.mk (𝟙 _) ⟶ C)
/-- A pointed curve with good reduction over a mixed characteristic DVR
has an integral abelian scheme representing its relative Picard functor. -/
theorem picard_model (K : Type u) [Field K] [PerfectField K] [Algebra R K] [IsFractionRing R K]
    [CharZero R] [PerfectField (IsLocalRing.ResidueField R)] :
    ∃ J : AbelianScheme (Spec (.of R)), Nonempty (yonedaGrp.obj J.group ≅ RelativePicard.functor c) := by
  obtain ⟨q,hfin,hflat,hq,hU⟩ := FlatPencil.exists_finite_flat C.hom c.left c.w K
  obtain ⟨P,hP⟩ := exists_cover_with_left q hq
  obtain ⟨H,hH⟩ := EtaleChart.within_pencil C.hom c.left c.w q hq hU
  have hr := H.range_affineOpen
  have hm : H.affineOpen.AvoidsMark c := fun x ↦ (hU _).mp (hH (hr ▸ Set.mem_range_self x))
  have hw : Set.range H.affineOpen.j ⊆ (P.l.U : Set C.left) := by rw [hr,hP]; exact hH
  have nonspecial : HasNonspecialPoints P H.affineOpen H.coord_unramified H.coord_flat := by
    intro k _ _ _
    obtain ⟨d,hd⟩ := exists_pointClass c
    let q' := H.affineIso.hom ≫ H.q
    have := H.finite
    have := H.surjective
    have : Surjective q' := inferInstanceAs (Surjective (H.affineIso.hom ≫ H.q))
    have : LocallyOfFiniteType q' := inferInstanceAs (LocallyOfFiniteType (H.affineIso.hom ≫ H.q))
    have hq' : Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := R) H.coordinate).toRingHom) =
        q' ≫ EtaleChart.lineInclusion H.h := by rw [H.coord_map]; exact (Category.assoc ..).symm
    obtain ⟨n,⟨w⟩⟩ := TupleLocus.exists_parameterPoint (k := k) (W := H.affineOpen)
      (P := P) (d := d) (hd := hd) (a := H.coordinate) H.coord_unramified H.coord_flat
      (CoordinateValues.distinct (k := k) H.coordinate H.h H.reduction_ne q' hq')
    obtain ⟨p,_,hn⟩ := H.affineOpen.point_of_map P H.coord_unramified H.coord_flat w
    exact ⟨n,p,hn⟩
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have atlas := PicardAtlas.covers c
    (fun n ↦ CurveSampling.of_power (PowerChart.of_chart C n H))
    (fiberCharts_of_nonspecial c P H.affineOpen H.coord_unramified H.coord_flat hm hw nonspecial)
  obtain ⟨V,hs,hsep,⟨rep⟩⟩ := picard_scheme_of_atlas c atlas
  let := GrpObj.ofRepresentableBy V (RelativePicard.functor c) rep
  let G : Grp (Over (Spec (.of R))) := ⟨V⟩
  let e : yonedaGrp.obj G ≅ RelativePicard.functor c := yonedaGrpObjIsoOfRepresentableBy V _ rep
  obtain ⟨D,f,hf,hp,hc⟩ := cover_of_represents c G e hsep
  obtain ⟨J,hJ⟩ := abelian_of_cover c G hs hsep e f hf hp hc
  exact ⟨J,hJ ▸ ⟨e⟩⟩
section Rational
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [Algebra O ℚ] [IsFractionRing O ℚ] [PerfectField (IsLocalRing.ResidueField O)]
    {X : Over (Spec (.of O))} [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyIntegral X.hom] (x : Over.mk (𝟙 _) ⟶ X)
local notation "iQ" => Spec.map (CommRingCat.ofHom (algebraMap O ℚ))
/-- One integral Abel map represents the rational Jacobian, and its ordered
sum generates on every fiber of the trait. -/
theorem integral_abel :
    ∃ (J : AbelianScheme (Spec (.of O))) (a : X ⟶ J.group.X),
      IsAlbanese (pullSection iQ x) (baseChange iQ J) ((Over.pullback iQ).map a) ∧
      ∃ n, ∀ {T : Scheme} (i : T ⟶ Spec (.of O)),
        Surjective (Lib.AbelSum.sumMap (baseChange i J) ((Over.pullback i).map a) n).left := by
  let F := Over.pullback iQ
  let Y := F.obj X
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  have : SmoothOfRelativeDimension 1 Y.hom := inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd X.hom iQ))
  have : Smooth Y.hom := SmoothOfRelativeDimension.smooth 1 Y.hom
  have : IsProper Y.hom := inferInstanceAs (IsProper (pullback.snd X.hom iQ))
  have : GeometricallyIntegral Y.hom := inferInstanceAs (GeometricallyIntegral (pullback.snd X.hom iQ))
  obtain ⟨J,⟨e⟩⟩ := picard_model x ℚ
  let B := baseChange iQ J
  let y := pullSection iQ x
  let eQ : yonedaGrp.obj B.group ≅ RelativePicard.functor y :=
    yonedaGroupPullbackIso iQ J.group ≪≫ Functor.isoWhiskerLeft _ e ≪≫ PicardBaseChange.functorIso iQ x
  obtain ⟨L,hL⟩ := exists_abelClass y
  obtain ⟨b,hb,hs,hr⟩ := RelativePicard.exists_abel_map y B eQ L hL
  have uni : IsAlbanese y B b := by
    refine ⟨hb, fun A f hf ↦ ?_⟩
    apply Submission.Mazur.abelian_hom_of_geometric_divisor_relations Y inferInstance
      inferInstance inferInstance y B A b f hb hf hs
    exact fun D hD ↦ Submission.Mazur.principal_divisor_sum_in_abelian_variety Y A f D (hr D hD)
  have := J.proper
  obtain ⟨a,ha⟩ := Mazur__abelian_scheme_neron_extension_for_curves_at_five.extend_over_dvr O ℚ X J.group.X b
  change F.map a = b at ha
  obtain ⟨n,hn⟩ := Mazur__pointed_curve_smooth_abel_sum.exists_surjective_sum uni
  have : IsSchemeTheoreticallyDominant iQ := Lib.GroupHomExtension.generic_point_schematically_dense O ℚ
  have hm := IntegralAlbaneseSum.model_sum_of_generic_sum iQ a n (by change Surjective (Lib.AbelSum.sumMap B (F.map a) n).left; rwa [ha])
  exact ⟨J,a,ha.symm ▸ uni,n,fun {T} i ↦ IntegralAlbaneseSum.fiber_sum i a n hm⟩
end Rational
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.TraitJacobian
