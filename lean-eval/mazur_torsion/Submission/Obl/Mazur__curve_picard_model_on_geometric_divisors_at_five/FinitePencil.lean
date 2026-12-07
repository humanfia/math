import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.CommonOpen
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.CompactPoles
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PolarMap
import Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety.CurvePoints
import Submission.Lib.ClosedFiberImmersion
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace FinitePencil
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.GroupHomExtension
open PencilCoordinates
universe u
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
/-- A reduced smooth proper pointed curve of relative dimension one over a
field has a topological point outside the marked section. -/
theorem other_point {k : Type u} [Field k] {Y : Scheme.{u}} [IsReduced Y]
    (s : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 s] [IsSeparated s]
    (a : Spec (.of k) ⟶ Y) (ha : a ≫ s = 𝟙 _) : ∃ z : Y, z ∉ Set.range a := by
  by_contra! h
  have : IsClosedImmersion a := isClosedImmersion_of_comp_eq_id s a ha
  have : Surjective a := ⟨h⟩
  have := isIso_of_isClosedImmersion_of_surjective a
  have : IsIso (a ≫ s) := ha ▸ inferInstanceAs (IsIso (𝟙 _))
  have := IsIso.of_isIso_comp_left a s
  obtain ⟨U,hU,V,hV,hx,e,hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := s) (a (closedPoint k))
  have : Nonempty V := ⟨_,hx⟩
  let := (s.appLE U V e).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 Γ(Spec (.of k),U) Γ(Y,V) := hstd
  have : Algebra.FormallyUnramified Γ(Spec (.of k),U) Γ(Y,V) := s.formallyUnramified_appLE hU hV e
  have := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := Γ(Spec (.of k),U)) (S := Γ(Y,V)) 1
  simp at this
variable {S : Scheme.{u}} {C V : Over S} (q : C ⟶ V)
    [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] [GeometricallyIntegral C.hom]
/-- If the complement of the finite coordinate open pulls back to the marked
section, the image of the generic point on each residue fiber is not closed. -/
theorem generic_image_not_closed (c : S ⟶ C.left) (hc : c ≫ C.hom = 𝟙 _)
    (U : V.left.Opens) (hU : ∀ x, q.left x ∈ U ↔ x ∉ Set.range c) (s : S) :
    let t := S.fromSpecResidueField s
    let r := ((Over.pullback t).map q).left
    ¬IsClosed ({r (genericPoint (C.hom.fiber s))} : Set (V.hom.fiber s)) := by
  let t := S.fromSpecResidueField s
  let r := ((Over.pullback t).map q).left
  let W := C.hom.fiber s
  let π : W ⟶ Spec (S.residueField s) := pullback.snd C.hom t
  have : SmoothOfRelativeDimension 1 π := inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd C.hom t))
  have : IsProper π := inferInstanceAs (IsProper (pullback.snd C.hom t))
  let p := C.hom.fiberι s
  let v := V.hom.fiberι s
  have : IsIntegral W := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := C.hom)) _ _
  let a : Spec (S.residueField s) ⟶ W := pullback.lift (t ≫ c) (𝟙 _) (by simp [hc,t])
  have ha : a ≫ π = 𝟙 _ := pullback.lift_snd ..
  have hp : a ≫ p = t ≫ c := pullback.lift_fst ..
  have hpr : r ≫ v = p ≫ q.left := (base_change_square t q).w
  have hmem (x : W) : p x ∈ Set.range c ↔ x ∈ Set.range a := by
    constructor
    · rintro ⟨b,hb⟩
      have hbase : t (π x) = b :=
        (congr($(pullback.condition (f := C.hom) (g := t)) x)).symm.trans
          ((congrArg C.hom hb.symm).trans (congr($(hc) b)))
      exact ⟨π x,p.isEmbedding.injective ((congr($(hp) (π x))).trans ((congrArg c hbase).trans hb))⟩
    · rintro ⟨b,rfl⟩
      exact ⟨t b,(congr($(hp) b)).symm⟩
  have hm (x : W) : v (r x) ∈ U ↔ x ∉ Set.range a := by
    rw [show v (r x) = q.left (p x) from congr($(hpr) x),hU]
    exact (hmem x).not
  obtain ⟨z,hz⟩ := other_point (k := S.residueField s) (Y := W) π a ha
  let y := a (closedPoint (S.residueField s))
  have hy : y ∈ Set.range a := Set.mem_range_self _
  change ¬ IsClosed ({r (genericPoint W)} : Set (V.hom.fiber s))
  intro hclosed
  have all_eq (x : W) : r x = r (genericPoint W) :=
    ((genericPoint_specializes x).map r.continuous).mem_closed hclosed rfl
  exact ((hm y).mp ((all_eq y).symm ▸ (all_eq z ▸ (hm z).mpr hz))) hy
open Mazur__principal_divisor_sum_in_abelian_variety in
theorem finite_of_polar_section {R : Type u} [CommRing R] [IsLocalRing R]
    [PerfectField (ResidueField R)] {C L : Over (Spec (.of R))}
    [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] [GeometricallyIntegral C.hom]
    [IsSeparated L.hom] (q : C ⟶ L) (c : Spec (.of R) ⟶ C.left) (hc : c ≫ C.hom = 𝟙 _)
    (U : L.left.Opens) (hU : ∀ x, q.left x ∈ U ↔ x ∉ Set.range c) : IsFinite q.left := by
  let S := Spec (.of R)
  let s : S := closedPoint R
  let k : Type u := S.residueField s
  let t := S.fromSpecResidueField s
  let W := C.hom.fiber s
  let r : W ⟶ L.hom.fiber s := ((Over.pullback t).map q).left
  let π : W ⟶ Spec (.of k) := pullback.snd C.hom t
  have : SmoothOfRelativeDimension 1 π := inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd C.hom t))
  have : IsProper π := inferInstanceAs (IsProper (pullback.snd C.hom t))
  let e : R ≃+* S.presheaf.stalk s := (stalkClosedPointIso (.of R)).symm.commRingCatIsoToRingEquiv
  have : PerfectField k := PerfectField.of_ringEquiv (ResidueField.mapEquiv e)
  have : IsIntegral W := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := C.hom)) _ _
  have := SmoothOfRelativeDimension.smooth 1 π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have : IsNoetherian W := isNoetherian_iff W |>.mpr ⟨inferInstance,inferInstance⟩
  have : IsProper (q.left ≫ L.hom) := q.w ▸ ‹IsProper C.hom›
  have := IsProper.of_comp q.left L.hom
  have : IsProper r := MorphismProperty.of_isPullback (P := @IsProper) (base_change_square t q).flip inferInstance
  apply Submission.Lib.ClosedFiberImmersion.finite_of_quasi_finite_closed_fiber q
  exact locallyQuasiFinite_of_curve r r.isClosedMap (smooth_curve_coheight_le_one π)
    (generic_image_not_closed q c hc U hU s)
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
  [Field K] [PerfectField K] [Algebra R K] [IsFractionRing R K]
include K in
/-- Every smooth proper geometrically integral pointed curve over a
characteristic-zero DVR with perfect residue field admits a finite pencil. -/
theorem exists_finite [PerfectField (ResidueField R)] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyIntegral f]
    (s : Spec (.of R) ⟶ C) (hs : s ≫ f = 𝟙 _) :
    ∃ q : C ⟶ Proj (grading R), IsFinite q ∧ q ≫ structureMap R = f ∧
      (∀ x, q x ∈ L₁ R ↔ x ∉ Set.range s) := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian f
  obtain ⟨A,j,a,c,Y,i,q,hj,ha,hbase,hcj,hca,hY,hi,hdi,hq,hcomp⟩ :=
    EtalePencil.exists_finite_compactification f s hs
  have : Nonempty (Spec A) := ⟨c (closedPoint R)⟩
  have := isIntegral_of_isOpenImmersion j
  have := proper_structureMap R
  obtain ⟨e,k,hU,he,hF⟩ := CompactPoles.functions q i a hcomp c hca
  obtain ⟨F,z,hp,horder⟩ := hF k le_rfl
  have hw : j ≫ f = i ≫ (q ≫ structureMap R) := by
    rw [← Category.assoc,hcomp,Category.assoc,affineChart_structureMap]
    exact hbase.symm
  obtain ⟨G,heq,hG⟩ := CommonOpen.transport (K := K) f (q ≫ structureMap R) j i hw c
    (by rw [← Category.assoc,hcj,hs]) F hp
  rw [hcj] at hG
  obtain ⟨r,hr,hU',hgen⟩ := PolarMap.of_function f _ G hG
  let m : Over.mk f ⟶ Over.mk (structureMap R) := Over.homMk r hr
  have : SmoothOfRelativeDimension 1 (Over.mk f).hom := ‹SmoothOfRelativeDimension 1 f›
  have : GeometricallyIntegral (Over.mk f).hom := ‹GeometricallyIntegral f›
  have : IsProper (Over.mk f).hom := ‹IsProper f›
  have : IsSeparated (Over.mk (structureMap R)).hom := inferInstanceAs (IsSeparated (structureMap R))
  exact ⟨r,finite_of_polar_section m s hs (L₁ R) hU',hr,hU'⟩
end
end FinitePencil
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
