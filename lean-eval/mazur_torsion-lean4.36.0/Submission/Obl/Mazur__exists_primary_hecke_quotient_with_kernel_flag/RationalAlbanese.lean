import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.GenericImage
import Submission.Obl.Mazur__abelian_hom_of_geometric_divisor_relations
import Submission.Lib.PrimeEisensteinQuotient
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.RationalAlbanese
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TopologicalSpace
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors Submission.Lib.AbelSum
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.GeometricDivisorDescent
open Submission.Lib.DominantDivisorFamily
open Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
open Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.GenericImage
noncomputable section
variable {C : Over baseQ} (c : Over.mk (𝟙 baseQ) ⟶ C)
private structure Target where
  A : AbelianScheme baseQ
  a : C ⟶ A.group.X
  pointed : c ≫ a = η[A.group.X]
private abbrev trivialAbelian : AbelianScheme baseQ where
  group := Grp.trivial (Over baseQ)
  smooth := inferInstanceAs (Smooth (𝟙 baseQ))
  proper := inferInstanceAs (IsProper (𝟙 baseQ))
  connected := by
    change GeometricallyConnected (𝟙 baseQ)
    refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
    exact (pullback.snd (𝟙 baseQ) y).homeomorph.connectedSpace_iff.mpr inferInstance
  commutative := inferInstanceAs (IsCommMonObj (𝟙_ (Over baseQ)))
private abbrev product (A B : AbelianScheme baseQ) : AbelianScheme baseQ where
  group := Grp.mk (A.group.X ⊗ B.group.X)
  smooth := by have := A.smooth; have := B.smooth; rw [Over.tensorObj_hom]; infer_instance
  proper := by have := A.proper; have := B.proper; rw [Over.tensorObj_hom]; infer_instance
  connected := by
    have := A.connected
    have := B.connected
    rw [Over.tensorObj_hom]
    exact GeometricallyConnected.comp _ _
  commutative := by
    have := A.commutative
    have := B.commutative
    exact inferInstanceAs (IsCommMonObj (A.group.X ⊗ B.group.X))
private abbrev pair (P Q : Target c) : Target c where
  A := product P.A Q.A
  a := lift P.a Q.a
  pointed := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, P.pointed, IsMonHom.one_hom]
    · rw [Category.assoc, lift_snd, Q.pointed, IsMonHom.one_hom]
private def locus (n : ℕ) (P : Target c) : Closeds (powerObj C n).left := by
  have := P.A.proper
  exact ⟨(sumMap P.A P.a n).left ⁻¹' Set.range η[P.A.group.X].left,
    η[P.A.group.X].left.isClosedMap.isClosed_range.preimage (sumMap P.A P.a n).left.continuous⟩
private theorem locus_le_of_factor (n : ℕ) {P Q : Target c}
    (h : P.A.group.X ⟶ Q.A.group.X) [IsMonHom h] (he : P.a ≫ h = Q.a) :
    locus c n P ≤ locus c n Q := by
  intro x hx
  obtain ⟨s, hs⟩ := hx
  refine ⟨s, ?_⟩
  have ht : sumMap P.A P.a n ≫ h = sumMap Q.A Q.a n := (sumMap_comp _ _ _ _ _).trans (he ▸ rfl)
  change η[Q.A.group.X].left s = (sumMap Q.A Q.a n).left x
  rw [← ht, Over.comp_left, Scheme.Hom.comp_apply, ← hs]
  exact congrArg (fun t : Over.mk (𝟙 baseQ) ⟶ Q.A.group.X ↦ t.left s) (IsMonHom.one_hom h).symm
private theorem point_mem_locus (n : ℕ) (P : Target c) (w : Points (powerObj C n)) :
    w.left (IsLocalRing.closedPoint (AlgebraicClosure ℚ)) ∈ locus c n P ↔ w ≫ sumMap P.A P.a n = 1 := by
  let y := (w ≫ sumMap P.A P.a n).left
  let e := η[P.A.group.X].left
  let pt := IsLocalRing.closedPoint (AlgebraicClosure ℚ)
  change y pt ∈ Set.range e ↔ _
  constructor
  · rintro ⟨s, hs⟩
    have := P.A.proper
    have : IsClosedImmersion e := isClosedImmersion_of_comp_eq_id P.A.group.X.hom e (Over.w _)
    obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := y) (g := e) pt s hs.symm
    let π := pullback.fst y e
    have : Subsingleton (Over.mk (geometricPoint ℚ)).left := inferInstanceAs (Subsingleton (Spec (.of (AlgebraicClosure ℚ))))
    have : IsReduced (Over.mk (geometricPoint ℚ)).left := inferInstanceAs (IsReduced (Spec (.of (AlgebraicClosure ℚ))))
    have : Surjective π := ⟨fun x ↦ ⟨z, Subsingleton.elim _ _⟩⟩
    have : IsIso π := isIso_of_isClosedImmersion_of_surjective π
    let b := inv π ≫ pullback.snd y e
    have hb : b ≫ e = y := by rw [Category.assoc, ← pullback.condition]; exact IsIso.inv_hom_id_assoc π y
    have hb' : b = geometricPoint ℚ := by
      have H := congrArg (· ≫ P.A.group.X.hom) hb
      rw [Category.assoc, show e ≫ P.A.group.X.hom = 𝟙 _ from η[P.A.group.X].w, Category.comp_id] at H
      exact H.trans (Over.w _)
    exact Over.OverMorphism.ext (hb.symm.trans (congrArg (· ≫ e) hb'))
  · intro he
    exact ⟨geometricPoint ℚ pt, (congrArg (fun t : Points P.A.group.X ↦ t.left pt) he).symm⟩
variable [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] [GeometricallyIntegral C.hom]
private theorem represents (n : ℕ) (P : Target c) (D : DivisorZero C) (w : Points (powerObj C n))
    (hw : IsPrincipal (tupleDivisor c n w - D)) :
    w ≫ sumMap P.A P.a n = value P.A P.a D := by
  have h := Submission.Mazur.principal_divisor_sum_in_abelian_variety C P.A P.a _ hw
  change valueHom P.A P.a (Multiplicative.ofAdd (tupleDivisor c n w) / Multiplicative.ofAdd D) = 1 at h
  rw [map_div, div_eq_one] at h
  exact (sumMap_eq_value c P.A P.a P.pointed n w).trans h
/-- Every smooth proper pointed geometrically integral curve over the rationals has
an Albanese. Its defining property includes every abelian variety over the rationals. -/
theorem exists_rational_curve_albanese :
    ∃ (J : AbelianScheme baseQ) (a : C ⟶ J.group.X), IsAlbanese c J a := by
  classical
  obtain ⟨n, hn⟩ := bounded_tuple_divisors C c
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have : IsProper (powerObj C n).hom := property_power_hom @IsProper C inferInstance n
  have := LocallyOfFiniteType.isLocallyNoetherian (powerObj C n).hom
  have := QuasiCompact.compactSpace_of_compactSpace (powerObj C n).hom
  have : AlgebraicGeometry.IsNoetherian (powerObj C n).left := {}
  have : Nonempty (Target c) := ⟨⟨trivialAbelian, 1, by rw [comp_one, one_eq_one]⟩⟩
  let P := Function.argmin (locus c n)
  have minimal (Q : Target c) : locus c n P ≤ locus c n Q := by
    let T := pair c P Q
    have hP : locus c n T ≤ locus c n P :=
      locus_le_of_factor c n (P := T) (fst P.A.group.X Q.A.group.X) (lift_fst _ _)
    have hQ : locus c n T ≤ locus c n Q :=
      locus_le_of_factor c n (P := T) (snd P.A.group.X Q.A.group.X) (lift_snd _ _)
    exact (hP.eq_of_not_lt (Function.not_lt_argmin (locus c n) T)).symm.le.trans hQ
  obtain ⟨J, m, a, hm, _, ham, ha, hs⟩ :=
    exists_generated_generic_image c P.A P.a P.pointed n (fun D ↦ by
      obtain ⟨w, hw⟩ := hn D
      exact ⟨w, represents c n P D w hw⟩)
  refine ⟨J, a, ha, ?_⟩
  intro B f hf
  let Q : Target c := ⟨B, f, hf⟩
  apply Submission.Mazur.abelian_hom_of_geometric_divisor_relations C inferInstance inferInstance
    inferInstance c J B a f ha hf
  · intro z
    obtain ⟨w, rfl⟩ := hs z
    exact ⟨tupleDivisor c n w, (sumMap_eq_value c J a ha n w).symm⟩
  · intro D hD
    have hP : value P.A P.a D = 1 := by rw [← ham, ← value_comp, show value J a D = 1 from hD, one_comp]
    obtain ⟨w, hw⟩ := hn D
    have h := (point_mem_locus c n Q w).mp (minimal Q ((point_mem_locus c n P w).mpr
      ((represents c n P D w hw).trans hP)))
    exact (represents c n Q D w hw).symm.trans h
/-- A nonempty open in a smooth proper pointed curve has the same Albanese
for maps to abelian varieties. -/
theorem exists_open_curve_albanese {U : Over baseQ} (i : U ⟶ C) [IsOpenImmersion i.left]
    (u : Over.mk (𝟙 baseQ) ⟶ U) :
    ∃ (J : AbelianScheme baseQ) (a : U ⟶ J.group.X), IsAlbanese u J a := by
  have : IsIntegral C.left := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
  have : Nonempty U.left := ⟨u.left (IsLocalRing.closedPoint ℚ)⟩
  have : IsDominant i.left := ⟨(IsOpenImmersion.isOpen_range i.left).dense (Set.range_nonempty _)⟩
  obtain ⟨J, a, ha, hu⟩ := exists_rational_curve_albanese (u ≫ i)
  refine ⟨J, i ≫ a, (Category.assoc u i a).symm.trans ha, ?_⟩
  intro B f hf
  have := B.proper
  have hb := Submission.Lib.SmoothCurveExtension.restrict_bijective_of_valuationRing (B := B.group.X)
    i (fun x _ ↦ Submission.Lib.SmoothCurveExtension.valuationRing_stalk_of_smooth_curve C.hom x)
  obtain ⟨g, hg⟩ := hb.surjective f
  change i ≫ g = f at hg
  obtain ⟨h, ⟨hh, hfac⟩, unique⟩ := hu B g (by rw [Category.assoc, hg, hf])
  refine ⟨h, ⟨hh, by rw [Category.assoc, hfac, hg]⟩, ?_⟩
  rintro v ⟨hv, hfv⟩
  exact unique v ⟨hv, hb.injective (by simpa only [Category.assoc, hg] using hfv)⟩
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.RationalAlbanese
