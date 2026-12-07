-- Adapted from: here:o035
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Submission.Lib.GroupHomExtension
namespace Submission.Lib.ValuativeHomExtension
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y S : Scheme.{u}} [IsIntegral X]
private theorem specMap_fraction_stalk (x : X) :
    Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
      X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) :=
  Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)
private theorem fromFunctionField_of_mem (p : X.PartialMap Y) {x : X} (hx : x ∈ p.domain) :
    Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
      p.fromSpecStalkOfMem hx = p.fromFunctionField := by
  dsimp only [Scheme.PartialMap.fromFunctionField, Scheme.PartialMap.fromSpecStalkOfMem]
  rw [← Category.assoc]
  congr 1
  apply (cancel_mono p.domain.ι).mp
  simp only [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, specMap_fraction_stalk]
/-- The domain of a rational map to a proper scheme contains each point of the source
at which the local ring is a valuation ring. -/
theorem valuation_point_mem_domain (sX : X ⟶ S) (sY : Y ⟶ S) [IsProper sY]
    (q : X.RationalMap Y)
    (hq : q.fromFunctionField ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (x : X) [ValuationRing (X.presheaf.stalk x)] : x ∈ q.domain := by
  let square : ValuativeCommSq sY := {
    R := X.presheaf.stalk x
    commRing := (X.presheaf.stalk x).commRing
    domain := inferInstanceAs (IsDomain (X.presheaf.stalk x))
    K := X.functionField
    field := inferInstanceAs (Field X.functionField)
    algebra := stalkFunctionFieldAlgebra X x
    isFractionRing := inferInstanceAs (IsFractionRing (X.presheaf.stalk x) X.functionField)
    i₁ := q.fromFunctionField
    i₂ := X.fromSpecStalk x ≫ sX
    commSq := ⟨hq.trans (congrArg (· ≫ sX) (specMap_fraction_stalk x).symm)⟩ }
  have hex : ValuativeCriterion.Existence sY := by
    have hp : IsProper sY := inferInstance
    rw [IsProper.eq_valuativeCriterion] at hp
    exact (ValuativeCriterion.iff.mp hp.1.1.1).1
  have hl := hex square
  let r := square.commSq.lift
  have hr : r ≫ sY = X.fromSpecStalk x ≫ sX := square.commSq.fac_right
  let p := Scheme.PartialMap.ofFromSpecStalk sX sY r hr
  have hx : x ∈ p.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk sX sY r hr
  refine Scheme.RationalMap.mem_domain.mpr ⟨p, hx, ?_⟩
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap, ← fromFunctionField_of_mem p hx,
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk]
  exact square.commSq.fac_left
open Limits Submission.Lib.GroupHomExtension
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false in
/-- If valuation stalks are dense in each fiber of a smooth integral group, a homomorphism
to a proper group over a dense open of the base extends over the base. -/
theorem extend_hom_of_dense_valuation_points {T : Scheme.{u}} (i : T ⟶ S)
    [S.IsSeparated] [QuasiCompact i] [IsOpenImmersion i] [IsSchemeTheoreticallyDominant i]
    {G A : Over S} [GrpObj G] [Smooth G.hom] [IsIntegral G.left] [GrpObj A] [IsProper A.hom]
    (q : (Over.pullback i).obj G ⟶ (Over.pullback i).obj A) [IsMonHom q]
    (hd : ∀ s : S, s ∉ Set.range i → Dense {x : G.hom.fiber s |
      ValuationRing (G.left.presheaf.stalk (G.hom.fiberι s x))}) :
    ∃ f : G ⟶ A, IsMonHom f ∧ (Over.pullback i).map f = q := by
  have : A.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from A.hom]
    infer_instance
  let F := Over.pullback i
  let v := pullback.fst G.hom i
  let w := pullback.fst A.hom i
  let p : G.left.PartialMap A.left := {
    domain := v.opensRange
    dense_domain := v.denseRange
    hom := v.isoOpensRange.inv ≫ q.left ≫ w }
  have qp : q.left ≫ w ≫ A.hom = v ≫ G.hom := by
    rw [pullback.condition, pullback.condition]
    exact q.w_assoc i
  have : p.IsOver G.hom A.hom := ⟨by
    change (v.isoOpensRange.inv ≫ q.left ≫ w) ≫ A.hom = v.opensRange.ι ≫ G.hom
    simp only [Category.assoc, qp, Scheme.Hom.isoOpensRange_inv_comp_assoc]⟩
  let m := p.toRationalMap.toPartialMap
  let U : Over S := Over.mk (m.domain.ι ≫ G.hom)
  let j : U ⟶ G := Over.homMk m.domain.ι
  let r : U ⟶ A := Over.homMk m.hom (m.over G.hom A.hom)
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion m.domain.ι)
  apply extend_hom_of_fiberwise_dense i q j _ r
  · apply Over.OverMorphism.ext
    apply (cancel_mono w).mp
    let u : (F.obj G).left ⟶ U.left := v.isoOpensRange.hom ≫ G.left.homOfLE p.le_domain_toRationalMap
    have hu : u ≫ j.left = v := by
      change (v.isoOpensRange.hom ≫ G.left.homOfLE p.le_domain_toRationalMap) ≫
        p.toRationalMap.domain.ι = _
      simp [p]
    have hur : u ≫ r.left = q.left ≫ w := by
      have h := p.toPartialMap_toRationalMap_restrict
      change G.left.homOfLE p.le_domain_toRationalMap ≫ m.hom = p.hom at h
      change (v.isoOpensRange.hom ≫ _) ≫ m.hom = _
      simp only [Category.assoc, h]
      change v.isoOpensRange.hom ≫ v.isoOpensRange.inv ≫ _ = _
      simp
    have hju : (F.map j).left ≫ u = pullback.fst U.hom i := by
      apply (cancel_mono j.left).mp
      rw [Category.assoc, hu]
      exact (base_change_square i j).w
    change ((F.map j).left ≫ q.left) ≫ w = (F.map r).left ≫ w
    rw [Category.assoc, ← hur, ← Category.assoc, hju]
    exact (base_change_square i r).w.symm
  · intro s
    constructor
    change Dense (Set.range _)
    have hs := Scheme.image_preimage_eq_of_isPullback
      (base_change_square (S.fromSpecResidueField s) j).flip Set.univ
    simp only [Set.preimage_univ, Set.image_univ] at hs
    rw [hs]
    by_cases hi : s ∈ Set.range i
    · apply dense_univ.mono
      intro x _
      change G.hom.fiberι s x ∈ Set.range m.domain.ι
      rw [Scheme.Opens.range_ι]
      apply p.le_domain_toRationalMap
      change G.hom.fiberι s x ∈ Set.range (pullback.fst G.hom i)
      rw [Scheme.Pullback.range_fst]
      have hx := Set.mem_range_self (f := G.hom.fiberι s) x
      rw [G.hom.range_fiberι, Set.mem_preimage, Set.mem_singleton_iff] at hx
      simpa only [Set.mem_preimage, hx] using hi
    apply (hd s hi).mono
    intro x hx
    have : ValuationRing (G.left.presheaf.stalk (G.hom.fiberι s x)) := hx
    change G.hom.fiberι s x ∈ Set.range m.domain.ι
    rw [Scheme.Opens.range_ι]
    apply valuation_point_mem_domain G.hom A.hom p.toRationalMap
    change (_ ≫ p.hom) ≫ A.hom = _
    rw [Category.assoc, p.over G.hom A.hom, Scheme.Opens.fromSpecStalkOfMem_ι_assoc]
/-- The fraction field of a discrete valuation ring is a principal open in its spectrum. -/
theorem isOpenImmersion_dvr_generic (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hinj := IsFractionRing.injective R K
  have hπ' : algebraMap R K π ≠ 0 := (map_ne_zero_iff _ hinj).mpr hπ.ne_zero
  have : IsLocalization.Away π K := by
    apply IsLocalization.Away.mk π (isUnit_iff_ne_zero.mpr hπ')
    · intro z
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R z
      obtain ⟨n, e, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (mem_nonZeroDivisors_iff_ne_zero.mp hb) hπ
      refine ⟨n, a * (↑e⁻¹ : R), ?_⟩
      rw [he, map_mul, map_pow, map_mul]
      have hu : algebraMap R K (e : R) ≠ 0 := (e.isUnit.map _).ne_zero
      have hv : algebraMap R K (↑e⁻¹ : R) * algebraMap R K (e : R) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      field_simp
      grind
    · intro a b hab
      exact ⟨0, by rw [hinj hab]⟩
  exact IsOpenImmersion.of_isLocalization π
/-- Over a discrete valuation ring the density condition is required only on the closed fiber. -/
theorem extend_hom_over_dvr (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {G A : Over (Spec (.of R))} [GrpObj G] [Smooth G.hom] [IsIntegral G.left]
    [GrpObj A] [IsProper A.hom]
    (q : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj G ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj A) [IsMonHom q]
    (hd : Dense {x : G.hom.fiber (IsLocalRing.closedPoint R) |
      ValuationRing (G.left.presheaf.stalk (G.hom.fiberι (IsLocalRing.closedPoint R) x))}) :
    ∃ f : G ⟶ A, IsMonHom f ∧
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map f = q := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have := isOpenImmersion_dvr_generic R K
  have := generic_point_schematically_dense R K
  apply extend_hom_of_dense_valuation_points i q
  intro s hs
  obtain ⟨I, hI⟩ := s
  have hI' : I ≠ ⊥ := by
    rintro rfl
    apply hs
    refine ⟨⟨⊥, inferInstance⟩, PrimeSpectrum.ext ?_⟩
    exact RingHom.injective_iff_ker_eq_bot _ |>.mp (IsFractionRing.injective R K)
  have hun := ((IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime R).mp inferInstance).2
  obtain rfl := hun.unique ⟨hI', hI⟩
    ⟨IsDiscreteValuationRing.not_a_field R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩
  exact hd
end Submission.Lib.ValuativeHomExtension
