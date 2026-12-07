import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.RingTheory.DiscreteValuationRing.Basic
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace TraitSection
open AlgebraicGeometry CategoryTheory Limits IsLocalRing MonoidalCategory CartesianMonoidalCategory MonObj
open scoped nonZeroDivisors
universe u
variable {R K A : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CommRing A] [IsLocalRing A]
/-- An intermediate local algebra in which a nonunit of the trait becomes
invertible contains every fraction of the base in its image. -/
private theorem surjective_of_nonlocal (a : R →+* A) (b : A →+* K)
    (h : b.comp a = algebraMap R K) (hn : ¬ IsLocalHom a) : Function.Surjective b := by
  have hu : ∃ r, IsUnit (a r) ∧ ¬ IsUnit r := by
    by_contra! hc
    exact hn ⟨hc⟩
  obtain ⟨r, hur, hnr⟩ := hu
  have hr : r ≠ 0 := fun e => hur.ne_zero (by rw [e, map_zero])
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, u, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hp
  have hn' : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero, _root_.mul_one] at he
    exact hnr (he ▸ u.isUnit)
  rw [he, map_mul, map_pow] at hur
  have hp' := (isUnit_pow_iff hn').mp (isUnit_of_mul_isUnit_right hur)
  have units (y : R⁰) : IsUnit (a y.val) := by
    obtain ⟨m, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (mem_nonZeroDivisors_iff_ne_zero.mp y.property) hp
    rw [hv, map_mul, map_pow]
    exact (v.isUnit.map a).mul (hp'.pow m)
  let k : K →+* A := IsLocalization.lift (S := K) units
  have hk : b.comp k = RingHom.id K := by
    apply IsLocalization.ringHom_ext R⁰
    ext x
    change b (k (algebraMap R K x)) = algebraMap R K x
    rw [show k (algebraMap R K x) = a x from IsLocalization.lift_eq ..]
    exact DFunLike.congr_fun h x
  exact fun z => ⟨k z, DFunLike.congr_fun hk z⟩
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (s : Spec (.of R) ⟶ X)
    (hs : s ≫ f = 𝟙 _)
include hs
/-- Over a trait, failure of a section to be closed gives a second extension
of that same generic section. -/
theorem closedImmersion_of_unique_extension
    (unique : ∀ t : Spec (.of R) ⟶ X, t ≫ f = 𝟙 _ →
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ t =
        Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s → t = s) : IsClosedImmersion s := by
  have : IsImmersion (s ≫ f) := by rw [hs]; infer_instance
  have := IsImmersion.of_comp s f
  apply IsClosedImmersion.of_isPreimmersion
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let g := i ≫ s
  let p := g (closedPoint K)
  have hg : ∀ z : Spec (.of R), i (closedPoint K) ⤳ z := by
    intro z
    apply (PrimeSpectrum.le_iff_specializes _ _).mp
    change (maximalIdeal K).comap (algebraMap R K) ≤ z.asIdeal
    rw [maximalIdeal_eq_bot]
    exact (RingHom.injective_iff_ker_eq_bot _ |>.mp (IsFractionRing.injective R K)).le.trans bot_le
  suffices h : closure {p} = Set.range s by rw [← h]; exact isClosed_closure
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    have hpx : p ⤳ x := specializes_iff_mem_closure.mpr hx
    let a := Spec.preimage (X.fromSpecStalk x ≫ f)
    let b := X.presheaf.stalkSpecializes hpx ≫ Scheme.stalkClosedPointTo g
    have hb : Spec.map b ≫ X.fromSpecStalk x = g := by
      simp only [b, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
      exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk g
    have hab : a ≫ b = CommRingCat.ofHom (algebraMap R K) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, hb]
      simp [g, i, hs]
    by_cases hloc : IsLocalHom a.hom
    · have hbij := bijective_rangeRestrict_comp_of_valuationRing a.hom b.hom
        (CommRingCat.hom_ext_iff.mp hab)
      let e := RingEquiv.ofBijective (b.hom.rangeRestrict.comp a.hom) hbij
      let v := CommRingCat.ofHom (e.symm.toRingHom.comp b.hom.rangeRestrict)
      have hav : a ≫ v = 𝟙 _ := by ext z; exact e.symm_apply_apply z
      have hvb : v ≫ CommRingCat.ofHom (algebraMap R K) = b := by
        rw [← hab]
        exact CommRingCat.hom_ext (RingHom.ext fun z =>
          congrArg Subtype.val (e.apply_symm_apply (b.hom.rangeRestrict z)))
      have : IsLocalHom v.hom :=
        IsLocalHom.of_surjective _ (e.symm.surjective.comp b.hom.rangeRestrict_surjective)
      let t := Spec.map v ≫ X.fromSpecStalk x
      have htf : t ≫ f = 𝟙 _ := by
        rw [show t ≫ f = Spec.map v ≫ Spec.map a by simp [t,a], ← Spec.map_comp, hav, Spec.map_id]
      have ht : i ≫ t = g := by rw [show i ≫ t = Spec.map (v ≫ CommRingCat.ofHom (algebraMap R K)) ≫ X.fromSpecStalk x by
                                       simp [i,t,Spec.map_comp], hvb, hb]
      have hc : t (closedPoint R) = x := by
        change X.fromSpecStalk x (Spec.map v (closedPoint R)) = x
        rw [show Spec.map v (closedPoint R) = closedPoint _ from comap_closedPoint v.hom,
          X.fromSpecStalk_closedPoint]
      exact ⟨closedPoint R, unique t htf ht ▸ hc⟩
    · have : IsLocalHom b.hom := IsLocalHom.of_surjective _
        (surjective_of_nonlocal a.hom b.hom (CommRingCat.hom_ext_iff.mp hab) hloc)
      refine ⟨i (closedPoint K), ?_⟩
      change g (closedPoint K) = x
      rw [← hb]
      change X.fromSpecStalk x (Spec.map b (closedPoint K)) = x
      rw [show Spec.map b (closedPoint K) = closedPoint _ from comap_closedPoint b.hom,
        X.fromSpecStalk_closedPoint]
  · rintro _ ⟨z, rfl⟩
    exact ((hg z).map s.continuous).mem_closure
omit hs in
/-- The diagonal of a group scheme is the inverse image of its unit by
the difference morphism. -/
theorem separated_of_unit {S : Scheme.{u}} (G : Over S) [GrpObj G]
    (h : IsClosedImmersion η[G].left) : IsSeparated G.hom := by
  let d := lift (𝟙 G) (𝟙 G)
  let q := fst G G / snd G G
  have sq : IsPullback d (toUnit G) q η[G] := by
    apply IsPullback.mk'
    · change d ≫ q = (1 : G ⟶ G)
      simp [d, q, GrpObj.comp_div]
    · intro T a b hab _
      simpa [d] using congrArg (· ≫ fst G G) hab
    · intro T a b e
      have hb : b = toUnit T := Subsingleton.elim _ _
      have he : a ≫ fst G G = a ≫ snd G G := by
        apply div_eq_one.mp
        rw [← GrpObj.comp_div]
        rw [hb] at e
        exact e
      refine ⟨a ≫ fst G G, ?_, Subsingleton.elim _ _⟩
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp [d]) (by simpa [d] using he)
  exact ⟨MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (sq.map (Over.forget S)).flip h⟩
end TraitSection
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
