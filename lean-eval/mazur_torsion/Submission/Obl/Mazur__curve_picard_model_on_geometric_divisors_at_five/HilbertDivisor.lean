import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertEquation
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.CartierIdeal
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.FiniteStability
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open AlgebraicGeometry CategoryTheory Limits Scheme.IdealSheafData
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open scoped TensorProduct Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u v
variable {X : Scheme.{u}}
private theorem regular_of_injective {B D : Type*} [CommRing B] [CommRing D]
    (f : B →+* D) (hf : Function.Injective f) {g : B} (hg : IsLeftRegular (f g)) :
    IsLeftRegular g := by
  intro x y h
  apply hf
  apply hg
  simpa only [map_mul] using congrArg f h
private theorem regular_specGerm (B : CommRingCat.{u}) (x : Spec B) {g : B} (hg : IsRegular g) :
    IsLeftRegular (((Scheme.ΓSpecIso B).inv ≫ (Spec B).presheaf.germ ⊤ x trivial) g) := by
  let e := (Spec.stalkIso B x).commRingCatIsoToRingEquiv
  apply regular_of_injective e.toRingHom e.injective
  have he : e (((Scheme.ΓSpecIso B).inv ≫ (Spec B).presheaf.germ ⊤ x trivial) g) =
      algebraMap B (Localization.AtPrime x.asIdeal) g := by
    rw [← Spec.algebraMap_stalkIso_inv]
    exact e.apply_symm_apply _
  rw [show e.toRingHom _ = _ from he]
  intro a b hab
  apply Module.Flat.isSMulRegular_of_isRegular (M := Localization.AtPrime x.asIdeal) hg
  simpa only [Algebra.smul_def] using! hab
/-- On D(r), the image in Spec B of the given ideal has regular local
generator g, if rI is contained in (g). Away from the closed image its
Cartier generator is 1. -/
theorem isCartier_of_chart {B : CommRingCat.{u}} (K : Ideal B)
    (j : Spec B ⟶ X) [IsOpenImmersion j]
    (i : Spec (.of (B ⧸ K)) ⟶ X)
    (hi : i = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) ≫ j)
    [IsClosedImmersion i]
    {g r : B} (hg : g ∈ K) (hreg : IsRegular g) (hr : r - 1 ∈ K) (hle : r • K ≤ Ideal.span {g}) :
    CartierIdeal.IsCartier i.ker := by
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K))
  have sq : IsPullback q (𝟙 _) j i := IsPullback.of_vert_isIso_mono ⟨by simp [hi,q]⟩
  have hK : specIdeal B (i.ker.comap j) = K := by
    rw [ker_comap_of_isPullback sq, specIdeal_ker]
    exact Ideal.mk_ker
  have atPoint (x : X) : HasGeneratorAt i.ker x ∧
      ∃ d : X.presheaf.stalk x, IsLeftRegular d ∧ stalkIdeal i.ker x = Ideal.span {d} := by
    by_cases hx : x ∈ Set.range i
    · obtain ⟨z,rfl⟩ := hx
      have hz : r ∉ (q z).asIdeal := by
        have hr' : Ideal.Quotient.mk K r = 1 := by
          have h := (Ideal.Quotient.eq_zero_iff_mem).mpr hr
          rwa [map_sub, map_one, sub_eq_zero] at h
        change Ideal.Quotient.mk K r ∉ z.asIdeal
        rw [hr']
        exact z.isPrime.one_notMem
      have xeq : i z = j (q z) := by rw [hi]; rfl
      rw [xeq]
      constructor
      · exact hasGeneratorAt_of_openImmersion j i.ker _ (hasGeneratorAt_spec _ (g := g) (r := r)
          (hK.symm ▸ hg) (hK.symm ▸ hle) (q z) hz)
      · let φ := (Scheme.ΓSpecIso B).inv ≫ (Spec B).presheaf.germ ⊤ (q z) trivial
        let e := (asIso (j.stalkMap (q z))).commRingCatIsoToRingEquiv
        refine ⟨e.symm (φ g), regular_of_injective e.toRingHom e.injective ?_, ?_⟩
        · rw [show e.toRingHom (e.symm (φ g)) = φ g from e.apply_symm_apply _]
          exact regular_specGerm B (q z) hreg
        · apply e.idealComapOrderIso.symm.injective
          change (stalkIdeal i.ker _).map (j.stalkMap (q z)).hom =
            (Ideal.span {e.symm (φ g)}).map e.toRingHom
          rw [← stalkIdeal_comap, Ideal.map_span, Set.image_singleton,
            show e.toRingHom (e.symm (φ g)) = φ g from e.apply_symm_apply _, stalkIdeal, Spec.fromSpecStalk_eq, specIdeal_comap, hK]
          have hunit : IsUnit (φ r) := by
            apply ((Spec B).mem_basicOpen ((Scheme.ΓSpecIso B).inv r) (q z) trivial).mp
            rwa [basicOpen_eq_of_affine]
          exact map_ideal_eq_span_of_unit_multiplier K hg hle φ.hom hunit
    · have h : x ∉ i.ker.support := by
        change x ∉ (i.ker.support : Set _)
        rwa [Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]
      exact ⟨hasGeneratorAt_of_notMem h,1,isRegular_one.left,by rw [stalkIdeal_eq_top h]; simp⟩
  exact ⟨fun x => (atPoint x).1, fun x => (atPoint x).2⟩
variable {R A T : Type u} [CommRing R] [CommRing A] [CommRing T] [Algebra R A] [Algebra R T]
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {b : ι → A}
theorem Point.ideal_fg (p : Point R b T) [IsNoetherianRing R] [Algebra.FiniteType R A] :
    p.ideal.FG := by
  let H := CoordinateRing R b
  let u : Point R b H := universal b
  have : Algebra.FiniteType R H := finiteType b
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing R H
  have : IsNoetherianRing (H ⊗[R] A) := Algebra.FiniteType.isNoetherianRing H (H ⊗[R] A)
  have e : u.map b (classify p) = p := homEquiv.apply_symm_apply p
  rw [← e, ideal_map]
  exact Ideal.FG.map (IsNoetherian.noetherian u.ideal) _
variable {n : ℕ}
abbrev Point.immersion {b : Fin n → A} (p : Point R b T) (j : Spec (.of (T ⊗[R] A)) ⟶ X) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk p.ideal)) ≫ j
theorem Point.isClosedImmersion {b : Fin n → A} (p : Point R b T)
    (j : Spec (.of (T ⊗[R] A)) ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (.of T)) [IsSeparated f]
    (w : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[R] A)))) :
    IsClosedImmersion (p.immersion j) := by
  have : Module.Finite T p.Quot := Module.Finite.equiv p.coordinates.symm
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap T p.Quot))) :=
    (IsFinite.SpecMap_iff _).mpr (by exact (RingHom.finite_algebraMap).mpr inferInstance)
  have hi : p.immersion j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap T p.Quot)) := by
    rw [Point.immersion, Category.assoc, w, ← Spec.map_comp]
    rfl
  have : IsProper (p.immersion j ≫ f) := hi ▸ inferInstance
  have := IsProper.of_comp (p.immersion j) f
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk p.ideal))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsPreimmersion (p.immersion j) := by unfold Point.immersion; infer_instance
  exact IsClosedImmersion.of_isPreimmersion _ (p.immersion j).isClosedMap.isClosed_range
set_option maxHeartbeats 700000 in
theorem Point.isCartier {a : A} (p : Point R (powers a n) T)
    (j : Spec (.of (T ⊗[R] A)) ⟶ X) [IsOpenImmersion j] [IsClosedImmersion (p.immersion j)]
    (hfg : p.ideal.FG)
    (hu : (Polynomial.aeval (R := R) a).toRingHom.FormallyUnramified)
    (hf : (Polynomial.aeval (R := R) a).toRingHom.Flat) :
    CartierIdeal.IsCartier (p.immersion j).ker := by
  obtain ⟨hg,r,hr,hle⟩ := p.local_equation hfg (unramified_coordinate (T := T) hu)
  exact isCartier_of_chart (B := CommRingCat.of (T ⊗[R] A)) p.ideal j (p.immersion j) rfl hg (p.regular_equation hf) hr hle
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
