import Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety.Pencil
import Submission.Lib.GroupHomExtension.Descent
namespace Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
open AlgebraicGeometry CategoryTheory Limits Polynomial
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open scoped Polynomial
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 340000
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
  {s : Y ⟶ Spec (.of k)} {φ : k[X] →+* Y.functionField} (P : AffinePencil s φ)
@[reassoc]
lemma specMap_stalkToField (y : Y) :
    specMap (algebraMap (Y.presheaf.stalk y) Y.functionField) ≫ Y.fromSpecStalk y =
      Y.fromSpecStalk (genericPoint Y) :=
  Y.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes y)
lemma AffinePencil.mem_of_regular (hc : φ.comp C = stalkScalars s (genericPoint Y))
    (y : Y) (b : Y.presheaf.stalk y) (hb : algebraMap _ Y.functionField b = φ X) :
    y ∈ Set.range P.j := by
  let a := eval₂RingHom (stalkScalars s y) b
  let h := algebraMap (Y.presheaf.stalk y) Y.functionField
  have he : h.comp a = φ := by
    apply Polynomial.ringHom_ext'
    · rw [RingHom.comp_assoc, eval₂RingHom_comp_C, hc]
      exact stalkScalars_specialize s y
    · simpa [a] using hb
  have hη : Y.fromSpecStalk (genericPoint Y) ≫ P.q = specMap φ ≫ affineChart k := by
    rw [← P.generic, Category.assoc, P.square.w, ← Category.assoc, specMap_comp, P.coord]
  have := Submission.Lib.GroupHomExtension.generic_point_schematically_dense
    (Y.presheaf.stalk y) Y.functionField
  have comm : Y.fromSpecStalk y ≫ P.q = specMap a ≫ affineChart k := by
    apply ext_of_isDominant (specMap h)
    rw [specMap_stalkToField_assoc, hη, specMap_comp_assoc, he]
  let g := P.square.lift (Y.fromSpecStalk y) (specMap a) comm
  refine ⟨g (IsLocalRing.closedPoint _), ?_⟩
  rw [← Scheme.Hom.comp_apply, IsPullback.lift_fst, Scheme.fromSpecStalk_closedPoint]
/-- The generic embedding of the affine coordinate ring is the composite
through the local ring at each prime of the chart. -/
lemma AffinePencil.generic_via_stalk (w : PrimeSpectrum P.A) (b : P.A) :
    algebraMap (Y.presheaf.stalk (P.j w)) Y.functionField
      ((stalkLocalizationIso P.j w).inv (algebraMap P.A (Localization.AtPrime w.asIdeal) b)) =
        P.ρ b := by
  let e := stalkLocalizationIso P.j w
  let loc := algebraMap P.A (Localization.AtPrime w.asIdeal)
  have hl : Spec.map e.inv ≫ specMap loc ≫ P.j = Y.fromSpecStalk (P.j w) := by
    have h₁ : Spec.map (Spec.stalkIso (.of P.A) w).inv ≫ specMap loc =
        (Spec (.of P.A)).fromSpecStalk w := by
      rw [← Spec.map_comp, Spec.fromSpecStalk_eq]
      exact congrArg Spec.map (Spec.algebraMap_stalkIso_inv (R := .of P.A) w)
    change Spec.map ((Spec.stalkIso (.of P.A) w).inv ≫ inv (P.j.stalkMap w)) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, ← Category.assoc (Spec.map (Spec.stalkIso _ _).inv),
      h₁, ← Scheme.SpecMap_stalkMap_fromSpecStalk P.j, ← Category.assoc, ← Spec.map_comp,
      IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  let h := algebraMap (Y.presheaf.stalk (P.j w)) Y.functionField
  have he : (h.comp e.inv.hom).comp loc = P.ρ := by
    apply specMap_injective
    apply (cancel_mono P.j).mp
    rw [← specMap_comp, ← specMap_comp, P.generic, Category.assoc, Category.assoc]
    change specMap h ≫ Spec.map e.inv ≫ specMap loc ≫ P.j = _
    rw [hl, specMap_stalkToField]
  exact RingHom.congr_fun he b
variable [IsLocallyNoetherian Y]
lemma AffinePencil.ord_of_notMem (w : PrimeSpectrum P.A) (b : P.A) (hb : b ∉ w.asIdeal) :
    Y.ord (P.ρ b) (P.j w) = 0 := by
  rw [← P.generic_via_stalk w b]
  apply Scheme.ord_algebraMap_eq_zero_of_isUnit
  apply IsUnit.map (stalkLocalizationIso P.j w).inv.hom
  exact IsLocalization.map_units (M := w.asIdeal.primeCompl) (Localization.AtPrime w.asIdeal) ⟨b, hb⟩
private lemma ord_via_dvr {y : Y} {L : Type u} [CommRing L] [IsDomain L]
    [IsDiscreteValuationRing L] (e : L ≃+* Y.presheaf.stalk y) (b : L) (hb : b ≠ 0) :
    Y.ord (algebraMap (Y.presheaf.stalk y) Y.functionField (e b)) y =
      (Ring.ord L b).toNat := by
  have := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible L
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hπ
  rw [Ring.ord_eq_addVal, IsDiscreteValuationRing.addVal_def b u hπ n hu, ENat.toNat_natCast]
  apply Scheme.ord_algebraMap_eq_of_eq_unit_mul_pow (e b) (Units.map e.toMonoidHom u)
    ((MulEquiv.irreducible_iff (f := e.toMulEquiv)).mpr hπ)
  simp [hu]
lemma AffinePencil.ord_at_fiber (c : k) (hnφ : φ (X - C c) ≠ 0) (z : P.A →+* k)
    (hz : z.comp (algebraMap k[X] P.A) = evalRingHom c) :
    Y.ord (φ (X - C c)) (P.j (specMap z (IsLocalRing.closedPoint k))) =
      (RingHom.ker z).ramificationIdx k[X] := by
  let w := specMap z (IsLocalRing.closedPoint k)
  let b := algebraMap k[X] P.A (X - C c)
  have hw : w.asIdeal = RingHom.ker z := specMap_closedPoint z
  have hb : b ≠ 0 := fun h => hnφ (by rw [← P.coord, RingHom.comp_apply]; exact (congrArg P.ρ h).trans (map_zero _))
  have hbp : b ∈ w.asIdeal := by
    rw [hw, RingHom.mem_ker]
    change (z.comp (algebraMap k[X] P.A)) _ = 0
    rw [hz]
    simp
  have hn : w.asIdeal ≠ ⊥ := fun he => hb (by simpa [he] using hbp)
  let L := Localization.AtPrime w.asIdeal
  have : IsDiscreteValuationRing L := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    P.A hn L
  have : w.asIdeal.LiesOver (RingHom.ker (evalRingHom c)) := ⟨by rw [hw, ← hz]; rfl⟩
  have hinj := IsLocalization.injective L w.asIdeal.primeCompl_le_nonZeroDivisors
  have ht := ord_via_dvr (stalkLocalizationIso P.j w).commRingCatIsoToRingEquiv.symm
    (algebraMap P.A L b) ((map_ne_zero_iff (algebraMap P.A L) hinj).mpr hb)
  rw [← hw, Ideal.ramificationIdx_eq (RingHom.ker (evalRingHom c)), ker_evalRingHom,
    Ideal.map_span, Set.image_singleton, IsScalarTower.algebraMap_apply k[X] P.A L]
  rw [← RingHom.congr_fun P.coord (X - C c), RingHom.comp_apply, ← P.generic_via_stalk w]
  exact ht
private lemma eq_eval_of_root (e : k[X] →+* k) (hc : e.comp C = RingHom.id k)
    (c : k) (hr : e (X - C c) = 0) : e = evalRingHom c := by
  apply Polynomial.ringHom_ext'
  · exact hc.trans (RingHom.ext fun _ => eval_C.symm)
  · have h : e X = e (C c) := sub_eq_zero.mp ((e.map_sub X (C c)).symm.trans hr)
    exact h.trans ((RingHom.congr_fun hc c).trans eval_X.symm)
/-- The order of a finite fiber at an arbitrary rational point of the chart
counts the sheets specializing to its residue character. -/
lemma AffinePencil.ord_eq_card {I : Type*} [Fintype I] (c : k) (hnφ : φ (X - C c) ≠ 0)
    (σ : I → P.A →+* k) (hσ : ∀ i, (σ i).comp (algebraMap k[X] P.A) = evalRingHom c)
    (hcard : ∀ z : P.A →+* k, z.comp (algebraMap k[X] P.A) = evalRingHom c →
      Nat.card {i // σ i = z} = (RingHom.ker z).ramificationIdx k[X])
    (z : P.A →+* k) (hC : (z.comp (algebraMap k[X] P.A)).comp C = RingHom.id k) :
    Y.ord (φ (X - C c)) (P.j (specMap z (IsLocalRing.closedPoint k))) =
      (Nat.card {i // σ i = z} : ℤ) := by
  classical
  by_cases he : z.comp (algebraMap k[X] P.A) = evalRingHom c
  · rw [P.ord_at_fiber c hnφ z he, hcard z he]
  have : IsEmpty {i // σ i = z} := ⟨fun i => he (i.2 ▸ hσ i.1)⟩
  rw [Nat.card_of_isEmpty, Nat.cast_zero]
  rw [← RingHom.congr_fun P.coord (X - C c), RingHom.comp_apply]
  apply P.ord_of_notMem
  rw [specMap_closedPoint, RingHom.mem_ker]
  change (z.comp (algebraMap k[X] P.A)) (X - C c) ≠ 0
  exact fun h => he (eq_eval_of_root _ hC c h)
/-- Outside the affine chart the pencil has a pole, and subtracting one
preserves its order. -/
lemma AffinePencil.ord_eq_outside [PerfectField k] [SmoothOfRelativeDimension 1 s]
    (hc : φ.comp C = stalkScalars s (genericPoint Y)) (y : Y) (hy : y ∉ Set.range P.j)
    (ht : φ X ≠ 0) (ht' : φ X - 1 ≠ 0) :
    Y.ord (φ X) y = Y.ord (φ X - 1) y := by
  have hnr : ¬ ∃ b, algebraMap (Y.presheaf.stalk y) Y.functionField b = φ X :=
    fun ⟨b, hb⟩ => hy (P.mem_of_regular hc y b hb)
  have hnf : ¬ IsField (Y.presheaf.stalk y) :=
    fun hf => hnr (IsFractionRing.surjective_iff_isField.mpr hf _)
  have hv := Submission.Lib.SmoothCurveExtension.valuationRing_stalk_of_smooth_curve s y
  have : IsDiscreteValuationRing (Y.presheaf.stalk y) :=
    ((IsDiscreteValuationRing.TFAE _ hnf).out 2 1).mp hv
  have hn := mt (Scheme.exists_algebraMap_eq_iff_ord_nonneg (φ X) (x := y)).mpr hnr
  have h₁ := Scheme.ord_add (x := y) (f := φ X) (g := -1) (by simpa [sub_eq_add_neg] using ht')
  have h₂ := Scheme.ord_add (x := y) (f := φ X - 1) (g := 1) (by simpa using ht)
  simp only [sub_add_cancel, Scheme.ord_neg, Scheme.ord_one, Pi.zero_apply,
    ← sub_eq_add_neg] at h₁ h₂
  omega
end
end Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
