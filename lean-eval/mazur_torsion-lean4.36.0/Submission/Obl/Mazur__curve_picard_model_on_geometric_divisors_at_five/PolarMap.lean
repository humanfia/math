import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.LineValues
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartPoles
import Submission.Lib.SmoothCurveExtension.CurveExtension
import Submission.Lib.SmoothCurveExtension.CurveStalk
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace PolarMap
open AlgebraicGeometry CategoryTheory
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open PencilCoordinates ChartPoles LineValues IsLocalRing
universe u
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X Y S : Scheme.{u}} [IsIntegral X]
abbrev fractionMap (x : X) := Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField))
theorem fractionMap_comp (x : X) : fractionMap x ≫ X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) :=
  X.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)
theorem fraction_partial (p : X.PartialMap Y) {x : X} (hx : x ∈ p.domain) :
    fractionMap x ≫ p.fromSpecStalkOfMem hx = p.fromFunctionField := by
  dsimp only [Scheme.PartialMap.fromFunctionField,Scheme.PartialMap.fromSpecStalkOfMem]
  rw [← Category.assoc]
  congr 1
  apply (cancel_mono p.domain.ι).mp
  simp only [Category.assoc,Scheme.Opens.fromSpecStalkOfMem_ι,fractionMap_comp]
/-- Stalkwise morphisms with a common value over the function field glue on
the whole integral source. -/
theorem of_stalks [S.IsSeparated] [Y.IsSeparated] (f : X ⟶ S) (g : Y ⟶ S) [LocallyOfFiniteType g]
    (η : Spec X.functionField ⟶ Y) (hη : η ≫ g = X.fromSpecStalk (genericPoint X) ≫ f)
    (a : ∀ x : X, Spec (X.presheaf.stalk x) ⟶ Y) (ha : ∀ x, a x ≫ g = X.fromSpecStalk x ≫ f)
    (hgen : ∀ x, fractionMap x ≫ a x = η) :
    ∃ q : X ⟶ Y, q ≫ g = f ∧ ∀ x, X.fromSpecStalk x ≫ q = a x := by
  let m := Scheme.RationalMap.ofFunctionField f g η hη
  have : m.IsOver f g := (Scheme.RationalMap.equivFunctionFieldOver f g ⟨η,hη⟩).2
  let p (x : X) := Scheme.PartialMap.ofFromSpecStalk f g (a x) (ha x)
  have hx (x : X) : x ∈ (p x).domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk f g _ _
  have hrep (x : X) : (p x).toRationalMap = m := by
    apply Scheme.RationalMap.eq_of_fromFunctionField_eq
    rw [Scheme.RationalMap.fromFunctionField_toRationalMap,
      ← fraction_partial (p x) (hx x),Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk,
      Scheme.RationalMap.fromFunctionField_ofFunctionField]
    exact hgen x
  have hd : m.domain = ⊤ := top_unique fun x _ ↦ Scheme.RationalMap.mem_domain.mpr ⟨p x,hx x,hrep x⟩
  have : IsIso m.domain.ι := by rw [hd,← X.topIso_hom]; infer_instance
  let b : m.domain.toScheme ⟶ Y := m.toPartialMap.hom
  let q := inv m.domain.ι ≫ b
  refine ⟨q,?_,fun x ↦ ?_⟩
  · apply (cancel_epi m.domain.ι).mp
    change m.domain.ι ≫ (inv m.domain.ι ≫ b) ≫ g = _
    rw [Category.assoc (inv m.domain.ι),IsIso.hom_inv_id_assoc]
    exact m.toPartialMap.over f g
  · have hle : (p x).domain ≤ m.domain := hrep x ▸ (p x).le_domain_toRationalMap
    have he : X.homOfLE hle ≫ b = (p x).hom := by
      have eq (w : X.RationalMap Y) (hw : (p x).toRationalMap = w) :
          X.homOfLE (hw ▸ (p x).le_domain_toRationalMap) ≫ w.toPartialMap.hom = (p x).hom := by
        subst w
        exact (p x).toPartialMap_toRationalMap_restrict
      exact eq m (hrep x)
    have hi : (p x).domain.ι ≫ inv m.domain.ι = X.homOfLE hle := by
      rw [← cancel_mono m.domain.ι]
      simp
    have hres : (p x).domain.ι ≫ q = (p x).hom := by
      change (p x).domain.ι ≫ inv m.domain.ι ≫ b = _
      rw [← Category.assoc,hi,he]
    rw [← (p x).domain.fromSpecStalkOfMem_ι x (hx x),Category.assoc,hres]
    exact Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk f g _ _
variable {R : Type u} [CommRing R] (f : X ⟶ Spec (.of R))
abbrev stalkScalars (x : X) : R →+* X.presheaf.stalk x := (Spec.preimage (X.fromSpecStalk x ≫ f)).hom
theorem scalars_fraction (x : X) :
    (algebraMap (X.presheaf.stalk x) X.functionField).comp (stalkScalars f x) =
      stalkScalars f (genericPoint X) := by
  apply congrArg CommRingCat.Hom.hom
  apply Spec.map_injective
  change Spec.map (Spec.preimage (X.fromSpecStalk x ≫ f) ≫ _) = Spec.map (Spec.preimage _)
  rw [Spec.map_comp,Spec.map_preimage,Spec.map_preimage,← Category.assoc]
  exact congrArg (· ≫ f) (fractionMap_comp x)
set_option backward.isDefEq.respectTransparency false in
/-- Giving the domain of poles determines both the morphism and the
set-theoretic inverse image of its finite coordinate chart. -/
theorem of_function (Z : Set X) (F : X.functionField) (h : HasPoles Z F) :
    ∃ q : X ⟶ Proj (grading R), q ≫ structureMap R = f ∧
      (∀ x : X, q x ∈ L₁ R ↔ x ∉ Z) ∧
      X.fromSpecStalk (genericPoint X) ≫ q = val₁ (stalkScalars f (genericPoint X)) F := by
  let g := structureMap R
  have := proper_structureMap R
  have : (Proj (grading R)).IsSeparated := ⟨by rw [← Limits.terminal.comp_from g]; infer_instance⟩
  let η := val₁ (stalkScalars f (genericPoint X)) F
  have hη : η ≫ g = X.fromSpecStalk (genericPoint X) ≫ f := (val₁_base ..).trans (Spec.map_preimage _)
  have localValues (x : X) : ∃ a : Spec (X.presheaf.stalk x) ⟶ Proj (grading R),
      (a ≫ g = X.fromSpecStalk x ≫ f) ∧ fractionMap x ≫ a = η ∧
      (a (closedPoint (X.presheaf.stalk x)) ∈ L₁ R ↔ x ∉ Z) := by
    by_cases hx : x ∈ Z
    · obtain ⟨b,hb,hbF⟩ := h.pole x hx
      refine ⟨val₀ (stalkScalars f x) b, (val₀_base ..).trans (Spec.map_preimage _),?_,?_⟩
      · rw [fractionMap,val₀_pull,scalars_fraction]
        exact (overlap _ F _ (by rwa [mul_comm])).symm
      · refine (val₀_mem_iff (stalkScalars f x) b (closedPoint (X.presheaf.stalk x))).trans ?_
        exact iff_of_false (not_not.mpr ((mem_maximalIdeal b).mpr hb)) (not_not.mpr hx)
    · obtain ⟨b,hb⟩ := h.regular x hx
      refine ⟨val₁ (stalkScalars f x) b, (val₁_base ..).trans (Spec.map_preimage _),?_,?_⟩
      · rw [fractionMap,val₁_pull,scalars_fraction,hb]
      · exact iff_of_true (val₁_mem (stalkScalars f x) b _) hx
  choose a ha he hm using localValues
  obtain ⟨q,hq,hst⟩ := of_stalks f g η hη a ha he
  refine ⟨q,hq,fun x ↦ ?_,?_⟩
  · rw [← hm x,← hst x]
    change q x ∈ _ ↔ q (X.fromSpecStalk x (closedPoint _)) ∈ _
    rw [Scheme.fromSpecStalk_closedPoint]
  · have eq := he (genericPoint X)
    rw [← hst,← Category.assoc,fractionMap_comp] at eq
    exact eq
end
end PolarMap
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
