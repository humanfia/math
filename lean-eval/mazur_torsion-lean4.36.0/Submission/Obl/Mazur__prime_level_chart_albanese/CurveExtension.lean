import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.ValuativeCriterion
namespace Submission.Obl.Mazur__prime_level_chart_albanese
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y S : Scheme.{u}} [IsIntegral X]
private theorem generic_comp_stalk (x : X) :
    Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
        X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) :=
  X.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)
private theorem generic_comp_partialMap (f : X.PartialMap Y) {x : X} (hx : x ∈ f.domain) :
    Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
        f.fromSpecStalkOfMem hx = f.fromFunctionField := by
  dsimp only [Scheme.PartialMap.fromFunctionField, Scheme.PartialMap.fromSpecStalkOfMem]
  rw [← Category.assoc]
  congr 1
  apply (cancel_mono f.domain.ι).mp
  simp only [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, generic_comp_stalk]
/-- A rational map to a proper scheme is defined at every valuative point
of its integral source. This includes every missing point of a normal curve. -/
theorem mem_domain_of_valuationRing (sX : X ⟶ S) (sY : Y ⟶ S) [IsProper sY]
    (f : X.PartialMap Y) [f.IsOver sX sY] (x : X) [ValuationRing (X.presheaf.stalk x)] :
    x ∈ f.toRationalMap.domain := by
  have h : UniversallyClosed sY := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  let sq : ValuativeCommSq sY :=
    { R := X.presheaf.stalk x
      commRing := (X.presheaf.stalk x).commRing
      K := X.functionField
      field := inferInstance
      algebra := stalkFunctionFieldAlgebra X x
      i₁ := f.fromFunctionField
      i₂ := X.fromSpecStalk x ≫ sX
      commSq := ⟨by
        rw [← Category.assoc, generic_comp_stalk]
        dsimp only [Scheme.PartialMap.fromFunctionField, Scheme.PartialMap.fromSpecStalkOfMem]
        rw [Category.assoc, f.over sX sY, Scheme.Opens.fromSpecStalkOfMem_ι_assoc]⟩ }
  obtain ⟨l, h₁, h₂⟩ := (h.1 sq).exists_lift
  let g := Scheme.PartialMap.ofFromSpecStalk (x := x) sX sY l h₂
  have hx := Scheme.PartialMap.mem_domain_ofFromSpecStalk (x := x) sX sY l h₂
  refine Scheme.RationalMap.mem_domain.mpr ⟨g, hx, ?_⟩
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  change g.fromFunctionField = f.fromFunctionField
  rw [← generic_comp_partialMap g hx,
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk (x := x) sX sY l h₂]
  exact h₁
/-- A map from a dense open to a proper target extends uniquely when the
complement consists of points whose local rings are valuation rings. -/
theorem extend_from_open (sX : X ⟶ S) (sY : Y ⟶ S) [S.IsSeparated] [IsProper sY]
    (U : X.Opens) (hU : Dense (U : Set X))
    (hv : ∀ x : X, x ∉ U → ValuationRing (X.presheaf.stalk x))
    (f : U.toScheme ⟶ Y) (hf : f ≫ sY = U.ι ≫ sX) :
    ∃! g : X ⟶ Y, g ≫ sY = sX ∧ U.ι ≫ g = f := by
  let p : X.PartialMap Y := ⟨U, hU, f⟩
  have : p.IsOver sX sY := ⟨hf⟩
  have : Y.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sY]; infer_instance⟩
  have hd : p.toRationalMap.domain = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    by_cases hx : x ∈ U
    · exact p.le_domain_toRationalMap hx
    · have := hv x hx
      exact mem_domain_of_valuationRing sX sY p x
  have : IsIso p.toRationalMap.domain.ι := by rw [hd, ← X.topIso_hom]; infer_instance
  let m : p.toRationalMap.domain.toScheme ⟶ Y := p.toRationalMap.toPartialMap.hom
  let g := inv p.toRationalMap.domain.ι ≫ m
  have hg : g ≫ sY = sX := by
    rw [← cancel_epi p.toRationalMap.domain.ι]
    simp only [g, Category.assoc, IsIso.hom_inv_id_assoc]
    exact p.toRationalMap.toPartialMap.over sX sY
  have hres : U.ι ≫ g = f := by
    have hi : U.ι ≫ inv p.toRationalMap.domain.ι = X.homOfLE p.le_domain_toRationalMap := by
      rw [← cancel_mono p.toRationalMap.domain.ι]
      simp [p]
    change U.ι ≫ inv p.toRationalMap.domain.ι ≫ m = f
    rw [← Category.assoc, hi]
    exact p.toPartialMap_toRationalMap_restrict
  refine ⟨g, ⟨hg, hres⟩, ?_⟩
  rintro g' ⟨hg', hres'⟩
  have := Opens.isDominant_ι hU
  exact ext_of_isDominant_of_isSeparated sY (hg'.trans hg.symm) U.ι (hres'.trans hres.symm)
/-- Restriction along a dense map into a reduced source detects morphisms
to any separated target over the base. -/
theorem restrict_injective {U C B : Over S} (i : U ⟶ C) [IsDominant i.left]
    [IsReduced C.left] [IsSeparated B.hom] :
    Function.Injective (fun g : C ⟶ B ↦ i ≫ g) := by
  intro g h e
  apply Over.OverMorphism.ext
  exact ext_of_isDominant_of_isSeparated B.hom (g.w.trans h.w.symm) i.left
    (congrArg (fun k : U ⟶ B ↦ k.left) e)
/-- Restriction along an open immersion with valuative complement is
bijective on maps to a proper scheme. -/
theorem restrict_bijective_of_valuationRing [S.IsSeparated] {U C B : Over S}
    (i : U ⟶ C) [IsOpenImmersion i.left] [IsDominant i.left] [IsIntegral C.left]
    [IsProper B.hom] (hv : ∀ x : C.left, x ∉ Set.range i.left →
      ValuationRing (C.left.presheaf.stalk x)) :
    Function.Bijective (fun g : C ⟶ B ↦ i ≫ g) := by
  refine ⟨restrict_injective i, fun f ↦ ?_⟩
  let e := i.left.isoOpensRange
  have hf : (e.inv ≫ f.left) ≫ B.hom = i.left.opensRange.ι ≫ C.hom := by
    rw [Category.assoc, f.w, ← i.w, ← Category.assoc, i.left.isoOpensRange_inv_comp]
  obtain ⟨g, ⟨hg, hr⟩, _⟩ := extend_from_open C.hom B.hom i.left.opensRange
    i.left.denseRange hv (e.inv ≫ f.left) hf
  refine ⟨Over.homMk g hg, Over.OverMorphism.ext ?_⟩
  change i.left ≫ g = f.left
  rw [← i.left.isoOpensRange_hom_ι, Category.assoc, hr]
  exact e.hom_inv_id_assoc _
end Submission.Obl.Mazur__prime_level_chart_albanese
