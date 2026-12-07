import Submission.Lib.HeckeChartTrace.Descent
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open AlgebraicGeometry CategoryTheory Submission.Lib.HeckeChartTrace
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]
noncomputable abbrev pointDomain (K L : Type u) [Field K] [Field L] [Algebra K L] :=
  geometricDomain (𝟙 (Spec (.of K))) L
/-- Galois action by precomposition on field-valued points. -/
noncomputable def conj {X : Over (Spec (CommRingCat.of K))} (g : Gal(L/K)) (x : pointDomain K L ⟶ X) :
    pointDomain K L ⟶ X := conjugation (𝟙 (Spec (CommRingCat.of K))) g ≫ x
omit [IsGalois K L] in
theorem conj_mul_gal {X : Over (Spec (CommRingCat.of K))} (g h : Gal(L/K)) (x : pointDomain K L ⟶ X) :
    conj (g*h) x = conj g (conj h x) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ x.left = Spec.map _ ≫ Spec.map _ ≫ x.left
  rw [← Spec.map_comp_assoc]
  rfl
/-- Galois conjugates of a point on a scheme locally of finite type depend
only on restriction to a finite Galois subextension. -/
theorem exists_finite_restriction {X : Over (Spec (CommRingCat.of K))} [LocallyOfFiniteType X.hom]
    (x : pointDomain K L ⟶ X) :
    ∃ E : FiniteGaloisIntermediateField K L, ∀ g h : Gal(L/K),
      AlgEquiv.restrictNormalHom E g = AlgEquiv.restrictNormalHom E h → conj g x = conj h x := by
  classical
  let pt := IsLocalRing.closedPoint L
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x.left pt) (U := ⊤) (by simp)
  let j := hU.fromSpec
  have hr : Set.range x.left ⊆ Set.range j := by
    rw [hU.range_fromSpec]
    rintro _ ⟨s, rfl⟩
    exact (Subsingleton.elim (α := PrimeSpectrum L) s pt) ▸ hx
  let l := IsOpenImmersion.lift j x.left hr
  let R := Γ(X.left,U)
  let t := Spec.preimage (j ≫ X.hom)
  let v := Spec.preimage l
  let := t.hom.toAlgebra
  have hft : t.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), Spec.map_preimage]
    infer_instance
  have : Algebra.FiniteType K R := hft
  have vj : Spec.map v ≫ j = x.left := by rw [Spec.map_preimage]; exact IsOpenImmersion.lift_fac _ _ _
  have hv : t ≫ v = CommRingCat.ofHom (algebraMap K L) := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp, show Spec.map t = j ≫ X.hom from Spec.map_preimage _, ← Category.assoc, vj, Over.w]
    exact Category.comp_id _
  let w : R →ₐ[K] L := ⟨v.hom, fun k ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hv) k⟩
  obtain ⟨b, hb⟩ := (inferInstance : Algebra.FiniteType K R).out
  let T := w '' (b : Set R)
  have : Finite T := (b.finite_toSet.image w).to_subtype
  let E := FiniteGaloisIntermediateField.adjoin K T
  refine ⟨E, fun g h e ↦ ?_⟩
  have eqv : g.toAlgHom.comp w = h.toAlgHom.comp w := by
    apply AlgHom.ext_of_adjoin_eq_top hb
    intro a ha
    let u : E := ⟨w a, FiniteGaloisIntermediateField.subset_adjoin K T ⟨a, ha, rfl⟩⟩
    exact (AlgEquiv.restrictNormalHom_apply E.1 g u).symm.trans
      ((congrArg Subtype.val (DFunLike.congr_fun e u)).trans (AlgEquiv.restrictNormalHom_apply E.1 h u))
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom g.toRingHom) ≫ x.left = Spec.map (CommRingCat.ofHom h.toRingHom) ≫ x.left
  rw [← vj, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  exact congrArg (fun φ ↦ Spec.map φ ≫ j) (CommRingCat.hom_ext (congrArg AlgHom.toRingHom eqv))
variable (L) in
/-- Extension of a rational point to the Galois field. -/
noncomputable def extend {X : Over (Spec (CommRingCat.of K))} (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ X) : pointDomain K L ⟶ X :=
  extensionMap (𝟙 (Spec (CommRingCat.of K))) L ≫ x
omit [IsGalois K L] in
theorem conj_extend {X : Over (Spec (CommRingCat.of K))} (g : Gal(L/K)) (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ X) :
    conj g (extend L x) = extend L x := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map _ ≫ _ = _
  rw [← Spec.map_comp_assoc]
  exact congrArg (fun φ ↦ Spec.map φ ≫ x.left) (CommRingCat.hom_ext (RingHom.ext g.commutes))
variable (L) in
omit [IsGalois K L] in
theorem extend_injective {X : Over (Spec (CommRingCat.of K))} :
    Function.Injective (extend L (X := X)) := by
  have : Epi (Spec.map (CommRingCat.ofHom (algebraMap K L))) := Flat.epi_of_flat_of_surjective _
  intro x y h
  exact Over.OverMorphism.ext ((cancel_epi (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mp
    (congrArg Over.Hom.left h))
/-- The fixed geometric points are precisely the extensions of rational points. -/
theorem exists_of_fixed {X : Over (Spec (CommRingCat.of K))} (x : pointDomain K L ⟶ X)
    (hx : ∀ g : Gal(L/K), conj g x = x) :
    ∃ y : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ X, extend L y = x := by
  obtain ⟨y, hy⟩ := exists_point_of_galois_invariant x.left (fun g ↦ congrArg Over.Hom.left (hx g))
  have : Epi (Spec.map (CommRingCat.ofHom (algebraMap K L))) := Flat.epi_of_flat_of_surjective _
  refine ⟨Over.homMk y ?_, Over.OverMorphism.ext hy⟩
  apply (cancel_epi (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mp
  rw [← Category.assoc, hy, Over.w]
  rfl
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
