import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FiniteZeroScheme
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.GlobalDivisorChart
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertAbel
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory FrameSections
open Submission.Lib.FiniteProjectiveLineFiber Submission.Lib.CurvePicardDiagonal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
variable {R A B T : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing T]
variable {X : Scheme.{u}}
theorem quotient_iso_subscheme (I : X.IdealSheafData) (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (h : (I.support : Set X) ⊆ Set.range j) :
    let J := specIdeal _ (I.comap j)
    ∃ e : Spec (.of (A ⧸ J)) ≅ I.subscheme,
      e.hom ≫ I.subschemeι = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ j := by
  let J := specIdeal _ (I.comap j)
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  have hr : Set.range I.subschemeι ⊆ Set.range j := I.range_subschemeι ▸ h
  let l := IsOpenImmersion.lift j I.subschemeι hr
  have sq : IsPullback l (𝟙 _) j I.subschemeι := IsOpenImmersion.isPullback_lift_id _ _ _
  have : IsClosedImmersion l := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip inferInstance
  have he : l.ker = q.ker := by
    apply (specIdeal (.of A)).injective
    rw [← ker_comap_of_isPullback sq, I.ker_subschemeι, specIdeal_ker]
    exact Ideal.mk_ker.symm
  have : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have := IsClosedImmersion.isIso_lift l q he
  refine ⟨asIso (IsClosedImmersion.lift l q he.le),?_⟩
  change IsClosedImmersion.lift l q he.le ≫ I.subschemeι = q ≫ j
  nth_rw 1 [← IsOpenImmersion.lift_fac j I.subschemeι hr]
  rw [← Category.assoc,IsClosedImmersion.lift_fac]
variable [Algebra R A] [Algebra R B]
theorem testMap_injective : Function.Injective (testMap (R := R) (T := A) (U := B)) := by
  intro f g h
  have he := Spec.map_injective (congrArg (fun t : affineTest R B ⟶ affineTest R A => t.left) h)
  exact AlgHom.ext (fun x => congr($(he) x))
theorem testMap_comp [Algebra R T] (g : A →ₐ[R] B) (f : B →ₐ[R] T) :
    testMap (f.comp g) = testMap f ≫ testMap g :=
  Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom g.toRingHom) (CommRingCat.ofHom f.toRingHom))
theorem testMap_id (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    testMap (AlgHom.id R A) = 𝟙 (affineTest R A) := Over.OverMorphism.ext (Spec.map_id _)
theorem algEquiv_of_specIso (e : Spec (.of A) ≅ Spec (.of B))
    (h : e.hom ≫ (affineTest R B).hom = (affineTest R A).hom) : Nonempty (A ≃ₐ[R] B) := by
  let u : affineTest R A ≅ affineTest R B := Over.isoMk e h
  obtain ⟨f,hf⟩ := testMap_surjective u.inv
  obtain ⟨g,hg⟩ := testMap_surjective u.hom
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
  · apply testMap_injective
    rw [testMap_comp,hf,hg,u.inv_hom_id,testMap_id]
  · apply testMap_injective
    rw [testMap_comp,hf,hg,u.hom_inv_id,testMap_id]
theorem quotient_algEquiv (p : X ⟶ Spec (.of R)) (I : X.IdealSheafData)
    (i : Spec (.of A) ⟶ X) (j : Spec (.of B) ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : i ≫ p = (affineTest R A).hom) (hj : j ≫ p = (affineTest R B).hom)
    (hA : (I.support : Set X) ⊆ Set.range i) (hB : (I.support : Set X) ⊆ Set.range j) :
    Nonempty ((A ⧸ specIdeal _ (I.comap i)) ≃ₐ[R] (B ⧸ specIdeal _ (I.comap j))) := by
  obtain ⟨a,ha⟩ := quotient_iso_subscheme I i hA
  obtain ⟨b,hb⟩ := quotient_iso_subscheme I j hB
  have commutes {V : Type u} [CommRing V] [Algebra R V] (v : Spec (.of V) ⟶ X)
      (hv : v ≫ p = (affineTest R V).hom) {K : Ideal V} (z : Spec (.of (V ⧸ K)) ≅ I.subscheme)
      (hz : z.hom ≫ I.subschemeι = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) ≫ v) :
      z.hom ≫ I.subschemeι ≫ p = (affineTest R (V ⧸ K)).hom := by
    rw [← Category.assoc,hz,Category.assoc,hv]
    exact (Spec.map_comp (CommRingCat.ofHom (algebraMap R V)) (CommRingCat.ofHom (Ideal.Quotient.mk K))).symm
  apply algEquiv_of_specIso (a ≪≫ b.symm)
  rw [← commutes j hj b hb, ← commutes i hi a ha]
  simp
variable [Algebra R T]
variable {C : Over (Spec (.of R))} [IsProper C.hom] (W : AffineOpen C A)
    (P : PencilChart (pullback.snd C.hom (affineTest R T).hom))
    {e : Frames (C ⊗ affineTest R T).left} (s : sections e⁻¹ ⊤)
theorem AffineOpen.finite_projective_quotient
    (hP : ∀ x : (C ⊗ affineTest R T).left, x ∈ (SectionIdeal.ideal s).support → x ∈ P.U)
    (hW : ((SectionIdeal.ideal s).support : Set _) ⊆ Set.range (W.intoCurve T)) :
    Module.Finite T ((T ⊗[R] A) ⧸ W.restriction (SectionIdeal.ideal s)) ∧
    Module.Projective T ((T ⊗[R] A) ⧸ W.restriction (SectionIdeal.ideal s)) := by
  let p := pullback.snd C.hom (affineTest R T).hom
  let := openScalars p P.U
  have := W.open_intoCurve (T := T)
  have hU (x : (C ⊗ affineTest R T).left) (hx : x ∈ (SectionIdeal.ideal s).support) :
      x ∈ Set.range P.affine.fromSpec := by
    change x ∈ P.affine.fromSpec.opensRange
    rw [P.affine.opensRange_fromSpec]
    exact hP x hx
  obtain ⟨z⟩ := quotient_algEquiv p (SectionIdeal.ideal s) P.affine.fromSpec (W.intoCurve T)
    (fromSpec_over_base p P.affine) W.intoCurve_snd (fun {x} => hU x) hW
  have eqI := SectionIdeal.affine_ideal (SectionIdeal.ideal s) ⟨_,P.affine⟩
  change specIdeal Γ(pullback C.hom (affineTest R T).hom,P.U) ((SectionIdeal.ideal s).comap P.affine.fromSpec) =
    SectionIdeal.idealAt s P.U at eqI
  let Z := (Ideal.quotientEquivAlgOfEq (A := Γ(pullback C.hom (affineTest R T).hom,P.U)) T eqI.symm).trans z
  have : Module.Finite T (Γ(pullback C.hom (affineTest R T).hom,P.U) ⧸ SectionIdeal.idealAt s P.U) := SectionIdeal.finite_affine p (SectionIdeal.ideal s) ⟨_,P.affine⟩ (fun {x} => hP x)
  have := SectionIdeal.projective_zero_algebra p P s (fun {x} => hP x)
  exact ⟨Module.Finite.equiv Z.toLinearEquiv,Module.Projective.of_equiv Z.toLinearEquiv⟩
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
