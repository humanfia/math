import Submission.Lib.PointedAlbanese
import Mathlib.AlgebraicGeometry.Stalk
namespace Submission.Obl.Mazur__smooth_of_generic_optimal_at_five
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
universe u
private theorem formallySmooth_of_retract {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    (f : R →+* A) (i : A →+* B) (r : B →+* A) (hir : r.comp i = RingHom.id A)
    (h : (i.comp f).FormallySmooth) : f.FormallySmooth := by
  let : Algebra R A := f.toAlgebra
  let : Algebra R B := (i.comp f).toAlgebra
  let j : A →ₐ[R] B := ⟨i, fun _ ↦ rfl⟩
  let p : B →ₐ[R] A := ⟨r, fun t ↦ DFunLike.congr_fun hir (f t)⟩
  have hjp : p.comp j = AlgHom.id R A := AlgHom.ext fun a ↦ DFunLike.congr_fun hir a
  have : Algebra.FormallySmooth R B := h
  change Algebra.FormallySmooth R A
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro C _ _ I hI g
  obtain ⟨l, hl⟩ := Algebra.FormallySmooth.comp_surjective R B I hI (g.comp p)
  exact ⟨l.comp j, by rw [← AlgHom.comp_assoc, hl, AlgHom.comp_assoc, hjp, AlgHom.comp_id]⟩
/-- A retract over the target of a smooth morphism is smooth if it is locally of
finite presentation. On stalks the infinitesimal lifting property passes to the retract. -/
theorem smooth_of_retract {X Y T : Scheme.{u}} (f : X ⟶ T) [LocallyOfFinitePresentation f]
    (i : X ⟶ Y) (r : Y ⟶ X) (hir : i ≫ r = 𝟙 X) [Smooth (r ≫ f)] : Smooth f := by
  apply f.smoothLocus_eq_top_iff.mp
  apply top_unique
  intro x _
  have e : r (i x) = x := congrArg (fun h : X ⟶ X ↦ h x) hir
  rw [← e]
  let c := X.presheaf.stalkCongr (.of_eq e)
  let j := r.stalkMap (i x)
  let p := i.stalkMap x ≫ c.inv
  have hjp : j ≫ p = 𝟙 _ := by
    dsimp [j, p]
    rw [← Category.assoc, ← Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_congr_hom _ _ hir]
    rw [Scheme.Hom.stalkMap_id]
    change (c.hom ≫ 𝟙 _) ≫ c.inv = 𝟙 _
    simp
  refine formallySmooth_of_retract (f.stalkMap _).hom j.hom p.hom
    (congrArg CommRingCat.Hom.hom hjp) ?_
  have h : i x ∈ (r ≫ f).smoothLocus := (r ≫ f).smoothLocus_eq_top.ge (Set.mem_univ _)
  rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.stalkMap_comp] at h
  exact h
/-- Translation by the value of the second coordinate, varying over the base. -/
private noncomputable def translate {S : Scheme.{u}} {G A : Over S} [GrpObj A]
    (f : G ⟶ A) : A ⊗ G ≅ A ⊗ G where
  hom := lift (fst A G * (snd A G ≫ f)) (snd A G)
  inv := lift (fst A G / (snd A G ≫ f)) (snd A G)
  hom_inv_id := by ext1 <;> simp [GrpObj.comp_div]
  inv_hom_id := by ext1 <;> simp [comp_mul]
open Limits in
private theorem smooth_whiskerRight {S : Scheme.{u}} {U A : Over S} (q : U ⟶ A)
    (G : Over S) [Smooth q.left] : Smooth (q ▷ G).left := by
  have H : IsPullback (q ▷ G).left (pullback.fst U.hom G.hom)
      (pullback.fst A.hom G.hom) q.left := by
    refine .of_right (t := (IsPullback.of_hasPullback A.hom G.hom).flip) ?_ (by simp)
    simpa using (IsPullback.of_hasPullback U.hom G.hom).flip
  exact MorphismProperty.of_isPullback H.flip inferInstance
/-- To show that a group homomorphism is smooth, it suffices to find a smooth
family mapping into the source, through the identity section, on which the
composite is smooth. -/
theorem smooth_of_identity_family {S : Scheme.{u}} {G A U : Over S} [MonObj G] [GrpObj A]
    [Smooth G.hom] (f : G ⟶ A) [IsMonHom f] [LocallyOfFinitePresentation f.left]
    (j : U ⟶ G) (e : 𝟙_ (Over S) ⟶ U) (he : e ≫ j = η[G])
    [Smooth (j ≫ f).left] : Smooth f.left := by
  let r : U ⊗ G ⟶ G := (fst U G ≫ j) * snd U G
  let i : G ⟶ U ⊗ G := lift (toUnit G ≫ e) (𝟙 G)
  have hir : i ≫ r = 𝟙 _ := by simp [i, r, comp_mul, he, one_eq_one]
  let q := j ≫ f
  let t := translate f
  have hr : r ≫ f = (q ▷ G) ≫ t.hom ≫ fst A G := by
    simp [r, q, t, translate, mul_comp, comp_mul]
  have : Smooth (q ▷ G).left := smooth_whiskerRight q G
  have : Smooth (fst A G).left := by rw [Over.fst_left]; infer_instance
  have : Smooth (r.left ≫ f.left) := by
    rw [← Over.comp_left, hr, Over.comp_left, Over.comp_left]
    infer_instance
  exact smooth_of_retract f.left i.left r.left (congrArg (fun h : G ⟶ G ↦ h.left) hir)
/-- Over a local base it is enough to test a homomorphism at the identity of the
closed fiber. Every open neighborhood of that point contains the whole identity section. -/
theorem smooth_of_formallySmooth_identity {R : CommRingCat.{u}} [IsLocalRing R]
    {G A : Over (Spec R)} [MonObj G] [GrpObj A] [Smooth G.hom]
    (f : G ⟶ A) [IsMonHom f] [LocallyOfFinitePresentation f.left]
    (h : (f.left.stalkMap (η[G].left (IsLocalRing.closedPoint R))).hom.FormallySmooth) :
    Smooth f.left := by
  let V := f.left.smoothLocus
  have hV : η[G].left ⁻¹ᵁ V = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem η[G].left h
  have hrange : Set.range η[G].left ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨s, rfl⟩
    exact hV.ge (Set.mem_univ s)
  let U : Over (Spec R) := Over.mk (V.ι ≫ G.hom)
  let j : U ⟶ G := Over.homMk V.ι rfl
  let e : 𝟙_ _ ⟶ U := Over.homMk (IsOpenImmersion.lift V.ι η[G].left hrange)
    (by simp [U, IsOpenImmersion.lift_fac_assoc])
  have : Smooth (j ≫ f).left := by
    change Smooth (V.ι ≫ f.left)
    apply (V.ι ≫ f.left).smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.2
  exact smooth_of_identity_family f j e (Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..))
end Submission.Obl.Mazur__smooth_of_generic_optimal_at_five
