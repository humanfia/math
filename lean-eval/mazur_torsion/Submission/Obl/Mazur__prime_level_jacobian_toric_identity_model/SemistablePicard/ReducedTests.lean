import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ScalarCover
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.ReducedTests
open AlgebraicGeometry CategoryTheory Limits
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ScalarCover
noncomputable section
universe u
theorem isIso_of_affines {X Y : Scheme.{u}} [IsReduced X] [IsReduced Y] (f : X ⟶ Y)
    (h : ∀ (U : Scheme.{u}) [IsAffine U] [IsReduced U], Function.Bijective (fun g : U ⟶ X ↦ g ≫ f)) : IsIso f := by
  have inj (U : Scheme.{u}) [IsReduced U] : Function.Injective (fun g : U ⟶ X ↦ g ≫ f) := by
    intro a b e
    apply U.affineCover.hom_ext
    intro i
    apply (h _).injective
    exact (Category.assoc ..).trans ((U.affineCover.f i ≫= e).trans (Category.assoc ..).symm)
  let V := Y.affineCover
  choose a ha using fun i ↦ (h _).surjective (V.f i)
  have compat (i j) : pullback.fst (V.f i) (V.f j) ≫ a i = pullback.snd (V.f i) (V.f j) ≫ a j := by
    have : IsReduced (pullback (V.f i) (V.f j)) := isReduced_of_isOpenImmersion (pullback.fst (V.f i) (V.f j))
    apply inj _
    exact (Category.assoc ..).trans ((pullback.fst _ _ ≫= ha i).trans
      (pullback.condition.trans ((pullback.snd _ _ ≫= (ha j).symm).trans (Category.assoc ..).symm)))
  let s := V.glueMorphisms a compat
  have hs : s ≫ f = 𝟙 _ := by
    apply V.hom_ext
    intro i
    rw [← Category.assoc,V.ι_glueMorphisms,Category.comp_id]
    exact ha i
  exact ⟨s,inj X (by change (f ≫ s) ≫ f = 𝟙 X ≫ f; rw [Category.assoc,hs,Category.comp_id,Category.id_comp]),hs⟩
variable {k : Type u} [CommRing k] {X Y : Over (Spec (.of k))} (f : X ⟶ Y)
private theorem affine_bijective
    (h : ∀ (A : Type u) [CommRing A] [Algebra k A] [_root_.IsReduced A],
      Function.Bijective (fun g : affine k A ⟶ X ↦ g ≫ f))
    (T : Over (Spec (.of k))) [IsAffine T.left] [IsReduced T.left] :
    Function.Bijective (fun g : T ⟶ X ↦ g ≫ f) := by
  obtain ⟨⟨A⟩,⟨e⟩⟩ := (essImage_algSpec (G := T)).mpr ‹IsAffine T.left›
  let E : Spec (.of A) ≅ T.left := (Over.forget _).mapIso e
  have hr : IsReduced (Spec (.of A)) := isReduced_of_isOpenImmersion E.hom
  have : _root_.IsReduced A := (affine_isReduced_iff _).mp hr
  refine ⟨fun a b eq ↦ (cancel_epi e.hom).mp ((h A).injective ?_),fun a ↦ ?_⟩
  · exact (Category.assoc ..).trans ((e.hom ≫= eq).trans (Category.assoc ..).symm)
  · obtain ⟨b,hb⟩ := (h A).surjective (e.hom ≫ a)
    exact ⟨e.inv ≫ b,(Category.assoc ..).trans ((e.inv ≫= hb).trans (e.inv_hom_id_assoc a))⟩
/-- A morphism of reduced schemes over an affine base is an isomorphism if
it is bijective on points of every reduced algebra over that base. -/
theorem isIso_of_algebras [IsReduced X.left] [IsReduced Y.left]
    (h : ∀ (A : Type u) [CommRing A] [Algebra k A] [_root_.IsReduced A],
      Function.Bijective (fun g : affine k A ⟶ X ↦ g ≫ f)) : IsIso f := by
  have : IsIso f.left := isIso_of_affines f.left fun U _ _ ↦ by
    constructor
    · intro a b eq
      change a ≫ f.left = b ≫ f.left at eq
      let T := Over.mk (a ≫ X.hom)
      have : IsAffine T.left := inferInstanceAs (IsAffine U)
      have : IsReduced T.left := inferInstanceAs (IsReduced U)
      let a' : T ⟶ X := Over.homMk a
      have hb : b ≫ X.hom = a ≫ X.hom := by
        rw [← f.w,← Category.assoc,← Category.assoc,eq]
      let b' : T ⟶ X := Over.homMk b hb
      exact congrArg Over.Hom.left ((affine_bijective f h T).injective (a₁ := a') (a₂ := b') (Over.OverMorphism.ext eq))
    · intro a
      let T := Over.mk (a ≫ Y.hom)
      have : IsAffine T.left := inferInstanceAs (IsAffine U)
      have : IsReduced T.left := inferInstanceAs (IsReduced U)
      let a' : T ⟶ Y := Over.homMk a
      obtain ⟨b,hb⟩ := (affine_bijective f h T).surjective a'
      exact ⟨b.left,congrArg Over.Hom.left hb⟩
  have : IsIso ((Over.forget _).map f) := ‹IsIso f.left›
  exact isIso_of_reflects_iso f (Over.forget _)
omit f in
theorem hom_ext [IsReduced X.left] {v w : X ⟶ Y}
    (h : ∀ (A : Type u) [CommRing A] [Algebra k A] [_root_.IsReduced A] (a : affine k A ⟶ X), a ≫ v = a ≫ w) :
    v = w := by
  apply Over.OverMorphism.ext
  apply X.left.affineCover.hom_ext
  intro i
  let j := X.left.affineCover.f i
  let W := Over.mk (j ≫ X.hom)
  let g : W ⟶ X := Over.homMk j
  have : IsAffine W.left := inferInstanceAs (IsAffine (X.left.affineCover.X i))
  have : IsReduced W.left := isReduced_of_isOpenImmersion j
  obtain ⟨⟨A⟩,⟨e⟩⟩ := (essImage_algSpec (G := W)).mpr ‹IsAffine W.left›
  let E : Spec (.of A) ≅ W.left := (Over.forget _).mapIso e
  have : _root_.IsReduced A := (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion E.hom)
  have eq : e.hom ≫ g ≫ v = e.hom ≫ g ≫ w :=
    (Category.assoc ..).symm.trans ((h A (e.hom ≫ g)).trans (Category.assoc ..))
  exact congrArg Over.Hom.left ((cancel_epi e.hom).mp eq)
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
theorem isMonHom_of_tests [MonObj X] [MonObj Y] [_root_.IsReduced k] [IsReduced (X ⊗ X).left]
    (h₁ : ∀ (A : Type u) [CommRing A] [Algebra k A] [_root_.IsReduced A], (1 : affine k A ⟶ X) ≫ f = 1)
    (h₂ : ∀ (A : Type u) [CommRing A] [Algebra k A] [_root_.IsReduced A] (a b : affine k A ⟶ X),
      (a*b) ≫ f = (a ≫ f)*(b ≫ f)) : IsMonHom f where
  one_hom := by
    have : IsReduced (𝟙_ (Over (Spec (.of k)))).left := inferInstanceAs (IsReduced (Spec (.of k)))
    apply hom_ext
    intro A _ _ _ t
    rw [← Category.assoc,toUnit_unique t (toUnit _)]
    exact h₁ A
  mul_hom := by
    apply hom_ext
    intro A _ _ _ t
    let a := t ≫ fst X X
    let b := t ≫ snd X X
    have ht : lift a b = t := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [a,b]
    have hm : lift (a ≫ f) (b ≫ f) = t ≫ (f ⊗ₘ f) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [a,b]
    have eq := h₂ A a b
    change (lift a b ≫ μ[X]) ≫ f = lift (a ≫ f) (b ≫ f) ≫ μ[Y] at eq
    simpa only [ht,hm,Category.assoc] using eq
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.ReducedTests
