import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.UniversalEqualizer
import Submission.Lib.GroupHomExtension.Descent
import Mathlib.AlgebraicGeometry.Morphisms.Descent
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Group.Affine
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Limits Opposite UniversalEqualizer
open scoped TensorProduct
noncomputable section
universe u
namespace ScalarCover
private abbrev fnEquiv (X : Scheme.{u}) :=
  AffineSpace.toSpecMvPolyIntEquiv PUnit.{u+1} (X := X)
theorem appTop_injective_of_epi {X Y : Scheme.{u}} (p : X ⟶ Y) [Epi p] :
    Function.Injective p.appTop := by
  intro a b hab
  let x := (fnEquiv Y).symm fun _ => a
  let y := (fnEquiv Y).symm fun _ => b
  have h : p ≫ x = p ≫ y := (fnEquiv X).injective <| funext fun i => by
    change p.appTop (fnEquiv Y x i) = p.appTop (fnEquiv Y y i)
    simpa [x, y] using hab
  have h' := congrArg (fun f => fnEquiv Y f PUnit.unit) ((cancel_epi p).mp h)
  simpa [x, y] using h'
theorem exists_global_section {X U V : Scheme.{u}} (p : U ⟶ X) [EffectiveEpi p]
    {f g : V ⟶ U} (H : IsPullback f g p p) (a : Γ(U, ⊤)) (h : f.appTop a = g.appTop a) :
    ∃ s : Γ(X, ⊤), p.appTop s = a := by
  let l := (fnEquiv U).symm fun _ => a
  have hl : f ≫ l = g ≫ l := (fnEquiv V).injective <| funext fun i => by
    change f.appTop (fnEquiv U l i) = g.appTop (fnEquiv U l i)
    simpa [l] using h
  have he {W : Scheme.{u}} (i j : W ⟶ U) (e : i ≫ p = j ≫ p) : i ≫ l = j ≫ l := by
    simpa using (H.lift i j e ≫= hl)
  let s := EffectiveEpi.desc p l he
  refine ⟨fnEquiv X s PUnit.unit, ?_⟩
  change fnEquiv U (p ≫ s) _ = _
  rw [show p ≫ s = l from EffectiveEpi.fac ..]
  simp [l]
/-- An affine scheme over the base ring. -/
abbrev affine (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] : Over (Spec (.of R)) :=
  Over.mk (Spec.algebraMap R A)
abbrev specMap {R A D : Type u} [CommRing R] [CommRing A] [CommRing D]
    [Algebra R A] [Algebra R D] (f : A →ₐ[R] D) : affine R D ⟶ affine R A :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]; exact congrArg Spec.map (CommRingCat.hom_ext f.comp_algebraMap))
variable {R : Type u} [CommRing R] (X : Over (Spec (.of R)))
structure Presentation where
  A : Type u
  D : Type u
  [ringA : CommRing A]
  [ringD : CommRing D]
  [algA : Algebra R A]
  [algD : Algebra R D]
  q : affine R A ⟶ X
  f : A →ₐ[R] D
  g : A →ₐ[R] D
  square : IsPullback (specMap f) (specMap g) q q
  flat : Flat q.left
  surjective : Surjective q.left
  qc : QuasiCompact q.left
attribute [local instance] Presentation.ringA Presentation.ringD Presentation.algA Presentation.algD
  Presentation.flat Presentation.qc Presentation.surjective
variable {X}
private theorem spec_sections {A D : Type u} [CommRing A] [CommRing D]
    (f : A →+* D) (a : A) :
    (Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of A)).inv a) =
      (Scheme.ΓSpecIso (.of D)).inv (f a) :=
  congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)) a).symm
theorem Presentation.scalar_iff (H : Presentation X) :
    ScalarEqualizer H.f H.g ↔ Function.Surjective X.hom.appTop := by
  have pb := H.square.map (Over.forget _)
  have w : H.q.left ≫ X.hom = Spec.algebraMap R H.A := H.q.w
  let tr (A : Type u) [CommRing A] := (Scheme.ΓSpecIso (.of A)).inv
  have pull (r : R) : H.q.left.appTop (X.hom.appTop (tr R r)) = tr H.A (algebraMap R H.A r) := by
    change (H.q.left ≫ X.hom).appTop _ = _
    rw [w]; exact spec_sections _ _
  constructor
  · intro h s
    obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (tr H.A)).surjective (H.q.left.appTop s)
    have e : H.f a = H.g a := by
      apply (ConcreteCategory.bijective_of_isIso (tr H.D)).injective
      refine (spec_sections H.f.toRingHom a).symm.trans (Eq.trans ?_ (spec_sections H.g.toRingHom a))
      change (specMap H.f).left.appTop (tr H.A a) = (specMap H.g).left.appTop (tr H.A a)
      rw [ha]
      exact congrArg (fun t : (affine R H.D).left ⟶ X.left => t.appTop s) pb.w
    obtain ⟨r, rfl⟩ := h _ e
    exact ⟨tr R r, appTop_injective_of_epi H.q.left ((pull r).trans ha)⟩
  · intro h a ha
    obtain ⟨s, hs⟩ := exists_global_section H.q.left pb (tr H.A a)
      ((spec_sections H.f.toRingHom a).trans ((congrArg (tr H.D) ha).trans (spec_sections H.g.toRingHom a).symm))
    obtain ⟨r, hr⟩ := h s
    obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso (tr R)).surjective r
    refine ⟨b, (ConcreteCategory.bijective_of_isIso (tr H.A)).injective ?_⟩
    rw [← pull, hr, hs]
private theorem specMap_surjective (A D : CommAlgCat.{u} R)
    (l : affine R D ⟶ affine R A) : ∃ f : A →ₐ[R] D, specMap f = l := by
  let e := Spec.homEquivAlgHom (R := R) (A := A) (B := D)
  let h := e ⟨l.left, l.w⟩
  refine ⟨h, Over.OverMorphism.ext ?_⟩
  exact congrArg Subtype.val (e.symm_apply_apply ⟨l.left, l.w⟩)
set_option backward.isDefEq.respectTransparency false in
theorem exists_presentation [QuasiCompact X.hom] [IsSeparated X.hom] :
    Nonempty (Presentation X) := by
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨U, v, hv, hflat, hU⟩ := Scheme.exists_hom_isAffine_of_isZariskiLocalAtSource
    (P := @Flat) X.left
  let V := Over.mk (v ≫ X.hom)
  let w : V ⟶ X := Over.homMk v
  obtain ⟨⟨A⟩, ⟨e⟩⟩ := (essImage_algSpec (G := V)).mpr hU
  let q : affine R A ⟶ X := e.hom ≫ w
  have : Flat q.left := inferInstanceAs (Flat (e.hom.left ≫ v))
  have : Surjective q.left := inferInstanceAs (Surjective (e.hom.left ≫ v))
  have : IsAffineHom (q.left ≫ X.hom) := by
    rw [q.w]; exact inferInstanceAs (IsAffineHom (Spec.algebraMap R A))
  have := IsAffineHom.of_comp q.left X.hom
  let W := Over.mk (pullback.fst q.left q.left ≫ (affine R A).hom)
  let l : W ⟶ affine R A := Over.homMk (pullback.fst q.left q.left)
  let r : W ⟶ affine R A := Over.homMk (pullback.snd q.left q.left)
    (by
      change pullback.snd q.left q.left ≫ (affine R A).hom = pullback.fst q.left q.left ≫ (affine R A).hom
      rw [← q.w, pullback.condition_assoc])
  have pb : IsPullback l r q q :=
    IsPullback.of_map_of_faithful (Over.forget _) (IsPullback.of_hasPullback q.left q.left)
  have : IsAffineHom (pullback.fst q.left q.left) := MorphismProperty.pullback_fst _ _ ‹IsAffineHom q.left›
  have : IsAffine (affine R A).left := inferInstanceAs (IsAffine (Spec _))
  have hW : IsAffine W.left := isAffine_of_isAffineHom (pullback.fst q.left q.left)
  obtain ⟨⟨D⟩, ⟨i⟩⟩ := (essImage_algSpec (G := W)).mpr hW
  obtain ⟨f, hf⟩ := specMap_surjective A D (i.hom ≫ l)
  obtain ⟨g, hg⟩ := specMap_surjective A D (i.hom ≫ r)
  refine ⟨⟨A, D, q, f, g, ?_, inferInstance, inferInstance, inferInstance⟩⟩
  exact pb.of_iso' i (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [hf]) (by simp [hg])
    (by simp) (by simp)
theorem Presentation.flat_overlap (H : Presentation X) [Flat X.hom] : Module.Flat R H.D := by
  have : Flat (specMap H.f).left := MorphismProperty.of_isPullback
    (H.square.map (Over.forget _)).flip H.flat
  have h : Flat (Spec.algebraMap R H.D) := by
    change Flat (affine R H.D).hom
    rw [← (specMap H.f ≫ H.q).w, Over.comp_left]
    infer_instance
  exact RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp h)
variable (R) (T A : Type u) [CommRing T] [Algebra R T] [CommRing A] [Algebra R A]
def tensorIso : affine T (T ⊗[R] A) ≅ (Over.pullback (Spec.algebraMap R T)).obj (affine R A) :=
  Over.isoMk ((pullbackSpecIso R T A).symm ≪≫ pullbackSymmetry _ _) (by
    simp [affine])
variable {R A} {D : Type u} [CommRing D] [Algebra R D]
theorem tensorIso_natural (f : A →ₐ[R] D) :
    (tensorIso R T D).hom ≫ (Over.pullback (Spec.algebraMap R T)).map (specMap f) =
      specMap (baseMap T f) ≫ (tensorIso R T A).hom := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [affine, Spec.algebraMap, Over.mk_hom, Over.comp_left, Over.pullback_map_left, Category.assoc, pullback.lift_fst,
      tensorIso, Over.isoMk_hom_left, Iso.trans_hom, Iso.symm_hom, pullbackSymmetry_hom_comp_fst_assoc,
      pullbackSymmetry_hom_comp_fst, pullbackSpecIso_inv_snd_assoc, pullbackSpecIso_inv_snd,
      specMap, Over.homMk_left, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))
  · simp only [affine, Spec.algebraMap, Over.mk_hom, Over.comp_left, Over.pullback_map_left, Category.assoc, pullback.lift_snd,
      tensorIso, Over.isoMk_hom_left, Iso.trans_hom, Iso.symm_hom,
      pullbackSymmetry_hom_comp_snd, pullbackSpecIso_inv_fst, specMap, Over.homMk_left,
      ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => by simp [baseMap]))
def Presentation.baseChange (H : Presentation X) :
    Presentation ((Over.pullback (Spec.algebraMap R T)).obj X) := by
  let i := Spec.algebraMap R T
  let F := Over.pullback i
  let q := (tensorIso R T H.A).hom ≫ F.map H.q
  have pb := (Submission.Lib.GroupHomExtension.base_change_square i H.q).flip
  have : Flat (F.map H.q).left := MorphismProperty.of_isPullback pb H.flat
  have : Surjective (F.map H.q).left := MorphismProperty.of_isPullback pb H.surjective
  have : QuasiCompact (F.map H.q).left := MorphismProperty.of_isPullback pb H.qc
  refine ⟨T ⊗[R] H.A, T ⊗[R] H.D, q, baseMap T H.f, baseMap T H.g, ?_,
    inferInstanceAs (Flat ((tensorIso R T H.A).hom.left ≫ (F.map H.q).left)),
    inferInstanceAs (Surjective ((tensorIso R T H.A).hom.left ≫ (F.map H.q).left)),
    inferInstanceAs (QuasiCompact ((tensorIso R T H.A).hom.left ≫ (F.map H.q).left))⟩
  exact (H.square.map F).of_iso' (tensorIso R T H.D) (tensorIso R T H.A) (tensorIso R T H.A)
    (Iso.refl _) (tensorIso_natural T H.f) (tensorIso_natural T H.g) (by simp [q]) (by simp [q])
end ScalarCover
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
