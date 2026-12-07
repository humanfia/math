import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.GenericFiberCoordinate
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.OddAffineTorsion
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FlatPencil
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open AlgebraicGeometry CategoryTheory Limits MonObj CartesianMonoidalCategory
open scoped CategoryTheory.Obj TensorProduct
universe u
noncomputable section
variable {S : Scheme.{u}} {G H : Grp (Over S)} [IsCommMonObj H.X] (f : G ⟶ H)
private abbrev kernelGroup := equalizer f (1 : G ⟶ H)
private abbrev kernelInclusion : (kernelGroup f).X ⟶ G.X := (equalizer.ι f (1 : G ⟶ H)).hom.hom
private theorem kernel_mono : Mono (kernelInclusion f) :=
  (Grp.forget _).map_mono (equalizer.ι f (1 : G ⟶ H))
private theorem kernelSquare :
    IsPullback (kernelInclusion f) (toUnit (kernelGroup f).X) f.hom.hom η[H.X] := by
  let F := Grp.forget (Over S)
  have he : kernelInclusion f ≫ f.hom.hom = 1 := by
    have eq := congrArg (fun g : kernelGroup f ⟶ H ↦ g.hom.hom) (equalizer.condition f (1 : G ⟶ H))
    change kernelInclusion f ≫ f.hom.hom = kernelInclusion f ≫ (1 : G.X ⟶ H.X) at eq
    exact eq.trans (comp_one _)
  apply IsPullback.mk'
  · exact he
  · intro T a b hab _
    have := kernel_mono f
    exact (cancel_mono _).mp hab
  · intro T a b hab
    have h : a ≫ F.map f = a ≫ F.map (1 : G ⟶ H) := by
      change a ≫ f.hom.hom = a ≫ (1 : G.X ⟶ H.X)
      rw [comp_one]
      exact hab.trans (by rw [show b = toUnit T from toUnit_unique _ _, ← Hom.one_def])
    let L := isLimitOfHasEqualizerOfPreservesLimit F f (1 : G ⟶ H)
    exact ⟨L.lift (Fork.ofι a h), L.fac _ WalkingParallelPair.zero, toUnit_unique _ _⟩
variable {R : Type u} [CommRing R] {X Y : Grp (Over (Spec (.of R)))} [IsCommMonObj Y.X]
  (h : X ⟶ Y) [AlgebraicGeometry.IsFinite h.hom.hom.left] [Flat h.hom.hom.left] [Surjective h.hom.hom.left]
/-- A Hopf spectrum presenting the actual scheme-theoretic identity fiber. -/
structure HopfPresentation where
  algebra : CommHopfAlgCat R
  inclusion : ((hopfSpec (.of R)).obj (.op algebra)).X ⟶ X.X
  isMonHom : IsMonHom inclusion
  square : IsPullback inclusion.left (test R algebra).hom h.hom.hom.left
    (1 : Over.mk (𝟙 (Spec (.of R))) ⟶ Y.X).left
namespace HopfPresentation
variable {h}
def presentation (P : HopfPresentation h) : FiberPresentation h.hom.hom 1 where
  ring := CommAlgCat.of R P.algebra
  point := P.inclusion
  square := P.square
  flat := RingHom.faithfullyFlat_algebraMap_iff.mp
    ((flat_and_surjective_SpecMap_iff _).mp ⟨MorphismProperty.of_isPullback (P := @Flat) P.square inferInstance,
      MorphismProperty.of_isPullback (P := @Surjective) P.square inferInstance⟩)
/-- Evaluation in Hopf coordinates identifies convolution with multiplication in the isogeny kernel. -/
def coordinates (P : HopfPresentation h) (D : Type u) [CommRing D] [Algebra R D] :
    WithConv (P.algebra →ₐ[R] D) ≃* (testGroupMap h.hom.hom D).ker where
  toEquiv := (WithConv.equiv _).trans (kernelPoint P.presentation D)
  map_mul' x y := by
    have := P.isMonHom
    let e : WithConv (P.algebra →ₐ[R] D) ≃*
        (test R D ⟶ ((hopfSpec (.of R)).obj (.op P.algebra)).X) := Spec.mapMulEquiv
    apply Subtype.ext
    change e (x*y) ≫ P.inclusion = (e x ≫ P.inclusion) * (e y ≫ P.inclusion)
    rw [map_mul]
    exact MonObj.mul_comp (e x) (e y) P.inclusion
omit [AlgebraicGeometry.IsFinite h.hom.hom.left] in
theorem coordinates_natural (P : HopfPresentation h) {D E : Type u} [CommRing D] [CommRing E]
    [Algebra R D] [Algebra R E] (f : D →ₐ[R] E) (z : WithConv (P.algebra →ₐ[R] D)) :
    (P.coordinates E (WithConv.toConv (f.comp z.ofConv))).val = testMap f ≫ (P.coordinates D z).val :=
  kernelPoint_natural P.presentation f z.ofConv
end HopfPresentation
omit [Flat h.hom.hom.left] [Surjective h.hom.hom.left] in
theorem exists_hopfPresentation : Nonempty (HopfPresentation h) := by
  let k := kernelGroup h
  let sq := (kernelSquare h).map (Over.forget _)
  have : AlgebraicGeometry.IsFinite k.X.hom := MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsFinite) sq (inferInstance : AlgebraicGeometry.IsFinite h.hom.hom.left)
  have := isAffine_of_isAffineHom k.X.hom
  obtain ⟨C,⟨e⟩⟩ := (essImage_hopfSpec (R := .of R) (G := k)).mpr this
  let j := e.hom.hom.hom ≫ kernelInclusion h
  let i := ((Grp.forget _ ⋙ Over.forget _).mapIso e)
  refine ⟨⟨C.unop, j, ?_, ?_⟩⟩
  · dsimp only [j]
    infer_instance
  · exact sq.of_iso i.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by exact (Category.comp_id (kernelInclusion h).left).trans (i.inv_hom_id_assoc _).symm)
      (by rw [Iso.refl_hom, Category.comp_id]; exact (Over.w e.inv.hom.hom).symm)
      (by simp) (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp];
                    exact (Category.id_comp η[Y.X].left).symm)
section Generic
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K] {A B : Over (Spec (.of R))}
  {g : A ⟶ B} {b : Over.mk (𝟙 (Spec (.of R))) ⟶ B} (P : FiberPresentation g b)
set_option backward.isDefEq.respectTransparency false in
/-- Étaleness of the generic isogeny passes to its affine fiber algebra. -/
theorem FiberPresentation.generic_etale [Etale ((generic K).map g).left] :
    Algebra.Etale K (K ⊗[R] P.ring) := by
  let t : test R P.ring ⟶ Over.mk (𝟙 (Spec (.of R))) := Over.homMk (test R P.ring).hom
  have sq : IsPullback P.point t g b :=
    IsPullback.of_map_of_faithful (Over.forget _) P.square
  let F := generic (R := R) K
  have sq' := (sq.map F).map (Over.forget _)
  have : Etale (F.map t).left := MorphismProperty.of_isPullback (P := @Etale) sq' (inferInstance : Etale ((generic K).map g).left)
  have : IsIso (F.obj (Over.mk (𝟙 (Spec (.of R))))).hom :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 _) _))
  have : Etale (F.obj (test R P.ring)).hom := by
    rw [← Over.w (F.map t)]
    infer_instance
  let L := Mazur__curve_picard_model_on_geometric_divisors_at_five.FlatPencil.tensor_square R K P.ring
  let i := L.flip.isoPullback
  have e : i.hom ≫ (F.obj (test R P.ring)).hom = (test K (K ⊗[R] P.ring)).hom :=
    L.flip.isoPullback_hom_snd
  have ht : Etale (test K (K ⊗[R] P.ring)).hom := by rw [← e]; infer_instance
  exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp ht)
end Generic
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
