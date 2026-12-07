import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.CyclotomicAction
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open AlgebraicGeometry CategoryTheory Limits MonObj
universe u
noncomputable section
abbrev test (R D : Type u) [CommRing R] [CommRing D] [Algebra R D] : Over (Spec (.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R D)))
variable {R C D E : Type u} [CommRing R] [CommRing C] [Algebra R C]
  [CommRing D] [Algebra R D] [CommRing E] [Algebra R E]
/-- Contravariance of affine test schemes. -/
def testMap (f : D →ₐ[R] E) : test R E ⟶ test R D :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext f.commutes)))
theorem testMap_comp (f : D →ₐ[R] E) (g : C →ₐ[R] D) :
    testMap (f.comp g) = testMap f ≫ testMap g :=
  Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom g.toRingHom) (CommRingCat.ofHom f.toRingHom))
private theorem testMap_bijective :
    Function.Bijective (testMap (R := R) (D := D) (E := E)) := by
  constructor
  · intro f g h
    apply AlgHom.toRingHom_injective
    exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp (congrArg Over.Hom.left h))
  · intro f
    let φ : CommRingCat.of D ⟶ CommRingCat.of E := Spec.preimage f.left
    have eq : CommRingCat.ofHom (algebraMap R D) ≫ φ = CommRingCat.ofHom (algebraMap R E) := by
      apply Spec.map_inj.mp
      rw [Spec.map_comp, Spec.map_preimage]
      exact Over.w f
    let e : D →ₐ[R] E := ⟨φ.hom, fun r ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) r⟩
    exact ⟨e, Over.OverMorphism.ext (Spec.map_preimage f.left)⟩
variable {X Y : Over (Spec (.of R))} (h : X ⟶ Y) (b : Over.mk (𝟙 (Spec (.of R))) ⟶ Y)
/-- Evaluation of a section on a test algebra. -/
def sectionAt (D : Type u) [CommRing D] [Algebra R D] : test R D ⟶ Y :=
  Over.homMk (test R D).hom ≫ b
theorem map_sectionAt (f : D →ₐ[R] E) : testMap f ≫ sectionAt b D = sectionAt b E :=
  Over.OverMorphism.ext (by change (testMap f).left ≫ (test R D).hom ≫ b.left = _
                            rw [← Category.assoc, Over.w]; rfl)
abbrev fiberPoints (D : Type u) [CommRing D] [Algebra R D] :=
  { x : test R D ⟶ X // x ≫ h = sectionAt b D }
def fiberPoints.map (f : D →ₐ[R] E) (x : fiberPoints h b D) : fiberPoints h b E :=
  ⟨testMap f ≫ x.val, by rw [Category.assoc, x.prop, map_sectionAt]⟩
/-- An affine presentation of the actual scheme-theoretic fiber. -/
structure FiberPresentation where
  ring : CommAlgCat.{u} R
  point : test R ring ⟶ X
  square : IsPullback point.left (test R ring).hom h.left b.left
  flat : Module.FaithfullyFlat R ring
theorem exists_fiberPresentation [IsAffineHom h.left] [Flat h.left] [Surjective h.left] :
    Nonempty (FiberPresentation h b) := by
  let F := pullback h.left b.left
  have : IsAffine (Over.mk (𝟙 (Spec (.of R)))).left := inferInstanceAs (IsAffine (Spec (.of R)))
  have : IsAffine F := inferInstanceAs (IsAffine (pullback h.left b.left))
  let j := F.isoSpec.inv
  let q := pullback.snd h.left b.left
  let f := Spec.preimage (j ≫ q)
  let := f.hom.toAlgebra
  let C := CommAlgCat.of R Γ(F, ⊤)
  have hq : (test R C).hom = j ≫ q := Spec.map_preimage _
  let x := j ≫ pullback.fst h.left b.left
  have sq : x ≫ h.left = (test R C).hom ≫ b.left := by
    rw [hq, Category.assoc]
    exact (Category.assoc _ _ _).trans (congrArg (j ≫ ·) pullback.condition)
  let pt : test R C ⟶ X := Over.homMk x (by
    change x ≫ X.hom = _
    rw [← Over.w h, ← Category.assoc, sq, Category.assoc, Over.w]
    exact Category.comp_id _)
  refine ⟨⟨C, pt, IsPullback.of_iso_pullback ⟨sq⟩ F.isoSpec.symm rfl hq.symm, ?_⟩⟩
  apply RingHom.faithfullyFlat_algebraMap_iff.mp
  apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R C))).mp
  change Flat (test R C).hom ∧ Surjective (test R C).hom
  rw [hq]
  dsimp only [j, q]
  exact ⟨inferInstance, inferInstance⟩
namespace FiberPresentation
variable {h b} (P : FiberPresentation h b)
private def pointOf (f : P.ring →ₐ[R] D) : fiberPoints h b D :=
  ⟨testMap f ≫ P.point, Over.OverMorphism.ext (by
    change ((testMap f).left ≫ P.point.left) ≫ h.left = _
    rw [Category.assoc, P.square.w, ← Category.assoc, Over.w]
    rfl)⟩
/-- The affine points of the presentation are exactly the lifts of the section. -/
def pointsEquiv (D : Type u) [CommRing D] [Algebra R D] :
    (P.ring →ₐ[R] D) ≃ fiberPoints h b D :=
  Equiv.ofBijective P.pointOf (by
    constructor
    · intro f g e
      apply testMap_bijective.injective
      apply Over.OverMorphism.ext
      exact P.square.hom_ext (congrArg (fun z : fiberPoints h b D ↦ z.val.left) e)
        ((Over.w (testMap f)).trans (Over.w (testMap g)).symm)
    · intro x
      let l := P.square.lift x.val.left (test R D).hom (congrArg Over.Hom.left x.prop)
      let m : test R D ⟶ test R P.ring := Over.homMk l (P.square.lift_snd ..)
      obtain ⟨f, hf⟩ := testMap_bijective.surjective m
      refine ⟨f, Subtype.ext (Over.OverMorphism.ext ?_)⟩
      change (testMap f).left ≫ P.point.left = _
      rw [hf]
      exact P.square.lift_fst ..)
theorem pointsEquiv_natural (f : D →ₐ[R] E) (x : P.ring →ₐ[R] D) :
    P.pointsEquiv E (f.comp x) = fiberPoints.map h b f (P.pointsEquiv D x) := by
  apply Subtype.ext
  change testMap (f.comp x) ≫ P.point = testMap f ≫ testMap x ≫ P.point
  rw [testMap_comp, Category.assoc]
end FiberPresentation
variable [GrpObj X] [GrpObj Y] [IsMonHom h]
variable {n : ℕ}
abbrev testGroupMap (D : Type u) [CommRing D] [Algebra R D] :=
  IsMonHom.monoidHom h (test R D)
/-- A cyclotomic integral kernel, expressed on affine test rings, including
rings of residue characteristic dividing n. -/
structure CyclotomicKernel (n : ℕ) where
  root (D : Type u) [CommRing D] [Algebra R D] :
    rootsOfUnity n D ≃* (testGroupMap h D).ker
  natural {D E : Type u} [CommRing D] [Algebra R D] [CommRing E] [Algebra R E]
    (f : D →ₐ[R] E) (t : rootsOfUnity n D) :
    testMap f ≫ (root D t).val = (root E (restrictRootsOfUnity f n t)).val
namespace CyclotomicKernel
variable {h b} (κ : CyclotomicKernel h n)
/-- Translation of an isogeny lift by an integral kernel point. -/
def translate (x : fiberPoints h b D) (t : rootsOfUnity n D) : fiberPoints h b D :=
  ⟨x.val * (κ.root D t).val, by
    change testGroupMap h D (x.val * _) = _
    rw [map_mul, MonoidHom.mem_ker.mp (κ.root D t).prop, _root_.mul_one]
    exact x.prop⟩
private theorem translate_mul (x : fiberPoints h b D) (s t : rootsOfUnity n D) :
    κ.translate (κ.translate x s) t = κ.translate x (s*t) := by
  apply Subtype.ext
  change (_ * _) * _ = _ * ((κ.root D (s*t)).val)
  rw [map_mul, Subgroup.coe_mul, _root_.mul_assoc]
private theorem translate_natural (f : D →ₐ[R] E) (x : fiberPoints h b D) (t : rootsOfUnity n D) :
    fiberPoints.map h b f (κ.translate x t) =
      κ.translate (fiberPoints.map h b f x) (restrictRootsOfUnity f n t) := by
  apply Subtype.ext
  change testMap f ≫ (_ * _) = (testMap f ≫ x.val) * _
  rw [MonObj.comp_mul, κ.natural]
theorem simply_transitive (x y : fiberPoints h b D) :
    ∃! t : rootsOfUnity n D, κ.translate x t = y := by
  let k : (testGroupMap h D).ker := ⟨x.val⁻¹ * y.val, by
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    change (x.val ≫ h)⁻¹ * (y.val ≫ h) = 1
    rw [x.prop, y.prop, inv_mul_cancel]⟩
  refine ⟨(κ.root D).symm k, Subtype.ext ?_, fun t ht ↦ ?_⟩
  · change x.val * ((κ.root D) ((κ.root D).symm k)).val = y.val
    rw [MulEquiv.apply_symm_apply]
    exact mul_inv_cancel_left _ _
  · apply (κ.root D).injective
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext
    exact (eq_inv_mul_iff_mul_eq).mpr (congrArg Subtype.val ht)
private def torsor (P : FiberPresentation h b) : CyclotomicTorsor R P.ring n where
  translate x t := (P.pointsEquiv _).symm (κ.translate (P.pointsEquiv _ x) t)
  compose x s t := by simp only [Equiv.apply_symm_apply, κ.translate_mul]
  natural f x t := by
    apply (P.pointsEquiv _).injective
    simp only [P.pointsEquiv_natural, Equiv.apply_symm_apply, κ.translate_natural]
  transitive x y := by
    obtain ⟨t, ht, hut⟩ := κ.simply_transitive (P.pointsEquiv _ x) (P.pointsEquiv _ y)
    refine ⟨t, (Equiv.symm_apply_eq _).mpr ht, fun s hs ↦ hut s ?_⟩
    exact (Equiv.symm_apply_eq _).mp hs
/-- A Kummer coordinate on the isogeny fiber over an integral section:
its nth power is a fixed unit in the local ring, and translation by a
kernel point multiplies it by the corresponding root. -/
structure FiberCoordinate (b : Over.mk (𝟙 (Spec (.of R))) ⟶ Y) where
  scalar : Rˣ
  value {D : Type u} [CommRing D] [Algebra R D] : fiberPoints h b D → Dˣ
  power {D : Type u} [CommRing D] [Algebra R D] (x : fiberPoints h b D) :
    (value x)^n = Units.map (algebraMap R D).toMonoidHom scalar
  natural {D E : Type u} [CommRing D] [Algebra R D] [CommRing E] [Algebra R E]
    (f : D →ₐ[R] E) (x : fiberPoints h b D) :
    value (fiberPoints.map h b f x) = Units.map f.toMonoidHom (value x)
  eigen {D : Type u} [CommRing D] [Algebra R D] (x : fiberPoints h b D) (t : rootsOfUnity n D) :
    value (κ.translate x t) = value x * t.val
theorem exists_fiberCoordinate [NeZero n] [IsLocalRing R] [IsAffineHom h.left]
    [Flat h.left] [Surjective h.left] (b : Over.mk (𝟙 (Spec (.of R))) ⟶ Y) :
    Nonempty (κ.FiberCoordinate b) := by
  obtain ⟨P⟩ := exists_fiberPresentation h b
  have := P.flat
  obtain ⟨w, u, hp, he⟩ := (κ.torsor P).exists_eigenunit
  refine ⟨⟨u, fun x ↦ Units.map ((P.pointsEquiv _).symm x).toMonoidHom w, ?_, ?_, ?_⟩⟩
  · intro D _ _ x
    rw [← map_pow, hp]
    exact Units.ext (((P.pointsEquiv D).symm x).commutes u.val)
  · intro D E _ _ _ _ f x
    have hw : (P.pointsEquiv E).symm (fiberPoints.map h b f x) =
        f.comp ((P.pointsEquiv D).symm x) := by
      apply (P.pointsEquiv E).injective
      rw [Equiv.apply_symm_apply, P.pointsEquiv_natural, Equiv.apply_symm_apply]
    rw [hw]
    rfl
  · intro D _ _ x t
    have ht := he ((P.pointsEquiv D).symm x) t
    change ((P.pointsEquiv D).symm (κ.translate _ t)) w.val = _ at ht
    rw [Equiv.apply_symm_apply] at ht
    exact Units.ext ht
end CyclotomicKernel
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
