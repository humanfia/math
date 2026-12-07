import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.EtaleGaloisCoordinates
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.GenericLocalDescent
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open AlgebraicGeometry CategoryTheory MonObj GrpObj
open scoped TensorProduct CategoryTheory.Obj
universe u
noncomputable section
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B] (h : A ⟶ B) [IsMonHom h]
variable {D E : Type u} [CommRing D] [CommRing E] [Algebra K D] [Algebra K E]
private def kernelMap (f : D →ₐ[K] E) : (testGroupMap h D).ker →* (testGroupMap h E).ker where
  toFun x := ⟨testMap f ≫ x.val, by
    change (testMap f ≫ x.val) ≫ h = 1
    rw [Category.assoc, show x.val ≫ h = 1 from x.prop, comp_one]⟩
  map_one' := Subtype.ext (comp_one _)
  map_mul' _ _ := Subtype.ext (MonObj.comp_mul ..)
variable {h} (H : FiberPresentation h 1)
private theorem kernelMap_point (f : D →ₐ[K] E) (x : H.ring →ₐ[K] D) :
    kernelMap h f (kernelPoint H D x) = kernelPoint H E (f.comp x) :=
  Subtype.ext (congrArg Subtype.val (H.pointsEquiv_natural f x)).symm
omit [GrpObj A] [IsMonHom h] in
private theorem kernel_etale [Etale h.left] : Algebra.Etale K H.ring := by
  have hp := MorphismProperty.of_isPullback (P := @Etale) H.square (inferInstance : Etale h.left)
  exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hp)
variable {n : ℕ} [NeZero n]
private theorem root_etale [CharZero K] : Algebra.Etale K (RootRing K n) := by
  let C := RootRing K n
  have : NeZero (Nat.card (ZMod n) : K) := ⟨by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    exact_mod_cast NeZero.ne n⟩
  have : IsArtinianRing C := IsArtinianRing.of_finite K C
  let (m : MaximalSpectrum C) : Field (C ⧸ m.asIdeal) := Ideal.Quotient.field _
  exact (Algebra.Etale.iff_exists_algEquiv_prod K C).mpr
    ⟨_, inferInstance, _, _, _, (IsArtinianRing.equivPi C).restrictScalars K, fun _ ↦ ⟨inferInstance, inferInstance⟩⟩
variable (K n) in
private def rootPoint (D : Type u) [CommRing D] [Algebra K D] :
    (RootRing K n →ₐ[K] D) ≃ rootsOfUnity n D where
  toFun f := restrictRootsOfUnity f n (universalRoot K n)
  invFun t := evaluateRoot (Algebra.ofId K D) t
  left_inv f := rootRing_ext (fun a ↦ (evaluate_coeff _ _ a).trans (f.commutes a).symm)
    (evaluate_generator ..)
  right_inv := evaluate_universalRoot _
private theorem rootPoint_natural (f : D →ₐ[K] E) (x : RootRing K n →ₐ[K] D) :
    rootPoint K n E (f.comp x) = restrictRootsOfUnity f n (rootPoint K n D x) := rfl
variable (χ : (geometricMap h L).ker ≃* rootsOfUnity n L)
private abbrev testCharacter : (testGroupMap h L).ker ≃* rootsOfUnity n L :=
  (geometricTestKernel h).symm.trans χ
omit [NeZero n] in
private theorem testCharacter_natural (hc : IsCyclotomic h χ) (g : Gal(L/K))
    (z : (testGroupMap h L).ker) :
    testCharacter χ (kernelMap h g.toAlgHom z) = restrictRootsOfUnity g.toAlgHom n (testCharacter χ z) := by
  let s := (geometricTestKernel h).symm z
  have hs : geometricTestKernel h s = z := (geometricTestKernel h).apply_symm_apply z
  have hg : geometricTestKernel h (onKernel h g s) = kernelMap h g.toAlgHom z := by
    rw [← hs]
    apply Subtype.ext
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ (Spec.map _ ≫ s.val.left) = Spec.map _ ≫ 𝟙 _ ≫ s.val.left
    rw [Category.id_comp, Category.id_comp]
    rfl
  change χ ((geometricTestKernel h).symm _) = _
  rw [← hg, MulEquiv.symm_apply_apply]
  exact Subtype.ext (hc g s)
private theorem exists_coordinate_equiv [Etale h.left] [AlgebraicGeometry.IsFinite h.left]
    [CharZero K] [IsAlgClosed L] [IsGalois K L] (hc : IsCyclotomic h χ) :
    ∃ e : RootRing K n ≃ₐ[K] H.ring, ∀ x : H.ring →ₐ[K] L,
      rootPoint K n L (x.comp e.toAlgHom) = testCharacter χ (kernelPoint H L x) := by
  have := H.finite
  have := kernel_etale H
  have := root_etale (K := K) (n := n)
  let F := ((kernelPoint H L).trans (testCharacter χ).toEquiv).trans (rootPoint K n L).symm
  have hF (x : H.ring →ₐ[K] L) : rootPoint K n L (F x) = testCharacter χ (kernelPoint H L x) :=
    (rootPoint K n L).apply_symm_apply _
  obtain ⟨e, he⟩ := EtaleCoordinates.equiv_of_equivariant F (fun g x ↦ by
    apply (rootPoint K n L).injective
    rw [hF, ← kernelMap_point, testCharacter_natural χ hc, rootPoint_natural, hF])
  exact ⟨e, fun x ↦ (congrArg (rootPoint K n L) (he x)).trans (hF x)⟩
variable (e : RootRing K n ≃ₐ[K] H.ring)
private def kernelValue (D : Type u) [CommRing D] [Algebra K D] :
    (testGroupMap h D).ker ≃ rootsOfUnity n D :=
  (kernelPoint H D).symm.trans ((Equiv.mk
    (fun x : H.ring →ₐ[K] D ↦ x.comp e.toAlgHom)
    (fun y : RootRing K n →ₐ[K] D ↦ y.comp e.symm.toAlgHom)
    (fun x ↦ AlgHom.ext fun d ↦ congrArg x (e.apply_symm_apply d))
    (fun y ↦ AlgHom.ext fun d ↦ congrArg y (e.symm_apply_apply d))).trans (rootPoint K n D))
private theorem kernelValue_natural (f : D →ₐ[K] E) (z : (testGroupMap h D).ker) :
    kernelValue H e E (kernelMap h f z) = restrictRootsOfUnity f n (kernelValue H e D z) := by
  obtain ⟨x, rfl⟩ := (kernelPoint H D).surjective z
  rw [kernelMap_point]
  change rootPoint K n E (((kernelPoint H E).symm (kernelPoint H E _)).comp _) =
    restrictRootsOfUnity f n (rootPoint K n D (((kernelPoint H D).symm (kernelPoint H D _)).comp _))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl
private theorem kernelValue_geometric
    (he : ∀ x : H.ring →ₐ[K] L,
      rootPoint K n L (x.comp e.toAlgHom) = testCharacter χ (kernelPoint H L x))
    (z : (testGroupMap h L).ker) : kernelValue H e L z = testCharacter χ z := by
  obtain ⟨x, rfl⟩ := (kernelPoint H L).surjective z
  change rootPoint K n L (((kernelPoint H L).symm (kernelPoint H L x)).comp _) = _
  rw [Equiv.symm_apply_apply, he]
private abbrev pairRing := H.ring ⊗[K] H.ring
private theorem kernelValue_mul_universal [Etale h.left] [IsAlgClosed L]
    (he : ∀ z, kernelValue H e L z = testCharacter χ z)
    (a b : (testGroupMap h (pairRing H)).ker) :
    kernelValue H e _ (a*b) = kernelValue H e _ a * kernelValue H e _ b := by
  have := kernel_etale H
  have : Algebra.Etale K (pairRing H) := Algebra.Etale.comp K H.ring _
  apply Subtype.ext
  apply Units.ext
  apply EtaleCoordinates.ext (K := K) (L := L)
  intro f
  change (restrictRootsOfUnity f n (kernelValue H e _ (a*b))).val.val =
    (restrictRootsOfUnity f n (kernelValue H e _ a * kernelValue H e _ b)).val.val
  rw [map_mul (restrictRootsOfUnity f n), ← kernelValue_natural H e f (a*b),
    ← kernelValue_natural H e f a, ← kernelValue_natural H e f b,
    map_mul (kernelMap h f), he, he, he, map_mul (testCharacter χ)]
private theorem kernelValue_mul [Etale h.left] [IsAlgClosed L]
    (he : ∀ z, kernelValue H e L z = testCharacter χ z) (x y : (testGroupMap h D).ker) :
    kernelValue H e D (x*y) = kernelValue H e D x * kernelValue H e D y := by
  let l : H.ring →ₐ[K] pairRing H := Algebra.TensorProduct.includeLeft
  let r : H.ring →ₐ[K] pairRing H := Algebra.TensorProduct.includeRight
  let a := kernelPoint H _ l
  let b := kernelPoint H _ r
  let u := (kernelPoint H D).symm x
  let v := (kernelPoint H D).symm y
  let f := Algebra.TensorProduct.lift u v (fun _ _ ↦ Commute.all ..)
  have hx : kernelMap h f a = x := (kernelMap_point H f l).trans
    ((congrArg (kernelPoint H D) (Algebra.TensorProduct.lift_comp_includeLeft ..)).trans
      ((kernelPoint H D).apply_symm_apply x))
  have hy : kernelMap h f b = y := (kernelMap_point H f r).trans
    ((congrArg (kernelPoint H D) (Algebra.TensorProduct.lift_comp_includeRight' u v (fun _ _ ↦ Commute.all ..))).trans
      ((kernelPoint H D).apply_symm_apply y))
  calc
    _ = kernelValue H e D (kernelMap h f (a*b)) := by rw [map_mul (kernelMap h f), hx, hy]
    _ = restrictRootsOfUnity f n (kernelValue H e _ a * kernelValue H e _ b) :=
      (kernelValue_natural H e f (a*b)).trans
        (congrArg (restrictRootsOfUnity f n) (kernelValue_mul_universal H χ e he a b))
    _ = _ := by rw [map_mul (restrictRootsOfUnity f n), ← kernelValue_natural H e f a,
        ← kernelValue_natural H e f b, hx, hy]
/-- Over a characteristic-zero field, a cyclotomic Galois character on the
geometric kernel of a finite étale isogeny identifies its whole kernel
group scheme with the group of nth roots of unity. -/
theorem exists_cyclotomicKernel [AlgebraicGeometry.IsFinite h.left] [Etale h.left] [Surjective h.left]
    [CharZero K] [IsAlgClosed L] [IsGalois K L] (hc : IsCyclotomic h χ) :
    ∃ κ : CyclotomicKernel h n, κ.character = χ := by
  obtain ⟨H⟩ := exists_fiberPresentation h 1
  obtain ⟨e, he⟩ := exists_coordinate_equiv H χ hc
  have hval := kernelValue_geometric H χ e he
  let ψ (D : Type u) [CommRing D] [Algebra K D] : (testGroupMap h D).ker ≃* rootsOfUnity n D :=
    { toEquiv := kernelValue H e D, map_mul' := kernelValue_mul H χ e hval }
  let κ : CyclotomicKernel h n := {
    root D _ _ := (ψ D).symm
    natural f t := by
      apply congrArg Subtype.val
        (show kernelMap h f ((ψ _).symm t) = (ψ _).symm (restrictRootsOfUnity f n t) from ?_)
      apply (ψ _).injective
      rw [MulEquiv.apply_symm_apply]
      exact (kernelValue_natural H e f _).trans
        (congrArg (restrictRootsOfUnity f n) ((ψ _).apply_symm_apply t)) }
  refine ⟨κ, MulEquiv.ext fun z ↦ ?_⟩
  exact (hval (geometricTestKernel h z)).trans
    (congrArg χ ((geometricTestKernel h).symm_apply_apply z))
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
