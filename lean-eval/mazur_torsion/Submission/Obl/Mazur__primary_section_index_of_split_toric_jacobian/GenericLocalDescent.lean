import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.GenericFiberCoordinate
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.LocalModels
import Submission.Lib.GroupHomExtension.Descent
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open AlgebraicGeometry CategoryTheory MonObj GrpObj
open scoped CategoryTheory.Obj
universe u
noncomputable section
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B] (h : A ⟶ B) [IsMonHom h]
private def testDomainIso : test K L ≅ pointDomain K L :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (Spec.map _ ≫ 𝟙 _) = _
    rw [Category.id_comp, Category.comp_id]
    rfl)
/-- The two presentations of a geometric point agree with its group law. -/
def geometricTest (A : Over (Spec (.of K))) [GrpObj A] :
    (pointDomain K L ⟶ A) ≃* (test K L ⟶ A) where
  toFun x := testDomainIso.hom ≫ x
  invFun x := testDomainIso.inv ≫ x
  left_inv x := Iso.inv_hom_id_assoc _ x
  right_inv x := Iso.hom_inv_id_assoc _ x
  map_mul' _ _ := MonObj.comp_mul ..
private theorem geometricTest_post (x : pointDomain K L ⟶ A) :
    geometricTest B (geometricMap h L x) = testGroupMap h L (geometricTest A x) :=
  (Category.assoc testDomainIso.hom x h).symm
theorem geometricTest_conj (g : Gal(L/K)) (x : pointDomain K L ⟶ A) :
    geometricTest A (conj g x) = testMap g.toAlgHom ≫ geometricTest A x := by
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ (Spec.map _ ≫ x.left) = Spec.map _ ≫ 𝟙 _ ≫ x.left
  rw [Category.id_comp, Category.id_comp]
  rfl
private theorem geometricTest_extend (b : Over.mk (𝟙 (Spec (.of K))) ⟶ B) :
    geometricTest (L := L) B (extend L b) = sectionAt b L := by
  apply Over.OverMorphism.ext
  exact Category.id_comp _
def geometricTestKernel : (geometricMap h L).ker ≃* (testGroupMap h L).ker where
  toFun k := ⟨geometricTest A k.val, by
    rw [MonoidHom.mem_ker, ← geometricTest_post, MonoidHom.mem_ker.mp k.prop, map_one]⟩
  invFun k := ⟨(geometricTest A).symm k.val, by
    rw [MonoidHom.mem_ker]
    apply (geometricTest (K := K) (L := L) B).injective
    rw [geometricTest_post, MulEquiv.apply_symm_apply, MonoidHom.mem_ker.mp k.prop, map_one]⟩
  left_inv k := Subtype.ext ((geometricTest A).symm_apply_apply k.val)
  right_inv k := Subtype.ext ((geometricTest A).apply_symm_apply k.val)
  map_mul' x y := Subtype.ext (map_mul (geometricTest A) x.val y.val)
variable {h} {n : ℕ} (κ : CyclotomicKernel h n)
/-- The geometric character of a cyclotomic group scheme over a field. -/
def CyclotomicKernel.character : (geometricMap h L).ker ≃* rootsOfUnity n L :=
  (geometricTestKernel h).trans (κ.root L).symm
variable [IsCommMonObj A] [IsCommMonObj B]
/-- An eigenfunction of the cyclotomic kernel computes the global Kummer class. -/
theorem CyclotomicKernel.FiberCoordinate.represents {b : Over.mk (𝟙 (Spec (.of K))) ⟶ B}
    (W : κ.FiberCoordinate b) [Surjective h.left] [LocallyOfFiniteType h.left] [IsAlgClosed L] :
    Represents h (κ.character (L := L)) b W.scalar := by
  obtain ⟨x, e⟩ : ∃ x : pointDomain K L ⟶ A, geometricMap h L x = extend L b :=
    Submission.Lib.AbelianTorsionPoints.lift_geometric_points_of_surjective h
      (pointDomain K L).hom (extend L b)
  let p : fiberPoints h b L := ⟨geometricTest A x,
    (geometricTest_post h x).symm.trans ((congrArg (geometricTest B) e).trans (geometricTest_extend b))⟩
  refine ⟨x, e, W.value p, W.power p, fun g ↦ ?_⟩
  let t := κ.character (delta h e g)
  have hr : (κ.root L t).val = geometricTest A (conj g x / x) :=
    congrArg Subtype.val ((κ.root L).apply_symm_apply _)
  have eq : fiberPoints.map h b g.toAlgHom p = κ.translate p t := by
    apply Subtype.ext
    change testMap g.toAlgHom ≫ geometricTest A x = geometricTest A x * (κ.root L t).val
    rw [hr, map_div, ← geometricTest_conj]
    simp
  have hv : g • W.value p = W.value p * t.val :=
    (W.natural g.toAlgHom p).symm.trans ((congrArg W.value eq).trans (W.eigen p t))
  rw [hv]
  simp [t]
variable {χ : (geometricMap h L).ker ≃* rootsOfUnity n L}
omit [IsCommMonObj A] in
/-- Changing the lift of a Kummer root scales the representative by an nth power. -/
theorem Represents.cancel_power {b : Over.mk (𝟙 (Spec (.of K))) ⟶ B}
    {a c s : Kˣ} (r : Represents h χ b a) (eq : a = s^n * c) : Represents h χ b c := by
  obtain ⟨x, e, v, hv, hg⟩ := r
  refine ⟨x, e, v / extUnit s, ?_, fun g ↦ ?_⟩
  · rw [div_pow, hv, eq, map_mul, map_pow, mul_div_cancel_left]
  · have hs : g • (extUnit s : Lˣ) = extUnit s := Units.ext (g.commutes s.val)
    rw [smul_div', hs, div_div_div_cancel_right, hg]
section
variable {V : ValuationSubring K} {X Y : Over (Spec (.of V))}
  [GrpObj X] [GrpObj Y] [IsCommMonObj X] [IsCommMonObj Y]
  (h : X ⟶ Y) [IsMonHom h] (κ : CyclotomicKernel ((generic K).map h) n)
/-- A proper target and a finite faithfully flat model suffice to force a
Kummer unit class when the kernel is cyclotomic on the generic fiber. -/
theorem represents_unit_of_generic_kernel [NeZero n] [IsProper Y.hom]
    [AlgebraicGeometry.IsFinite h.left] [Flat h.left] [Surjective h.left] [IsAlgClosed L]
    (b : Over.mk (𝟙 (Spec (.of K))) ⟶ (generic K).obj Y) :
    ∃ u : Vˣ, Represents ((generic K).map h) (κ.character (L := L)) b
      (Units.map (algebraMap V K).toMonoidHom u) := by
  obtain ⟨b₀, hb⟩ := integral_section (viewRational Y b)
  have he : genericSection K b₀ = b := (viewRational Y).symm_apply_eq.mpr hb
  obtain ⟨H⟩ := exists_fiberPresentation h 1
  obtain ⟨P⟩ := exists_fiberPresentation h b₀
  have sq := (Submission.Lib.GroupHomExtension.base_change_square (test V K).hom h).flip
  have : AlgebraicGeometry.IsFinite ((generic K).map h).left :=
    MorphismProperty.of_isPullback sq (inferInstance : AlgebraicGeometry.IsFinite h.left)
  have : Flat ((generic K).map h).left :=
    MorphismProperty.of_isPullback sq (inferInstance : Flat h.left)
  have : Surjective ((generic K).map h).left :=
    MorphismProperty.of_isPullback sq (inferInstance : Surjective h.left)
  obtain ⟨W⟩ := κ.exists_fiberCoordinate (genericSection K b₀)
  obtain ⟨s, u, hu⟩ := generic_scalar_unit_class κ H P W
  exact ⟨u, he ▸ (W.represents κ (L := L)).cancel_power hu⟩
end
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
