import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.IntegralFiber
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.IsogenyDescent
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open AlgebraicGeometry CategoryTheory Limits MonObj GrpObj CartesianMonoidalCategory
open scoped CategoryTheory.Obj
universe u
noncomputable section
variable {S T U : Scheme.{u}} (i : T ⟶ S) (a : U ⟶ T) (c : U ⟶ S) (e : a ≫ i = c)
/-- Points of a base change are points over the composite structure morphism. -/
def projectedPoints (X : Over S) :
    (Over.mk a ⟶ (Over.pullback i).obj X) ≃ (Over.mk c ⟶ X) where
  toFun p := Over.homMk (p.left ≫ pullback.fst X.hom i) <| by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ i) (Over.w p)).trans e
  invFun p := Over.homMk (pullback.lift p.left a (p.w.trans e.symm)) (pullback.lift_snd ..)
  left_inv p := Over.OverMorphism.ext <| pullback.hom_ext (pullback.lift_fst ..)
    ((pullback.lift_snd ..).trans p.w.symm)
  right_inv p := Over.OverMorphism.ext (pullback.lift_fst ..)
/-- The projection equivalence preserves the group law on points. -/
def projectedGroup (X : Over S) [GrpObj X] :
    (Over.mk a ⟶ (Over.pullback i).obj X) ≃* (Over.mk c ⟶ X) where
  toEquiv := projectedPoints i a c e X
  map_mul' x y := by
    let F := Over.pullback i
    let E := projectedPoints i a c e X
    have prodEq : (lift x y).left ≫ (Functor.LaxMonoidal.μ F X X).left ≫ pullback.fst _ _ =
        (lift (E x) (E y)).left := by
      apply pullback.hom_ext
      · simp only [F, Category.assoc, Over.μ_pullback_left_fst_fst, Over.lift_left, limit.lift_π_assoc,
          limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app]
        rfl
      · simp only [F, Category.assoc, Over.μ_pullback_left_fst_snd, Over.lift_left, limit.lift_π_assoc,
          limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app]
        rfl
    apply Over.OverMorphism.ext
    change ((lift x y).left ≫ (Functor.LaxMonoidal.μ F X X).left ≫ (F.map μ[X]).left) ≫
      pullback.fst _ _ = (lift (E x) (E y)).left ≫ μ[X].left
    rw [← prodEq]
    simp only [Category.assoc, F, Over.pullback_map_left, limit.lift_π,
      PullbackCone.mk_pt, PullbackCone.mk_π_app]
variable {R K L : Type u} [CommRing R] [Field K] [Field L]
  [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
private theorem towerSpec : (pointDomain K L).hom ≫ (test R K).hom = (test R L).hom := by
  change (Spec.map _ ≫ 𝟙 _) ≫ Spec.map _ = Spec.map _
  rw [Category.comp_id, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R K L).symm)
abbrev generic (K : Type u) [Field K] [Algebra R K] : Over (Spec (.of R)) ⥤ Over (Spec (.of K)) :=
  Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))
def viewGeometric (X : Over (Spec (.of R))) [GrpObj X] :
    (pointDomain K L ⟶ (generic K).obj X) ≃* (test R L ⟶ X) :=
  projectedGroup (test R K).hom _ _ towerSpec X
def viewRational (X : Over (Spec (.of R))) :
    (Over.mk (𝟙 (Spec (.of K))) ⟶ (generic K).obj X) ≃ (test R K ⟶ X) :=
  projectedPoints (test R K).hom _ _ (Category.id_comp _) X
variable {X Y : Over (Spec (.of R))} [GrpObj X] [GrpObj Y]
variable (h : X ⟶ Y) [IsMonHom h]
private theorem view_post (x : pointDomain K L ⟶ (generic K).obj X) :
    viewGeometric (K := K) (L := L) Y (geometricMap ((generic K).map h) L x) =
      testGroupMap h L (viewGeometric (K := K) (L := L) X x) := by
  apply Over.OverMorphism.ext
  change (x.left ≫ ((generic K).map h).left) ≫ pullback.fst _ _ =
    (x.left ≫ pullback.fst _ _) ≫ h.left
  simp [generic]
private theorem view_conj (g : Gal(L/K)) (x : pointDomain K L ⟶ (generic K).obj X) :
    viewGeometric (K := K) (L := L) X (conj g x) = testMap (g.toAlgHom.restrictScalars R) ≫ viewGeometric (K := K) (L := L) X x :=
  Over.OverMorphism.ext (Category.assoc ..)
def viewKernel : (geometricMap ((generic K).map h) L).ker ≃* (testGroupMap h L).ker where
  toFun k := ⟨viewGeometric (K := K) (L := L) X k.val, by
    rw [MonoidHom.mem_ker, ← view_post h k.val, MonoidHom.mem_ker.mp k.prop, map_one]⟩
  invFun k := ⟨(viewGeometric (K := K) (L := L) X).symm k.val, by
    rw [MonoidHom.mem_ker]
    apply (viewGeometric (K := K) (L := L) Y).injective
    rw [view_post (K := K) (L := L) h, MulEquiv.apply_symm_apply,
      MonoidHom.mem_ker.mp k.prop, map_one]⟩
  left_inv k := Subtype.ext ((viewGeometric (K := K) (L := L) X).symm_apply_apply k.val)
  right_inv k := Subtype.ext ((viewGeometric (K := K) (L := L) X).apply_symm_apply k.val)
  map_mul' x y := Subtype.ext (map_mul (viewGeometric (K := K) (L := L) X) x.val y.val)
variable {h} {n : ℕ} (κ : CyclotomicKernel h n)
def CyclotomicKernel.genericCharacter :
    (geometricMap ((generic K).map h) L).ker ≃* rootsOfUnity n L :=
  (viewKernel h).trans (κ.root L).symm
private theorem view_extend (b : Over.mk (𝟙 (Spec (.of K))) ⟶ (generic K).obj Y) :
    viewGeometric (K := K) (L := L) Y (extend L b) =
      testMap (IsScalarTower.toAlgHom R K L) ≫ viewRational Y b :=
  Over.OverMorphism.ext (Category.assoc ..)
omit [GrpObj Y] in
theorem integral_section [IsDomain R] [ValuationRing R] [IsFractionRing R K]
    [IsProper Y.hom] (y : test R K ⟶ Y) :
    ∃ b : Over.mk (𝟙 (Spec (.of R))) ⟶ Y, sectionAt b K = y := by
  let sq : ValuativeCommSq Y.hom := {
    R := R, K := K, i₁ := y.left, i₂ := 𝟙 (Spec (.of R))
    commSq := ⟨y.w.trans (Category.comp_id _).symm⟩ }
  have ex : ValuativeCriterion.Existence Y.hom := by
    have hp : IsProper Y.hom := inferInstance
    rw [IsProper.eq_valuativeCriterion] at hp
    exact (ValuativeCriterion.iff.mp hp.1.1.1).1
  have := ex sq
  exact ⟨Over.homMk sq.commSq.lift sq.commSq.fac_right, Over.OverMorphism.ext sq.commSq.fac_left⟩
variable [IsCommMonObj X] [IsCommMonObj Y]
theorem CyclotomicKernel.represents_unit [NeZero n] [IsDomain R] [ValuationRing R]
    [IsFractionRing R K] [IsProper Y.hom] [IsAffineHom h.left] [Flat h.left]
    [Surjective h.left] [LocallyOfFiniteType h.left] [IsAlgClosed L]
    (b : Over.mk (𝟙 (Spec (.of K))) ⟶ (generic K).obj Y) :
    ∃ u : Rˣ, Represents ((generic K).map h) (κ.genericCharacter (K := K) (L := L)) b
      (Units.map (algebraMap R K).toMonoidHom u) := by
  obtain ⟨b₀, hb₀⟩ := integral_section (viewRational Y b)
  obtain ⟨V⟩ := κ.exists_fiberCoordinate b₀
  obtain ⟨z, hz⟩ := Submission.Lib.AbelianTorsionPoints.lift_geometric_points_of_surjective h
    (test R L).hom (sectionAt b₀ L)
  let p : fiberPoints h b₀ L := ⟨z, hz⟩
  let E := viewGeometric (K := K) (L := L) X
  let x := E.symm p.val
  have hx : E x = p.val := E.apply_symm_apply _
  have eq : geometricMap ((generic K).map h) L x = extend L b := by
    apply (viewGeometric (K := K) (L := L) Y).injective
    rw [view_post, view_extend, ← hb₀, map_sectionAt, show viewGeometric X x = _ from hx]
    exact hz
  refine ⟨V.scalar, x, eq, V.value p, ?_, fun g ↦ ?_⟩
  · rw [V.power]
    exact Units.ext (IsScalarTower.algebraMap_apply R K L V.scalar.val)
  · let φ := g.toAlgHom.restrictScalars R
    let t := κ.genericCharacter (delta ((generic K).map h) eq g)
    have hr : (κ.root L t).val = E (conj g x / x) :=
      congrArg Subtype.val ((κ.root L).apply_symm_apply _)
    have ht : fiberPoints.map h b₀ φ p = κ.translate p t := by
      apply Subtype.ext
      change testMap φ ≫ p.val = p.val * (κ.root L t).val
      rw [← hx, hr, map_div]
      change testMap (g.toAlgHom.restrictScalars R) ≫ viewGeometric X x = _
      rw [← view_conj]
      simp [E]
    have hv : g • V.value p = V.value p * t.val :=
      (V.natural φ p).symm.trans ((congrArg V.value ht).trans (V.eigen p t))
    rw [hv]
    simp [t]
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
