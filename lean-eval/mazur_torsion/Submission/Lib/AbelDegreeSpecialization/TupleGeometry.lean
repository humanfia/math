import Submission.Lib.AbelDegreeSpecialization.OrderedAbelSum
import Submission.Lib.GeometricDivisors
import Submission.Lib.GroupHomExtension
/-! Adapted from: here:o037 (x0164, commit 8f1831a).
Products over the base and base change for ordered Abel sums. -/
namespace Submission.Lib.AbelDegreeSpecialization
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors Submission.Lib.AbelSum
noncomputable section
universe u
variable {S T : Scheme.{u}} (U : Over S)
def tupleZero : tuple U 0 ≅ 𝟙_ (Over S) where
  hom := toUnit _
  inv := Pi.lift fun (i : Fin 0) ↦ i.elim0
  hom_inv_id := by apply Pi.hom_ext; intro i; exact i.elim0
  inv_hom_id := Subsingleton.elim _ _
def tupleSucc (n : ℕ) : tuple U (n+1) ≅ U ⊗ tuple U n where
  hom := lift (coordinate U 0) (Pi.lift fun i ↦ coordinate U i.succ)
  inv := Pi.lift (Fin.cases (fst _ _) (fun i ↦ snd _ _ ≫ coordinate U i))
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [coordinate]
  inv_hom_id := by
    apply hom_ext
    · simp [coordinate]
    · apply Pi.hom_ext
      intro i
      simp [coordinate]
/-- A property of structure maps stable under composition and base change
passes to ordered powers. -/
theorem tuple_property (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative]
    [P.IsStableUnderBaseChange] (hU : P U.hom) (n : ℕ) : P (tuple U n).hom := by
  induction n with
  | zero =>
    rw [← (tupleZero U).hom.w]
    apply P.comp_mem
    · exact P.of_isIso _
    · exact P.id_mem S
  | succ n ih =>
    rw [← (tupleSucc U n).hom.w, Over.tensorObj_hom]
    exact P.comp_mem _ _ (P.of_isIso _) (P.comp_mem _ _ (MorphismProperty.pullback_fst _ _ ih) hU)
theorem tuple_integral [IsIntegral S] [IsLocallyNoetherian S]
    [GeometricallyIntegral U.hom] [Smooth U.hom] (n : ℕ) : IsIntegral (tuple U n).left := by
  induction n with
  | zero => exact IsIntegral.of_isIso (X := S) (tupleZero U).inv.left
  | succ n ih =>
    have : LocallyOfFiniteType (tuple U n).hom :=
      tuple_property U (@LocallyOfFiniteType) inferInstance n
    have : IsLocallyNoetherian (tuple U n).left := LocallyOfFiniteType.isLocallyNoetherian (tuple U n).hom
    have : IsIntegral (U ⊗ tuple U n).left := inferInstanceAs (IsIntegral (pullback U.hom (tuple U n).hom))
    exact IsIntegral.of_isIso (tupleSucc U n).inv.left
variable {U}
def tupleMap {V : Over S} (j : U ⟶ V) (n : ℕ) : tuple U n ⟶ tuple V n :=
  Limits.Pi.map (f := fun _ : Fin n ↦ U) (g := fun _ ↦ V) fun _ ↦ j
private theorem tupleMap_succ {V : Over S} (j : U ⟶ V) (n : ℕ) :
    tupleMap j (n+1) ≫ (tupleSucc V n).hom = (tupleSucc U n).hom ≫ (j ⊗ₘ tupleMap j n) := by
  apply hom_ext
  · simp [tupleMap, tupleSucc, coordinate]
  · apply Pi.hom_ext
    intro i
    simp [tupleMap, tupleSucc, coordinate]
/-- Restriction to an open of the curve restricts its ordered tuples to an open. -/
theorem tupleMap_openImmersion {V : Over S} (j : U ⟶ V) [IsOpenImmersion j.left] (n : ℕ) :
    IsOpenImmersion (tupleMap j n).left := by
  induction n with
  | zero =>
    have h : tupleMap j 0 = (tupleZero U).hom ≫ (tupleZero V).inv := by
      apply Pi.hom_ext
      intro i
      exact i.elim0
    rw [h, Over.comp_left]
    infer_instance
  | succ n ih =>
    have h := (Iso.eq_comp_inv (tupleSucc V n)).2 (tupleMap_succ j n)
    have : IsOpenImmersion (j ⊗ₘ tupleMap j n).left := by
      rw [Over.tensorHom_left]
      exact MorphismProperty.pullbackMap ‹IsOpenImmersion j.left› ih j.w.symm (tupleMap j n).w.symm
    rw [h, Over.comp_left, Over.comp_left]
    infer_instance
theorem tupleMap_sum {V : Over S} {J : AbelianScheme S} (j : U ⟶ V) (a : V ⟶ J.group.X) (n : ℕ) :
    tupleMap j n ≫ sumMap J a n = sumMap J (j ≫ a) n := by
  have := J.commutative
  let m : (tuple V n ⟶ J.group.X) →* (tuple U n ⟶ J.group.X) := ((yonedaGrp.obj J.group).map (tupleMap j n).op).hom
  change m (∏ i : Fin n, coordinate V i ≫ a) = ∏ i : Fin n, coordinate U i ≫ j ≫ a
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ a) (Pi.map_π (fun _ : Fin n ↦ j) i)).trans (Category.assoc _ _ _))
/-- Base change preserves the actual ordered Abel sum defined via the group law. -/
theorem sum_baseChange (h : T ⟶ S) {J : AbelianScheme S} (a : U ⟶ J.group.X) (n : ℕ) :
    let F := Over.pullback h
    F.map (sumMap J a n) = piComparison F (fun _ : Fin n ↦ U) ≫
      sumMap (baseChange h J) (F.map a) n := by
  let F := Over.pullback h
  have := J.commutative
  let : GrpObj (F.obj J.group.X) := (baseChange h J).group.grp
  have := (baseChange h J).commutative
  let b := piComparison F (fun _ : Fin n ↦ U)
  let m : (tuple (F.obj U) n ⟶ (baseChange h J).group.X) →*
      (F.obj (tuple U n) ⟶ (baseChange h J).group.X) := ((yonedaGrp.obj (baseChange h J).group).map b.op).hom
  let q : (tuple U n ⟶ J.group.X) →* (F.obj (tuple U n) ⟶ (baseChange h J).group.X) := {
    toFun := F.map
    map_one' := F.map_one
    map_mul' := fun x y ↦ F.map_mul x y }
  change q (∏ i : Fin n, coordinate U i ≫ a) =
    m (∏ i : Fin n, coordinate (F.obj U) i ≫ F.map a)
  rw [map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change F.map (coordinate U i ≫ a) = b ≫ coordinate (F.obj U) i ≫ F.map a
  rw [Functor.map_comp]
  exact (congrArg (· ≫ F.map a) (piComparison_comp_π F (fun _ : Fin n ↦ U) i).symm).trans
    (Category.assoc _ _ _)
end
end Submission.Lib.AbelDegreeSpecialization
