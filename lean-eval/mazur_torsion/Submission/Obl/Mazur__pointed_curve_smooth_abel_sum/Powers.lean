import Mathlib
import Submission.Lib.AbelSum
namespace Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.AbelSum
set_option backward.isDefEq.respectTransparency false
universe u
variable {S : Scheme.{u}}
noncomputable abbrev Power (X : Over S) (n : ℕ) := piObj (fun _ : Fin n => X)
noncomputable def powerZero (X : Over S) : Power X 0 ≅ 𝟙_ (Over S) where
  hom := toUnit _
  inv := Pi.lift fun i => i.elim0
  hom_inv_id := by ext i; exact i.elim0
  inv_hom_id := Subsingleton.elim _ _
noncomputable def powerSucc (X : Over S) (n : ℕ) :
    Power X (n+1) ≅ X ⊗ Power X n where
  hom := lift (Pi.π _ 0) (Pi.lift fun i : Fin n => Pi.π (fun _ : Fin (n+1) => X) i.succ)
  inv := Pi.lift (Fin.cases (fst _ _) (fun i => snd _ _ ≫ Pi.π _ i))
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  inv_hom_id := by
    ext1
    · simp
    · apply Pi.hom_ext
      intro i
      simp
theorem smooth_power (X : Over S) [Smooth X.hom] (n : ℕ) : Smooth (Power X n).hom := by
  induction n with
  | zero =>
    rw [← (powerZero X).hom.w]
    have : Smooth (𝟙_ (Over S)).hom := inferInstanceAs (Smooth (𝟙 S))
    infer_instance
  | succ n ih =>
    rw [← (powerSucc X n).hom.w, Over.tensorObj_hom]
    infer_instance
theorem proper_power (X : Over S) [IsProper X.hom] (n : ℕ) : IsProper (Power X n).hom := by
  induction n with
  | zero =>
    rw [← (powerZero X).hom.w]
    have : IsProper (𝟙_ (Over S)).hom := inferInstanceAs (IsProper (𝟙 S))
    infer_instance
  | succ n ih =>
    rw [← (powerSucc X n).hom.w, Over.tensorObj_hom]
    infer_instance
theorem geometricallyIrreducible_power (X : Over S) [Smooth X.hom] [GeometricallyIrreducible X.hom]
    (n : ℕ) : GeometricallyIrreducible (Power X n).hom := by
  induction n with
  | zero =>
    constructor
    intro K _ y Z f g h
    have : IsIso (Power X 0).hom := by
      rw [← (powerZero X).hom.w]
      have : IsIso (𝟙_ (Over S)).hom := inferInstanceAs (IsIso (𝟙 S))
      infer_instance
    have := h.isIso_snd_of_isIso
    exact g.homeomorph.irreducibleSpace_iff.mpr inferInstance
  | succ n ih =>
    have := smooth_power X n
    have h : GeometricallyIrreducible (X ⊗ Power X n).hom := by
      rw [Over.tensorObj_hom]
      exact GeometricallyIrreducible.comp _ _
    exact MorphismProperty.of_isPullback (P := @GeometricallyIrreducible)
      (.of_horiz_isIso (fst := (powerSucc X n).hom.left) (g := 𝟙 S) ⟨by rw [Category.comp_id]; exact (powerSucc X n).hom.w⟩) h
theorem comp_sumMap {X T : Over S} (J : AbelianScheme S) (b : X ⟶ J.group.X)
    {n : ℕ} (v : T ⟶ Power X n) :
    let := J.commutative
    v ≫ sumMap J b n = ∏ j, v ≫ Pi.π _ j ≫ b := by
  let := J.commutative
  let H : (Power X n ⟶ J.group.X) →* (T ⟶ J.group.X) := ((yonedaGrp.obj J.group).map v.op).hom
  exact map_prod H _ _
/-- Concatenating two tuples adds their evaluations. -/
theorem exists_sumMap_mul {X T : Over S} (J : AbelianScheme S) (b : X ⟶ J.group.X)
    {m n : ℕ} (u : T ⟶ Power X m) (v : T ⟶ Power X n) :
    ∃ w : T ⟶ Power X (m+n), w ≫ sumMap J b (m+n) = (u ≫ sumMap J b m) * (v ≫ sumMap J b n) := by
  let := J.commutative
  let w : T ⟶ Power X (m+n) := Pi.lift
    (Fin.addCases (fun j => u ≫ Pi.π _ j) (fun j => v ≫ Pi.π _ j))
  refine ⟨w, ?_⟩
  simp only [comp_sumMap, Fin.prod_univ_add]
  simp [w]
theorem base_sumMap {X : Over S} {J : AbelianScheme S} {b : X ⟶ J.group.X}
    {c : 𝟙_ _ ⟶ X} (hc : c ≫ b = η[J.group.X]) (n : ℕ) {T : Over S} :
    (Pi.lift fun _ : Fin n => toUnit T ≫ c) ≫ sumMap J b n = 1 := by
  let := J.commutative
  rw [comp_sumMap]
  simp only [Pi.lift_comp_π_assoc, Category.assoc, hc]
  exact Finset.prod_const_one
variable {K : Type u} [Field K] {X U : Over (Spec (.of K))}
end Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
