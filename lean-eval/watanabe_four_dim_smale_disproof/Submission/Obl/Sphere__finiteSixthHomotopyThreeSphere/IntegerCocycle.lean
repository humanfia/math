import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CyclicCover
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CocycleFiniteType

/-! # Finite generation for integral Eilenberg–Mac Lane spaces of positive degree -/

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CocycleFiniteType

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
open CocycleFibration
noncomputable section

private def constantAt (d : SimplexCategoryᵒᵖ) (i : ℤ) : (cochainGroup ℤ 0).obj d := by
  have : Subsingleton (Fin (⦋0⦌.len+1)) := inferInstanceAs (Subsingleton (Fin 1))
  exact ⟨fun _ ↦ i, fun _ h ↦ (h (Function.injective_of_subsingleton _)).elim⟩

private lemma eval_closed (d : SimplexCategory) (c : simplexCocycles ℤ 0 d) (f : ⦋0⦌ ⟶ d) :
    c.val f = c.val (SimplexCategory.const _ d 0) := by
  let u := SimplexCategory.mkOfLe 0 (f 0) (Fin.zero_le _)
  have h₀ : SimplexCategory.δ 0 ≫ u = f := SimplexCategory.Hom.ext_zero_left _ _ rfl
  have h₁ : SimplexCategory.δ 1 ≫ u = SimplexCategory.const _ d 0 :=
    SimplexCategory.Hom.ext_zero_left _ _ rfl
  have h := c.property.2 u
  change ∑ i : Fin 2, (-1 : ℤ)^i.val • c.val (SimplexCategory.δ i ≫ u) = 0 at h
  apply sub_eq_zero.mp
  simpa [Fin.sum_univ_two, h₀, h₁, ← sub_eq_add_neg] using h

private lemma closed_iff_constant (d : SimplexCategoryᵒᵖ) (x : (cochainGroup ℤ 0).obj d) :
    (coboundary ℤ 0).app d x = 0 ↔ ∃ i, x = constantAt d i := by
  rw [coboundary_exact]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨_, Subtype.ext (funext (eval_closed d.unop c))⟩
  · rintro ⟨i,rfl⟩
    refine ⟨⟨(constantAt d i).val, (constantAt d i).property, ?_⟩, rfl⟩
    intro θ
    change ∑ j : Fin 2, (-1 : ℤ)^j.val • i = 0
    simp [Fin.sum_univ_two]

private abbrev sectionAt (d : SimplexCategoryᵒᵖ) (b : (targetGroup ℤ 1).obj d) :=
  (coboundary_surjective (A := ℤ) (k := 0) d b).choose

private def coordinates (d : SimplexCategoryᵒᵖ) :
    (target ℤ 1).obj d × ℤ ≃ (cochains ℤ 0).obj d :=
  Equiv.ofBijective (fun a ↦ sectionAt d a.1 + constantAt d a.2) (by
    have h (b : (targetGroup ℤ 1).obj d) (i : ℤ) :
        (coboundary ℤ 0).app d (sectionAt d b + constantAt d i) = b := by
      rw [map_add ((coboundary ℤ 0).app d).hom, (closed_iff_constant ..).mpr ⟨i,rfl⟩, add_zero]
      exact (coboundary_surjective d b).choose_spec
    constructor
    · rintro ⟨b,i⟩ ⟨c,j⟩ eq
      have hb := (h b i).symm.trans ((congrArg ((coboundary ℤ 0).app d) eq).trans (h c j))
      subst c
      have hij : constantAt d i = constantAt d j := add_left_cancel (a := sectionAt d b) eq
      exact Prod.ext rfl (congrArg (fun z : (cochainGroup ℤ 0).obj d ↦ z.val (SimplexCategory.const _ _ 0)) hij)
    · intro x
      change (cochainGroup ℤ 0).obj d at x
      let b := (coboundary ℤ 0).app d x
      have hx : (coboundary ℤ 0).app d (x - sectionAt d b) = 0 := by
        exact (map_sub ((coboundary ℤ 0).app d).hom x (sectionAt d b)).trans
          (sub_eq_zero.mpr (coboundary_surjective d b).choose_spec.symm)
      obtain ⟨i,hi⟩ := (closed_iff_constant ..).mp hx
      exact ⟨(b,i), by change sectionAt d b + constantAt d i = x; rw [← hi]; abel⟩)

private def shift : cochains ℤ 0 ⟶ cochains ℤ 0 where
  app d := ↾fun z ↦ (show (cochainGroup ℤ 0).obj d from z) + constantAt d 1
  naturality _ _ _ := rfl

/-- Taking the product with the integral one-cocycle space preserves finite type.
The covering adds a choice of an integral primitive and its deck map adds one. -/
theorem finiteType_prod_one (X : SSet.{0}) (hX : FiniteType X) :
    FiniteType (X ⊗ target ℤ 1) := by
  let p := X ◁ projection ℤ 0
  let t := X ◁ shift
  let c (d : SimplexCategoryᵒᵖ) : (X ⊗ target ℤ 1).obj d × ℤ ≃ (X ⊗ cochains ℤ 0).obj d :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (.refl _) (coordinates d))
  apply CyclicCover.finite_homology p t c
  · intro d b i
    apply Prod.ext
    · rfl
    change (coboundary ℤ 0).app d (sectionAt d b.2 + constantAt _ i) = b.2
    rw [map_add ((coboundary ℤ 0).app d).hom, (closed_iff_constant ..).mpr ⟨i,rfl⟩, add_zero]
    exact (coboundary_surjective d b.2).choose_spec
  · intro d b i
    apply Prod.ext
    · rfl
    change (sectionAt d b.2 + constantAt _ i) + constantAt _ 1 = sectionAt d b.2 + constantAt _ (i+1)
    rw [add_assoc]
    rfl
  · exact finiteType_prod_cochains ℤ 0 X hX

private def powerCongr {X Y : SSet.{0}} (e : X ≅ Y) (ι : Type) : power X ι ≅ power Y ι :=
  NatIso.ofComponents (fun d ↦ (Equiv.piCongrRight (fun _ ↦ (e.app d).toEquiv)).toIso) (by
    intro d f θ
    apply ConcreteCategory.hom_ext
    intro z
    funext i
    exact e.hom.naturality_apply θ (z i))

private def powerIndex (X : SSet.{0}) {ι κ : Type} (e : ι ≃ κ) : power X ι ≅ power X κ :=
  NatIso.ofComponents (fun d ↦ (Equiv.arrowCongr e (Equiv.refl (X.obj d))).toIso) (by intros; rfl)

private def powerSucc (X : SSet.{0}) (m : ℕ) : power X (Fin m) ⊗ X ≅ power X (Fin (m+1)) :=
  NatIso.ofComponents (fun d ↦ ((Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ ↦ X.obj d))).toIso) (by
    intro d e f
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    cases i using Fin.cases <;> rfl)

private def powerProd (X : SSet.{0}) (ι κ : Type) : power X (ι × κ) ≅ power (power X κ) ι :=
  NatIso.ofComponents (fun d ↦ (Equiv.curry ι κ (X.obj d)).toIso) (by intros; rfl)

theorem finiteType_integer_one_power (ι : Type) [Finite ι] :
    FiniteType (power (target ℤ 1) ι) := by
  have h (m : ℕ) : FiniteType (power (target ℤ 1) (Fin m)) := by
    induction m with
    | zero => exact finiteType_of_degreewise_finite _ (fun _ ↦ inferInstanceAs (Finite (Fin 0 → _)))
    | succ m ih => exact (finiteType_prod_one _ ih).ofIso (powerSucc _ m)
  let _ := Fintype.ofFinite ι
  exact (h _).ofIso (powerIndex _ (Fintype.equivFin ι).symm)

theorem finiteType_power_delooping (A : Type) [AddCommGroup A] (k : ℕ)
    (h : ∀ (ι : Type) [Finite ι], FiniteType (power (target A k) ι)) (ι : Type) [Finite ι] :
    FiniteType (power (target A (k+1)) ι) := by
  apply FiniteType.ofIso _ (coefficientPiIso A (k+1) ι)
  apply delooping
  intro m
  exact (h (Fin m × ι)).ofIso (powerProd _ (Fin m) ι ≪≫ powerCongr (coefficientPiIso A k ι).symm _)

/-- Every finite power of a positive-degree integral cocycle space has finitely
generated integral homology in every degree. -/
theorem finiteType_integer_power (k : ℕ) (ι : Type) [Finite ι] :
    FiniteType (power (target ℤ (k+1)) ι) := by
  induction k generalizing ι with
  | zero => exact finiteType_integer_one_power ι
  | succ k ih => exact finiteType_power_delooping ℤ (k+1) ih ι

theorem finiteType_integer (k : ℕ) : FiniteType (target ℤ (k+1)) := by
  let e : power (target ℤ (k+1)) Unit ≅ target ℤ (k+1) :=
    NatIso.ofComponents (fun d ↦ (Equiv.funUnique Unit _).toIso) (by intros; rfl)
  exact (finiteType_integer_power k Unit).ofIso e

end
end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CocycleFiniteType
