import Submission.Obl.hs304_diagonal_additive_nerve_linearization.Coordinates

set_option linter.unusedVariables false

namespace Submission.Obl.hs304_diagonal_additive_nerve_linearization

open CategoryTheory Opposite

/-- The native categorical nerve of the additive group of a rational module. -/
abbrev additiveNerve : ModuleCat.{0} ℚ ⥤ SSet.{0} :=
  forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0} ⋙
    AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat.{0} GrpCat.{0} ⋙
      forget₂ GrpCat.{0} MonCat.{0} ⋙ MonCat.toCat ⋙ nerveFunctor

/-- The diagonal whose linear lift is required. -/
abbrev nativeDiagonal (A : SimplicialObject (ModuleCat.{0} ℚ)) : SSet.{0} :=
  Functor.diag SimplexCategoryᵒᵖ ⋙ Functor.uncurry.obj (A ⋙ additiveNerve)

/-- The native diagonal in edge coordinates. -/
noncomputable def nativeCoordinates (A : SimplicialObject (ModuleCat.{0} ℚ))
    (Δ : SimplexCategoryᵒᵖ) :
    (nativeDiagonal A).obj Δ ≃ (Fin Δ.unop.len → A.obj Δ) :=
  edgeEquiv (A.obj Δ) Δ.unop.len

/-- A general simplex operator composes precisely the corresponding consecutive edges. -/
lemma nativeMap_formula (A : SimplicialObject (ModuleCat.{0} ℚ))
    {Δ Γ : SimplexCategoryᵒᵖ} (α : Δ ⟶ Γ) (x : (nativeDiagonal A).obj Δ)
    (i : Fin Γ.unop.len) :
    nativeCoordinates A Γ ((nativeDiagonal A).map α x) i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin Δ.unop.len =>
        (α.unop.toOrderHom i.castSucc).val ≤ j.val ∧
          j.val < (α.unop.toOrderHom i.succ).val),
        A.map α (nativeCoordinates A Δ x j) := by
  change A.map α (Multiplicative.toAdd (x.map'
    (α.unop.toOrderHom i.castSucc).val (α.unop.toOrderHom i.succ).val
      (α.unop.toOrderHom.monotone (Fin.castSucc_le_succ i))
      (Nat.le_of_lt_succ (α.unop.toOrderHom i.succ).isLt))) = _
  rw [arrow_sum (V := A.obj Δ) (n := Δ.unop.len) x _ _
    (α.unop.toOrderHom.monotone (Fin.castSucc_le_succ i))
    (Nat.le_of_lt_succ (α.unop.toOrderHom i.succ).isLt), map_sum]
  rfl

/-- The maps of the native diagonal, transferred to tuples, are linear. -/
noncomputable def liftedMap (A : SimplicialObject (ModuleCat.{0} ℚ))
    {Δ Γ : SimplexCategoryᵒᵖ} (α : Δ ⟶ Γ) :
    (Fin Δ.unop.len → A.obj Δ) →ₗ[ℚ] (Fin Γ.unop.len → A.obj Γ) where
  toFun x := nativeCoordinates A Γ ((nativeDiagonal A).map α ((nativeCoordinates A Δ).symm x))
  map_add' x y := by
    funext i
    simp only [nativeMap_formula, Equiv.apply_symm_apply, Pi.add_apply, map_add,
      Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [nativeMap_formula, Equiv.apply_symm_apply, Pi.smul_apply, map_smul,
      Finset.smul_sum, RingHom.id_apply]

/-- A simplicial rational module lifting the native diagonal additive nerve. -/
noncomputable def bar (A : SimplicialObject (ModuleCat.{0} ℚ)) :
    SimplicialObject (ModuleCat.{0} ℚ) where
  obj Δ := ModuleCat.of ℚ (Fin Δ.unop.len → A.obj Δ)
  map α := ModuleCat.ofHom (liftedMap A α)
  map_id Δ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    change nativeCoordinates A Δ
      ((nativeDiagonal A).map (𝟙 Δ) ((nativeCoordinates A Δ).symm x)) i = x i
    rw [(nativeDiagonal A).map_id]
    exact congrFun ((nativeCoordinates A Δ).apply_symm_apply x) i
  map_comp {Δ Γ Θ} α β := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    change nativeCoordinates A Θ
      ((nativeDiagonal A).map (α ≫ β) ((nativeCoordinates A Δ).symm x)) i =
        nativeCoordinates A Θ ((nativeDiagonal A).map β ((nativeCoordinates A Γ).symm
          (nativeCoordinates A Γ ((nativeDiagonal A).map α
            ((nativeCoordinates A Δ).symm x))))) i
    rw [(nativeDiagonal A).map_comp]
    simp only [Equiv.symm_apply_apply, types_comp_apply]

/-- Forgetting the transferred linear structure recovers the native diagonal. -/
noncomputable def underlyingIso (A : SimplicialObject (ModuleCat.{0} ℚ)) :
    bar A ⋙ forget (ModuleCat.{0} ℚ) ≅ nativeDiagonal A :=
  NatIso.ofComponents (fun Δ => (nativeCoordinates A Δ).symm.toIso) (by
    intro Δ Γ α
    ext x
    change (nativeCoordinates A Γ).symm
      (nativeCoordinates A Γ ((nativeDiagonal A).map α
        ((nativeCoordinates A Δ).symm x))) =
      (nativeDiagonal A).map α ((nativeCoordinates A Δ).symm x)
    exact (nativeCoordinates A Γ).symm_apply_apply _)

/-- The coordinate formula for the lifted maps. -/
lemma liftedMap_formula (A : SimplicialObject (ModuleCat.{0} ℚ))
    {Δ Γ : SimplexCategoryᵒᵖ} (α : Δ ⟶ Γ) (x : Fin Δ.unop.len → A.obj Δ)
    (i : Fin Γ.unop.len) :
    liftedMap A α x i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin Δ.unop.len =>
        (α.unop.toOrderHom i.castSucc).val ≤ j.val ∧
          j.val < (α.unop.toOrderHom i.succ).val), A.map α (x j) := by
  exact (nativeMap_formula A α ((nativeCoordinates A Δ).symm x) i).trans (by
    rw [(nativeCoordinates A Δ).apply_symm_apply])

end Submission.Obl.hs304_diagonal_additive_nerve_linearization
