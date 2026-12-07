import Submission.Obl.hs304_doldkan_bar_delooping_comparison.BarSES

/-! The concrete additive bar is the diagonal of the native categorical nerves.
Homogeneous coordinates define a simplex by the differences between its vertices.
Partial sums and adjacent arrows give the two inverse coordinate maps. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
namespace Submission.Obl.hs304_doldkan_bar_delooping_comparison.NativeBridge

/-- The fully expanded native bar object used in the frozen statement. -/
abbrev nativeBar (A : SimplicialObject (ModuleCat.{0} ℚ)) : SSet.{0} :=
  Functor.diag SimplexCategoryᵒᵖ ⋙ Functor.uncurry.obj
    (A ⋙ forget₂ (ModuleCat ℚ) AddCommGrpCat ⋙ AddCommGrpCat.toCommGrp ⋙
      forget₂ CommGrpCat GrpCat ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat ⋙ nerveFunctor)

/-- Differences of vertices give a native nerve simplex. -/
def nativeHomogeneousSimplex (A : SimplicialObject (ModuleCat.{0} ℚ))
    (Δ : SimplexCategoryᵒᵖ) (v : Fin (Δ.unop.len + 1) → A.obj Δ) : (nativeBar A).obj Δ :=
  SingleObj.differenceFunctor (G := Multiplicative (A.obj Δ)) (fun j => Multiplicative.ofAdd (v j))

lemma nativeHomogeneousSimplex_naturality (A : SimplicialObject (ModuleCat.{0} ℚ))
    {Δ Δ' : SimplexCategoryᵒᵖ} (φ : Δ ⟶ Δ') (v : Fin (Δ.unop.len + 1) → A.obj Δ) :
    (nativeBar A).map φ (nativeHomogeneousSimplex A Δ v) =
      nativeHomogeneousSimplex A Δ' (fun i => A.map φ (v (φ.unop.toOrderHom i))) := by
  refine ComposableArrows.ext ?_ ?_
  · intro i
    rfl
  · intro i hi
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change Multiplicative.ofAdd ((A.map φ).hom (v (φ.unop.toOrderHom _) + -v (φ.unop.toOrderHom _))) =
      Multiplicative.ofAdd ((A.map φ).hom (v (φ.unop.toOrderHom _)) + -(A.map φ).hom (v (φ.unop.toOrderHom _)))
    simp only [map_add, map_neg]

private lemma singleObj_eqToHom {M : Type} [Monoid M]
    {x y : SingleObj M} (h : x = y) : eqToHom h = (1 : M) := by
  cases h
  rfl

/-- Adjacent arrows of a native bar simplex, in additive coordinates. -/
def nativeEdges (A : SimplicialObject (ModuleCat.{0} ℚ)) (Δ : SimplexCategoryᵒᵖ)
    (f : (nativeBar A).obj Δ) : Fin Δ.unop.len → A.obj Δ :=
  fun i => Multiplicative.toAdd
    (show Multiplicative (A.obj Δ) from f.map (homOfLE i.castSucc_le_succ))

lemma nativeEdges_homogeneous (A : SimplicialObject (ModuleCat.{0} ℚ))
    (Δ : SimplexCategoryᵒᵖ) (v : Fin (Δ.unop.len + 1) → A.obj Δ) :
    nativeEdges A Δ (nativeHomogeneousSimplex A Δ v) = diffs _ _ v := by
  funext i
  change v i.succ + -v i.castSucc = v i.succ - v i.castSucc
  exact (sub_eq_add_neg _ _).symm

lemma nativeHomogeneous_sub_const (A : SimplicialObject (ModuleCat.{0} ℚ))
    (Δ : SimplexCategoryᵒᵖ) (v : Fin (Δ.unop.len + 1) → A.obj Δ) (c : A.obj Δ) :
    nativeHomogeneousSimplex A Δ (v - fun _ => c) = nativeHomogeneousSimplex A Δ v := by
  refine ComposableArrows.ext ?_ ?_
  · intro i; rfl
  · intro i hi
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply Multiplicative.toAdd.injective
    change (v _ - c) + -(v _ - c) = v _ + -v _
    abel

/-- The simplex whose arrows are the differences of partial sums. -/
def nativeFromCoords (A : SimplicialObject (ModuleCat.{0} ℚ))
    (Δ : SimplexCategoryᵒᵖ) (v : Fin Δ.unop.len → A.obj Δ) : (nativeBar A).obj Δ :=
  nativeHomogeneousSimplex A Δ (psums _ _ v)

lemma nativeEdges_fromCoords (A : SimplicialObject (ModuleCat.{0} ℚ))
    (Δ : SimplexCategoryᵒᵖ) (v : Fin Δ.unop.len → A.obj Δ) :
    nativeEdges A Δ (nativeFromCoords A Δ v) = v := by
  rw [nativeFromCoords, nativeEdges_homogeneous, diffs_psums]

lemma nativeFromCoords_edges (A : SimplicialObject (ModuleCat.{0} ℚ))
    (Δ : SimplexCategoryᵒᵖ) (f : (nativeBar A).obj Δ) :
    nativeFromCoords A Δ (nativeEdges A Δ f) = f := by
  refine ComposableArrows.ext (C := SingleObj (Multiplicative (A.obj Δ))) ?_ ?_
  · intro i
    exact @Subsingleton.elim (SingleObj (Multiplicative (A.obj Δ))) inferInstance _ _
  · intro i hi
    simp only [singleObj_eqToHom, SingleObj.comp_as_mul, one_mul, mul_one]
    apply Multiplicative.toAdd.injective
    exact congrFun (nativeEdges_fromCoords A Δ (nativeEdges A Δ f)) ⟨i, hi⟩

/-- Native simplices identify with additive bar coordinates. -/
def nativeSimplexEquiv (A : SimplicialObject (ModuleCat.{0} ℚ)) (Δ : SimplexCategoryᵒᵖ) :
    (Fin Δ.unop.len → A.obj Δ) ≃ (nativeBar A).obj Δ where
  toFun := nativeFromCoords A Δ
  invFun := nativeEdges A Δ
  left_inv := nativeEdges_fromCoords A Δ
  right_inv := nativeFromCoords_edges A Δ

/-- The concrete diagonal bar model is the native diagonal categorical nerve. -/
def nativeBarIso (A : SimplicialObject (ModuleCat.{0} ℚ)) :
    D A ⋙ forget (ModuleCat ℚ) ≅ nativeBar A :=
  NatIso.ofComponents (fun Δ => (nativeSimplexEquiv A Δ).toIso) (by
    intro Δ Δ' φ
    ext v
    change nativeFromCoords A Δ' (((D A).map φ).hom v) =
      (nativeBar A).map φ (nativeFromCoords A Δ v)
    rw [nativeFromCoords, nativeFromCoords, nativeHomogeneousSimplex_naturality]
    change nativeHomogeneousSimplex A Δ'
        (psums _ _ (diffs _ _ (((E A).map φ).hom (psums _ _ v)))) =
      nativeHomogeneousSimplex A Δ' (((E A).map φ).hom (psums _ _ v))
    rw [psums_diffs']
    exact nativeHomogeneous_sub_const A Δ' _ _)

end Submission.Obl.hs304_doldkan_bar_delooping_comparison.NativeBridge
