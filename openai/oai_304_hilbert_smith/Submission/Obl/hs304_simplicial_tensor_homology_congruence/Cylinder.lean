import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_simplicial_tensor_homology_congruence

/-- Linear extension of maps on an indexed family of vector spaces. -/
def indexedMap {A B : Type} {M N : ModuleCat.{0} ℚ}
    (a : A → B) (f : M ⟶ N) :
    ModuleCat.of ℚ (A →₀ M) ⟶ ModuleCat.of ℚ (B →₀ N) :=
  ModuleCat.ofHom (Finsupp.lsum ℚ (fun i => (Finsupp.lsingle (a i)).comp f.hom))

@[simp]
lemma indexedMap_single {A B : Type} {M N : ModuleCat.{0} ℚ}
    (a : A → B) (f : M ⟶ N) (i : A) (x : M) :
    indexedMap a f (Finsupp.single i x) = Finsupp.single (a i) (f x) := by
  simp [indexedMap]

/-- The linear simplicial cylinder, with one copy of `Xₙ` for each simplex of `Δ[1]`. -/
@[implicit_reducible]
def linearCylinder (X : SimplicialObject (ModuleCat.{0} ℚ)) :
    SimplicialObject (ModuleCat.{0} ℚ) where
  obj Δ := ModuleCat.of ℚ ((Δ[1]).obj Δ →₀ X.obj Δ)
  map θ := indexedMap ((Δ[1]).map θ) (X.map θ)
  map_id Δ := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro α x
    change indexedMap _ _ (Finsupp.single α x) = Finsupp.single α x
    simp [indexedMap, Finsupp.lsum_single]
  map_comp θ ψ := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro α x
    change indexedMap _ _ (Finsupp.single α x) =
      indexedMap _ _ (indexedMap _ _ (Finsupp.single α x))
    simp [indexedMap, Finsupp.lsum_single]

@[simp]
lemma linearCylinder_map_single (X : SimplicialObject (ModuleCat.{0} ℚ))
    {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') (α : (Δ[1]).obj Δ) (x : X.obj Δ) :
    (linearCylinder X).map θ (Finsupp.single α x) =
      Finsupp.single ((Δ[1]).map θ α) (X.map θ x) := by
  exact indexedMap_single _ _ _ _

@[simp]
lemma linearCylinder_δ_single (X : SimplicialObject (ModuleCat.{0} ℚ))
    {n : ℕ} (i : Fin (n + 2)) (α : Δ[1] _⦋n + 1⦌) (x : X _⦋n + 1⦌) :
    (linearCylinder X).δ i (Finsupp.single α x) =
      Finsupp.single ((Δ[1]).δ i α) (X.δ i x) := by
  exact indexedMap_single _ _ _ _

@[simp]
lemma linearCylinder_σ_single (X : SimplicialObject (ModuleCat.{0} ℚ))
    {n : ℕ} (i : Fin (n + 1)) (α : Δ[1] _⦋n⦌) (x : X _⦋n⦌) :
    (linearCylinder X).σ i (Finsupp.single α x) =
      Finsupp.single ((Δ[1]).σ i α) (X.σ i x) := by
  exact indexedMap_single _ _ _ _

/-- The two endpoints of the cylinder. -/
def cylinderEndpoint (X : SimplicialObject (ModuleCat.{0} ℚ)) (b : Fin 2) :
    X ⟶ linearCylinder X where
  app Δ := ModuleCat.ofHom (Finsupp.lsingle (SSet.stdSimplex.const 1 b Δ))
  naturality {Δ Δ'} θ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Finsupp.single _ (X.map θ x) = indexedMap _ _ (Finsupp.single _ x)
    rw [indexedMap_single]
    congr 1

@[simp]
lemma cylinderEndpoint_apply (X : SimplicialObject (ModuleCat.{0} ℚ))
    (b : Fin 2) (Δ : SimplexCategoryᵒᵖ) (x : X.obj Δ) :
    (cylinderEndpoint X b).app Δ x = Finsupp.single (SSet.stdSimplex.const 1 b Δ) x := rfl


@[simp]
lemma interval_zero (n : ℕ) :
    SSet.stdSimplex.objMk₁ (0 : Fin (n + 2)) =
      SSet.stdSimplex.const 1 1 (op ⦋n⦌) := by
  ext i
  simp [SSet.stdSimplex.objMk₁_apply, SSet.stdSimplex.const]

@[simp]
lemma interval_last (n : ℕ) :
    SSet.stdSimplex.objMk₁ (Fin.last (n + 1)) =
      SSet.stdSimplex.const 1 0 (op ⦋n⦌) := by
  ext i
  simp [SSet.stdSimplex.objMk₁_apply, SSet.stdSimplex.const]

/-- The prism operators of the linear cylinder. -/
def cylinderH (X : SimplicialObject (ModuleCat.{0} ℚ)) {n : ℕ} (i : Fin (n + 1)) :
    X _⦋n⦌ ⟶ (linearCylinder X) _⦋n + 1⦌ :=
  X.σ i ≫ ModuleCat.ofHom (Finsupp.lsingle (SSet.stdSimplex.objMk₁ i.castSucc.succ))

@[simp]
lemma cylinderH_apply (X : SimplicialObject (ModuleCat.{0} ℚ))
    {n : ℕ} (i : Fin (n + 1)) (x : X _⦋n⦌) :
    cylinderH X i x = Finsupp.single (SSet.stdSimplex.objMk₁ i.castSucc.succ) (X.σ i x) := rfl

/-- The endpoints of the linear cylinder are simplicially homotopic. -/
def cylinderHomotopy (X : SimplicialObject (ModuleCat.{0} ℚ)) :
    SimplicialObject.Homotopy (cylinderEndpoint X 0) (cylinderEndpoint X 1) where
  h i := cylinderH X i
  h_zero_comp_δ_zero n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (cylinderH X 0 ≫ (linearCylinder X).δ 0) x = (cylinderEndpoint X 1).app _ x
    simp only [ModuleCat.comp_apply, cylinderH_apply, linearCylinder_δ_single, cylinderEndpoint_apply]
    rw [SSet.stdSimplex.δ_objMk₁_of_lt _ _ (by simp), Fin.pred_succ, Fin.castSucc_zero, interval_zero]
    congr 1
    exact ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := (0 : Fin (n + 1)))) x
  h_last_comp_δ_last n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (cylinderH X (Fin.last n) ≫ (linearCylinder X).δ (Fin.last (n + 1))) x =
      (cylinderEndpoint X 0).app _ x
    simp only [ModuleCat.comp_apply, cylinderH_apply, linearCylinder_δ_single, cylinderEndpoint_apply]
    rw [SSet.stdSimplex.δ_objMk₁_of_le _ _ (by simp)]
    have heq : ((Fin.last n).castSucc.succ).castPred (by simp) = Fin.last (n + 1) := by
      ext
      simp
    rw [heq, interval_last]
    congr 1
    exact ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := Fin.last n)) x
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (cylinderH X j.succ ≫ (linearCylinder X).δ i.castSucc) x = (X.δ i ≫ cylinderH X j) x
    simp only [ModuleCat.comp_apply, cylinderH_apply, linearCylinder_δ_single]
    rw [SSet.stdSimplex.δ_objMk₁_of_lt _ _ (by
      change i.val < j.val + 2
      have : i.val ≤ j.val := hij
      omega)]
    apply congrArg₂ Finsupp.single
    · congr 1
    · exact ConcreteCategory.congr_hom (X.δ_comp_σ_of_le hij) x
  h_succ_comp_δ_castSucc_succ j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (cylinderH X j.succ ≫ (linearCylinder X).δ j.castSucc.succ) x = (cylinderH X j.castSucc ≫ (linearCylinder X).δ j.castSucc.succ) x
    simp only [ModuleCat.comp_apply, cylinderH_apply, linearCylinder_δ_single]
    rw [SSet.stdSimplex.δ_objMk₁_of_lt _ _ (by simp),
      SSet.stdSimplex.δ_objMk₁_of_le _ _ (by simp)]
    apply congrArg₂ Finsupp.single
    · congr 1
    · have h₁ := X.δ_comp_σ_self (i := j.succ)
      have h₂ := X.δ_comp_σ_succ (i := j.castSucc)
      rw [Fin.castSucc_succ] at h₁
      exact (ConcreteCategory.congr_hom h₁ x).trans
        (ConcreteCategory.congr_hom h₂ x).symm
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (cylinderH X j.castSucc ≫ (linearCylinder X).δ i.succ) x = (X.δ i ≫ cylinderH X j) x
    simp only [ModuleCat.comp_apply, cylinderH_apply, linearCylinder_δ_single]
    rw [SSet.stdSimplex.δ_objMk₁_of_le _ _ (by
      simpa using Fin.le_of_lt hji)]
    apply congrArg₂ Finsupp.single
    · congr 1
    · exact ConcreteCategory.congr_hom (X.δ_comp_σ_of_gt hji) x
  h_comp_σ_castSucc_of_le i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (cylinderH X j ≫ (linearCylinder X).σ i.castSucc) x = (X.σ i ≫ cylinderH X j.succ) x
    simp only [ModuleCat.comp_apply, cylinderH_apply, linearCylinder_σ_single]
    rw [SSet.stdSimplex.σ_objMk₁_of_lt _ _ (by simpa)]
    apply congrArg₂ Finsupp.single
    · congr 1
    · exact ConcreteCategory.congr_hom (X.σ_comp_σ hij) x
  h_comp_σ_succ_of_lt i j hji := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (cylinderH X j ≫ (linearCylinder X).σ i.succ) x = (X.σ i ≫ cylinderH X j.castSucc) x
    simp only [ModuleCat.comp_apply, cylinderH_apply, linearCylinder_σ_single]
    rw [SSet.stdSimplex.σ_objMk₁_of_le _ _ (by simpa)]
    apply congrArg₂ Finsupp.single
    · congr 1
    · exact ConcreteCategory.congr_hom (X.σ_comp_σ hji).symm x

end Submission.Obl.hs304_simplicial_tensor_homology_congruence
