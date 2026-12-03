import Mathlib.AlgebraicTopology.ExtraDegeneracy


-- Adapted from LOT o101, session x0359, commit b8f28c0, Submission/Obl/hs304_odd_doldkan_integral_rational_homology_equiv/Decalage.lean.

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso
namespace Decalage

/-- Prepend a distinguished initial vertex to every simplex. -/
def prepend : SimplexCategory ⥤ SimplexCategory where
  obj Δ := ⦋Δ.len + 1⦌
  map {Δ Δ'} f := SimplexCategory.Hom.mk
    { toFun := Fin.cases 0 (fun i => (f.toOrderHom i).succ)
      monotone' := by
        intro i j hij
        cases i using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ i =>
          cases j using Fin.cases with
          | zero => exact (not_le_of_gt (Fin.succ_pos i) hij).elim
          | succ j =>
            exact Fin.succ_le_succ_iff.2 (f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hij)) }
  map_id Δ := by
    ext i
    cases i using Fin.cases <;> rfl
  map_comp f g := by
    ext i
    cases i using Fin.cases <;> rfl

lemma prepend_map_zero {Δ Δ' : SimplexCategory} (f : Δ ⟶ Δ') :
    (prepend.map f).toOrderHom 0 = 0 := rfl

lemma prepend_map_succ {Δ Δ' : SimplexCategory} (f : Δ ⟶ Δ') (i : Fin (Δ.len + 1)) :
    (prepend.map f).toOrderHom i.succ = (f.toOrderHom i).succ := rfl

lemma prepend_δ {n : ℕ} (i : Fin (n + 2)) :
    prepend.map (SimplexCategory.δ i) = SimplexCategory.δ i.succ := by
  ext j
  cases j using Fin.cases with
  | zero => simp [prepend, SimplexCategory.δ]
  | succ j => simp [prepend, SimplexCategory.δ]

lemma prepend_σ {n : ℕ} (i : Fin (n + 1)) :
    prepend.map (SimplexCategory.σ i) = SimplexCategory.σ i.succ := by
  ext j
  cases j using Fin.cases with
  | zero => simp [prepend, SimplexCategory.σ]
  | succ j => simp [prepend, SimplexCategory.σ]

/-- The unaugmented décalage of a simplicial object. -/
def obj {C : Type*} [Category* C] (V : SimplicialObject C) : SimplicialObject C :=
  prepend.op ⋙ V

lemma δ_obj {C : Type*} [Category* C] (V : SimplicialObject C) {n : ℕ}
    (i : Fin (n + 2)) : (obj V).δ i = V.δ i.succ := by
  change V.map (prepend.map (SimplexCategory.δ i)).op = _
  rw [prepend_δ]
  rfl

lemma σ_obj {C : Type*} [Category* C] (V : SimplicialObject C) {n : ℕ}
    (i : Fin (n + 1)) : (obj V).σ i = V.σ i.succ := by
  change V.map (prepend.map (SimplexCategory.σ i)).op = _
  rw [prepend_σ]
  rfl

lemma δ_zero_prepend {Δ Δ' : SimplexCategory} (f : Δ ⟶ Δ') :
    SimplexCategory.δ (0 : Fin (Δ.len + 2)) ≫ prepend.map f =
      f ≫ SimplexCategory.δ (0 : Fin (Δ'.len + 2)) := by
  ext i
  rfl

/-- The zeroth face maps the décalage onto the original simplicial object. -/
def toOriginal {C : Type*} [Category* C] (V : SimplicialObject C) : obj V ⟶ V where
  app Δ := V.map (SimplexCategory.δ (0 : Fin (Δ.unop.len + 2))).op
  naturality {Δ Δ'} θ := by
    change V.map (prepend.map θ.unop).op ≫
        V.map (SimplexCategory.δ (0 : Fin (Δ'.unop.len + 2))).op =
      V.map (SimplexCategory.δ (0 : Fin (Δ.unop.len + 2))).op ≫ V.map θ
    rw [← V.map_comp, ← V.map_comp]
    congr 1

/-- The distinguished initial vertex augments the décalage to `V₀`. -/
def augmented {C : Type*} [Category* C] (V : SimplicialObject C) :
    SimplicialObject.Augmented C where
  left := obj V
  right := V.obj (op ⦋0⦌)
  hom :=
    { app Δ := V.map (SimplexCategory.const ⦋0⦌ ⦋Δ.unop.len + 1⦌ 0).op
      naturality {Δ Δ'} θ := by
        change V.map (prepend.map θ.unop).op ≫
            V.map (SimplexCategory.const ⦋0⦌ ⦋Δ'.unop.len + 1⦌ 0).op =
          V.map (SimplexCategory.const ⦋0⦌ ⦋Δ.unop.len + 1⦌ 0).op ≫ 𝟙 _
        rw [Category.comp_id, ← V.map_comp]
        congr 1
        }

lemma augmentation_zero {C : Type*} [Category* C] (V : SimplicialObject C) :
    (augmented V).hom.app (op ⦋0⦌) = V.δ (1 : Fin 2) := by
  change V.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = V.map (SimplexCategory.δ (1 : Fin 2)).op
  apply congrArg V.map
  apply congrArg Quiver.Hom.op
  ext i
  fin_cases i
  rfl

/-- The original zeroth degeneracy contracts the augmented décalage. -/
def extraDegeneracy {C : Type*} [Category* C] (V : SimplicialObject C) :
    SimplicialObject.Augmented.ExtraDegeneracy (augmented V) where
  s' := V.σ (0 : Fin 1)
  s n := V.σ (0 : Fin (n + 2))
  s'_comp_ε := by
    rw [augmentation_zero]
    exact V.δ_comp_σ_succ
  s₀_comp_δ₁ := by
    change V.σ (0 : Fin 2) ≫ (obj V).δ 1 = _
    rw [δ_obj, augmentation_zero]
    exact V.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)
  s_comp_δ₀ n := by
    change V.σ (0 : Fin (n + 2)) ≫ (obj V).δ 0 = _
    rw [δ_obj]
    exact V.δ_comp_σ_succ
  s_comp_δ n i := by
    change V.σ (0 : Fin (n + 3)) ≫ (obj V).δ i.succ =
      (obj V).δ i ≫ V.σ (0 : Fin (n + 2))
    rw [δ_obj, δ_obj]
    simpa using V.δ_comp_σ_of_gt (i := i.succ) (j := (0 : Fin (n + 2))) (Fin.succ_pos i)
  s_comp_σ n i := by
    change V.σ (0 : Fin (n + 2)) ≫ (obj V).σ i.succ =
      (obj V).σ i ≫ V.σ (0 : Fin (n + 3))
    rw [σ_obj, σ_obj]
    simpa using (V.σ_comp_σ (i := (0 : Fin (n + 2))) (j := i.succ) (Fin.zero_le _)).symm

/-- If `V₀` is zero, its décalage is simplicially contracted to zero. -/
def contraction {C : Type*} [Category* C] [Limits.HasZeroMorphisms C]
    (V : SimplicialObject C) (h0 : Limits.IsZero (V.obj (op ⦋0⦌))) :
    SimplicialObject.Homotopy (0 : obj V ⟶ obj V) (𝟙 (obj V)) := by
  have hε : (augmented V).hom = 0 := by
    ext Δ : 1
    exact h0.eq_of_tgt _ _
  have h := (extraDegeneracy V).homotopy
  rw [hε, Limits.zero_comp] at h
  exact h

/-- The zeroth degeneracy splits the projection in every degree. -/
def toOriginalSplitting {C : Type*} [Category* C] (V : SimplicialObject C) (n : ℕ) :
    SplitEpi ((toOriginal V).app (op ⦋n⦌)) where
  section_ := V.σ (0 : Fin (n + 1))
  id := V.δ_comp_σ_self

/-- The décalage projection is degreewise a split epimorphism. -/
theorem toOriginal_app_isSplitEpi {C : Type*} [Category* C] (V : SimplicialObject C)
    (n : ℕ) : IsSplitEpi ((toOriginal V).app (op ⦋n⦌)) :=
  ⟨⟨toOriginalSplitting V n⟩⟩

/-- The décalage projection is an epimorphism of simplicial objects. -/
theorem toOriginal_epi {C : Type*} [Category* C] (V : SimplicialObject C) :
    Epi (toOriginal V) := by
  have hApp : ∀ Δ : SimplexCategoryᵒᵖ, Epi ((toOriginal V).app Δ) := by
    intro Δ
    have : IsSplitEpi ((toOriginal V).app Δ) := toOriginal_app_isSplitEpi V Δ.unop.len
    infer_instance
  exact NatTrans.epi_of_epi_app _

end Decalage
end Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso
