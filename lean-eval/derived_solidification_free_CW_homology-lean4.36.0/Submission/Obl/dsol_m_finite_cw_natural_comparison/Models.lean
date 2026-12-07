import Mathlib
import ChallengeDeps

/-!
Transport of the cube hypothesis to retracts and standard simplices.
All isomorphisms here concern the actual projection to a point, so they
remain compatible with maps between models.
-/

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace Submission.Obl.dsol_m_finite_cw_natural_comparison

abbrev point : TopCat := TopCat.of PUnit.{1}

def projection (X : TopCat) : X ⟶ point :=
  TopCat.ofHom (ContinuousMap.const X PUnit.unit)

@[simp, reassoc]
theorem comp_projection {X Y : TopCat} (f : X ⟶ Y) :
    f ≫ projection Y = projection X := by
  ext

abbrev cube (n : ℕ) : TopCat := TopCat.of (Fin n → Set.Icc (0 : ℝ) 1)

variable {C : Type*} [Category* C] (F : TopCat ⥤ C)

/-- An equivalence of the projection on a model passes to every retract of that model. -/
theorem isIso_map_projection_of_retract {X Y : TopCat}
    (i : X ⟶ Y) (r : Y ⟶ X) (h : i ≫ r = 𝟙 X)
    [IsIso (F.map (projection Y))] : IsIso (F.map (projection X)) := by
  refine ⟨⟨inv (F.map (projection Y)) ≫ F.map r, ?_, ?_⟩⟩
  · rw [← comp_projection i, F.map_comp]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, ← F.map_comp, h, F.map_id]
  · simp [← F.map_comp]

/-- A map between models with invertible projections is determined by those projections. -/
theorem map_eq_of_projections {X Y : TopCat} (f : X ⟶ Y)
    [IsIso (F.map (projection Y))] :
    F.map f = F.map (projection X) ≫ inv (F.map (projection Y)) := by
  apply (cancel_mono (F.map (projection Y))).mp
  simp [← F.map_comp]

theorem isIso_map_of_projections {X Y : TopCat} (f : X ⟶ Y)
    [IsIso (F.map (projection X))] [IsIso (F.map (projection Y))] : IsIso (F.map f) := by
  rw [map_eq_of_projections F f]
  infer_instance

theorem isIso_map_projection_of_iso {X Y : TopCat} (e : X ≅ Y)
    [IsIso (F.map (projection Y))] : IsIso (F.map (projection X)) :=
  isIso_map_projection_of_retract F e.hom e.inv e.hom_inv_id

open Convexity

/-- The coordinate inclusion of a simplex into the cube on its vertices. -/
def simplexInclusion (n : ℕ) :
    C(StdSimplex ℝ (Fin (n + 1)), Fin (n + 1) → Set.Icc (0 : ℝ) 1) where
  toFun x i := ⟨x.weights i, x.weights_nonneg i, by
    rw [← x.total_of_fintype]
    exact Finset.single_le_sum (fun j _ ↦ x.weights_nonneg j) (Finset.mem_univ i)⟩
  continuous_toFun := continuous_pi fun i ↦
    (StdSimplex.continuous_weights_apply ℝ i).subtype_mk _

/-- Normalize by the maximum of one and the total weight, putting the
remaining mass at the zeroth vertex. This is continuous even at the origin. -/
def simplexRetraction (n : ℕ) :
    C(Fin (n + 1) → Set.Icc (0 : ℝ) 1, StdSimplex ℝ (Fin (n + 1))) where
  toFun x := {
    weights := Finsupp.equivFunOnFinite.symm (fun i ↦
      (x i : ℝ) / max 1 (∑ j, (x j : ℝ)) +
        if i = 0 then 1 - (∑ j, (x j : ℝ)) / max 1 (∑ j, (x j : ℝ)) else 0)
    nonneg i := by
      change 0 ≤ (x i : ℝ) / max 1 (∑ j, (x j : ℝ)) + _
      apply add_nonneg
      · exact div_nonneg (x i).property.1 (zero_le_one.trans (le_max_left _ _))
      · split_ifs
        · exact sub_nonneg.mpr ((div_le_one (lt_of_lt_of_le zero_lt_one
            (le_max_left _ _))).mpr (le_max_right _ _))
        · exact le_rfl
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      change (∑ i : Fin (n + 1), ((x i : ℝ) / max 1 (∑ j, (x j : ℝ)) +
        if i = 0 then 1 - (∑ j, (x j : ℝ)) / max 1 (∑ j, (x j : ℝ)) else 0)) = 1
      rw [Finset.sum_add_distrib, ← Finset.sum_div]
      simp }
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff]
    apply continuous_pi
    intro i
    change Continuous (fun x : Fin (n + 1) → Set.Icc (0 : ℝ) 1 ↦
      (x i : ℝ) / max 1 (∑ j, (x j : ℝ)) +
        if i = 0 then 1 - (∑ j, (x j : ℝ)) / max 1 (∑ j, (x j : ℝ)) else 0)
    have hm (x : Fin (n + 1) → Set.Icc (0 : ℝ) 1) :
        max 1 (∑ j, (x j : ℝ)) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    split_ifs <;> fun_prop (disch := exact hm _)

@[simp]
theorem simplexRetraction_inclusion (n : ℕ) (x : StdSimplex ℝ (Fin (n + 1))) :
    simplexRetraction n (simplexInclusion n x) = x := by
  ext i
  change x.weights i / max 1 (∑ j, x.weights j) +
    (if i = 0 then 1 - (∑ j, x.weights j) / max 1 (∑ j, x.weights j) else 0) = _
  simp

/-- The topological simplex (including its universe lift) is a retract of a cube. -/
def simplexRetractCube (n : ℕ) :
    Retract (SimplexCategory.toTop.obj ⦋n⦌) (cube (n + 1)) where
  i := TopCat.ofHom ((simplexInclusion n).comp ⟨ULift.down, continuous_uliftDown⟩)
  r := TopCat.ofHom (ContinuousMap.comp ⟨ULift.up, continuous_uliftUp⟩ (simplexRetraction n))
  retract := by
    ext x
    exact congrArg ULift.up (simplexRetraction_inclusion n x.down)

theorem isIso_map_simplex_projection
    (h : ∀ n : ℕ, IsIso (F.map (projection (cube n)))) (n : ℕ) :
    IsIso (F.map (projection (SimplexCategory.toTop.obj ⦋n⦌))) := by
  have := h (n + 1)
  exact isIso_map_projection_of_retract F (simplexRetractCube n).i
    (simplexRetractCube n).r (simplexRetractCube n).retract

/-- The projections form one transformation, including all face and degeneracy maps. -/
def simplexProjection : SimplexCategory.toTop ⋙ F ⟶ (Functor.const _).obj (F.obj point) where
  app n := F.map (projection (SimplexCategory.toTop.obj n))
  naturality n m f := by
    change F.map (SimplexCategory.toTop.map f) ≫
      F.map (projection (SimplexCategory.toTop.obj m)) =
      F.map (projection (SimplexCategory.toTop.obj n)) ≫ 𝟙 _
    rw [Category.comp_id, ← F.map_comp, comp_projection]

/-- The cube hypothesis gives a coherent identification on the entire cosimplicial simplex. -/
def simplexProjectionIso (h : ∀ n : ℕ, IsIso (F.map (projection (cube n)))) :
    SimplexCategory.toTop ⋙ F ≅ (Functor.const _).obj (F.obj point) := by
  have (n : SimplexCategory) : IsIso ((simplexProjection F).app n) :=
    isIso_map_simplex_projection F h n.len
  exact NatIso.ofComponents (fun n ↦ asIso ((simplexProjection F).app n))
    (fun f ↦ (simplexProjection F).naturality f)

@[simp]
theorem simplexProjectionIso_hom_app
    (h : ∀ n : ℕ, IsIso (F.map (projection (cube n)))) (n : SimplexCategory) :
    (simplexProjectionIso F h).hom.app n =
      F.map (projection (SimplexCategory.toTop.obj n)) := rfl

abbrev derivedFreeFunctor
    (D : LightCondensed.Solid.DLightCondAb ⥤ LightCondensed.Solid.DSolid) :
    TopCat ⥤ LightCondensed.Solid.DSolid :=
  LightCondensed.Solid.freeLightCondAbOfTopFunctor ⋙ DerivedCategory.singleFunctor LightCondAb 0 ⋙ D

abbrev includedDerivedFreeFunctor
    (D : LightCondensed.Solid.DLightCondAb ⥤ LightCondensed.Solid.DSolid) :
    TopCat ⥤ LightCondensed.Solid.DLightCondAb :=
  derivedFreeFunctor D ⋙ LightCondensed.Solid.derivedInclusion

theorem included_cube_projection_isIso
    (D : LightCondensed.Solid.DLightCondAb ⥤ LightCondensed.Solid.DSolid)
    (h : ∀ n : ℕ, IsIso ((derivedFreeFunctor D).map (projection (cube n)))) (n : ℕ) :
    IsIso ((includedDerivedFreeFunctor D).map (projection (cube n))) := by
  have := h n
  exact Functor.map_isIso LightCondensed.Solid.derivedInclusion _

/-- The exact inclusion retains the specified, natural simplex identifications. -/
def includedSimplexProjectionIso
    (D : LightCondensed.Solid.DLightCondAb ⥤ LightCondensed.Solid.DSolid)
    (h : ∀ n : ℕ, IsIso ((derivedFreeFunctor D).map (projection (cube n)))) :
    SimplexCategory.toTop ⋙ includedDerivedFreeFunctor D ≅
      (Functor.const _).obj ((includedDerivedFreeFunctor D).obj point) :=
  simplexProjectionIso _ (included_cube_projection_isIso D h)

end Submission.Obl.dsol_m_finite_cw_natural_comparison
