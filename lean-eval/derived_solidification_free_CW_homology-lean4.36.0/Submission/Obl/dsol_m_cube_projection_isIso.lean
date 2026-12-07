import Mathlib
import ChallengeDeps
import Submission.Obl.dsol_m_cube_projection_isIso.Action
set_option linter.unusedVariables false

/-!
# `Submission.dsol_m_cube_projection_isIso`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.dsol_m_cube_projection_isIso`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/dsol_m_cube_projection_isIso/`
belong to this obligation.

## Proof

The cube `Z = [0,1]^n` contracts onto `0` along `h(t, y) = t • y`. The dyadic action built from
`h` (`Action.lean`, through the light profinite dyadic tree, `Tree.lean`/`TreeDescent.lean`) has
zeroth slice `𝟙 - ℤ[const 0]`; by the dyadic argument in the derived category (`Dyadic.lean`,
`DerivedAdj.lean`) every left adjoint `D` of the derived inclusion inverts the split
epimorphism `ℤ[Z] ⟶ ℤ[pt]` (in degree `0`).
-/

open CategoryTheory Limits LightCondensed LightCondensed.Solid

namespace Submission.Obl.dsol_m_cube_projection_isIso

/-- The straight-line contraction of the cube `[0,1]^n` onto `0`. -/
noncomputable def cubeContraction (n : ℕ) :
    C(unitInterval × (Fin n → Set.Icc (0 : ℝ) 1), Fin n → Set.Icc (0 : ℝ) 1) where
  toFun p := fun i => ⟨(p.1 : ℝ) * (p.2 i : ℝ), unitInterval.mul_mem p.1.2 (p.2 i).2⟩
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).subtype_mk _

lemma cubeContraction_one (n : ℕ) (y : Fin n → Set.Icc (0 : ℝ) 1) :
    cubeContraction n (1, y) = y := by
  funext i
  apply Subtype.ext
  change (1 : ℝ) * (y i : ℝ) = y i
  rw [one_mul]

lemma cubeContraction_zero (n : ℕ) (y : Fin n → Set.Icc (0 : ℝ) 1) :
    cubeContraction n (0, y) = fun _ => ⟨0, Set.left_mem_Icc.2 zero_le_one⟩ := by
  funext i
  apply Subtype.ext
  change (0 : ℝ) * (y i : ℝ) = 0
  rw [zero_mul]

theorem cube_projection_isIso (D : DLightCondAb ⥤ DSolid) (adjD : D ⊣ derivedInclusion) (n : ℕ) :
    IsIso (D.map ((DerivedCategory.singleFunctor LightCondAb 0).map
      (freeLightCondAbOfTopFunctor.map (TopCat.ofHom (ContinuousMap.const (Fin n → Set.Icc (0 : ℝ) 1)
        (PUnit.unit : PUnit.{1})))))) := by
  let z₀ : Fin n → Set.Icc (0 : ℝ) 1 := fun _ => ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
  let p : TopCat.of (Fin n → Set.Icc (0 : ℝ) 1) ⟶ TopCat.of PUnit.{1} :=
    TopCat.ofHom (ContinuousMap.const (Fin n → Set.Icc (0 : ℝ) 1) (PUnit.unit : PUnit.{1}))
  let s : TopCat.of PUnit.{1} ⟶ TopCat.of (Fin n → Set.Icc (0 : ℝ) 1) :=
    TopCat.ofHom (ContinuousMap.const PUnit.{1} z₀)
  have hsp : s ≫ p = 𝟙 _ := by
    ext x
  have hps : p ≫ s = TopCat.ofHom (ContinuousMap.const (Fin n → Set.Icc (0 : ℝ) 1) z₀) := by
    ext x
    rfl
  have hsf : freeLightCondAbOfTopFunctor.map s ≫ freeLightCondAbOfTopFunctor.map p = 𝟙 _ := by
    rw [← Functor.map_comp, hsp, CategoryTheory.Functor.map_id]
  have hfs : freeLightCondAbOfTopFunctor.map p ≫ freeLightCondAbOfTopFunctor.map s =
      (free ℤ).map (topCatToLightCondSet.map
        (TopCat.ofHom (ContinuousMap.const (Fin n → Set.Icc (0 : ℝ) 1) z₀))) := by
    rw [← Functor.map_comp, hps]
    rfl
  let act := contractionDyadicAction (cubeContraction n) z₀ (cubeContraction_one n)
    (cubeContraction_zero n)
  rw [← hfs] at act
  exact isIso_of_dyadicAction _ _ hsf act D adjD

end Submission.Obl.dsol_m_cube_projection_isIso

theorem Submission.dsol_m_cube_projection_isIso : ∀ (D : CategoryTheory.Functor LightCondensed.Solid.DLightCondAb LightCondensed.Solid.DSolid) (_adjD : CategoryTheory.Adjunction D LightCondensed.Solid.derivedInclusion), (∀ n : ℕ, CategoryTheory.IsIso ((CategoryTheory.Functor.comp LightCondensed.Solid.freeLightCondAbOfTopFunctor (CategoryTheory.Functor.comp (DerivedCategory.singleFunctor LightCondAb 0) D)).map (TopCat.ofHom (ContinuousMap.const (Fin n → Set.Icc (0 : ℝ) 1) (PUnit.unit : PUnit.{1}))))) := by
  intro D adjD n
  exact Submission.Obl.dsol_m_cube_projection_isIso.cube_projection_isIso D adjD n
