module

public import Mathlib
public import Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.Model
public import Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.CocycleMap
public import Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.CocycleEvaluation
public import Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.BoundaryLifting
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2
import all Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.TopLifting
import all Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.CocycleLifting

/-!
# Boundary lifting for the cocycle map of a weak integral Eilenberg--Mac Lane space

A lifting problem of the boundary inclusion `∂Δ[m] ⟶ Δ[m]` against the cocycle
map `Sing Y ⟶ Γ(ℤ[n + 2])` is a compatible family of singular `m - 1`-simplices of
`Y` and a model simplex. We solve it with the topological filling lemmas of
`TopLifting` and `CocycleLifting`, and check the model side with the facts of
`Model`.

The singular simplex dictionary (`FirstHurewicz.simplexIndexEquiv`,
`simplexIndex_face`, `pathSimplex`) is the private API of `LeanPool.HopfProblem`
(`HomologyTheory/SingularMayerVietoris.lean`), used by `import all`.
-/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.Lifting

open CategoryTheory Opposite Mathoverflow1973 SecondHurewicz.SimplyConnected
open AlgebraicTopology AlgebraicTopology.DoldKan
open Submission.Obl.hs304_odd_em_integral_doldkan_homology_model
open Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.TopLifting
open scoped Simplicial

noncomputable section

local instance (A : AddCommGrpCat.{0}) (n : ℕ) :
    IsIso ((inclusionOfMooreComplexMap
      (CategoryTheory.Abelian.DoldKan.Γ.obj (singleComplex A n))).f n) :=
  model_degree_moore_inclusion_isIso A n

/-! ### The model in degree `n + 1` -/

/-- The alternating sum of the faces of a model simplex one degree above the
distinguished one vanishes. -/
theorem model_alternating_faces (n : ℕ) (x : (model (AddCommGrpCat.of ℤ) n) _⦋n + 1⦌) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (CategoryTheory.Abelian.DoldKan.Γ.obj (singleComplex (AddCommGrpCat.of ℤ) n)).δ i x = 0 := by
  let A := CategoryTheory.Abelian.DoldKan.Γ.obj (singleComplex (AddCommGrpCat.of ℤ) n)
  have hP1 : (PInfty (X := A)).f (n + 1) = 0 := by
    rw [← PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap,
      HomologicalComplex.comp_f,
      (moore_obj_isZero (AddCommGrpCat.of ℤ) n (n + 1) (by omega)).eq_of_tgt
        ((PInftyToNormalizedMooreComplex A).f (n + 1)) 0, Limits.zero_comp]
  have hP0 : (PInfty (X := A)).f n = 𝟙 _ := by
    have h := HomologicalComplex.congr_hom (inclusionOfMooreComplexMap_comp_PInfty A) n
    rw [HomologicalComplex.comp_f] at h
    rw [← cancel_epi ((inclusionOfMooreComplexMap A).f n), h]
    simp
  have hd : (AlternatingFaceMapComplex.obj A).d (n + 1) n = 0 := by
    have h := (PInfty (X := A)).comm (n + 1) n
    rw [hP1, hP0, Category.comp_id, Limits.zero_comp] at h
    exact h.symm
  rw [AlternatingFaceMapComplex.obj_d_eq] at hd
  let ev : (A _⦋n + 1⦌ ⟶ A _⦋n⦌) →+ A _⦋n⦌ :=
    { toFun := fun f => f x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have := congrArg ev hd
  rw [map_sum] at this
  simpa [ev] using this


/-! ### Lifting problems as compatible families of singular simplices -/

variable {Y : TopCat.{0}}

/-- The faces of a map from the boundary of `Δ[k + 1]`, as singular simplices. -/
def boundaryFace {k : ℕ} (a : (∂Δ[k + 1] : SSet.{0}) ⟶ TopCat.toSSet.obj Y) (i : Fin (k + 2)) :
    FirstHurewicz.SingularSimplex Y k :=
  (FirstHurewicz.simplexIndexEquiv Y k).symm (SSet.yonedaEquiv (SSet.boundary.ι i ≫ a))

theorem simplexIndex_boundaryFace {k : ℕ} (a : (∂Δ[k + 1] : SSet.{0}) ⟶ TopCat.toSSet.obj Y)
    (i : Fin (k + 2)) :
    FirstHurewicz.simplexIndex Y k (boundaryFace a i) = SSet.yonedaEquiv (SSet.boundary.ι i ≫ a) :=
  (FirstHurewicz.simplexIndexEquiv Y k).apply_symm_apply _

theorem boundary_ι_comp {k : ℕ} (i j : Fin (k + 2)) (hij : i ≤ j) :
    SSet.stdSimplex.δ i ≫ SSet.boundary.ι.{0} (n := k + 1) j.succ =
      SSet.stdSimplex.δ j ≫ SSet.boundary.ι i.castSucc := by
  rw [← cancel_mono (SSet.boundary.{0} (k + 2)).ι]
  simp only [Category.assoc, SSet.boundary.ι_ι]
  exact SSet.stdSimplex.δ_comp_δ hij

theorem boundaryFace_isSphere {k : ℕ} (a : (∂Δ[k + 2] : SSet.{0}) ⟶ TopCat.toSSet.obj Y) :
    IsSphere (boundaryFace a) := by
  intro i j hij
  apply (FirstHurewicz.simplexIndexEquiv Y k).injective
  change FirstHurewicz.simplexIndex Y k _ = FirstHurewicz.simplexIndex Y k _
  rw [← FirstHurewicz.simplexIndex_face, ← FirstHurewicz.simplexIndex_face,
    simplexIndex_boundaryFace, simplexIndex_boundaryFace]
  erw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
  rw [← Category.assoc, ← Category.assoc, boundary_ι_comp i j hij]

section Square

variable {K : SSet.{0}} (p : TopCat.toSSet.obj Y ⟶ K) {k : ℕ}
  {a : (∂Δ[k + 1] : SSet.{0}) ⟶ TopCat.toSSet.obj Y} {b : Δ[k + 1] ⟶ K}

/-- A filler of the faces solves the lifting problem once its image is the
given simplex of the target. -/
theorem hasLift_of_filler (sq : CommSq a (∂Δ[k + 1]).ι p b)
    (τ : FirstHurewicz.SingularSimplex Y (k + 1))
    (hτ : ∀ i s, τ (FirstHurewicz.simplexFace k i s) = boundaryFace a i s)
    (hb : p.app _ (FirstHurewicz.simplexIndex Y (k + 1) τ) = SSet.yonedaEquiv b) :
    sq.HasLift := by
  let l : Δ[k + 1] ⟶ TopCat.toSSet.obj Y :=
    SSet.yonedaEquiv.symm (FirstHurewicz.simplexIndex Y (k + 1) τ)
  have hl : (∂Δ[k + 1]).ι ≫ l = a := by
    apply SSet.boundary.hom_ext
    intro i
    rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    erw [FirstHurewicz.simplexIndex_face]
    have : τ.comp (FirstHurewicz.simplexFace k i) = boundaryFace a i := ContinuousMap.ext (hτ i)
    rw [this, simplexIndex_boundaryFace, Equiv.symm_apply_apply]
  have hr : l ≫ p = b := by
    rw [SSet.yonedaEquiv_symm_comp, hb, Equiv.symm_apply_apply]
  exact ⟨⟨{ l := l, fac_left := hl, fac_right := hr }⟩⟩

/-- The faces of the image of a filler are the faces of the given simplex. -/
theorem face_image_of_filler (sq : CommSq a (∂Δ[k + 1]).ι p b)
    (τ : FirstHurewicz.SingularSimplex Y (k + 1))
    (hτ : ∀ i s, τ (FirstHurewicz.simplexFace k i s) = boundaryFace a i s) (i : Fin (k + 2)) :
    K.δ i (p.app _ (FirstHurewicz.simplexIndex Y (k + 1) τ)) = K.δ i (SSet.yonedaEquiv b) := by
  rw [← SSet.δ_naturality_apply]
  erw [FirstHurewicz.simplexIndex_face]
  have : τ.comp (FirstHurewicz.simplexFace k i) = boundaryFace a i := ContinuousMap.ext (hτ i)
  rw [this, simplexIndex_boundaryFace, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
    ← SSet.boundary.ι_ι, Category.assoc, ← sq.w, ← Category.assoc]
  rfl

theorem face_boundaryFace (sq : CommSq a (∂Δ[k + 1]).ι p b) (i : Fin (k + 2)) :
    p.app _ (FirstHurewicz.simplexIndex Y k (boundaryFace a i)) = K.δ i (SSet.yonedaEquiv b) := by
  rw [simplexIndex_boundaryFace, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
    ← SSet.boundary.ι_ι, Category.assoc, ← sq.w, ← Category.assoc]
  rfl

end Square


/-! ### The boundary lifting property of the cocycle map -/

section Main

variable {n : ℕ}
  (c : (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (.down ℕ) (n + 2)).obj (ModuleCat.of ℤ ℤ))

/-- The normalized integral cochain of the comparison map, on singular chains. -/
abbrev cochain : FirstHurewicz.Chains Y (n + 2) →ₗ[ℤ] ℤ := normalizedFunctional (n + 2) c

theorem cochain_cocycle :
    (cochain c).comp ((FirstHurewicz.singularComplex Y).d (n + 3) (n + 2)).hom = 0 := by
  ext b
  exact normalizedFunctional_boundary (n + 2) c b

theorem coordinate_eq (τ : FirstHurewicz.SingularSimplex Y (n + 2)) :
    (modelDegreeIso (AddCommGrpCat.of ℤ) (n + 2)).hom
        ((cocycleMap (n + 2) c).app (op ⦋n + 2⦌) (FirstHurewicz.simplexIndex Y (n + 2) τ)) =
      cochain c (FirstHurewicz.simplexChain Y (n + 2) τ) :=
  cocycleMap_coordinate (n + 2) c _

theorem coordinate_injective :
    Function.Injective (modelDegreeIso (AddCommGrpCat.of ℤ) (n + 2)).hom := by
  intro x x' h
  have := congrArg (modelDegreeIso (AddCommGrpCat.of ℤ) (n + 2)).inv h
  simpa only [Iso.hom_inv_id_apply] using this

/-- The comparison map lifts against every simplex boundary. -/
theorem liftsBoundaries [SimplyConnectedSpace Y] (y : Y)
    (e : HomotopyGroup.Pi (n + 2) Y y ≃* Multiplicative ℤ)
    (hπ : ∀ (k : ℕ) (y' : Y), 1 ≤ k → k ≠ n + 2 → Subsingleton (HomotopyGroup.Pi k Y y'))
    (hnorm : IsNormalized y e (cochain c)) :
    LiftsBoundaries (cocycleMap (n + 2) c) := by
  intro m
  cases m with
  | zero =>
    constructor
    intro a b sq
    let l : Δ[0] ⟶ TopCat.toSSet.obj Y :=
      SSet.yonedaEquiv.symm (FirstHurewicz.simplexIndex Y 0 (ContinuousMap.const _ y))
    have hr : l ≫ cocycleMap (n + 2) c = b := by
      apply SSet.yonedaEquiv.injective
      have := model_obj_subsingleton (AddCommGrpCat.of ℤ) (n + 2) 0 (by omega)
      exact Subsingleton.elim _ _
    exact ⟨⟨{ l := l, fac_left := SSet.boundary.hom_ext₀, fac_right := hr }⟩⟩
  | succ m =>
    cases m with
    | zero =>
      constructor
      intro a b sq
      let v : FirstHurewicz.Simplex 0 := SimplexSet.vertex (S := ℝ) (0 : Fin 1)
      let γ : Path (boundaryFace a 1 v) (boundaryFace a 0 v) :=
        (PathConnectedSpace.joined _ _).somePath
      refine hasLift_of_filler _ sq (FirstHurewicz.pathSimplex γ) (fun i s => ?_) ?_
      · rw [FirstHurewicz.simplexZero_eq_vertex s]
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, FirstHurewicz.simplexFace_zero_zero,
            FirstHurewicz.pathSimplex_vertex_one]
          rfl
        · simp only [Fin.mk_one, Fin.isValue, FirstHurewicz.simplexFace_zero_one,
            FirstHurewicz.pathSimplex_vertex_zero]
          rfl
      · have := model_obj_subsingleton (AddCommGrpCat.of ℤ) (n + 2) 1 (by omega)
        exact Subsingleton.elim _ _
    | succ k =>
      constructor
      intro a b sq
      by_cases hlow : k + 2 < n + 2
      · obtain ⟨τ, hτ⟩ := exists_fill_of_isSphere (m := k)
          (fun y' => hπ (k + 1) y' (by omega) (by omega)) (boundaryFace a)
          (boundaryFace_isSphere a)
        refine hasLift_of_filler _ sq τ hτ ?_
        have := model_obj_subsingleton (AddCommGrpCat.of ℤ) (n + 2) (k + 2) hlow
        exact Subsingleton.elim _ _
      by_cases hdeg : k = n
      · subst hdeg
        obtain ⟨τ, hτ, hval⟩ := exists_fill_with_value y e (cochain c) (cochain_cocycle c) hnorm
          (fun y' => hπ (k + 1) y' (by omega) (by omega)) (boundaryFace a)
          (boundaryFace_isSphere a)
          ((modelDegreeIso (AddCommGrpCat.of ℤ) (k + 2)).hom (SSet.yonedaEquiv b))
        refine hasLift_of_filler _ sq τ hτ ?_
        apply coordinate_injective
        rw [coordinate_eq c τ, hval]
      have hhigh : ∀ τ : FirstHurewicz.SingularSimplex Y (k + 2),
          (∀ i s, τ (FirstHurewicz.simplexFace (k + 1) i s) = boundaryFace a i s) →
          (cocycleMap (n + 2) c).app _ (FirstHurewicz.simplexIndex Y (k + 2) τ) =
            SSet.yonedaEquiv b := by
        intro τ hτ
        exact model_eq_of_higher_faces (AddCommGrpCat.of ℤ) (n + 2) (k + 1) (by omega) _ _
          (fun i => face_image_of_filler _ sq τ hτ i.succ)
      by_cases hT : k = n + 1
      · subst hT
        have hsum : sphereSum (cochain c) (boundaryFace a) = 0 := by
          unfold sphereSum
          have hface : ∀ i : Fin (n + 4),
              cochain c (FirstHurewicz.simplexChain Y (n + 2) (boundaryFace a i)) =
                (modelDegreeIso (AddCommGrpCat.of ℤ) (n + 2)).hom
                  ((CategoryTheory.Abelian.DoldKan.Γ.obj
                    (singleComplex (AddCommGrpCat.of ℤ) (n + 2))).δ i (SSet.yonedaEquiv b)) := by
            intro i
            rw [← coordinate_eq c, face_boundaryFace _ sq i]
            rfl
          simp only [hface]
          have h0 := congrArg (modelDegreeIso (AddCommGrpCat.of ℤ) (n + 2)).hom
            (model_alternating_faces (n + 2) (SSet.yonedaEquiv b))
          rw [map_sum, map_zero] at h0
          simpa only [map_zsmul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
            using h0
        obtain ⟨τ, hτ⟩ := exists_fill_of_cocycle_sum_eq_zero y e (cochain c) (cochain_cocycle c)
          hnorm (boundaryFace a) (boundaryFace_isSphere a) hsum
        exact hasLift_of_filler _ sq τ hτ (hhigh τ hτ)
      · obtain ⟨τ, hτ⟩ := exists_fill_of_isSphere (m := k)
          (fun y' => hπ (k + 1) y' (by omega) (by omega)) (boundaryFace a)
          (boundaryFace_isSphere a)
        exact hasLift_of_filler _ sq τ hτ (hhigh τ hτ)

end Main

end

end Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.Lifting
