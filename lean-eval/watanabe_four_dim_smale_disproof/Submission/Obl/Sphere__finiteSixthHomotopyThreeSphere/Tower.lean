import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.IntegerCocycle
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.SerreFiniteType
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.SingularLayer
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.SimplexShape
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.GroupPostnikov
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.TopHomology
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.Connectivity
import Submission.Obl.Sphere__thirdHomotopyCyclic

/-! # Finite generation and torsion in the Whitehead tower of the three-sphere -/

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere

open CategoryTheory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen
open Submission.Lib.SimplicialConnectedCover Submission.Lib.KanPostnikovSection
open Submission.Lib.SimplicialSectionHomology Submission.Lib.SingularPointedClasses
open Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven
open CocycleFibration CocycleFiniteType
noncomputable section

private def nestedCoverIso {S : SSet.{0}} (x : S _⦋0⦌) (k m : ℕ) (hk : k ≤ m) :
    (connectedCover (coverPoint x k) m).toSSet ≅ (connectedCover x m).toSSet where
  hom := { app _ := ↾fun s ↦ ⟨s.val.val, fun j hj θ ↦ congrArg Subtype.val (s.property j hj θ)⟩
           naturality _ _ _ := rfl }
  inv := { app _ := ↾fun s ↦ ⟨⟨s.val, fun j hj θ ↦ s.property j (hj.trans hk) θ⟩,
               fun j hj θ ↦ Subtype.ext (s.property j hj θ)⟩
           naturality _ _ _ := rfl }

private def coeffEquiv (A D : Type) [AddCommGroup A] [AddCommGroup D] (k : ℕ) (e : A ≃+ D) :
    target A k ≅ target D k := by
  let f {A D : Type} [AddCommGroup A] [AddCommGroup D] (f : A →+ D) : target A k ⟶ target D k := {
    app _ := ↾fun x ↦ ⟨fun θ ↦ f (x.val θ), fun θ h ↦ (congrArg f (x.property.1 θ h)).trans f.map_zero,
      fun θ ↦ by simpa only [map_sum, map_zsmul, map_zero] using congrArg f (x.property.2 θ)⟩
    naturality _ _ _ := rfl }
  refine ⟨f e.toAddMonoidHom, f e.symm.toAddMonoidHom, ?_, ?_⟩
  all_goals
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext θ
  · exact e.symm_apply_apply _
  · exact e.apply_symm_apply _

private theorem finiteType_for_finite (A : Type) [AddCommGroup A] [Finite A] (k : ℕ) :
    FiniteType (target A k) :=
  finiteType_of_degreewise_finite _ (fun j ↦ inferInstanceAs (Finite (simplexCocycles A k ⦋j⦌)))

private theorem finiteType_for_cyclic (A : Type) [AddCommGroup A] [IsAddCyclic A] (k : ℕ) :
    FiniteType (target A (k+1)) := by
  cases finite_or_infinite A with
  | inl h => exact finiteType_for_finite A _
  | inr h => exact (finiteType_integer k).ofIso (coeffEquiv ℤ A _ (intCyclicAddEquiv (G := A)))

/-- Removing one homotopy group from a reduced singular cover preserves finite type
if the cocycle space for that group has finite type. -/
theorem nextCoverFiniteType {X : Type} [TopologicalSpace X] (x : X) (n : ℕ)
    (hE : FiniteType (singularCover x (n+1)))
    (hA : FiniteType (target (Additive (HomotopyGroup.Pi (n+2) X x)) (n+2))) :
    FiniteType (singularCover x (n+2)) := by
  let E := singularCover x (n+1)
  let b := coverPoint (vertex x) (n+1)
  let p := skeletonProj E (n+2)
  let B := skeletonQuot E (n+2)
  have : KanComplex (sing (X := X)) := singular_kanComplex _
  have : KanComplex E := cover_kanComplex _ _
  have : Subsingleton (E _⦋0⦌) := cover_subsingleton _ _ (Nat.zero_le _)
  have : E.IsConnected := (isConnected_iff E).mpr ⟨π₀.mk_surjective.subsingleton, ⟨b⟩⟩
  have : KanComplex B := skeletonQuot_kanComplex E _
  have : B.IsConnected := skeletonQuot_isConnected E _
  have : Subsingleton (E.PtSimplex 1 b) := coverPointed_subsingleton _ _ (by omega)
  have : Subsingleton (pointedClasses b 1) := Quot.mk_surjective.subsingleton
  have : Subsingleton (pointedClasses (p.app _ b) 1) :=
    (skeletonQuot_pointedClassesEquiv E (n+2) b (by omega : 1 ≤ n+2)).surjective.subsingleton
  have hb (j : ℕ) : Module.Finite ℤ (B.homology R j : ModuleCat ℤ) := by
    have : Module.Finite ℤ ((target (Additive (HomotopyGroup.Pi (n+2) X x)) (n+2)).homology R j : ModuleCat ℤ) := hA j
    exact Module.Finite.equiv (singularLayerHomologyIso x n j).symm.toLinearEquiv
  have h := SerreFiniteType.finiteType_fiber p (p.app _ b) ((modelCategoryQuillen.fibration_iff _).mp (skeletonProj_fibration E _)) hb hE
  change FiniteType (((Subcomplex.ofSimplex (p.app _ b)).preimage p).toSSet) at h
  rw [show (Subcomplex.ofSimplex (p.app _ b)).preimage p = connectedCover b (n+2) from skeletonProj_fiber E _ b] at h
  exact h.ofIso (nestedCoverIso (vertex x) _ _ (Nat.le_succ _))

private theorem finite_pi_of_torsion_and_cover {X : Type} [TopologicalSpace X] (x : X) (n : ℕ)
    (h : FiniteType (singularCover x (n+1))) (ht : IsMulTorsion (HomotopyGroup.Pi (n+2) X x)) :
    Finite (HomotopyGroup.Pi (n+2) X x) := by
  obtain ⟨f,hf⟩ := coverHomology_surjects_pi x n
  have := h (n+2)
  have hfg := Module.Finite.of_surjective f hf
  change Finite (Additive (HomotopyGroup.Pi (n+2) X x))
  apply Module.finite_of_fg_torsion
  apply isAddTorsion_iff_isTorsion_int.mp
  intro a
  obtain ⟨d,hd,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht a.toMul)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨d,hd,congrArg Additive.ofMul he⟩

private theorem finiteType_two (b : ThreeSphere)
    (low : ∀ i : ℕ, i ≤ 2 → Subsingleton (HomotopyGroup.Pi i ThreeSphere b)) :
    FiniteType (singularCover b 2) := by
  let S := sing (X := ThreeSphere)
  have : PathConnectedSpace ThreeSphere := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_cast; rw [finrank_euclideanSpace_fin]; decide) _ zero_le_one)
  have : S.IsConnected := (isConnected_iff S).mpr
    ⟨(TopCat.zerothHomotopyEquiv (X := TopCat.of ThreeSphere)).surjective.subsingleton, ⟨vertex b⟩⟩
  have : KanComplex S := singular_kanComplex _
  have hS (j : ℕ) : Module.Finite ℤ (S.homology R j : ModuleCat ℤ) := by
    by_cases h₀ : j = 0
    · subst j
      exact Module.Finite.equiv (asIso (S.homology₀ε R)).symm.toLinearEquiv
    by_cases h₃ : j = 3
    · subst j
      exact Module.Finite.equiv topHomologyIso.some.symm.toLinearEquiv
    have : Subsingleton (S.homology R j : ModuleCat ℤ) :=
      Mathoverflow1973.SphereHomology.unitSphere_homology_subsingleton 2 j h₀ h₃
    infer_instance
  have hs (i : ℕ) (hi : i+1 ≤ 2) : Subsingleton (pointedClasses (vertex b) (i+1)) := by
    have := low _ hi
    obtain ⟨e,he⟩ := simplex_cube_pair (i+1)
    exact (classesEquivPiOfHomeomorph (X := TopCat.of ThreeSphere) b e he).injective.subsingleton
  intro j
  have := cover_homology_iso (X := S) (vertex b) 2 hs j
  have := hS j
  exact Module.Finite.equiv (asIso (SSet.homologyMap (connectedCover (vertex b) 2).ι R j)).symm.toLinearEquiv

theorem finite_sixth_by_tower (b : ThreeSphere) : Finite (HomotopyGroup.Pi 6 ThreeSphere b) := by
  have low (i : ℕ) (hi : i ≤ 2) : Subsingleton (HomotopyGroup.Pi i ThreeSphere b) :=
    subsingleton_pi_sphere_of_lt (by rw [finrank_euclideanSpace_fin]; omega) b
  have c₃ := Submission.Sphere.thirdHomotopyCyclic b (low 1 (by decide)) (low 2 (by decide))
  have h₃ := nextCoverFiniteType b 1 (finiteType_two b low)
    (finiteType_for_cyclic (Additive (HomotopyGroup.Pi 3 ThreeSphere b)) 2)
  have f₄ := finite_pi_of_torsion_and_cover b 2 h₃ (sphere_higher_pi_torsion 4 (by decide) b)
  have : Finite (Additive (HomotopyGroup.Pi 4 ThreeSphere b)) := f₄
  have h₄ := nextCoverFiniteType b 2 h₃ (finiteType_for_finite (Additive (HomotopyGroup.Pi 4 ThreeSphere b)) 4)
  have f₅ := finite_pi_of_torsion_and_cover b 3 h₄ (sphere_higher_pi_torsion 5 (by decide) b)
  have : Finite (Additive (HomotopyGroup.Pi 5 ThreeSphere b)) := f₅
  have h₅ := nextCoverFiniteType b 3 h₄ (finiteType_for_finite (Additive (HomotopyGroup.Pi 5 ThreeSphere b)) 5)
  exact finite_pi_of_torsion_and_cover b 4 h₅ (sphere_higher_pi_torsion 6 (by decide) b)

end
end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere
