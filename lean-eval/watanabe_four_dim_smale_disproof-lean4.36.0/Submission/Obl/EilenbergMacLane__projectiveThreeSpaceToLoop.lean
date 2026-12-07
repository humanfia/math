import Submission.Obl.Sphere__orientationFiberConnectivity.Generator
import Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop.Cells
import Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop.Hopf
import Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop.PathLifting
import Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop.Chains

namespace Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop

open scoped Topology
open Submission.Lib.PathFiber Submission.Lib.PrincipalDelooping
open Submission.Obl.Sphere__orientationFiberConnectivity (simplyConnected_of_pi_one bijective_of_hits_generator)

noncomputable section

private theorem homology_of_fiber {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (v : C(X,Y)) (b : X) [PathConnectedSpace Y] [PathConnectedSpace (Space v (v b))]
    (hf : ∀ n, n ≤ 6 → Subsingleton (π_ n (Space v (v b)) (basepoint v b))) (j : ℕ) (hj : j ≤ 6) :
    Function.Bijective (integralMap v j) := by
  have hp (n : ℕ) (hn : n ≤ j+1) : LiftsCubes (endpoint v) n := by
    apply endpoint_lift v (v b)
    intro g
    cases n with
    | zero =>
      refine ⟨ContinuousMap.const _ (basepoint v b),fun u ↦ ?_⟩
      obtain ⟨a,_⟩ := u.2
      exact a.elim0
    | succ n =>
      have := hf n (by omega)
      exact extends_cube_boundary (basepoint v b) g
  have hs := bijective_homotopyEquiv (totalEquiv v).symm j
  have he := bijective_of_liftsCubes (endpoint v) (constantSection v b) j hp
  change Function.Bijective (integralMap ((endpoint v).comp (constantSection v)) j)
  rw [integralMap_comp]
  exact he.comp hs

private theorem projective_comparison {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) (e : π_ 2 X x ≃* Multiplicative ℤ)
    (hX : ∀ n, 1 ≤ n → n ≠ 2 → Subsingleton (π_ n X x)) :
    ∃ v : C(Projective,X), ∀ j : ℕ, j ≤ 6 → Function.Bijective (integralMap v j) := by
  have := hX 3 (by decide) (by decide)
  have := hX 5 (by decide) (by decide)
  obtain ⟨⟨g⟩,hg⟩ := e.surjective (Multiplicative.ofAdd 1)
  obtain ⟨v,b,a,hb,ha⟩ := realizes_projective g
  subst x
  have : IsCyclic (π_ 2 Projective b) :=
    isCyclic_of_surjective (piTwoProjective b).symm (piTwoProjective b).symm.surjective
  let F := piMap (N := Fin 2) v (x := b) rfl
  have hgen : (e.toMonoidHom.comp F) ⟦a⟧ = Multiplicative.ofAdd 1 :=
    (congrArg e (congrArg Quotient.mk'' ha)).trans hg
  have hF : Function.Bijective F := by
    have h := bijective_of_hits_generator _ _ hgen
    refine ⟨fun _ _ hxy ↦ h.1 (congrArg e hxy), fun z ↦ ?_⟩
    obtain ⟨w,hw⟩ := h.2 (e z)
    exact ⟨w,e.injective hw⟩
  have : SimplyConnectedSpace Projective := projective_simplyConnected
  have : PathConnectedSpace (Space v (v b)) := pathConnected_fiber v b
  refine ⟨v,homology_of_fiber v b ?_⟩
  intro n hn
  by_cases hz : n = 0
  · subst n
    exact HomotopyGroup.pi0EquivZerothHomotopy.injective.subsingleton
  have : NeZero n := ⟨hz⟩
  apply subsingleton_pi_fiber
  · by_cases ht : n = 2
    · subst n
      exact hF.1
    · have : Subsingleton (π_ n Projective b) := by
        by_cases ho : n = 1
        · subst n
          exact HomotopyGroup.pi1EquivFundamentalGroup.injective.subsingleton
        · exact subsingleton_pi_projective b n (by omega) hn
      exact fun _ _ _ ↦ Subsingleton.elim ..
  · by_cases ht : n = 1
    · subst n
      exact hF.2
    · have := hX (n+1) (by omega) (by omega)
      exact fun _ ↦ ⟨1,Subsingleton.elim ..⟩

private theorem loop_comparison (B : TopCat.{0}) (y : B) [SimplyConnectedSpace B]
    (e : π_ 3 B y ≃* Multiplicative ℤ)
    (hB : ∀ n, 2 ≤ n → n ≠ 3 → Subsingleton (π_ n B y)) :
    ∃ v : C(Projective,Path y y), ∀ j : ℕ, j ≤ 6 → Function.Bijective (integralMap v j) := by
  have hL (n : ℕ) (hn : 1 ≤ n) (h : n ≠ 2) : Subsingleton (π_ n (Path y y) (Path.refl y)) := by
    have : NeZero n := ⟨by omega⟩
    have := hB (n+1) (by omega) (by omega)
    exact (piLoopShift n y).injective.subsingleton
  have : PathConnectedSpace (Path y y) := by
    refine ⟨⟨Path.refl y⟩, fun p q ↦ ?_⟩
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p q
    exact ⟨⟨⟨H.eval,Path.continuous_uncurry_iff.mp H.continuous⟩,H.eval_zero,H.eval_one⟩⟩
  have := hL 1 (by decide) (by decide)
  have := simplyConnected_of_pi_one (Path.refl y)
  exact projective_comparison _ ((piLoopShift 2 y).trans e) hL

end
end Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop

theorem Submission.EilenbergMacLane.projectiveThreeSpaceToLoop : ∀ (B : TopCat.{0}) (y : B), SimplyConnectedSpace B → Nonempty ((HomotopyGroup.Pi 3 B y) ≃* Multiplicative ℤ) → (∀ i : ℕ, 2 ≤ i → i ≠ 3 → Subsingleton (HomotopyGroup.Pi i B y)) → ∃ v : C((Projectivization ℂ (EuclideanSpace ℂ (Fin 4))), Path y y), ∀ j : ℕ, j ≤ 6 → Function.Bijective (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom v)) (ModuleCat.of ℤ ℤ) j).hom := by
  rintro B y hB ⟨e⟩ h
  exact Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop.loop_comparison B y e h
