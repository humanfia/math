import Mathlib
import Submission.Lib.LoopClutching
import Submission.Lib.LoopActionReduction
import Submission.Lib.SingularCocycles
import Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel.Detection

/-! # Finiteness of the kernel and cokernel of the equatorial loop action -/

namespace Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel

open Submission.Lib.LoopClutching (overlap)
open Submission.Lib.LoopActionReduction (reducedAction overlap_reduced finite_kernel_cokernel_cyclic)
open CategoryTheory HomologicalComplex Mathoverflow1973.FirstHurewicz

noncomputable section

variable {B : Type} [TopologicalSpace B] {y : B}

private abbrev FiniteOverlap (τ : C(SphereTwo, Path y y)) (n : ℕ) :=
  Finite (overlap τ n).ker ∧
    Finite ((H (Path y y) n × H (Path y y) n) ⧸ (overlap τ n).range)

private theorem liftFiniteness (τ : C(SphereTwo, Path y y)) (n : ℕ)
    [Finite (reducedAction τ n).ker] [Finite (H (Path y y) n ⧸ (reducedAction τ n).range)] :
    FiniteOverlap τ n := by
  obtain ⟨⟨e⟩, ⟨f⟩⟩ := overlap_reduced spherePoint τ n
  exact ⟨Finite.of_equiv _ e.symm.toEquiv, Finite.of_equiv _ f.symm.toEquiv⟩

private theorem cyclicDegree (τ : C(SphereTwo, Path y y)) (j : ℕ)
    (e : H (Path y y) j ≃+ ℤ) (f : H (Path y y) (j+2) ≃+ ℤ)
    (hne : reducedAction τ (j+2) ≠ 0) : FiniteOverlap τ (j+2) := by
  obtain ⟨hker,hcoker⟩ := finite_kernel_cokernel_cyclic ((sphereProjectionKernel _ j).trans e)
    f (reducedAction τ (j+2)) hne
  have : Subsingleton (reducedAction τ (j+2)).ker := hker
  have : Finite (H (Path y y) (j+2) ⧸ (reducedAction τ (j+2)).range) := hcoker
  exact liftFiniteness τ (j+2)

private theorem trivialDegree (τ : C(SphereTwo, Path y y)) (j : ℕ)
    [Subsingleton (H (Path y y) j)] [Subsingleton (H (Path y y) (j+2))] :
    FiniteOverlap τ (j+2) := by
  have : Subsingleton (reducedAction τ (j+2)).ker :=
    ⟨fun x y ↦ Subtype.ext ((sphereProjectionKernel _ j).injective (Subsingleton.elim _ _))⟩
  exact liftFiniteness τ (j+2)

/-- Surjectivity hits a generator with vanishing projection. The cyclic projection
kernel then maps injectively, so the nonzero sphere slice detects the loop family. -/
private theorem degreeTwo [SimplyConnectedSpace B] (τ : C(SphereTwo, Path y y))
    (e₀ : H (Path y y) 0 ≃+ ℤ) (e₂ : H (Path y y) 2 ≃+ ℤ)
    (hs : Function.Surjective (overlap τ 2)) : reducedAction τ 2 ≠ 0 ∧ inducedAdd τ 2 ≠ 0 := by
  let b := e₂.symm 1
  have hb : b ≠ 0 := by
    intro h
    exact one_ne_zero ((e₂.apply_symm_apply 1).symm.trans ((congrArg e₂ h).trans (map_zero e₂)))
  obtain ⟨z,hz⟩ := hs (0,-b)
  let d : (inducedAdd (ContinuousMap.snd : C(SphereTwo × Path y y, Path y y)) 2).ker :=
    ⟨z,congrArg Prod.fst hz⟩
  have hd : reducedAction τ 2 d = b := neg_inj.mp (congrArg Prod.snd hz)
  have hn : reducedAction τ 2 ≠ 0 := by
    intro h
    rw [h] at hd
    exact hb hd.symm
  have : Subsingleton (reducedAction τ 2).ker := (finite_kernel_cokernel_cyclic ((sphereProjectionKernel _ 0).trans e₀) e₂
    (reducedAction τ 2) hn).1
  refine ⟨hn, ?_⟩
  intro h
  obtain ⟨u,hu,a,ha⟩ := sphereCoordinate τ
  have hzero : reducedAction τ 2 u = 0 := ha.trans ((DFunLike.congr_fun h a).trans rfl)
  exact hu (congrArg Subtype.val (Subsingleton.elim (⟨u,hzero⟩ : (reducedAction τ 2).ker) 0))

/-- Extend a generator of the dual of H₂ to singular chains and evaluate its
square and cube on the cycles of the iterated loop action. -/
private theorem higherDegrees [SimplyConnectedSpace B] (τ : C(SphereTwo, Path y y))
    (e₂ : H (Path y y) 2 ≃+ ℤ) (hτ : inducedAdd τ 2 ≠ 0) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    reducedAction τ (2*(k+1)) ≠ 0 := by
  let C := singularComplex (Path y y)
  let A := ModuleCat.of ℤ ℤ
  let f : C.homology 2 ⟶ A := ModuleCat.ofHom e₂.toIntLinearEquiv.toLinearMap
  let : Module.Free ℤ (C.X 1) := Submission.Lib.SingularCocycles.free_chains _ 1
  obtain ⟨Z, hZ⟩ := Submission.Lib.SingularCocycles.exists_chain_map_to_single C 1 A f
  have hi : Function.Injective (homologyMap Z 2).hom := by
    intro x x' h
    apply e₂.injective
    change f.hom x = f.hom x'
    rw [← hZ]
    exact congrArg (singleObjHomologySelfIso _ 2 A).hom.hom h
  obtain ⟨z,hp,ha⟩ := detected_loop_action τ hτ Z hi k hk
  intro h
  exact ha (DFunLike.congr_fun h ⟨z,hp⟩)

private theorem finiteRange [SimplyConnectedSpace B] (τ : C(SphereTwo, Path y y))
    (hH : ∀ j : ℕ, j ≤ 6 → (Even j → Nonempty (H (Path y y) j ≃+ ℤ)) ∧
      (Odd j → Subsingleton (H (Path y y) j)))
    (hs : Function.Surjective (overlap τ 2)) (n : ℕ) (hn : 2 ≤ n) (hn' : n < 6) :
    Finite (overlap τ n).ker ∧
      Finite ((H (Path y y) (n+1) × H (Path y y) (n+1)) ⧸ (overlap τ (n+1)).range) := by
  let evenEquiv (j : ℕ) (h : j ≤ 6) (p : Even j) := ((hH j h).1 p).some
  let e₀ := evenEquiv 0 (by decide) (by decide)
  let e₂ := evenEquiv 2 (by decide) (by decide)
  let e₄ := evenEquiv 4 (by decide) (by decide)
  let e₆ := evenEquiv 6 (by decide) (by decide)
  obtain ⟨h₂,hτ⟩ := degreeTwo τ e₀ e₂ hs
  have d₂ := cyclicDegree τ 0 e₀ e₂ h₂
  have d₄ := cyclicDegree τ 2 e₂ e₄ (higherDegrees τ e₂ hτ 1 (Or.inl rfl))
  have d₆ := cyclicDegree τ 4 e₄ e₆ (higherDegrees τ e₂ hτ 2 (Or.inr rfl))
  have := (hH 1 (by decide)).2 (by decide)
  have := (hH 3 (by decide)).2 (by decide)
  have := (hH 5 (by decide)).2 (by decide)
  have d₃ := trivialDegree τ 1
  have d₅ := trivialDegree τ 3
  interval_cases n
  · exact ⟨d₂.1,d₃.2⟩
  · exact ⟨d₃.1,d₄.2⟩
  · exact ⟨d₄.1,d₅.2⟩
  · exact ⟨d₅.1,d₆.2⟩

end
end Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel

theorem Submission.LoopSpace.equatorialActionFiniteKernelCokernel :
    ∀ (B : TopCat.{0}) (y : B) (τ : C((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), Path y y)),
      SimplyConnectedSpace B →
      (∀ j : ℕ, j ≤ 6 →
        (Even j → Nonempty (Submission.Lib.LoopClutching.H (Path y y) j ≃+ ℤ)) ∧
        (Odd j → Subsingleton (Submission.Lib.LoopClutching.H (Path y y) j))) →
      Function.Surjective (Submission.Lib.LoopClutching.overlap τ 2) →
      ∀ n : ℕ, 2 ≤ n → n < 6 →
        Finite (Submission.Lib.LoopClutching.overlap τ n).ker ∧
        Finite ((Submission.Lib.LoopClutching.H (Path y y) (n+1) ×
          Submission.Lib.LoopClutching.H (Path y y) (n+1)) ⧸
          (Submission.Lib.LoopClutching.overlap τ (n+1)).range) := by
  intro B y τ hB
  exact Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel.finiteRange τ
