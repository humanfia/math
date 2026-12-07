import Submission.Obl.hs304_simply_connected_delooping_rational_acyclic.PathTopology

/-! Rational acyclicity of the pullback of the based path fibration to a
contractible space. -/

noncomputable section

namespace Submission.Obl.hs304_simply_connected_delooping_rational_acyclic

open CategoryTheory AlgebraicTopology
open scoped ContinuousMap unitInterval
open Submission.Obl.hs304_postnikov_mapping_fiber_homotopy

abbrev rationalHomologyFunctor (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)

abbrev RationalHomology (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (rationalHomologyFunctor n).obj (TopCat.of X)

variable {X Y K : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]

/-- Homotopy domination transfers vanishing of singular homology. -/
theorem rationalHomology_subsingleton_of_dominated (i : C(X, Y)) (r : C(Y, X))
    (h : (i.comp r).Homotopic (ContinuousMap.id Y)) (n : ℕ)
    [Subsingleton (RationalHomology X n)] : Subsingleton (RationalHomology Y n) := by
  obtain ⟨H⟩ := h
  let F := rationalHomologyFunctor n
  have he : F.map (TopCat.ofHom r) ≫ F.map (TopCat.ofHom i) = 𝟙 (F.obj (TopCat.of Y)) := by
    rw [← F.map_comp]
    have hh := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (C := ModuleCat.{0} ℚ)
      (f := TopCat.ofHom (i.comp r)) (g := 𝟙 (TopCat.of Y)) H (ModuleCat.of ℚ ℚ) n
    exact hh.trans (F.map_id _)
  refine ⟨fun a b => ?_⟩
  have ha := congrArg (fun f : F.obj (TopCat.of Y) ⟶ F.obj (TopCat.of Y) => f.hom a) he
  have hb := congrArg (fun f : F.obj (TopCat.of Y) ⟶ F.obj (TopCat.of Y) => f.hom b) he
  exact ha.symm.trans ((congrArg (F.map (TopCat.ofHom i)).hom
    (Subsingleton.elim _ _)).trans hb)

/-- A path homotopy is a path in the compact-open path space. -/
theorem pathSpace_pathConnected [SimplyConnectedSpace X] (a b : X) :
    PathConnectedSpace (Path a b) where
  nonempty := ⟨PathConnectedSpace.somePath a b⟩
  joined p q := by
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p q
    refine ⟨⟨⟨fun t => H.eval t, ?_⟩, Path.Homotopy.eval_zero H,
      Path.Homotopy.eval_one H⟩⟩
    apply Path.continuous_uncurry_iff.mp
    exact H.continuous

/-- Homotopy domination also transfers path connectedness. -/
theorem pathConnected_of_dominated (i : C(X, Y)) (r : C(Y, X))
    (h : (i.comp r).Homotopic (ContinuousMap.id Y)) [PathConnectedSpace X] :
    PathConnectedSpace Y := by
  obtain ⟨a⟩ := PathConnectedSpace.nonempty (X := X)
  obtain ⟨H⟩ := h
  refine { nonempty := ⟨i a⟩, joined := ?_ }
  intro y z
  exact ⟨((H.evalAt y).symm.trans
    ((PathConnectedSpace.somePath (r y) (r z)).map i.continuous)).trans (H.evalAt z)⟩

/-- Pulling the based path fibration back over a contractible domain gives
a path connected space when the target is simply connected. -/
theorem homotopyFiber_pathConnected [ContractibleSpace K] [SimplyConnectedSpace X]
    (f : C(K, X)) (x : X) : PathConnectedSpace (HomotopyFiber.Fiber f x) := by
  obtain ⟨k, ⟨H⟩⟩ := id_nullhomotopic K
  obtain ⟨r, hr⟩ := homotopyFiber_dominated f x k H
  letI := pathSpace_pathConnected (f k) x
  exact pathConnected_of_dominated (fiberInclusion f x k) r hr

/-- Every such pullback is rationally acyclic if the loop space is. -/
theorem homotopyFiber_rationalAcyclic [ContractibleSpace K] [PathConnectedSpace X]
    (f : C(K, X)) (x : X)
    (h : ∀ n : ℕ, Subsingleton (RationalHomology (Path x x) (n + 1))) (n : ℕ) :
    Subsingleton (RationalHomology (HomotopyFiber.Fiber f x) (n + 1)) := by
  obtain ⟨k, ⟨H⟩⟩ := id_nullhomotopic K
  obtain ⟨r, hr⟩ := homotopyFiber_dominated f x k H
  let e := pathSpaceEquiv (c := x) (PathConnectedSpace.somePath x (f k))
  letI := h n
  letI : Subsingleton (RationalHomology (Path (f k) x) (n + 1)) :=
    rationalHomology_subsingleton_of_dominated e.invFun e.toFun e.left_inv (n + 1)
  exact rationalHomology_subsingleton_of_dominated (fiberInclusion f x k) r hr (n + 1)

end Submission.Obl.hs304_simply_connected_delooping_rational_acyclic
