import Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.CoverHomotopy
import Submission.Obl.hs304_locally_finite_cover_rational_homology
import Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.DeckHomotopy

/-! Assemble the homology and higher homotopy comparisons for one fixed covering model. -/

namespace Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison

open CategoryTheory

noncomputable section

variable {F C W : TopCat.{0}}

/-- A weak comparison to a CW model, followed by a rationally trivial universal
cover, gives the common model needed in the frozen theorem. -/
theorem comparison_of_cover [PathConnectedSpace C] [T2Space C]
    [Topology.CWComplex (Set.univ : Set C)]
    [SimplyConnectedSpace W]
    (e : C(C, F)) (he : Function.Surjective e)
    (hepi : ∀ (r : ℕ) (c : C), Function.Bijective
      (Submission.Lib.HS304HomotopyMaps.inducedMapHom (r + 1) c e))
    (hehom : ∀ q : ℕ, Function.Bijective
      ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ)
        (q + 1)).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom e)).hom))
    (p : C(W, C)) (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hfinite : ∀ s : Finset (deck (p : W → C)),
      Finite (Subgroup.closure (s : Set (deck (p : W → C)))))
    (hhom : ∀ g : deck (p : W → C),
      ((g : W ≃ₜ W) : C(W, W)).Homotopic (ContinuousMap.id W)) :
    (∀ q : ℕ, Nonempty
      ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ)
        (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj W) ≃ₗ[ℚ]
      (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ)
        (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj F))) ∧
    (∀ (r : ℕ) (z : F), ∃ w : W,
      Nonempty (HomotopyGroup.Pi (r + 2) W w ≃* HomotopyGroup.Pi (r + 2) F z)) := by
  constructor
  · intro q
    let H := (AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
      (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)
    exact ⟨(LinearEquiv.ofBijective (H.map (TopCat.ofHom p)).hom
      (Submission.hs304_locally_finite_cover_rational_homology C W inferInstance
        inferInstance ⟨inferInstance⟩ inferInstance p hp hs hfinite hhom (q + 1))).trans
        (LinearEquiv.ofBijective (H.map (TopCat.ofHom e)).hom (hehom q))⟩
  · intro r z
    obtain ⟨c, rfl⟩ := he z
    obtain ⟨w, rfl⟩ := hs c
    exact ⟨w, ⟨(coveringPiMulEquiv p hp r w).trans
      (MulEquiv.ofBijective
        (Submission.Lib.HS304HomotopyMaps.inducedMapHom (r + 1) (p w) e)
        (hepi r (p w)))⟩⟩

/-- Evaluation loops on the base supply homotopic deck maps in the preceding
comparison theorem. -/
theorem comparison_of_evaluation [PathConnectedSpace C] [T2Space C]
    [Topology.CWComplex (Set.univ : Set C)]
    [SimplyConnectedSpace W]
    (e : C(C, F)) (he : Function.Surjective e)
    (hepi : ∀ (r : ℕ) (c : C), Function.Bijective
      (Submission.Lib.HS304HomotopyMaps.inducedMapHom (r + 1) c e))
    (hehom : ∀ q : ℕ, Function.Bijective
      ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ)
        (q + 1)).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom e)).hom))
    (p : C(W, C)) (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hfinite : ∀ s : Finset (deck (p : W → C)),
      Finite (Subgroup.closure (s : Set (deck (p : W → C)))))
    (heval : ∀ c : C, ∀ γ : Path c c,
      ∃ H : (ContinuousMap.id C).Homotopy (ContinuousMap.id C),
        (H.evalAt c).Homotopic γ) :
    (∀ q : ℕ, Nonempty
      ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ)
        (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj W) ≃ₗ[ℚ]
      (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ)
        (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj F))) ∧
    (∀ (r : ℕ) (z : F), ∃ w : W,
      Nonempty (HomotopyGroup.Pi (r + 2) W w ≃* HomotopyGroup.Pi (r + 2) F z)) := by
  classical
  apply comparison_of_cover e he hepi hehom p hp hs hfinite
  intro g
  let w : W := Classical.arbitrary W
  exact deck_homotopic_id_of_evaluation p hp w (heval (p w)) g

end

end Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison
