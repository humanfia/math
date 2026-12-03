-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/Local.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s o008 branch, commit ced747d, Local.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.Excision
import all LeanPool.HopfProblem.Recognition.Smale9
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology2
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1

/-!
# Euclidean local homology

The punctured-space deformation retraction and the integral homology of spheres
come from `LeanPool.HopfProblem.Recognition.Smale9` and
`LeanPool.HopfProblem.HomologyTheory.SphereHomology2`.
-/

public section

set_option autoImplicit false

open Set Function Mathoverflow1973

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

/-- Translation identifies a puncture at any point with the puncture at zero. -/
@[expose] def punctureCenter {E : Type} [NormedAddCommGroup E] (x : E) :
    ↥({x}ᶜ : Set E) ≃ₜ {u : E // u ≠ 0} :=
  (Homeomorph.subRight x).subtype (fun y => by simp [sub_eq_zero])

/-- Top-dimensional integral local homology of Euclidean space of dimension at
least two, with a consistent coordinate choice obtained by translation. -/
def pointEquiv (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    homology ({x}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) ≃ₗ[ℤ] ℤ :=
  (boundaryEquiv ({x}ᶜ) (n + 1) (Nat.succ_pos n)).trans
    ((PeriodTorusHigherHomology.homeomorphHomologyEquiv (punctureCenter x) (n + 1)).trans
      ((PeriodTorusHigherHomology.homotopyEquivHomologyEquiv
          (Smale.PuncturedRadial.sphereHomotopyEquiv
            (N := EuclideanSpace ℝ (Fin (n + 2))) 1 zero_lt_one) (n + 1)).symm.trans
        (SphereHomology.unitSphereHomologyTopEquiv n)))

/-- The chosen Euclidean local orientation class. -/
@[expose] def pointClass (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    homology ({x}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) :=
  (pointEquiv n x).symm 1

theorem pointEquiv_pointClass (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    pointEquiv n x (pointClass n x) = 1 := (pointEquiv n x).apply_symm_apply 1

theorem pointClass_ne_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    pointClass n x ≠ 0 := by
  intro h
  have h1 := pointEquiv_pointClass n x
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- Every local class is a unique integer multiple of the orientation class. -/
theorem pointClass_generates (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 2)))
    (a : homology ({x}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2)) :
    a = (pointEquiv n x a) • pointClass n x := by
  apply (pointEquiv n x).injective
  simp [pointEquiv_pointClass]

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
