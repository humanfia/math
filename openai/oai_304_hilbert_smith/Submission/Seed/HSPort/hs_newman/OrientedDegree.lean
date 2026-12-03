-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/OrientedDegree.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.BrouwerDegree
public import Submission.Seed.HSPort.hs_newman.DegreeOne
public import Submission.Seed.HSPort.hs_newman.RelativeDegreeFormula

/-!
# Brouwer degree in the Euclidean orientation

This supplies the degree-one conclusion together with the exact relative
homology interpretation for the same concrete degree function.
-/

public section

open Set Function

noncomputable section

namespace Submission.Seed.HSPort.hs_newman

/-- The degree function whose relative coefficients use the standard local orientation. -/
def orientedDegree (A : Set (EuclideanSpace ℝ (Fin 3))) (hA : IsOpen A) :=
  brouwerDegree hA (Relative.orientedEuclideanCoordinate 1)

/-- A singleton identity fiber forces degree one throughout a connected
set of targets avoiding the boundary image. -/
theorem orientedDegree_eq_one (A : Set (EuclideanSpace ℝ (Fin 3))) (hA : IsOpen A)
    (f : A → EuclideanSpace ℝ (Fin 3)) (hf : Continuous f)
    (W : Set A) (hW : IsOpen W) (hWc : IsCompact (closure W))
    (D : Set (EuclideanSpace ℝ (Fin 3))) (hD : IsConnected D) (havoid : Disjoint D (f '' frontier W))
    (z : A) (hzW : z ∈ W) (hfzD : f z ∈ D)
    (hsingle : ∀ x ∈ W, f x = f z → x = z)
    (hlocal : ∃ U : Set A, IsOpen U ∧ z ∈ U ∧ U ⊆ W ∧ ∀ x ∈ U, f x = x.val) :
    ∀ y ∈ D, orientedDegree A hA f W y = 1 := by
  apply degree_one_of_axioms A hA (orientedDegree A hA)
    (brouwerDegree_identity hA 1 (Relative.orientedEuclideanCoordinate 1))
    (brouwerDegree_add hA 2 (Relative.orientedEuclideanCoordinate 1))
    (brouwerDegree_homotopy hA (Relative.orientedEuclideanCoordinate 1))
    f hf W hW hWc D hD havoid z hzW hfzD hsingle hlocal

/-- A chosen compactification computes the oriented degree. -/
theorem orientedDegree_eq (A : Set (EuclideanSpace ℝ (Fin 3))) (hA : IsOpen A)
    (f : A → EuclideanSpace ℝ (Fin 3)) (hf : Continuous f)
    (W : Set A) (hW : IsOpen W) (hWc : IsCompact (closure W))
    (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∉ f '' frontier W)
    (D : CompactifiedLocalMap (ambientSet W) (ambientClosureMap W hWc ⟨f, hf⟩) y) :
    orientedDegree A hA f W y = D.degree (Relative.orientedEuclideanCoordinate 1) :=
  brouwerDegree_eq hA (Relative.orientedEuclideanCoordinate 1) f hf W hW hWc y hy D

/-- The oriented degree is the relative coefficient of its compact-support class. -/
theorem orientedDegree_eq_relative (A : Set (EuclideanSpace ℝ (Fin 3))) (hA : IsOpen A)
    (f : A → EuclideanSpace ℝ (Fin 3)) (hf : Continuous f)
    (W : Set A) (hW : IsOpen W) (hWc : IsCompact (closure W))
    (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∉ f '' frontier W)
    (D : CompactifiedLocalMap (ambientSet W) (ambientClosureMap W hWc ⟨f, hf⟩) y)
    (K V : Set (EuclideanSpace ℝ (Fin 3))) (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) (hVW : V ⊆ ambientSet W)
    (hfiber : ∀ x : closure (ambientSet W), x.val ∈ ambientSet W →
      ambientClosureMap W hWc ⟨f, hf⟩ x = y → x.val ∈ K)
    (hg : MapsTo (Relative.closureMapRestriction (ambientClosureMap W hWc ⟨f, hf⟩) hVW)
      ((Subtype.val : V → _) ⁻¹' Kᶜ) ({y}ᶜ)) :
    orientedDegree A hA f W y = Relative.pointEquiv 1 y
      (Relative.homologyMap (Relative.closureMapRestriction (ambientClosureMap W hWc ⟨f, hf⟩) hVW)
        ((Subtype.val : V → _) ⁻¹' Kᶜ) ({y}ᶜ) hg 3
        (Relative.openSupportClass K V hK hV hKV 3 ((Relative.orientedEuclideanCoordinate 1).symm 1))) := by
  rw [orientedDegree_eq A hA f hf W hW hWc y hy D]
  exact Relative.localDegree_eq_pointEquiv_pushforward 1 D K hK hV hKV hVW hfiber hg

end Submission.Seed.HSPort.hs_newman
