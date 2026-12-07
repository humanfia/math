-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/EmbeddedOrientation.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.EmbeddedSupportClass
public import Submission.Seed.HSPort.hs_newman.Cyclic.GermActions

public section

set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Relative

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [T1Space X] [T1Space Y]

theorem embeddedEuclideanCoordinate_locallyRepresented [LocallyCompactSpace X]
    (n : ℕ) (i : C(X, EuclideanSpace ℝ (Fin (n + 2)))) (hi : IsOpenEmbedding i) :
    Cyclic.Relative.LocallyRepresented
      (fun x => (embeddedEuclideanCoordinate n i hi x).symm 1) := by
  intro x
  obtain ⟨K, _, hKn, a, ha⟩ := embeddedEuclideanCoordinate_compactlyRepresented n i hi x
  exact ⟨K, hKn, a, ha⟩

theorem homologyMap_family_of_push_eq {n : ℕ} (g : Y ≃ₜ Y)
    (s : Cyclic.Relative.LocalFamily Y n)
    (hs : Cyclic.Relative.pushLocalFamily g s = s) (x y : Y) (hxy : g x = y)
    (hm : MapsTo g ({x}ᶜ) ({y}ᶜ)) :
    homologyMap (g : C(Y, Y)) ({x}ᶜ) ({y}ᶜ) hm n (s x) = s y := by
  subst y
  exact Cyclic.Relative.homeomorphPointEquiv_apply_of_push_eq g s hs x

/-- Preservation of the standard local orientation passes along a compatible
open embedding of an invariant source domain. -/
theorem embeddedEuclideanCoordinate_preserved
    (n : ℕ) (j : C(X, Y)) (hj : IsOpenEmbedding j)
    (i : C(Y, EuclideanSpace ℝ (Fin (n + 2)))) (hi : IsOpenEmbedding i)
    (gX : X ≃ₜ X) (gY : Y ≃ₜ Y) (hc : ∀ x, gY (j x) = j (gX x))
    (hp : Cyclic.Relative.pushLocalFamily gY
      (fun y => (embeddedEuclideanCoordinate n i hi y).symm 1) =
        fun y => (embeddedEuclideanCoordinate n i hi y).symm 1) :
    Cyclic.Relative.pushLocalFamily gX
      (fun x => (embeddedEuclideanCoordinate n (i.comp j) (hi.comp hj) x).symm 1) =
        fun x => (embeddedEuclideanCoordinate n (i.comp j) (hi.comp hj) x).symm 1 := by
  apply (Cyclic.Relative.pushLocalFamily_eq_iff _ _).mpr
  intro x
  have hcomp : j.comp (gX : C(X, X)) = (gY : C(Y, Y)).comp j := by
    ext z
    exact (hc z).symm
  have hm : MapsTo gY ({j x}ᶜ) ({j (gX x)}ᶜ) := by
    intro z hz he
    apply hz
    exact gY.injective (he.trans (hc x).symm)
  have hnat : (openEmbeddingPointEquiv j hj (gX x) (n + 2)).toLinearMap.comp
      (Cyclic.Relative.homeomorphPointEquiv gX x (n + 2)).toLinearMap =
      (homologyMap (gY : C(Y, Y)) ({j x}ᶜ) ({j (gX x)}ᶜ) hm (n + 2)).comp
        (openEmbeddingPointEquiv j hj x (n + 2)).toLinearMap := by
    ext a
    change openEmbeddingPointEquiv j hj (gX x) (n + 2)
      (Cyclic.Relative.homeomorphPointEquiv gX x (n + 2) a) =
      homologyMap (gY : C(Y, Y)) _ _ _ (n + 2)
        (openEmbeddingPointEquiv j hj x (n + 2) a)
    rw [openEmbeddingPointEquiv_apply, openEmbeddingPointEquiv_apply]
    change homologyMap j _ _ _ (n + 2)
      (homologyMap (gX : C(X, X)) ({x}ᶜ) ({gX x}ᶜ)
        (fun z hz he => hz (gX.injective he)) (n + 2) a) = _
    rw [← LinearMap.comp_apply, homologyMap_comp, ← LinearMap.comp_apply, homologyMap_comp]
    simp only [hcomp]
  apply (openEmbeddingPointEquiv j hj (gX x) (n + 2)).injective
  calc
    _ = homologyMap (gY : C(Y, Y)) ({j x}ᶜ) ({j (gX x)}ᶜ) hm (n + 2)
        (openEmbeddingPointEquiv j hj x (n + 2)
          ((embeddedEuclideanCoordinate n (i.comp j) (hi.comp hj) x).symm 1)) :=
      congrArg (fun T => T ((embeddedEuclideanCoordinate n (i.comp j) (hi.comp hj) x).symm 1)) hnat
    _ = homologyMap (gY : C(Y, Y)) ({j x}ᶜ) ({j (gX x)}ᶜ) hm (n + 2)
        ((embeddedEuclideanCoordinate n i hi (j x)).symm 1) := by
      rw [embeddedEuclideanGenerator_comp]
    _ = (embeddedEuclideanCoordinate n i hi (j (gX x))).symm 1 :=
      homologyMap_family_of_push_eq gY _ hp (j x) (j (gX x)) (hc x) hm
    _ = _ := (embeddedEuclideanGenerator_comp n j hj i hi (gX x)).symm

end Submission.Seed.HSPort.hs_newman.Relative
