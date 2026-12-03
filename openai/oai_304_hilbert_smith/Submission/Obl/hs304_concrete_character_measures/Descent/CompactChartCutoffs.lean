-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CompactChartCutoffs.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.TestCutoff
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffDerived

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Metric Set
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_germ_calculus.Poly

noncomputable section

local instance chartCutoffDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
/-- Compact sets in an arbitrary Euclidean open admit a compact cutoff
whose two closed pieces have finite convex covers. The open piece is open
in the entire Euclidean space. -/
theorem exists_open_finite_convex_cutoff {n : ℕ} (F V : Set (Fin n → ℝ))
    (hF : IsCompact F) (hV : IsOpen V) (hFV : F ⊆ V) :
    ∃ U C : Set (Fin n → ℝ), IsOpen U ∧ F ⊆ U ∧ U ⊆ C ∧ C ⊆ V ∧ IsCompact C ∧
      (∃ A : Finset (Set (Fin n → ℝ)),
        (∀ a ∈ A, Convex ℝ a ∧ IsCompact a) ∧ (⋃ a ∈ A, a) = C) ∧
      (∃ A : Finset (Set (Fin n → ℝ)),
        (∀ a ∈ A, Convex ℝ a ∧ IsCompact a) ∧ (⋃ a ∈ A, a) = C \ U) := by
  obtain ⟨R, hR⟩ := hF.isBounded.subset_ball (0 : Fin n → ℝ)
  obtain ⟨U, C, hU, hFU, hUC, hCV, hC, hCs, hCc, hBc⟩ :=
    Cutoff.exists_finite_convex_cutoff (closedBall 0 R) F (V ∩ ball 0 R)
      (convex_closedBall 0 R) (isCompact_closedBall 0 R) hF
      (hR.trans ball_subset_closedBall) (hV.inter isOpen_ball)
      (fun x hx => ⟨hFV hx, hR hx⟩)
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp hU
  have hOU' (x : Fin n → ℝ) (hx : x ∈ closedBall 0 R) : x ∈ O ↔ x ∈ U := by
    exact Set.ext_iff.mp hOU ⟨x, hx⟩
  let U' := O ∩ ball (0 : Fin n → ℝ) R
  have hCU (x : Fin n → ℝ) (hx : x ∈ C) : x ∈ U' ↔ x ∈ U := by
    have hxR := (hCV hx).2
    simp only [U', mem_inter_iff, hxR, and_true]
    exact hOU' x (ball_subset_closedBall hxR)
  have hdiff : C \ U' = C \ U := by
    ext x
    by_cases hx : x ∈ C
    · simp only [mem_sdiff, hx, true_and, hCU x hx]
    · simp only [mem_sdiff, hx, false_and]
  refine ⟨U', C, hO.inter isOpen_ball, ?_, ?_, (fun x hx => (hCV hx).1), hC, hCc, ?_⟩
  · intro x hx
    exact ⟨(hOU' x (ball_subset_closedBall (hR hx))).mpr (hFU hx), hR hx⟩
  · intro x hx
    exact hUC ((hOU' x (ball_subset_closedBall hx.2)).mp hx.1)
  · simpa only [hdiff] using hBc

/-- The cutoff construction is independent of the chosen finite-dimensional
real coordinates. In particular it applies to the EuclideanSpace chart model. -/
theorem exists_finiteDim_open_cutoff
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F V : Set E) (hF : IsCompact F) (hV : IsOpen V) (hFV : F ⊆ V) :
    ∃ U C : Set E, IsOpen U ∧ F ⊆ U ∧ U ⊆ C ∧ C ⊆ V ∧ IsCompact C ∧
      (∃ A : Finset (Set E),
        (∀ a ∈ A, Convex ℝ a ∧ IsCompact a) ∧ (⋃ a ∈ A, a) = C) ∧
      (∃ A : Finset (Set E),
        (∀ a ∈ A, Convex ℝ a ∧ IsCompact a) ∧ (⋃ a ∈ A, a) = C \ U) := by
  classical
  let m := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin m → ℝ) :=
    (LinearEquiv.ofFinrankEq E (Fin m → ℝ) (by simp [m])).toContinuousLinearEquiv
  have hcover (S : Set (Fin m → ℝ))
      (hS : ∃ A : Finset (Set (Fin m → ℝ)),
        (∀ a ∈ A, Convex ℝ a ∧ IsCompact a) ∧ (⋃ a ∈ A, a) = S) :
      ∃ A : Finset (Set E),
        (∀ a ∈ A, Convex ℝ a ∧ IsCompact a) ∧ (⋃ a ∈ A, a) = e ⁻¹' S := by
    obtain ⟨A, hA, rfl⟩ := hS
    refine ⟨A.image (fun a => e ⁻¹' a), ?_, ?_⟩
    · intro C hC
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC
      exact ⟨(hA a ha).1.linear_preimage e.toLinearEquiv.toLinearMap,
        e.toHomeomorph.isCompact_preimage.mpr (hA a ha).2⟩
    · ext x
      simp only [mem_iUnion, exists_prop, Finset.mem_image, mem_preimage]
      constructor
      · rintro ⟨C, ⟨a, ha, rfl⟩, hxa⟩
        exact ⟨a, ha, hxa⟩
      · rintro ⟨a, ha, hxa⟩
        exact ⟨_, ⟨a, ha, rfl⟩, hxa⟩
  obtain ⟨U, C, hU, hFU, hUC, hCV, hCc, hCcover, hBcover⟩ :=
    exists_open_finite_convex_cutoff (e '' F) (e '' V)
      (hF.image e.continuous) (e.toHomeomorph.isOpenMap _ hV) (Set.image_mono hFV)
  refine ⟨e ⁻¹' U, e ⁻¹' C, hU.preimage e.continuous,
    (fun x hx => hFU ⟨x, hx, rfl⟩), Set.preimage_mono hUC, ?_,
    e.toHomeomorph.isCompact_preimage.mpr hCc, hcover _ hCcover, hcover _ hBcover⟩
  intro x hx
  obtain ⟨v, hv, hev⟩ := hCV hx
  exact (e.injective hev) ▸ hv

/-- The cutoff kernel itself is a compact-source core object on the open
chart, despite the full constant sheaf on that chart not being a core object. -/
theorem exists_chart_core_cutoff
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Opens E)
    (F : Set W) (hF : IsCompact F) :
    ∃ U C : Set W, IsOpen U ∧ IsClosed C ∧ U ⊆ C ∧
      F ⊆ U ∧ IsCompact C ∧
      testObjects (TopCat.of W) (cutoffCoefficientComplex (TopCat.of W) C U) := by
  have hFc : IsCompact ((Subtype.val : W → E) '' F) :=
    hF.image continuous_subtype_val
  have hFW : ((Subtype.val : W → E) '' F) ⊆ (W : Set E) := by
    rintro x ⟨w, _, rfl⟩
    exact w.property
  obtain ⟨U, C, hU, hFU, hUC, hCW, hCc, hCcover, hBcover⟩ :=
    exists_finiteDim_open_cutoff E _ _ hFc W.isOpen hFW
  let Uw : Set W := (Subtype.val : W → E) ⁻¹' U
  let Cw : Set W := (Subtype.val : W → E) ⁻¹' C
  have hUw : IsOpen Uw := hU.preimage continuous_subtype_val
  have hCw : IsClosed Cw := hCc.isClosed.preimage continuous_subtype_val
  have hUCw : Uw ⊆ Cw := Set.preimage_mono hUC
  have hCwc : IsCompact Cw := by
    let e := nestedSubsetHomeomorph (TopCat.of E) (W : Set E) C hCW
    letI : CompactSpace C := isCompact_iff_compactSpace.mp hCc
    letI : CompactSpace Cw := e.symm.compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  have hBcompact : IsCompact (C \ U) := by
    obtain ⟨A, hA, hEq⟩ := hBcover
    rw [← hEq]
    exact A.isCompact_biUnion fun a ha => (hA a ha).2
  have hCt := subsetConstant_mem_test_of_finite_convex_cover_on_subspace
    E (W : Set E) C hCW hCcover
  have hBt := subsetConstant_mem_test_of_finite_convex_cover_on_subspace
    E (W : Set E) (C \ U) (Set.sdiff_subset.trans hCW) hBcover
  have htest : testObjects (TopCat.of W) (cutoffCoefficientComplex (TopCat.of W) Cw Uw) :=
    cutoffCoefficientComplex_mem_test (TopCat.of W) Cw Uw
      (hBcompact.isClosed.preimage continuous_subtype_val) hCt hBt
  refine ⟨Uw, Cw, hUw, hCw, hUCw, ?_, hCwc, htest⟩
  · intro w hw
    exact hFU ⟨w, hw, rfl⟩

end
end Submission.hs304_concrete_character_measures.Descent
