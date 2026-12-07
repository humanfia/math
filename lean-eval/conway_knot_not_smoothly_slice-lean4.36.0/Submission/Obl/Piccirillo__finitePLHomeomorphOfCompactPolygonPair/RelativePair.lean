import Mathlib
import ChallengeDeps
import Submission.Lib.PolygonalMoves
import Submission.Lib.PolyhedralPairs
import Submission.Obl.Piccirillo__projectVertexStep.PolygonParameter
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MarkedMesh

open LeanEval.KnotTheory Function Set
open Submission.Obl.Piccirillo__projectVertexStep
open Submission.Lib.PolyhedralPairs (HasEdgeTriangulation FixesBoundary Carries PLNear)

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

-- The circle parameter and relative gluing argument come from x0091, split s012, commit 709ae76.

/-- Descending the periodic parameter to the circle identifies the circle with
the actual half-open-period polygon image. -/
theorem circle_homeomorph_image (P : PLKnot) (hP : P.IsSimple) :
    Nonempty (Circle ≃ₜ P.image) := by
  let param := regularParameter_of_simple P hP
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let curve : AddCircle (2 * Real.pi) → R3 := param.per.lift
  have hc : Continuous curve := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr param.cont
  have hinj : Injective curve := by
    intro x y hxy
    obtain ⟨s, hs, rfl⟩ := AddCircle.eq_coe_Ico x
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico y
    exact congrArg (fun u : ℝ => (u : AddCircle (2 * Real.pi))) (param.inj hs ht hxy)
  have himage : range curve = P.image := by
    rw [← range_polygon_parameter P]
    exact (QuotientAddGroup.mk_surjective.range_comp curve).symm
  exact ⟨(AddCircle.homeomorphCircle'.symm.trans
    (hc.isClosedEmbedding hinj).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr himage)⟩

/-- The relative core and germ extension statements together imply the original
compactly supported polygon-pair theorem. Both inputs are the frozen types. -/
theorem finitePL_of_core_and_extension
    (matchCore : ∀ (b : AffineBasis (Fin 4) ℝ R3) (A B : Set R3),
      A ⊆ interior (solid b) → B ⊆ interior (solid b) →
      Nonempty (Circle ≃ₜ A) → Nonempty (Circle ≃ₜ B) →
      HasEdgeTriangulation (solid b) A → HasEdgeTriangulation (solid b) B →
      ∀ h : solid b ≃ₜ solid b, FixesBoundary h → Carries h A B →
      ∃ k : solid b ≃ₜ solid b, FixesBoundary k ∧ Carries k A B ∧ PLNear k A)
    (extendGerm : ∀ (b : AffineBasis (Fin 4) ℝ R3) (S : Set R3) (k : solid b ≃ₜ solid b),
      IsCompact S → FixesBoundary k → PLNear k S →
      ∃ f : R3 → R3, BijOn f (solid b) (solid b) ∧ EqOn f id (frontier (solid b)) ∧
        (∀ x : solid b, x.val ∈ S → f x.val = (k x).val) ∧
        Submission.Lib.PolyhedralPairs.AffineCoverOn f (solid b))
    (P Q : PLKnot) (h : R3 ≃ₜ R3) (K : Set R3) (hP : P.IsSimple) (hQ : Q.IsSimple)
    (hc : IsCompact K) (hoff : EqOn h id Kᶜ) (hPQ : h '' P.image = Q.image) :
    ∃ g : R3 ≃ₜ R3, Submission.Lib.PolygonalMoves.FinitePL g ∧ g '' P.image = Q.image := by
  refine finitePL_of_relative_tetrahedron ?_ P Q h K hP hQ hc hoff hPQ
  intro b P₀ Q₀ hP hQ hPD hQD h₀ hb hmark
  have trP := polygon_triangulation b P₀ hPD
  have trQ := polygon_triangulation b Q₀ hQD
  obtain ⟨k, hk, hkmark, hnear⟩ := matchCore b P₀.image Q₀.image
    hPD hQD (circle_homeomorph_image P₀ hP) (circle_homeomorph_image Q₀ hQ) trP trQ h₀ hb hmark
  obtain ⟨f, hf, hboundary, hagree, hcover⟩ :=
    extendGerm b P₀.image k (isCompact_polygon_image P₀) hk hnear
  refine ⟨f, hf, hboundary, ?_, hcover⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    let p : solid b := ⟨x, interior_subset (hPD hx)⟩
    rw [hagree p hx]
    exact (hkmark p).mp hx
  · intro hy
    let q : solid b := ⟨y, interior_subset (hQD hy)⟩
    have hx : (k.symm q).val ∈ P₀.image :=
      (hkmark (k.symm q)).mpr (by simpa only [k.apply_symm_apply] using hy)
    exact ⟨(k.symm q).val, hx, (hagree _ hx).trans (congrArg Subtype.val (k.apply_symm_apply q))⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
