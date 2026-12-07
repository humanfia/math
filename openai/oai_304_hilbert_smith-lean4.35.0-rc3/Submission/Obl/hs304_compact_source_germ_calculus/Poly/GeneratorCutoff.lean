-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/GeneratorCutoff.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.TestCutoff
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffDerived
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffPushRestriction
import Submission.Lib.HS304CompactSourceFunctors.TestTopology
import Submission.Lib.HS304CompactSourceFunctors.TestPush

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

local instance generatorCutoffDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance generatorCutoffRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (Submission.Lib.HS304TestTopology.topologicalRestriction ℝ U).Additive where
  map_add := by intros; rfl
local instance generatorCutoffSourceRestrictionAdditive {X Y : TopCat.{0}}
    (q : X ⟶ Y) (U : Opens Y) :
    (Submission.Lib.HS304TestTopology.sourcePreimageRestriction ℝ q U).Additive where
  map_add := by intros; rfl

/-- A compact finite source can be cut off over a prescribed open set, with
an actual target neighborhood on whose inverse image the cutoff is unchanged. -/
theorem exists_generator_source_cutoff {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (hK : K.faces.Finite)
    (X : TopCat.{0}) [T2Space X] (f : C(↥K.space, X))
    (L : Set X) (hL : IsClosed L) (O : Opens X) (hLO : L ⊆ O) :
    ∃ (U C : Set ↥K.space) (N : Opens X),
      IsOpen U ∧ IsCompact C ∧ U ⊆ C ∧ C ⊆ f ⁻¹' (O : Set X) ∧
      L ⊆ N ∧ f ⁻¹' (N : Set X) ⊆ U ∧
      testObjects (TopCat.of ↥K.space) (cutoffCoefficientComplex (TopCat.of ↥K.space) C U) := by
  let : CompactSpace ↥K.space := isCompact_iff_compactSpace.mp
    (Submission.Lib.HS304CompactSourceFunctors.polyhedron_isCompact n K hK)
  let F : Set (Fin n → ℝ) := (Subtype.val : ↥K.space → Fin n → ℝ) '' (f ⁻¹' L)
  have hF : IsCompact F := (hL.preimage f.continuous).isCompact.image continuous_subtype_val
  have hFK : F ⊆ K.space := by rintro x ⟨y, _, rfl⟩; exact y.2
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp (O.isOpen.preimage f.continuous)
  have hFV : F ⊆ V := by
    rintro x ⟨y, hy, rfl⟩
    change y ∈ (Subtype.val : ↥K.space → Fin n → ℝ) ⁻¹' V
    rw [hVeq]
    exact hLO hy
  obtain ⟨U₀, C₀, hU₀, hFU, hUC, hCV, hCc, _, htest⟩ :=
    exists_finite_polyhedron_test_cutoff_on_source K hK F V hF hFK hV hFV
  let U : Set ↥K.space := Subtype.val ⁻¹' U₀
  let C : Set ↥K.space := Subtype.val ⁻¹' C₀
  have hU : IsOpen U := hU₀
  have hC : IsCompact C := (hCc.isClosed.preimage continuous_subtype_val).isCompact
  let N : Opens X := ⟨(f '' Uᶜ)ᶜ,
    (f.continuous.isClosedMap _ hU.isClosed_compl).isOpen_compl⟩
  refine ⟨U, C, N, hU, hC, Set.preimage_mono hUC, ?_, ?_, ?_, htest⟩
  · intro x hx
    have hxV : x ∈ (Subtype.val : ↥K.space → Fin n → ℝ) ⁻¹' V := hCV hx
    rw [hVeq] at hxV
    exact hxV
  · intro y hy
    change y ∉ f '' Uᶜ
    rintro ⟨x, hx, hxy⟩
    apply hx
    exact hFU ⟨x, by change f x ∈ L; rw [hxy]; exact hy, rfl⟩
  · intro x hx
    by_contra hxu
    exact hx ⟨x, hxu, rfl⟩

/-- Direct image of the explicit finite-source cutoff is an actual test
object and its actual map agrees with the original generator near the closed
locus. Its closed source support lies over the prescribed open set. -/
theorem exists_generator_cutoff_map {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (hK : K.faces.Finite)
    (X : TopCat.{0}) [T2Space X] (f : C(↥K.space, X))
    (L : Set X) (hL : IsClosed L) (O : Opens X) (hLO : L ⊆ O) :
    ∃ (U C : Set ↥K.space) (N : Opens X) (hU : IsOpen U) (hC : IsCompact C) (hUC : U ⊆ C),
      C ⊆ f ⁻¹' (O : Set X) ∧ L ⊆ N ∧ f ⁻¹' (N : Set X) ⊆ U ∧
      testObjects X ((derivedPush (TopCat.ofHom f)).obj
        (cutoffCoefficientComplex (TopCat.of ↥K.space) C U)) ∧
      IsIso ((Submission.Lib.HS304TestTopology.topologicalRestriction ℝ N).rightDerivedFunctorPlus.map
        ((derivedPush (TopCat.ofHom f)).map
          (cutoffToConstantComplex (TopCat.of ↥K.space) C U hC.isClosed hU hUC))) := by
  obtain ⟨U, C, N, hU, hC, hUC, hCO, hLN, hNU, htest⟩ :=
    exists_generator_source_cutoff K hK X f L hL O hLO
  let q : TopCat.of ↥K.space ⟶ X := TopCat.ofHom f
  let s := cutoffToConstantComplex (TopCat.of ↥K.space) C U hC.isClosed hU hUC
  have : (Submission.Lib.HS304TestTopology.sourcePreimageRestriction ℝ q N).Additive :=
    ⟨by intros; rfl⟩
  have : IsIso ((Submission.Lib.HS304TestTopology.sourcePreimageRestriction ℝ q N).rightDerivedFunctorPlus.map s) :=
    cutoffToConstantComplex_restriction_isIso_of_le (TopCat.of ↥K.space) C U hC.isClosed hU hUC
      ((Opens.map q).obj N) hNU
  exact ⟨U, C, N, hU, hC, hUC, hCO, hLN, hNU,
    Submission.Lib.HS304CompactSourceFunctors.derivedPush_testObjects q _ htest,
    derivedPush_isIso_on_open_of_source q N s⟩

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
