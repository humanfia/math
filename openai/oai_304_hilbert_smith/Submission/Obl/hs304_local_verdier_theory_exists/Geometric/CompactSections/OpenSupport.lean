-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/OpenSupport.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenSoft
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Support

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

variable {X : TopCat.{0}} [T2Space X]

/-- A compact section of a sheaf zero off an open has a compact support
contained in that open, even when the ambient space is not compact. -/
theorem compactSection_supported_in_open (F : RealSheaf X)
    {U V : Opens X} (s : compactSections F V)
    (hzero : ∀ x : X, x ∈ V → x ∉ U → IsZero (sheafStalk X F x)) :
    ∃ C : Set X, IsCompact C ∧ C ⊆ U ∧ s.val ∈ sectionsSupportedIn F V C := by
  obtain ⟨K, hK, hKV, hsK⟩ := s.property
  obtain ⟨Z, hZV, hsZ, hZzero⟩ := exists_zeroOpen F V s.val
  refine ⟨K \ Z, hK.diff Z.isOpen, ?_, ?_⟩
  · intro x hx
    by_contra hxU
    exact hx.2 (hZzero x (hKV hx.1) (hzero x (hKV hx.1) hxU))
  · exact sectionsSupportedIn_diff_open F V K hK.isClosed Z hZV s.val hsK hsZ

/-- Extension on compact sections is onto whenever all stalks outside the
smaller open vanish. -/
theorem compactCorestrict_surjective_of_zero_stalks (F : RealSheaf X)
    {U V : Opens X} (hUV : U ≤ V)
    (hzero : ∀ x : X, x ∈ V → x ∉ U → IsZero (sheafStalk X F x)) :
    Function.Surjective (compactCorestrict F hUV) := by
  intro s
  obtain ⟨C, hC, hCU, hsC⟩ := compactSection_supported_in_open F s hzero
  let t : compactSections F U :=
    ⟨F.obj.map (homOfLE hUV).op s.val, C, hC, hCU,
      sectionsSupportedIn_restrict F hUV C hsC⟩
  refine ⟨t, Subtype.ext ?_⟩
  exact compactExtension_unique F hUV t.val _ s.val
    (extendCompactSection_spec F hUV t) ⟨rfl, C, hC, hCU, hsC⟩

/-- The compact corestriction itself is the canonical equivalence; the
inverse is forced by uniqueness of extension by zero. -/
def compactCorestrictEquiv_of_zero_stalks (F : RealSheaf X)
    {U V : Opens X} (hUV : U ≤ V)
    (hzero : ∀ x : X, x ∈ V → x ∉ U → IsZero (sheafStalk X F x)) :
    compactSections F U ≃ₗ[ℝ] compactSections F V :=
  LinearEquiv.ofBijective (compactCorestrict F hUV)
    ⟨compactCorestrict_injective F hUV,
      compactCorestrict_surjective_of_zero_stalks F hUV hzero⟩

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
