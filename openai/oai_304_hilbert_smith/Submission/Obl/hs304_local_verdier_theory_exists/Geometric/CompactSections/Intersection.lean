-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/Intersection.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Support

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {R : Type} [Ring R] {X : TopCat.{0}} [T2Space X]

/-- The intersection of compact sections extended from two opens comes from their intersection. -/
theorem compactCorestrict_intersection (F : X.Sheaf (ModuleCat.{0} R))
    (T U V : Opens X) (hUT : U ≤ T) (hVT : V ≤ T)
    (u : compactSections F U) (v : compactSections F V)
    (huv : compactCorestrict F hUT u = compactCorestrict F hVT v) :
    ∃ w : compactSections F (U ⊓ V),
      compactCorestrict F inf_le_left w = u ∧ compactCorestrict F inf_le_right w = v := by
  obtain ⟨K, hK, hKU, huK⟩ := u.property
  obtain ⟨L, hL, hLV, hvL⟩ := v.property
  let t : compactSections F T := compactCorestrict F hUT u
  have htK : t.val ∈ sectionsSupportedIn F T K := compactCorestrict_support F hUT K hK hKU u huK
  have htL : t.val ∈ sectionsSupportedIn F T L := by
    change (compactCorestrict F hUT u).val ∈ sectionsSupportedIn F T L
    rw [huv]
    exact compactCorestrict_support F hVT L hL hLV v hvL
  have htKL : t.val ∈ sectionsSupportedIn F T (K ∩ L) :=
    sectionsSupportedIn_inter_closed F T K L hK.isClosed hL.isClosed t.val htK htL
  have hKL : IsCompact (K ∩ L) := hK.inter_right hL.isClosed
  have hKLI : K ∩ L ⊆ (U ⊓ V : Opens X) := fun x hx => ⟨hKU hx.1, hLV hx.2⟩
  have hIT : U ⊓ V ≤ T := inf_le_left.trans hUT
  let w : compactSections F (U ⊓ V) :=
    ⟨(F.obj.map (homOfLE hIT).op).hom t.val,
      K ∩ L, hKL, hKLI, sectionsSupportedIn_restrict F hIT (K ∩ L) htKL⟩
  have hw : compactCorestrict F hIT w = t := Subtype.ext
    (compactExtension_unique F hIT w.val _ t.val (extendCompactSection_spec F hIT w)
      ⟨rfl, K ∩ L, hKL, hKLI, htKL⟩)
  refine ⟨w, ?_, ?_⟩
  · apply compactCorestrict_injective F hUT
    calc
      compactCorestrict F hUT (compactCorestrict F inf_le_left w) =
          compactCorestrict F hIT w := congrArg (fun a => a w)
            (compactCorestrict_comp F inf_le_left hUT)
      _ = _ := hw
  · apply compactCorestrict_injective F hVT
    calc
      compactCorestrict F hVT (compactCorestrict F inf_le_right w) =
          compactCorestrict F hIT w := congrArg (fun a => a w)
            (compactCorestrict_comp F inf_le_right hVT)
      _ = compactCorestrict F hUT u := hw
      _ = _ := huv

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
