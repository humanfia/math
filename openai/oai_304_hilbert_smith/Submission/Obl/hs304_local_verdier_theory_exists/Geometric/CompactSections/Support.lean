-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/Support.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Corestriction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {R : Type} [Ring R] {X : TopCat.{0}}

theorem sectionsSupportedIn_of_restriction_zero (F : X.Sheaf (ModuleCat.{0} R))
    (U : Opens X) (K : Set X) (hK : IsClosed K) (s : F.obj.obj (op U))
    (hs : (F.obj.map (homOfLE (show U ⊓ ⟨Kᶜ, hK.isOpen_compl⟩ ≤ U from
      inf_le_left)).op).hom s = 0) : s ∈ sectionsSupportedIn F U K := by
  intro W hWU hWK
  have hW : W ≤ U ⊓ ⟨Kᶜ, hK.isOpen_compl⟩ := by
    intro x hx
    exact ⟨hWU hx, fun hxK => Set.disjoint_left.mp hWK hx hxK⟩
  change F.obj.map (homOfLE hWU).op s = 0
  rw [← sectionRestriction_comp F hW inf_le_left s, hs, map_zero]

/-- Removing an open region on which a section vanishes removes it from the support. -/
theorem sectionsSupportedIn_diff_open (F : X.Sheaf (ModuleCat.{0} R))
    (U : Opens X) (K : Set X) (hK : IsClosed K) (O : Opens X) (hOU : O ≤ U)
    (s : F.obj.obj (op U)) (hs : s ∈ sectionsSupportedIn F U K)
    (hzero : (F.obj.map (homOfLE hOU).op).hom s = 0) :
    s ∈ sectionsSupportedIn F U (K \ O) := by
  intro W hWU hWK
  let A : Opens X := W ⊓ O
  let B : Opens X := W ⊓ ⟨Kᶜ, hK.isOpen_compl⟩
  have hAW : A ≤ W := inf_le_left
  have hAO : A ≤ O := inf_le_right
  have hBW : B ≤ W := inf_le_left
  have hBK : Disjoint (B : Set X) K := Set.disjoint_left.mpr (by
    intro x hx hxK
    exact hx.2 hxK)
  have hcover : W ≤ A ⊔ B := by
    intro x hx
    by_cases hxK : x ∈ K
    · left
      exact ⟨hx, by
        by_contra hxO
        exact Set.disjoint_left.mp hWK hx ⟨hxK, hxO⟩⟩
    · exact Or.inr ⟨hx, hxK⟩
  change F.obj.map (homOfLE hWU).op s = 0
  apply F.eq_of_locally_eq₂ (homOfLE hAW) (homOfLE hBW) hcover
  · rw [map_zero, sectionRestriction_comp]
    change F.obj.map (homOfLE (hAO.trans hOU)).op s = 0
    rw [← sectionRestriction_comp F hAO hOU s, hzero, map_zero]
  · rw [map_zero, sectionRestriction_comp]
    exact hs B (hBW.trans hWU) hBK

/-- A section supported on two closed sets is supported on their intersection. -/
theorem sectionsSupportedIn_inter_closed (F : X.Sheaf (ModuleCat.{0} R))
    (U : Opens X) (K L : Set X) (hK : IsClosed K) (hL : IsClosed L)
    (s : F.obj.obj (op U)) (hsK : s ∈ sectionsSupportedIn F U K)
    (hsL : s ∈ sectionsSupportedIn F U L) : s ∈ sectionsSupportedIn F U (K ∩ L) := by
  intro W hWU hWKL
  let A : Opens X := W ⊓ ⟨Kᶜ, hK.isOpen_compl⟩
  let B : Opens X := W ⊓ ⟨Lᶜ, hL.isOpen_compl⟩
  have hAW : A ≤ W := inf_le_left
  have hBW : B ≤ W := inf_le_left
  have hcover : W ≤ A ⊔ B := by
    intro x hx
    by_cases hxK : x ∈ K
    · right
      exact ⟨hx, fun hxL => Set.disjoint_left.mp hWKL hx ⟨hxK, hxL⟩⟩
    · exact Or.inl ⟨hx, hxK⟩
  change F.obj.map (homOfLE hWU).op s = 0
  apply F.eq_of_locally_eq₂ (homOfLE hAW) (homOfLE hBW) hcover
  · rw [map_zero, sectionRestriction_comp]
    exact hsK A (hAW.trans hWU) (Set.disjoint_left.mpr (by
      intro x hx hxK
      exact hx.2 hxK))
  · rw [map_zero, sectionRestriction_comp]
    exact hsL B (hBW.trans hWU) (Set.disjoint_left.mpr (by
      intro x hx hxL
      exact hx.2 hxL))

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
