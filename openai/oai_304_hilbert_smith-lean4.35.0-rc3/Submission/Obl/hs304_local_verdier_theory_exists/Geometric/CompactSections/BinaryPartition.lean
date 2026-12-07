-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/BinaryPartition.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Support
import Mathlib.Topology.Sheaves.Flasque

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {R : Type} [Ring R] {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X]

/-- Flabbiness splits every compactly supported section subordinate to two opens. -/
theorem compactSection_binary_partition (F : X.Sheaf (ModuleCat.{0} R))
    [TopCat.Sheaf.IsFlasque F] (T U V : Opens X) (hUT : U ≤ T) (hVT : V ≤ T)
    (hcover : T ≤ U ⊔ V) (s : compactSections F T) :
    ∃ (u : compactSections F U) (v : compactSections F V),
      compactCorestrict F hUT u + compactCorestrict F hVT v = s := by
  obtain ⟨K, hK, hKT, hsK⟩ := s.property
  have hCU : K \ (V : Set X) ⊆ U := by
    intro x hx
    exact (hcover (hKT hx.1)).resolve_right hx.2
  obtain ⟨B, hB, hCB, hBU⟩ := exists_compact_between
    (hK.diff V.isOpen) U.isOpen hCU
  let O : Opens X := (T ⊓ ⟨interior B, isOpen_interior⟩) ⊔
    (T ⊓ ⟨Kᶜ, hK.isClosed.isOpen_compl⟩)
  let Q : Opens X := T ⊓ ⟨Bᶜ, hB.isClosed.isOpen_compl⟩
  have hOT : O ≤ T := sup_le inf_le_left inf_le_left
  have hQT : Q ≤ T := inf_le_left
  have hOQK : Disjoint ((O ⊓ Q : Opens X) : Set X) K := by
    apply Set.disjoint_left.mpr
    intro x hx hxK
    rcases hx.1 with hxO | hxO
    · exact hx.2.2 (interior_subset hxO.2)
    · exact hxO.2 hxK
  let A : Bool → Opens X
    | false => O
    | true => Q
  let sa : ∀ b : Bool, F.obj.obj (op (A b))
    | false => F.obj.map (homOfLE hOT).op s.val
    | true => 0
  have hA : ∀ b : Bool, A b ≤ O ⊔ Q := by
    intro b
    cases b
    · exact le_sup_left
    · exact le_sup_right
  have hcovA : O ⊔ Q ≤ iSup A := by
    apply sup_le
    · exact le_iSup A false
    · exact le_iSup A true
  have hcomp : TopCat.Presheaf.IsCompatible F.obj A sa := by
    intro a b
    cases a <;> cases b
    · rfl
    · change F.obj.map (Opens.infLELeft O Q).op
          (F.obj.map (homOfLE hOT).op s.val) = F.obj.map (Opens.infLERight O Q).op 0
      rw [map_zero, ← Functor.map_comp_apply]
      exact hsK (O ⊓ Q) (inf_le_left.trans hOT) hOQK
    · change F.obj.map (Opens.infLELeft Q O).op 0 =
          F.obj.map (Opens.infLERight Q O).op (F.obj.map (homOfLE hOT).op s.val)
      rw [map_zero, ← Functor.map_comp_apply]
      exact (hsK (Q ⊓ O) (inf_le_right.trans hOT) (by
        simpa only [inf_comm] using hOQK)).symm
    · rfl
  obtain ⟨t, ht, _⟩ := F.existsUnique_gluing' A (O ⊔ Q)
    (fun b => homOfLE (hA b)) hcovA sa hcomp
  have hAT : O ⊔ Q ≤ T := sup_le hOT hQT
  have hEpi : Epi (F.obj.map (homOfLE hAT).op) :=
    TopCat.Presheaf.IsFlasque.epi (F := F.obj) _
  obtain ⟨g, hg⟩ := (ModuleCat.epi_iff_surjective
    (F.obj.map (homOfLE hAT).op)).mp hEpi t
  have hgO : (F.obj.map (homOfLE hOT).op).hom g =
      (F.obj.map (homOfLE hOT).op).hom s.val := by
    change F.obj.map (homOfLE hOT).op g = _
    rw [← sectionRestriction_comp F le_sup_left hAT g, hg]
    exact ht false
  have hgQ : (F.obj.map (homOfLE hQT).op).hom g = 0 := by
    change F.obj.map (homOfLE hQT).op g = 0
    rw [← sectionRestriction_comp F le_sup_right hAT g, hg]
    exact ht true
  have hgB : g ∈ sectionsSupportedIn F T B :=
    sectionsSupportedIn_of_restriction_zero F T B hB.isClosed g hgQ
  have hhKB : s.val - g ∈ sectionsSupportedIn F T (K ∪ B) :=
    (sectionsSupportedIn F T (K ∪ B)).sub_mem
      (sectionsSupportedIn_mono F T Set.subset_union_left hsK)
      (sectionsSupportedIn_mono F T Set.subset_union_right hgB)
  have hhO : (F.obj.map (homOfLE hOT).op).hom (s.val - g) = 0 := by
    rw [map_sub, hgO, sub_self]
  let L : Set X := (K ∪ B) \ O
  have hL : IsCompact L := (hK.union hB).diff O.isOpen
  have hLV : L ⊆ V := by
    intro x hx
    by_contra hxV
    have hxT : x ∈ T := hx.1.elim (fun hxK => hKT hxK) (fun hxB => hUT (hBU hxB))
    apply hx.2
    by_cases hxK : x ∈ K
    · exact Or.inl ⟨hxT, hCB ⟨hxK, hxV⟩⟩
    · exact Or.inr ⟨hxT, hxK⟩
  have hhL : s.val - g ∈ sectionsSupportedIn F T L :=
    sectionsSupportedIn_diff_open F T (K ∪ B) (hK.union hB).isClosed O hOT
      (s.val - g) hhKB hhO
  let u : compactSections F U := ⟨(F.obj.map (homOfLE hUT).op).hom g,
    B, hB, hBU, sectionsSupportedIn_restrict F hUT B hgB⟩
  let v : compactSections F V := ⟨(F.obj.map (homOfLE hVT).op).hom (s.val - g),
    L, hL, hLV, sectionsSupportedIn_restrict F hVT L hhL⟩
  have hu : (compactCorestrict F hUT u).val = g :=
    compactExtension_unique F hUT u.val _ g (extendCompactSection_spec F hUT u)
      ⟨rfl, B, hB, hBU, hgB⟩
  have hv : (compactCorestrict F hVT v).val = s.val - g :=
    compactExtension_unique F hVT v.val _ (s.val - g) (extendCompactSection_spec F hVT v)
      ⟨rfl, L, hL, hLV, hhL⟩
  refine ⟨u, v, Subtype.ext ?_⟩
  change (compactCorestrict F hUT u).val + (compactCorestrict F hVT v).val = s.val
  rw [hu, hv, add_sub_cancel]

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
