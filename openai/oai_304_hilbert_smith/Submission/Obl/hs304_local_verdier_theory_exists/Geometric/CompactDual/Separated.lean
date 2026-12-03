-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/Separated.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.BinaryGluing
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.CompactBase

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X]

theorem compactDual_vanish_on_sup (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] (T U V : Opens X) (hUT : U ≤ T) (hVT : V ≤ T)
    (φ : Module.Dual K (compactSections F T))
    (hU : φ.comp (compactCorestrict F hUT) = 0)
    (hV : φ.comp (compactCorestrict F hVT) = 0) :
    φ.comp (compactCorestrict F (sup_le hUT hVT)) = 0 := by
  apply LinearMap.ext
  intro s
  obtain ⟨u, v, huv⟩ := compactSection_binary_partition F (U ⊔ V) U V le_sup_left le_sup_right le_rfl s
  change φ (compactCorestrict F (sup_le hUT hVT) s) = 0
  rw [← huv, map_add, map_add]
  have heU := LinearMap.congr_fun (compactCorestrict_comp F le_sup_left (sup_le hUT hVT)) u
  have heV := LinearMap.congr_fun (compactCorestrict_comp F le_sup_right (sup_le hUT hVT)) v
  change compactCorestrict F (sup_le hUT hVT) (compactCorestrict F le_sup_left u) =
    compactCorestrict F hUT u at heU
  change compactCorestrict F (sup_le hUT hVT) (compactCorestrict F le_sup_right v) =
    compactCorestrict F hVT v at heV
  rw [heU, heV]
  change (φ.comp (compactCorestrict F hUT)) u + (φ.comp (compactCorestrict F hVT)) v = 0
  rw [hU, hV, LinearMap.zero_apply, LinearMap.zero_apply, zero_add]

/-- Compact supports reduce separation over every open cover to binary partitions. -/
theorem compactDual_vanish_of_cover (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] {ι : Type} (T : Opens X) (U : ι → Opens X)
    (hUT : ∀ i, U i ≤ T) (hcover : T ≤ iSup U)
    (φ : Module.Dual K (compactSections F T))
    (hφ : ∀ i, φ.comp (compactCorestrict F (hUT i)) = 0) : φ = 0 := by
  classical
  have hf (a : Finset ι) : ∃ hAT : a.sup U ≤ T,
      φ.comp (compactCorestrict F hAT) = 0 := by
    apply Finset.sup_induction (s := a) (f := U)
      (p := fun W : Opens X => ∃ hWT : W ≤ T, φ.comp (compactCorestrict F hWT) = 0)
    · refine ⟨bot_le, ?_⟩
      apply LinearMap.ext
      intro s
      have hs : s = 0 := Subtype.ext (section_on_empty_zero F s.val)
      simp only [hs, LinearMap.comp_apply, map_zero]
    · intro V ⟨hVT, hV⟩ W ⟨hWT, hW⟩
      exact ⟨sup_le hVT hWT, compactDual_vanish_on_sup F T V W hVT hWT φ hV hW⟩
    · intro i _
      exact ⟨hUT i, hφ i⟩
  apply LinearMap.ext
  intro s
  obtain ⟨C, hC, hCT, hsC⟩ := s.property
  obtain ⟨a, ha⟩ := hC.elim_finite_subcover (fun i => (U i : Set X))
    (fun i => (U i).isOpen) (by
      intro x hx
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover (hCT hx))
      exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hCA : C ⊆ (a.sup U : Opens X) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ha hx)
    obtain ⟨hia, hxU⟩ := Set.mem_iUnion.mp hi
    exact (Finset.le_sup (f := U) hia) hxU
  have hAT : a.sup U ≤ T := Finset.sup_le (fun i _ => hUT i)
  let t : compactSections F (a.sup U) :=
    ⟨(F.obj.map (homOfLE hAT).op).hom s.val,
      C, hC, hCA, sectionsSupportedIn_restrict F hAT C hsC⟩
  have ht : compactCorestrict F hAT t = s := Subtype.ext
    (compactExtension_unique F hAT t.val _ s.val (extendCompactSection_spec F hAT t)
      ⟨rfl, C, hC, hCA, hsC⟩)
  have he := LinearMap.congr_fun (hf a).choose_spec t
  change φ (compactCorestrict F hAT t) = 0 at he
  simpa only [ht, LinearMap.zero_apply] using he

theorem compactDual_ext_of_cover (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] {ι : Type} (T : Opens X) (U : ι → Opens X)
    (hUT : ∀ i, U i ≤ T) (hcover : T ≤ iSup U)
    (φ ψ : Module.Dual K (compactSections F T))
    (hφ : ∀ i, φ.comp (compactCorestrict F (hUT i)) = ψ.comp (compactCorestrict F (hUT i))) :
    φ = ψ := by
  apply sub_eq_zero.mp
  apply compactDual_vanish_of_cover F T U hUT hcover (φ - ψ)
  intro i
  rw [LinearMap.sub_comp, hφ i, sub_self]

theorem compactDual_ext_of_binary_cover (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] (T U V : Opens X) (hUT : U ≤ T) (hVT : V ≤ T)
    (hcover : T ≤ U ⊔ V) (φ ψ : Module.Dual K (compactSections F T))
    (hU : φ.comp (compactCorestrict F hUT) = ψ.comp (compactCorestrict F hUT))
    (hV : φ.comp (compactCorestrict F hVT) = ψ.comp (compactCorestrict F hVT)) : φ = ψ := by
  let A : Bool → Opens X := fun b => if b then U else V
  have hAT (b : Bool) : A b ≤ T := by cases b <;> assumption
  apply compactDual_ext_of_cover F T A hAT
  · apply hcover.trans
    apply sup_le
    · exact le_iSup A true
    · exact le_iSup A false
  · intro b
    cases b
    · exact hV
    · exact hU

theorem compactDualRestrict_comp (F : X.Sheaf (ModuleCat.{0} K))
    {U V T : Opens X} (hUV : U ≤ V) (hVT : V ≤ T)
    (φ : Module.Dual K (compactSections F T)) :
    (φ.comp (compactCorestrict F hVT)).comp (compactCorestrict F hUV) =
      φ.comp (compactCorestrict F (hUV.trans hVT)) := by
  rw [LinearMap.comp_assoc, compactCorestrict_comp]

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
