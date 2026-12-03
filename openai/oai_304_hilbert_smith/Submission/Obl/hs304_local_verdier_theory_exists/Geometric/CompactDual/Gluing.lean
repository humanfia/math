-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/Gluing.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Partial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X]

/-- Compatible compact-dual functionals glue over an arbitrary open cover. -/
theorem compactDual_gluing (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] {ι : Type} (T : Opens X) (U : ι → Opens X)
    (hUT : ∀ i, U i ≤ T) (hcover : T ≤ iSup U)
    (sf : ∀ i, Module.Dual K (compactSections F (U i)))
    (hsf : ∀ i j,
      (sf i).comp (compactCorestrict F (show U i ⊓ U j ≤ U i from inf_le_left)) =
      (sf j).comp (compactCorestrict F (show U i ⊓ U j ≤ U j from inf_le_right))) :
    ∃! φ : Module.Dual K (compactSections F T),
      ∀ i, φ.comp (compactCorestrict F (hUT i)) = sf i := by
  classical
  let c : Set (compactSections F T →ₗ.[K] K) := {p | ∃ (W : Opens X) (hWT : W ≤ T)
    (φ : Module.Dual K (compactSections F W)),
      IsCompactDualGluingOn F U sf W φ ∧ p = compactDualPartial F hWT φ}
  have hc : DirectedOn (· ≤ ·) c := by
    rintro p ⟨W, hWT, φ, hφ, rfl⟩ q ⟨Z, hZT, ψ, hψ, rfl⟩
    obtain ⟨χ, hχ, hχW, hχZ⟩ := compactDual_local_gluing_binary F U sf W Z
      ((sup_le hWT hZT).trans hcover) φ ψ hφ hψ
    refine ⟨compactDualPartial F (sup_le hWT hZT) χ,
      ⟨W ⊔ Z, sup_le hWT hZT, χ, hχ, rfl⟩, ?_, ?_⟩
    · exact compactDualPartial_le F hWT (sup_le hWT hZT) le_sup_left φ χ hχW
    · exact compactDualPartial_le F hZT (sup_le hWT hZT) le_sup_right ψ χ hχZ
  let p : compactSections F T →ₗ.[K] K := LinearPMap.sSup c hc
  have hpTop : p.domain = ⊤ := by
    apply top_unique
    intro s _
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
    obtain ⟨φ, hφ⟩ := compactDual_local_gluing_finite F U sf hsf a
    have hmem : compactDualPartial F hAT φ ∈ c := ⟨a.sup U, hAT, φ, hφ, rfl⟩
    exact (LinearPMap.le_sSup hc hmem).1 ⟨t, ht⟩
  let φ : Module.Dual K (compactSections F T) :=
    p.toFun.comp (LinearEquiv.ofTop p.domain hpTop).symm.toLinearMap
  have hφ (i : ι) : φ.comp (compactCorestrict F (hUT i)) = sf i := by
    apply LinearMap.ext
    intro s
    have hmem : compactDualPartial F (hUT i) (sf i) ∈ c :=
      ⟨U i, hUT i, sf i, hsf i, rfl⟩
    have hle := LinearPMap.le_sSup hc hmem
    have hs : compactCorestrict F (hUT i) s ∈ (compactDualPartial F (hUT i) (sf i)).domain :=
      ⟨s, rfl⟩
    calc
      φ (compactCorestrict F (hUT i) s) = p ⟨compactCorestrict F (hUT i) s, hle.1 hs⟩ := rfl
      _ = compactDualPartial F (hUT i) (sf i) ⟨compactCorestrict F (hUT i) s, hs⟩ :=
        (hle.2 rfl).symm
      _ = sf i s := compactDualPartial_apply F (hUT i) (sf i) s hs
  refine ⟨φ, hφ, ?_⟩
  intro ψ hψ
  apply compactDual_ext_of_cover F T U hUT hcover
  intro i
  exact (hψ i).trans (hφ i).symm

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
