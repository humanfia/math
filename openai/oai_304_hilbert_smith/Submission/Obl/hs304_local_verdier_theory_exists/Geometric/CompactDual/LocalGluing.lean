-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/LocalGluing.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Separated

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X]

/-- Agreement with all prescribed local functionals, including on partial overlaps. -/
def IsCompactDualGluingOn (F : X.Sheaf (ModuleCat.{0} K)) {ι : Type}
    (U : ι → Opens X) (sf : ∀ i, Module.Dual K (compactSections F (U i)))
    (W : Opens X) (φ : Module.Dual K (compactSections F W)) : Prop :=
  ∀ i, φ.comp (compactCorestrict F (show W ⊓ U i ≤ W from inf_le_left)) =
    (sf i).comp (compactCorestrict F (show W ⊓ U i ≤ U i from inf_le_right))

theorem compactDual_local_agreement_overlap (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] {ι : Type} (U : ι → Opens X)
    (sf : ∀ i, Module.Dual K (compactSections F (U i))) (W Z : Opens X)
    (hcover : W ⊓ Z ≤ iSup U)
    (φ : Module.Dual K (compactSections F W)) (ψ : Module.Dual K (compactSections F Z))
    (hφ : IsCompactDualGluingOn F U sf W φ) (hψ : IsCompactDualGluingOn F U sf Z ψ) :
    φ.comp (compactCorestrict F (show W ⊓ Z ≤ W from inf_le_left)) =
      ψ.comp (compactCorestrict F (show W ⊓ Z ≤ Z from inf_le_right)) := by
  let A : ι → Opens X := fun i => (W ⊓ Z) ⊓ U i
  have hAI (i : ι) : A i ≤ W ⊓ Z := inf_le_left
  have hcov : W ⊓ Z ≤ iSup A := by
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover hx)
    exact Opens.mem_iSup.mpr ⟨i, hx, hi⟩
  apply compactDual_ext_of_cover F (W ⊓ Z) A hAI hcov
  intro i
  have hAWU : A i ≤ W ⊓ U i := fun x hx => ⟨hx.1.1, hx.2⟩
  have hAZU : A i ≤ Z ⊓ U i := fun x hx => ⟨hx.1.2, hx.2⟩
  calc
    _ = (φ.comp (compactCorestrict F (show W ⊓ U i ≤ W from inf_le_left))).comp
        (compactCorestrict F hAWU) := by simp only [compactDualRestrict_comp]
    _ = ((sf i).comp (compactCorestrict F (show W ⊓ U i ≤ U i from inf_le_right))).comp
        (compactCorestrict F hAWU) := congrArg (fun a => a.comp (compactCorestrict F hAWU)) (hφ i)
    _ = ((sf i).comp (compactCorestrict F (show Z ⊓ U i ≤ U i from inf_le_right))).comp
        (compactCorestrict F hAZU) := by simp only [compactDualRestrict_comp]
    _ = (ψ.comp (compactCorestrict F (show Z ⊓ U i ≤ Z from inf_le_left))).comp
        (compactCorestrict F hAZU) := congrArg (fun a => a.comp (compactCorestrict F hAZU)) (hψ i).symm
    _ = _ := by simp only [compactDualRestrict_comp]

theorem compactDual_local_gluing_binary (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] {ι : Type} (U : ι → Opens X)
    (sf : ∀ i, Module.Dual K (compactSections F (U i))) (W Z : Opens X)
    (hcover : W ⊔ Z ≤ iSup U)
    (φ : Module.Dual K (compactSections F W)) (ψ : Module.Dual K (compactSections F Z))
    (hφ : IsCompactDualGluingOn F U sf W φ) (hψ : IsCompactDualGluingOn F U sf Z ψ) :
    ∃ χ : Module.Dual K (compactSections F (W ⊔ Z)),
      IsCompactDualGluingOn F U sf (W ⊔ Z) χ ∧
      χ.comp (compactCorestrict F le_sup_left) = φ ∧
      χ.comp (compactCorestrict F le_sup_right) = ψ := by
  have hcomp := compactDual_local_agreement_overlap F U sf W Z
    (inf_le_left.trans (le_sup_left.trans hcover)) φ ψ hφ hψ
  obtain ⟨χ, ⟨hχW, hχZ⟩, _⟩ := compactDual_binary_gluing F (W ⊔ Z) W Z
    le_sup_left le_sup_right le_rfl φ ψ hcomp
  refine ⟨χ, ?_, hχW, hχZ⟩
  intro i
  have hWI : W ⊓ U i ≤ (W ⊔ Z) ⊓ U i := inf_le_inf_right _ le_sup_left
  have hZI : Z ⊓ U i ≤ (W ⊔ Z) ⊓ U i := inf_le_inf_right _ le_sup_right
  apply compactDual_ext_of_binary_cover F ((W ⊔ Z) ⊓ U i) (W ⊓ U i) (Z ⊓ U i) hWI hZI
  · intro x hx
    exact hx.1.elim (fun hxW => Or.inl ⟨hxW, hx.2⟩) (fun hxZ => Or.inr ⟨hxZ, hx.2⟩)
  · calc
      _ = (χ.comp (compactCorestrict F (show W ≤ W ⊔ Z from le_sup_left))).comp
          (compactCorestrict F (show W ⊓ U i ≤ W from inf_le_left)) := by
            simp only [compactDualRestrict_comp]
      _ = φ.comp (compactCorestrict F (show W ⊓ U i ≤ W from inf_le_left)) := by rw [hχW]
      _ = (sf i).comp (compactCorestrict F (show W ⊓ U i ≤ U i from inf_le_right)) := hφ i
      _ = _ := by simp only [compactDualRestrict_comp]
  · calc
      _ = (χ.comp (compactCorestrict F (show Z ≤ W ⊔ Z from le_sup_right))).comp
          (compactCorestrict F (show Z ⊓ U i ≤ Z from inf_le_left)) := by
            simp only [compactDualRestrict_comp]
      _ = ψ.comp (compactCorestrict F (show Z ⊓ U i ≤ Z from inf_le_left)) := by rw [hχZ]
      _ = (sf i).comp (compactCorestrict F (show Z ⊓ U i ≤ U i from inf_le_right)) := hψ i
      _ = _ := by simp only [compactDualRestrict_comp]

theorem compactDual_local_gluing_finite (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] {ι : Type} (U : ι → Opens X)
    (sf : ∀ i, Module.Dual K (compactSections F (U i)))
    (hsf : ∀ i j,
      (sf i).comp (compactCorestrict F (show U i ⊓ U j ≤ U i from inf_le_left)) =
      (sf j).comp (compactCorestrict F (show U i ⊓ U j ≤ U j from inf_le_right)))
    (a : Finset ι) : ∃ φ : Module.Dual K (compactSections F (a.sup U)),
      IsCompactDualGluingOn F U sf (a.sup U) φ := by
  have hfinite : ∃ hWT : a.sup U ≤ iSup U,
      ∃ φ : Module.Dual K (compactSections F (a.sup U)),
        IsCompactDualGluingOn F U sf (a.sup U) φ := by
    apply Finset.sup_induction (s := a) (f := U)
      (p := fun W : Opens X => ∃ hWT : W ≤ iSup U,
        ∃ φ : Module.Dual K (compactSections F W), IsCompactDualGluingOn F U sf W φ)
    · refine ⟨bot_le, 0, ?_⟩
      intro i
      apply LinearMap.ext
      intro s
      have hz (W : Opens X) (hW : W = ⊥) (t : F.obj.obj (op W)) : t = 0 := by
        subst W
        exact section_on_empty_zero F t
      have hs : s = 0 := Subtype.ext (hz _ (bot_inf_eq _) s.val)
      simp only [hs, map_zero]
    · intro W ⟨hW, φ, hφ⟩ Z ⟨hZ, ψ, hψ⟩
      obtain ⟨χ, hχ, _, _⟩ := compactDual_local_gluing_binary F U sf W Z (sup_le hW hZ) φ ψ hφ hψ
      exact ⟨sup_le hW hZ, χ, hχ⟩
    · intro i _
      exact ⟨le_iSup U i, sf i, hsf i⟩
  exact hfinite.choose_spec

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
