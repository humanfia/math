-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/BoundaryCoverSections/CoverSections.lean.
-- Adapted from: here:o022
module
public import Mathlib

noncomputable section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology

section
namespace CoverCriterion
open Set Function Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.twoPointPermEquiv, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/CoverSections.lean:12-21, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o306/x0653, CoverSections.lean.
/-- The permutation group of a two-point set is the multiplicative mod-two group. -/
def twoPointPermEquiv {A : Type*} (hA : Nat.card A = 2) :
    Equiv.Perm A ≃* Multiplicative (ZMod 2) := by
  classical
  letI : Finite A := Nat.finite_of_card_ne_zero (by omega)
  letI : Fintype A := Fintype.ofFinite A
  apply mulEquivOfPrimeCardEq (p := 2)
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hA]
    decide
  · simp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.doubleCover_monodromy_trivial, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/CoverSections.lean:23-33, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o306/x0653, CoverSections.lean.
/-- With no mod-two characters, a double cover has trivial monodromy. -/
theorem doubleCover_monodromy_trivial
    {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {p : E → X} (hp : IsCoveringMap p) (hcard : ∀ x, Nat.card (p ⁻¹' {x}) = 2)
    (hchar : ∀ x : X, ∀ φ : FundamentalGroup X x →* Multiplicative (ZMod 2), φ = 1)
    (x : X) (γ : FundamentalGroup X x) : hp.monodromyPerm x γ = 1 := by
  let e := twoPointPermEquiv (hcard x)
  apply e.injective
  have h := congrArg (fun φ : FundamentalGroup X x →* Multiplicative (ZMod 2) => φ γ)
    (hchar x (e.toMonoidHom.comp (hp.monodromyPerm x)))
  simpa using h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.covering_lift_of_fixed_monodromy, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/CoverSections.lean:37-61, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o306/x0653, CoverSections.lean.
set_option backward.isDefEq.respectTransparency.types false in
open Path.Homotopic.Quotient in
/-- A covering lifts maps from a connected, locally path-connected space when
its monodromy fixes the chosen initial lift of every loop in the base. -/
theorem covering_lift_of_fixed_monodromy
    {X E A : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace A]
    [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : E → X} (hp : IsCoveringMap p) (f : C(A, X)) (a₀ : A) (e₀ : E)
    (he : p e₀ = f a₀)
    (hmono : ∀ γ : FundamentalGroup X (f a₀), hp.monodromy γ.toPath ⟨e₀, he⟩ = ⟨e₀, he⟩) :
    ∃! F : C(A, E), F a₀ = e₀ ∧ p ∘ F = f := by
  refine hp.isLocalHomeomorph.existsUnique_continuousMap_lifts f a₀ e₀ he
    (fun γ γ_0 => ?_)
    fun γ γ' Γ Γ' γ_0 γ'_0 Γ_0 Γ'_0 Γ_lifts Γ'_lifts γγ'1 => ?_
  · simpa [and_comm] using hp.exists_path_lifts (f.comp γ) e₀ (by simp [γ_0, he])
  rw [(hp.eq_liftPath_iff' <| by simp [γ_0, he]).mpr ⟨Γ_lifts, Γ_0⟩,
    (hp.eq_liftPath_iff' <| by simp [γ'_0, he]).mpr ⟨Γ'_lifts, Γ'_0⟩]
  let pγ : Path a₀ (γ 1) := ⟨γ, γ_0, rfl⟩
  let pγ' : Path a₀ (γ 1) := ⟨γ', γ'_0, γγ'1.symm⟩
  change (hp.monodromy (.mk <| pγ.map f.continuous) ⟨e₀, he⟩).1 =
    (hp.monodromy (.mk <| pγ'.map f.continuous) ⟨e₀, he⟩).1
  rw [← Subtype.ext_iff]
  apply (hp.monodromy_bijective <| .mk (pγ'.map f.continuous).symm).1
  simp_rw [← hp.monodromy_trans_apply, ← mk_trans]
  conv_rhs => rw [← eq.2 ⟨.reflTransSymm _⟩, mk_refl, hp.monodromy_refl]
  rw [Path.map_symm, ← Path.map_trans]
  exact hmono (FundamentalGroup.fromPath (.mk ((pγ.trans pγ'.symm).map f.continuous)))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.doubleCover_section_of_characters_trivial, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/CoverSections.lean:63-108, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o306/x0653, CoverSections.lean.
/-- Trivial mod-two fundamental-group characters give a section of every
double cover, even when the base has arbitrarily many connected components. -/
theorem doubleCover_section_of_characters_trivial
    {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [LocallyPathConnectedSpace X]
    {p : E → X} (hp : IsCoveringMap p) (hcard : ∀ x, Nat.card (p ⁻¹' {x}) = 2)
    (hchar : ∀ x : X, ∀ φ : FundamentalGroup X x →* Multiplicative (ZMod 2), φ = 1) :
    ∃ s : X → E, Continuous s ∧ ∀ x, p (s x) = x := by
  classical
  choose r hr using (ConnectedComponents.surjective_coe :
    Surjective (ConnectedComponents.mk : X → ConnectedComponents X))
  let C (c : ConnectedComponents X) := connectedComponent (r c)
  have hmem (x : X) : x ∈ C (.mk x) := by
    apply ConnectedComponents.coe_eq_coe'.mp
    exact (hr (.mk x)).symm
  have hlift (c : ConnectedComponents X) :
      ∃ F : C(C c, E), ∀ x : C c, p (F x) = x.val := by
    let : LocallyPathConnectedSpace (C c) := isOpen_connectedComponent.locallyPathConnectedSpace
    let : ConnectedSpace (C c) := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    let : PathConnectedSpace (C c) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
    obtain ⟨e, _, _, _⟩ := Nat.card_eq_two_iff.mp (hcard (r c))
    obtain ⟨F, ⟨_, hF⟩, _⟩ := covering_lift_of_fixed_monodromy hp
      ⟨Subtype.val, continuous_subtype_val⟩ ⟨r c, mem_connectedComponent⟩ e.val e.property
      (fun γ => by
        have h := doubleCover_monodromy_trivial hp hcard hchar (r c) γ
        exact congrArg (fun σ : Equiv.Perm (p ⁻¹' {r c}) => σ e) h)
    exact ⟨F, congr_fun hF⟩
  choose F hF using hlift
  let s (x : X) := F (.mk x) ⟨x, hmem x⟩
  refine ⟨s, ?_, fun x => hF (.mk x) ⟨x, hmem x⟩⟩
  have hs (c : ConnectedComponents X) (x : C c) : s x.val = F c x := by
    have hx : ConnectedComponents.mk x.val = c :=
      (ConnectedComponents.coe_eq_coe'.mpr x.property).trans (hr c)
    rcases x with ⟨x, hxc⟩
    dsimp only at hx
    subst c
    rfl
  apply continuous_of_continuousOn_iUnion_of_isOpen (s := C)
  · intro c
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (F c).continuous.congr (fun x => (hs c x).symm)
  · intro c
    exact isOpen_connectedComponent
  · apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨.mk x, hmem x⟩

end CoverCriterion
end

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology
end
