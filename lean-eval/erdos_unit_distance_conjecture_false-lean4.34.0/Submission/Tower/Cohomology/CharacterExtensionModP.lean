import Mathlib

/-!
# Extending mod-`p` characters

This file isolates the linear-algebra step in the idèle-character argument.
A `ZMod p`-valued character on a subgroup of an abelian group extends to the
ambient group exactly when it vanishes on the subgroup elements which are
`p`-multiples in the ambient group.
-/

namespace Submission.Tower.CharacterExtensionModP

variable {p : ℕ}
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- An element is zero modulo `p` exactly when it is a `p`-multiple. -/
theorem modN_mkQ_eq_zero_iff (b : B) :
    ModN.mkQ p b = 0 ↔ ∃ x : B, p • x = b := by
  change Submodule.Quotient.mk b = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    simpa using hx
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    simpa using hx

variable [Fact p.Prime]

/-- A character on an additive subgroup extends to the ambient abelian group
if and only if it kills the kernel of the induced map modulo `p`. -/
theorem character_extends_iff_kills_modN_kernel
    (A : AddSubgroup B) (f : A →+ ZMod p) :
    (∃ g : B →+ ZMod p, g.comp A.subtype = f) ↔
      ∀ a : A, ModN.mkQ p (a : B) = 0 → f a = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ a ha
    let gbar : ModN B p →ₗ[ZMod p] ZMod p :=
      (ModN.liftEquiv').symm ⟨g, by intro x; simp⟩
    change g (a : B) = 0
    change gbar (ModN.mkQ p (a : B)) = 0
    rw [ha, map_zero]
  · intro h
    let fbar : ModN A p →ₗ[ZMod p] ZMod p :=
      (ModN.liftEquiv').symm ⟨f, by intro x; simp⟩
    let i : ModN A p →ₗ[ZMod p] ModN B p :=
      (ModN.liftEquiv').symm
        ⟨(ModN.mkQ p).comp A.subtype, by
          intro x
          simp only [AddMonoidHom.coe_comp, Function.comp_apply]
          rw [← Nat.cast_smul_eq_nsmul (R := ZMod p)]
          simp⟩
    have hker : i.ker ≤ fbar.ker := by
      intro x hx
      have hsurj : Function.Surjective (ModN.mkQ p : A → ModN A p) :=
        Submodule.mkQ_surjective _
      obtain ⟨a, rfl⟩ := hsurj x
      rw [LinearMap.mem_ker] at hx ⊢
      change f a = 0
      apply h a
      change i (ModN.mkQ p a) = 0 at hx
      exact hx
    let fquot : ((ModN A p) ⧸ i.ker) →ₗ[ZMod p] ZMod p :=
      i.ker.liftQ fbar hker
    let frange : i.range →ₗ[ZMod p] ZMod p :=
      fquot.comp i.quotKerEquivRange.symm.toLinearMap
    obtain ⟨gbar, hgbar⟩ := LinearMap.exists_extend (K := ZMod p) frange
    let g : B →+ ZMod p := gbar.toAddMonoidHom.comp (ModN.mkQ p)
    refine ⟨g, ?_⟩
    ext a
    change gbar (ModN.mkQ p (a : B)) = f a
    have hi : i (ModN.mkQ p a) = ModN.mkQ p (a : B) := rfl
    rw [← hi]
    have hext := LinearMap.congr_fun hgbar
      (⟨i (ModN.mkQ p a), i.mem_range_self (ModN.mkQ p a)⟩ : i.range)
    change (gbar.comp i.range.subtype)
      (⟨i (ModN.mkQ p a), i.mem_range_self (ModN.mkQ p a)⟩ : i.range) = f a
    rw [hext]
    change fquot (i.quotKerEquivRange.symm
      ⟨i (ModN.mkQ p a), i.mem_range_self (ModN.mkQ p a)⟩) = f a
    have hquot :
        i.quotKerEquivRange.symm
            ⟨i (ModN.mkQ p a), i.mem_range_self (ModN.mkQ p a)⟩ =
          Submodule.Quotient.mk (ModN.mkQ p a) := by
      apply i.quotKerEquivRange.injective
      apply Subtype.ext
      simp only [LinearEquiv.apply_symm_apply,
        LinearMap.quotKerEquivRange_apply_mk]
    rw [hquot]
    change fquot (Submodule.Quotient.mk (ModN.mkQ p a)) = f a
    rw [Submodule.liftQ_apply]
    rfl

/-- The explicit ambient-`p`-multiples formulation of the extension
criterion. -/
theorem character_extends_iff_kills_multiples
    (A : AddSubgroup B) (f : A →+ ZMod p) :
    (∃ g : B →+ ZMod p, g.comp A.subtype = f) ↔
      ∀ (a : A) (b : B), p • b = (a : B) → f a = 0 := by
  rw [character_extends_iff_kills_modN_kernel]
  constructor
  · intro h a b hb
    apply h a
    rw [modN_mkQ_eq_zero_iff]
    exact ⟨b, hb⟩
  · intro h a ha
    rw [modN_mkQ_eq_zero_iff] at ha
    obtain ⟨b, hb⟩ := ha
    exact h a b hb

section Topological

variable [TopologicalSpace B] [IsTopologicalAddGroup B]

/-- A continuous mod-`p` character on an open subgroup extends continuously
to the ambient topological abelian group exactly when it kills the subgroup
elements which are `p`-multiples in the ambient group. -/
theorem continuous_character_extends_iff_kills_multiples
    (A : AddSubgroup B) (hA : IsOpen (A : Set B))
    (f : A →+ ZMod p) (hf : Continuous f) :
    (∃ g : B →+ ZMod p,
        g.comp A.subtype = f ∧ Continuous g) ↔
      ∀ (a : A) (b : B), p • b = (a : B) → f a = 0 := by
  constructor
  · rintro ⟨g, hg, _⟩
    exact (character_extends_iff_kills_multiples A f).1 ⟨g, hg⟩
  · intro hkill
    obtain ⟨g, hg⟩ :=
      (character_extends_iff_kills_multiples A f).2 hkill
    let K : AddSubgroup B := f.ker.map A.subtype
    have hKcarrier : (K : Set B) = A.subtype '' (f.ker : Set A) := by
      ext x
      change (∃ y, y ∈ f.ker ∧ A.subtype y = x) ↔
        ∃ y, y ∈ f.ker ∧ A.subtype y = x
      rfl
    have hKopen : IsOpen (K : Set B) := by
      rw [hKcarrier]
      apply hA.isOpenEmbedding_subtypeVal.isOpenMap
      exact (isOpen_discrete ({0} : Set (ZMod p))).preimage hf
    have hKle : K ≤ g.ker := by
      intro x hx
      change x ∈ (K : Set B) at hx
      rw [hKcarrier] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      change g (a : B) = 0
      have hga := DFunLike.congr_fun hg a
      change g (a : B) = f a at hga
      exact hga.trans ha
    have hker : IsOpen (g.ker : Set B) :=
      AddSubgroup.isOpen_mono hKle hKopen
    refine ⟨g, hg, ?_⟩
    apply continuous_of_continuousAt_zero g
    rw [ContinuousAt, map_zero, nhds_discrete (ZMod p)]
    apply Filter.tendsto_pure.2
    filter_upwards [hker.mem_nhds g.ker.zero_mem] with x hx
    exact hx

end Topological

end Submission.Tower.CharacterExtensionModP
