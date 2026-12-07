import Submission.Lib.RibbonPermutation.Euler
import Submission.Lib.RibbonPermutation.OptionClasses

/-!
Generic cycle, component and genus-zero permutation bookkeeping.
Adapted from: here:o023
Original proofs written in this workspace by session x0081.
-/


set_option autoImplicit false

namespace Submission.Lib.RibbonPermutation

open Equiv

variable {D : Type*}

/-- A permutation fixing `none` is the extension of its bypass permutation. -/
theorem optionCongr_removeNone_of_fixed (α : Perm (Option D)) (ha : α none = none) :
    α.removeNone.optionCongr = α := by
  classical
  rw [map_equiv_removeNone]
  simp [ha, Perm.mul_def]

/-- Bypassing a fixed dart in the edge pairing also bypasses it in the face permutation. -/
theorem removeNone_face_of_fixed (α ρ : Perm (Option D)) (ha : α none = none) :
    (α * ρ).removeNone = α.removeNone * ρ.removeNone := by
  conv_lhs => rw [← optionCongr_removeNone_of_fixed α ha]
  exact removeNone_mul_optionCongr ρ α.removeNone

/-- Cycles of either generating permutation stay in graph components. -/
theorem sameCycle_left_component (α ρ : Perm D) {x y : D} (h : α.SameCycle x y) :
    componentSetoid α ρ x y :=
  sameCycle_le_setoid α (componentSetoid α ρ) id (component_left α ρ) h

theorem sameCycle_right_component (α ρ : Perm D) {x y : D} (h : ρ.SameCycle x y) :
    componentSetoid α ρ x y :=
  sameCycle_le_setoid ρ (componentSetoid α ρ) id (component_right α ρ) h

/-- Bypassing an unpaired dart preserves connectivity among the other darts. -/
theorem component_removeNone_of_fixed (α ρ : Perm (Option D)) (ha : α none = none)
    (x y : D) :
    componentSetoid α.removeNone ρ.removeNone x y ↔
      componentSetoid α ρ (some x) (some y) := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · apply sameCycle_left_component α ρ
        apply (sameCycle_removeNone α x _).mp
        exact Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
      · apply sameCycle_right_component α ρ
        apply (sameCycle_removeNone ρ x _).mp
        exact Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
    | refl => exact (componentSetoid _ _).refl _
    | symm x y hxy ih => exact (componentSetoid _ _).symm ih
    | trans x y z hxy hyz ih₁ ih₂ => exact (componentSetoid _ _).trans ih₁ ih₂
  · let f : Option D → D := fun z => z.getD ((ρ none).getD x)
    have stepα (z : Option D) :
        componentSetoid α.removeNone ρ.removeNone (f z) (f (α z)) := by
      cases z with
      | none => rw [ha]
      | some z =>
        have he : some (α.removeNone z) = α (some z) :=
          congrArg (fun e : Perm (Option D) => e (some z))
            (optionCongr_removeNone_of_fixed α ha)
        have hf := congrArg f he
        change α.removeNone z = f (α (some z)) at hf
        rw [← hf]
        exact component_left _ _ z
    have stepρ (z : Option D) :
        componentSetoid α.removeNone ρ.removeNone (f z) (f (ρ z)) :=
      sameCycle_right_component _ _ (removeNone_projection_step ρ x z)
    intro h
    have lift {u v : Option D} (h : componentSetoid α ρ u v) :
        componentSetoid α.removeNone ρ.removeNone (f u) (f v) := by
      induction h with
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · exact stepα x
        · exact stepρ x
      | refl => exact (componentSetoid _ _).refl _
      | symm x y hxy ih => exact (componentSetoid _ _).symm ih
      | trans x y z hxy hyz ih₁ ih₂ => exact (componentSetoid _ _).trans ih₁ ih₂
    exact lift h

/-- A dart fixed by both generators is an isolated component. -/
theorem component_eq_of_fixed (α ρ : Perm D) {x y : D} (ha : α x = x) (hr : ρ x = x)
    (h : componentSetoid α ρ x y) : x = y := by
  have all {a b : D} (h : componentSetoid α ρ a b) : a = x ↔ b = x := by
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact ⟨fun h => by subst a; exact ha,
          fun h => α.injective (h.trans ha.symm)⟩
      · exact ⟨fun h => by subst a; exact hr,
          fun h => ρ.injective (h.trans hr.symm)⟩
    | refl => rfl
    | symm a b hab ih => exact ih.symm
    | trans a b c hab hbc ih₁ ih₂ => exact ih₁.trans ih₂
  exact ((all h).mp rfl).symm

/-- Bypassing an unpaired dart removes one component exactly when that dart was isolated. -/
theorem card_components_removeNone_of_fixed [Finite D]
    (α ρ : Perm (Option D)) (ha : α none = none) :
    Nat.card (Components α ρ) = Nat.card (Components α.removeNone ρ.removeNone) +
      if ρ none = none then 1 else 0 := by
  classical
  split_ifs with hr
  · exact card_quotient_of_isolated (componentSetoid α ρ)
      (componentSetoid α.removeNone ρ.removeNone) (component_removeNone_of_fixed α ρ ha)
      (fun a h => Option.some_ne_none a (component_eq_of_fixed α ρ ha hr h).symm)
  · obtain ⟨a, he⟩ := Option.ne_none_iff_exists'.mp hr
    have hh : componentSetoid α ρ none (some a) := he ▸ component_right α ρ none
    simpa only [Nat.add_zero] using
      (card_quotient_of_attached (componentSetoid α ρ)
        (componentSetoid α.removeNone ρ.removeNone)
        (component_removeNone_of_fixed α ρ ha) a hh).symm

/-- Suppressing an unpaired dart preserves the spherical Euler identity. -/
theorem spherical_removeNone_of_fixed [Fintype D] (α ρ : Perm (Option D))
    (ha : α none = none) (h : Spherical α ρ) : Spherical α.removeNone ρ.removeNone := by
  classical
  have hcα := card_cycles_removeNone_of_eq α ha
  have hcρ := card_cycles_removeNone ρ
  have hcf := card_cycles_removeNone (α * ρ)
  have hcc := card_components_removeNone_of_fixed α ρ ha
  have hf : (α * ρ) none = none ↔ ρ none = none := by
    change α (ρ none) = none ↔ ρ none = none
    simpa only [ha] using
      (show α (ρ none) = α none ↔ ρ none = none from α.injective.eq_iff)
  simp only [removeNone_face_of_fixed α ρ ha, hf] at hcf
  unfold Spherical at h ⊢
  rw [Fintype.card_option] at h
  omega

end Submission.Lib.RibbonPermutation
