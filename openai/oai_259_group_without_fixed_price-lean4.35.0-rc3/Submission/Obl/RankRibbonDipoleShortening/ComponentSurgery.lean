import Mathlib
import Submission.Obl.RankRibbonDipoleShortening.Surgery
import Submission.Lib.RibbonPermutation.Bypass
import Submission.Lib.PermutationPotentials.CycleSwaps

/-! Component counts for joining vertex cycles and retaining the removed edge as a bubble. -/

namespace Submission.Obl.RankRibbonDipoleShortening
namespace ComponentSurgery

open Equiv
open Submission.Lib.RibbonPermutation

variable {D : Type*} [DecidableEq D]

/-- Bypass a dart while retaining it as a fixed point. -/
def isolate (ρ : Perm D) (i : D) : Perm D := swap i (ρ i) * ρ

@[simp] theorem isolate_apply (ρ : Perm D) (i : D) : isolate ρ i i = i := by
  simp [isolate, Perm.mul_apply]

/-- Swapping related points preserves their class in any setoid. -/
theorem setoid_swap (r : Setoid D) (i j : D) (hij : r i j) (x : D) :
    r x (swap i j x) := by
  by_cases hxi : x = i
  · subst x
    simpa only [swap_apply_left] using hij
  · by_cases hxj : x = j
    · subst x
      simpa only [swap_apply_right] using r.symm hij
    · rw [swap_apply_of_ne_of_ne hxi hxj]

omit [DecidableEq D] in
/-- A relation containing both generator steps contains their component relation. -/
theorem component_le (α ρ : Perm D) (r : Setoid D)
    (hα : ∀ x, r x (α x)) (hρ : ∀ x, r x (ρ x)) :
    componentSetoid α ρ ≤ r := by
  intro a b hab
  exact Relation.EqvGen.eqvGen_le (by
    intro x y h
    rcases h with rfl | rfl
    · exact hα x
    · exact hρ x) a b hab

/-- Inserting a fixed dart into a vertex cycle adds precisely one component identification. -/
theorem component_swap_of_fixed (α ρ : Perm D) (i j : D) (hρ : ρ i = i) :
    componentSetoid α (swap i j * ρ) = mergeSetoid (componentSetoid α ρ) i j := by
  let r := mergeSetoid (componentSetoid α ρ) i j
  have hij : r i j := mergeSetoid_pair _ _ _
  have forward : componentSetoid α (swap i j * ρ) ≤ r := by
    apply component_le
    · intro x
      exact mergeSetoid_of_rel _ _ _ (component_left α ρ x)
    · intro x
      exact r.trans (mergeSetoid_of_rel _ _ _ (component_right α ρ x))
        (setoid_swap r i j hij (ρ x))
  have hnew : componentSetoid α (swap i j * ρ) i j := by
    simpa only [Perm.mul_apply, hρ, swap_apply_left] using
      component_right α (swap i j * ρ) i
  have hold : componentSetoid α ρ ≤ componentSetoid α (swap i j * ρ) := by
    apply component_le
    · exact component_left _ _
    · intro x
      have hx := component_right α (swap i j * ρ) x
      exact (componentSetoid _ _).trans hx
        ((componentSetoid _ _).symm (setoid_swap _ i j hnew (ρ x)))
  apply Setoid.ext
  intro x y
  constructor
  · intro h
    exact forward h
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with hab | ⟨rfl, rfl⟩
      · exact hold hab
      · exact hnew
    | refl => exact (componentSetoid _ _).refl _
    | symm a b hab ih => exact (componentSetoid _ _).symm ih
    | trans a b c hab hbc ih₁ ih₂ => exact (componentSetoid _ _).trans ih₁ ih₂

/-- Isolating an unpaired nonfixed dart creates exactly one additional component. -/
theorem card_components_isolate [Finite D] (α ρ : Perm D) (i : D)
    (hα : α i = i) (hρ : ρ i ≠ i) :
    Nat.card (Components α (isolate ρ i)) = Nat.card (Components α ρ) + 1 := by
  have hnot : ¬ componentSetoid α (isolate ρ i) i (ρ i) := by
    intro h
    exact hρ (component_eq_of_fixed α (isolate ρ i) hα (isolate_apply ρ i) h).symm
  have hc := card_mergeSetoid_of_not_rel (componentSetoid α (isolate ρ i)) i (ρ i) hnot
  have he := component_swap_of_fixed α (isolate ρ i) i (ρ i) (isolate_apply ρ i)
  have hinv : swap i (ρ i) * isolate ρ i = ρ := by simp [isolate, ← mul_assoc]
  rw [hinv] at he
  rw [← he] at hc
  exact hc

/-- Unpairing an edge while merging its endpoint cycles preserves components. -/
theorem component_unpair_merge [Finite D] (α ρ : Perm D) (i j : D)
    (hαi : α i = j) (hcycle : ¬ ρ.SameCycle i j) :
    componentSetoid (swap i j * α) (swap i j * ρ) = componentSetoid α ρ := by
  let β := swap i j * α
  let σ := swap i j * ρ
  have hpair : componentSetoid α ρ i j := by
    simpa only [hαi] using component_left α ρ i
  have hpair' : componentSetoid β σ i j := sameCycle_right_component β σ
    (Submission.Lib.PermutationPotentials.CycleSwaps.sameCycle_swap_mul_of_not_sameCycle
      ρ i j hcycle)
  have hforward : componentSetoid β σ ≤ componentSetoid α ρ := by
    apply component_le
    · intro x
      exact (componentSetoid α ρ).trans (component_left α ρ x)
        (setoid_swap _ i j hpair (α x))
    · intro x
      exact (componentSetoid α ρ).trans (component_right α ρ x)
        (setoid_swap _ i j hpair (ρ x))
  have hback : componentSetoid α ρ ≤ componentSetoid β σ := by
    apply component_le
    · intro x
      exact (componentSetoid β σ).trans (component_left β σ x)
        ((componentSetoid β σ).symm (setoid_swap _ i j hpair' (α x)))
    · intro x
      exact (componentSetoid β σ).trans (component_right β σ x)
        ((componentSetoid β σ).symm (setoid_swap _ i j hpair' (ρ x)))
  exact le_antisymm hforward hback

/-- Bypassing a second point leaves an already isolated point fixed. -/
theorem isolate_preserves_fixed (ρ : Perm D) (i j : D) (hρ : ρ i = i) (hij : i ≠ j) :
    isolate ρ j i = i := by
  have hne : i ≠ ρ j := fun h => hij (ρ.injective (hρ.trans h))
  simp only [isolate, Perm.mul_apply, hρ, swap_apply_of_ne_of_ne hij hne]

/-- The second bypass is nontrivial unless both original endpoint cycles were singletons. -/
theorem isolate_merge_ne (ρ : Perm D) (i j : D)
    (hij : i ≠ j) (hρi : ρ i ≠ j) (hρj : ρ j ≠ i)
    (hrest : ρ i ≠ i ∨ ρ j ≠ j) :
    isolate (swap i j * ρ) i j ≠ j := by
  by_cases hi : ρ i = i
  · have hj : ρ j ≠ j := hrest.resolve_left (not_not.mpr hi)
    simpa [isolate, Perm.mul_apply, hi, ← mul_assoc] using hj
  · by_cases hj : ρ j = j
    · simpa [isolate, Perm.mul_apply, swap_apply_of_ne_of_ne hi hρi, hj] using hρi
    · have hdiff : ρ j ≠ ρ i := ρ.injective.ne hij.symm
      simpa only [isolate, Perm.mul_apply, swap_apply_of_ne_of_ne hi hρi,
        swap_apply_of_ne_of_ne hρj hj, swap_apply_of_ne_of_ne hρj hdiff] using hj

/-- The two bypasses plus the retained bubble give precisely the port rewiring. -/
theorem rewire_eq_double_isolate (ρ : Perm D) (i j : D) :
    rewire ρ i j = swap i j * isolate (isolate (swap i j * ρ) i) j := by
  let t := swap i j
  have h (x : D) : t (swap i ((t * ρ) i) x) = swap j (ρ i) (t x) := by
    simpa only [t, swap_apply_left, Perm.mul_apply, swap_apply_self] using
      t.injective.map_swap i ((t * ρ) i) x
  ext x
  simp only [rewire, isolate, Perm.mul_apply]
  change swap i ((swap j (ρ i) * ρ) j) ((swap j (ρ i) * ρ) x) =
    t (swap j ((swap i ((t * ρ) i) * (t * ρ)) j)
      ((swap i ((t * ρ) i) * (t * ρ)) x))
  rw [t.injective.map_swap]
  simp only [t, swap_apply_right]
  change _ = swap i (t (swap i ((t * ρ) i) ((t * ρ) j)))
    (t (swap i ((t * ρ) i) ((t * ρ) x)))
  rw [h, h]
  simp only [Perm.mul_apply, t, swap_apply_self]

/-- Nondegenerate bubble surgery adds one component. -/
theorem card_components_rewire [Finite D] (α ρ : Perm D) (i j : D)
    (hαi : α i = j) (hαj : α j = i) (hcycle : ¬ ρ.SameCycle i j)
    (hrest : ρ i ≠ i ∨ ρ j ≠ j) :
    Nat.card (Components α (rewire ρ i j)) = Nat.card (Components α ρ) + 1 := by
  have hij : i ≠ j := fun h => hcycle (h.sameCycle ρ)
  have hρi : ρ i ≠ j := by
    intro h
    apply hcycle
    simpa only [h] using
      (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl ρ i))
  have hρj : ρ j ≠ i := by
    intro h
    apply hcycle
    simpa only [h] using
      (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl ρ j)).symm
  let β := swap i j * α
  let σ := swap i j * ρ
  let τ₁ := isolate σ i
  let τ₂ := isolate τ₁ j
  have hβi : β i = i := by simp [β, Perm.mul_apply, hαi]
  have hβj : β j = j := by simp [β, Perm.mul_apply, hαj]
  have hσi : σ i ≠ i := by
    intro h
    exact hρi ((swap_apply_eq_iff.mp h).trans (swap_apply_left i j))
  have hτ₁j : τ₁ j ≠ j := isolate_merge_ne ρ i j hij hρi hρj hrest
  have hτ₂i : τ₂ i = i := isolate_preserves_fixed τ₁ i j (isolate_apply σ i) hij
  have hτ₂j : τ₂ j = j := isolate_apply τ₁ j
  have hc₁ := card_components_isolate β σ i hβi hσi
  have hc₂ := card_components_isolate β τ₁ j hβj hτ₁j
  have hnot : ¬ componentSetoid β τ₂ i j := fun h =>
    hij (component_eq_of_fixed β τ₂ hβi hτ₂i h)
  have hc₃ := card_components_swap_of_not_related β τ₂ i j hβi hβj hnot
  have hrestore : swap i j * β = α := by simp [β, ← mul_assoc]
  rw [hrestore] at hc₃
  have hpair : componentSetoid α τ₂ i j := by
    simpa only [hαi] using component_left α τ₂ i
  have hrotate : componentSetoid α (swap i j * τ₂) = componentSetoid α τ₂ := by
    rw [component_swap_of_fixed α τ₂ i j hτ₂i,
      mergeSetoid_eq_of_rel _ i j hpair]
  have hbase : componentSetoid β σ = componentSetoid α ρ :=
    component_unpair_merge α ρ i j hαi hcycle
  dsimp only [Components] at hc₁ hc₂ hc₃ ⊢
  rw [hbase] at hc₁
  rw [rewire_eq_double_isolate]
  change Nat.card (Quotient (componentSetoid α (swap i j * τ₂))) = _
  rw [hrotate]
  change Nat.card (Quotient (componentSetoid β τ₁)) = _ at hc₁
  change Nat.card (Quotient (componentSetoid β τ₂)) = _ at hc₂
  omega

/-- A connected nondegenerate witness becomes exactly the outer component and its bubble. -/
theorem card_components_rewire_connected [Finite D] (α ρ : Perm D) (i j : D)
    (hαi : α i = j) (hαj : α j = i) (hcycle : ¬ ρ.SameCycle i j)
    (hrest : ρ i ≠ i ∨ ρ j ≠ j)
    (hconn : ∀ a b, componentSetoid α ρ a b) :
    Nat.card (Components α (rewire ρ i j)) = 2 := by
  have hcard : Nat.card (Components α ρ) = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨Quotient.mk _ i, ?_⟩
    intro z
    induction z using Quotient.inductionOn with
    | h z => exact Quotient.sound (hconn z i)
  rw [card_components_rewire α ρ i j hαi hαj hcycle hrest, hcard]

end ComponentSurgery
end Submission.Obl.RankRibbonDipoleShortening
