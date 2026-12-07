import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import ChallengeDeps

namespace Submission.Obl.FixedPriceConstruction

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

/-- Express a left action as a right action. -/
def rightTranslate (x : X) (g : Γ) : X := g⁻¹ • x

@[simp] theorem rightTranslate_one (x : X) : rightTranslate x (1 : Γ) = x := by
  simp [rightTranslate]

theorem rightTranslate_mul (x : X) (g h : Γ) :
    rightTranslate x (g * h) = rightTranslate (rightTranslate x g) h := by
  simp [rightTranslate, mul_smul]

@[simp] theorem rightTranslate_inv_cancel (x : X) (g : Γ) :
    rightTranslate (rightTranslate x g⁻¹) g = x := by simp [rightTranslate]

@[simp] theorem rightTranslate_cancel_inv (x : X) (g : Γ) :
    rightTranslate (rightTranslate x g) g⁻¹ = x := by simp [rightTranslate]

/-- The propagation argument of Proposition 2.4, isolated from measure theory.
The first 99 source heights, together with the subgroup edges, supply every a-edge. -/
theorem height_propagation
    (a w : Γ) (u : Fin 100 → Γ) (b : Fin 99 → Γ)
    (hu0 : u 0 = 1)
    (hu : ∀ i : Fin 99, u i.succ = u i.castSucc * a * b i)
    (hw : w = u 99 * a)
    (M : ℕ) [NeZero M] (height : X → ZMod M)
    (huheight : ∀ (i : Fin 100) (x : X),
      height (rightTranslate x (u i)) = height x + (i.val : ZMod M))
    (R : X → X → Prop) (hR : Equivalence R)
    (hb : ∀ (i : Fin 99) (x : X), R x (rightTranslate x (b i)))
    (hwR : ∀ x : X, R x (rightTranslate x w))
    (hinit : ∀ x : X, (height x).val < 99 → R x (rightTranslate x a)) :
    ∀ x : X, R x (rightTranslate x a) := by
  have h : ∀ n : ℕ, ∀ x : X, (height x).val = n → R x (rightTranslate x a) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx
      by_cases hn : n < 99
      · exact hinit x (hx ▸ hn)
      have hn99 : 99 ≤ n := Nat.le_of_not_gt hn
      let y := rightTranslate x (u 99)⁻¹
      have hyu : rightTranslate y (u 99) = x := rightTranslate_inv_cancel x (u 99)
      have hxheight : height x = (n : ZMod M) := by
        rw [← hx]
        exact (ZMod.natCast_zmod_val (height x)).symm
      have hyheight : height y = ((n - 99 : ℕ) : ZMod M) := by
        apply add_left_injective (99 : ZMod M)
        change height y + ((99 : ℕ) : ZMod M) =
          ((n - 99 : ℕ) : ZMod M) + ((99 : ℕ) : ZMod M)
        have hy : height (rightTranslate y (u 99)) =
            height y + ((99 : ℕ) : ZMod M) := huheight 99 y
        rw [← hy, hyu, hxheight, ← Nat.cast_add, Nat.sub_add_cancel hn99]
      have hnext (i : Fin 99) :
          R (rightTranslate y (u i.castSucc))
            (rightTranslate (rightTranslate y (u i.castSucc)) a) := by
        have hi : n - 99 + i.val < n := by omega
        apply ih (n - 99 + i.val) hi
        rw [huheight, hyheight]
        simp only [Fin.val_castSucc, ← Nat.cast_add]
        apply ZMod.val_natCast_of_lt
        have hM := ZMod.val_lt (height x)
        omega
      have hpath : ∀ i : Fin 100, R y (rightTranslate y (u i)) := by
        intro i
        induction i using Fin.induction with
        | zero => simpa only [hu0, rightTranslate_one] using hR.refl y
        | succ i ih =>
          rw [hu i, rightTranslate_mul, rightTranslate_mul]
          exact hR.trans ih (hR.trans (hnext i) (hb i _))
      have hyx : R y x := hyu ▸ hpath 99
      have hyxa : R y (rightTranslate x a) := by
        have ht := hwR y
        rw [hw, rightTranslate_mul, hyu] at ht
        exact ht
      exact hR.trans (hR.symm hyx) hyxa
  intro x
  exact h (height x).val x rfl

/-- The same propagation argument applies on any invariant subset. -/
theorem height_propagation_on_invariant
    (a w : Γ) (u : Fin 100 → Γ) (b : Fin 99 → Γ)
    (hu0 : u 0 = 1)
    (hu : ∀ i : Fin 99, u i.succ = u i.castSucc * a * b i)
    (hw : w = u 99 * a)
    (M : ℕ) [NeZero M] (height : X → ZMod M)
    (huheight : ∀ (i : Fin 100) (x : X),
      height (rightTranslate x (u i)) = height x + (i.val : ZMod M))
    (R : X → X → Prop) (hR : Equivalence R)
    (S : Set X) (hS : ∀ (g : Γ) {x : X}, x ∈ S → g • x ∈ S)
    (hb : ∀ (i : Fin 99) (x : X), x ∈ S → R x (rightTranslate x (b i)))
    (hwR : ∀ x : X, x ∈ S → R x (rightTranslate x w))
    (hinit : ∀ x : X, x ∈ S → (height x).val < 99 → R x (rightTranslate x a)) :
    ∀ x : X, x ∈ S → R x (rightTranslate x a) := by
  let _ : MulAction Γ S := {
    smul g x := ⟨g • x.val, hS g x.property⟩
    one_smul x := Subtype.ext (one_smul Γ x.val)
    mul_smul g h x := Subtype.ext (mul_smul g h x.val) }
  have hp := height_propagation (X := S) a w u b hu0 hu hw M (fun x => height x.val)
    (fun i x => huheight i x.val) (fun x y => R x.val y.val)
    ⟨fun x => hR.refl x.val, fun h => hR.symm h, fun h k => hR.trans h k⟩
    (fun i x => hb i x.val x.property) (fun x => hwR x.val x.property)
    (fun x => hinit x.val x.property)
  intro x hx
  exact hp ⟨x, hx⟩

end Submission.Obl.FixedPriceConstruction
