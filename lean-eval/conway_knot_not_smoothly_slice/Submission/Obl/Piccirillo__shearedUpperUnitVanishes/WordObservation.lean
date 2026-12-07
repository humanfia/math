-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/WordObservation.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Observations

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes
open ColorBundle
open Submission.Obl.Piccirillo__leeBoundariesAreCycles (scale scale_ne_zero)
open scoped Classical
noncomputable section

/-- A crossing in the wholly colored cube. The four corner colors are in
the order of the frozen disk layout. -/
structure Leaf where
  negative : Bool
  bit : Bool
  corners : Fin 4 → Bool
  deriving DecidableEq

namespace Leaf

def hom (a : Leaf) : ℤ := (a.bit.toNat : ℤ) - a.negative.toNat

def value (z a : Leaf) : ℂ :=
  if z.negative = a.negative ∧ z.corners = a.corners ∧ a.bit = false ∧ z.bit = true then
    2 * scale (a.corners 0) else 0

end Leaf

namespace ColoredWord

def degree (xs : List Leaf) : ℤ := (xs.map Leaf.hom).sum

/-- The tensor differential in scan order, including the homological shift
at every previously scanned negative crossing. -/
def value : List Leaf → List Leaf → ℂ
  | z :: zs, a :: as => z.value a * Observation.delta zs as +
      (if z = a then paritySign z.hom else 0) * value zs as
  | _,_ => 0

theorem degree_cons (z : Leaf) (zs : List Leaf) : degree (z::zs) = z.hom + degree zs := rfl

@[simp] theorem degree_append (z a : List Leaf) : degree (z++a) = degree z + degree a := by
  simp [degree]

private theorem append_eq {a b c d : List Leaf} (h : a.length = c.length) :
    a++b = c++d ↔ a = c ∧ b = d := by
  constructor
  · intro e
    exact List.append_inj e h
  · rintro ⟨rfl,rfl⟩; rfl

private theorem delta_append (a b c d : List Leaf) (h : a.length = c.length) :
    Observation.delta (a++b) (c++d) = Observation.delta a c * Observation.delta b d := by
  simp only [Observation.delta,append_eq h]
  split_ifs <;> simp_all

theorem value_append (z a w b : List Leaf) (len : z.length = a.length) :
    value (z++w) (a++b) = value z a * Observation.delta w b +
      (if z = a then paritySign (degree z) else 0) * value w b := by
  induction z generalizing a with
  | nil =>
    obtain rfl : a = [] := List.length_eq_zero_iff.mp len.symm
    simp [value,degree,paritySign]
  | cons u us ih =>
    cases a with
    | nil => simp at len
    | cons v vs =>
      have h : us.length = vs.length := Nat.succ.inj len
      simp only [List.cons_append,value,delta_append us w vs b h,ih vs h,
        List.cons.injEq,degree_cons,paritySign_mul]
      by_cases e : u = v <;> by_cases ee : us = vs <;> by_cases ew : w = b <;> simp [e,ee,ew,Observation.delta] <;> ring

theorem single (z a : Leaf) : value [z] [a] = z.value a := by simp [value,Observation.delta]

theorem diagonal (a : List Leaf) : value a a = 0 := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    cases h : a.bit <;> simp [value,Leaf.value,ih,h]

private theorem equal_colors_of_value {z a : Leaf} (h : z.value a ≠ 0) : z.corners = a.corners := by
  by_contra ne
  exact h (ite_eq_right (fun t => ne t.2.1))

/-- Any nonzero tensor edge preserves the full list of corner colors. -/
theorem colors_eq {z a : List Leaf} (hn : value z a ≠ 0) :
    z.map Leaf.corners = a.map Leaf.corners := by
  induction z generalizing a with
  | nil => cases a <;> exact False.elim (hn rfl)
  | cons t ts ih =>
    cases a with
    | nil => exact False.elim (hn rfl)
    | cons u us =>
      change _ + _ ≠ 0 at hn
      by_cases e : t.value u * Observation.delta ts us = 0
      · rw [e,zero_add] at hn
        obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
        obtain rfl : t = u := by by_contra he; exact h₁ (ite_eq_right he)
        simp [ih h₂]
      · obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp e
        obtain rfl : ts = us := by by_contra he; exact h₂ (ite_eq_right he)
        simp [equal_colors_of_value h₁]

end ColoredWord

namespace ColorBundle.Observation
variable {B C E : Type} {G : Wiring B C E} {X : ColorBundle B} {Y : ColorBundle C}
  {D : X.Hom X} {T : Y.Hom Y}

/-- Reading the recursive pair of observations as one flat crossing list. -/
structure Reading (x : Observation X D) where
  width : ℕ
  leaves : x.Data → List Leaf
  length : ∀ d, (leaves d).length = width
  injective : Function.Injective leaves
  degree : ∀ d, x.hom d = ColoredWord.degree (leaves d)
  value : ∀ z a, x.value z a = ColoredWord.value (leaves z) (leaves a)

def Reading.sew {x : Observation X D} {y : Observation Y T} (rx : Reading x) (ry : Reading y)
    (F : Charts G) (eff : EffectiveWiring G) : Reading (x.sew y F eff) where
  width := rx.width + ry.width
  leaves p := rx.leaves p.1 ++ ry.leaves p.2
  length _ := by rw [List.length_append,rx.length,ry.length]
  injective := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    obtain ⟨h₁,h₂⟩ := List.append_inj h ((rx.length i).trans (rx.length k).symm)
    exact Prod.ext (rx.injective h₁) (ry.injective h₂)
  degree z := by
    change x.hom z.1 + y.hom z.2 = _
    rw [rx.degree,ry.degree,ColoredWord.degree_append]
  value z a := by
    change sumValue x y z a = _
    rw [ColoredWord.value_append _ _ _ _ ((rx.length _).trans (rx.length _).symm)]
    simp only [sumValue,rx.value,ry.value,rx.degree,delta,rx.injective.eq_iff,ry.injective.eq_iff]

end ColorBundle.Observation
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
