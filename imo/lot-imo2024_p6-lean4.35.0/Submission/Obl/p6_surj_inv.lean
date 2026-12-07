import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p6_surj_inv`

An injective aquaesulian `f` with `f 0 = 0` is surjective, satisfies
`f (-(f x)) = -x`, and satisfies `f (f x) = x + (f x + f (-x))`.

The proof follows Sections 2–3 of the parent's proof:

* An aquaesulian function is surjective: if `q` is missing from the range, then
  `P (q - f y) y` cannot take its second branch, so `f (q - f y) = f q - y` for
  every `y`, and instantiating `y := f q - q` gives `q` in the range.
* `f (-(f x)) = -x`: pick `w` with `f w = -x`; both branches of `P x w` force
  `f x + w = 0` (using `f 0 = 0` and injectivity), hence `w = -(f x)`.
* Fixed points are closed under addition, and `x + f x` is always a fixed point,
  so `G x = f x + f (-x)` is a fixed point. Applying `P (f x) (-x)` then gives
  `f (f x) = x + G x` in either branch (injectivity is used in the second).
-/

namespace Submission.Obl.p6_surj_inv

/-- An aquaesulian function is surjective. -/
theorem surjective_of_aquaesulian {f : ℚ → ℚ} (hf : Imo2024P6.Aquaesulian f) :
    Function.Surjective f := by
  intro q
  by_contra hq
  push Not at hq
  have key : ∀ y : ℚ, f (q - f y) = f q - y := by
    intro y
    rcases hf (q - f y) y with h | h
    · have hqy : q - f y + f y = q := by ring
      rw [hqy] at h
      linarith
    · have hqy : q - f y + f y = q := by ring
      rw [hqy] at h
      exact absurd h (hq _)
  have hy : f (q - f (f q - q)) = q := by
    have h := key (f q - q)
    linarith
  exact hq _ hy

/-- For an aquaesulian `f` with `f 0 = 0` and injective, `f (-(f x)) = -x`. -/
theorem neg_apply_of_aquaesulian {f : ℚ → ℚ} (hf : Imo2024P6.Aquaesulian f)
    (hinj : Function.Injective f) (h0 : f 0 = 0) :
    ∀ x : ℚ, f (-(f x)) = -x := by
  intro x
  obtain ⟨w, hw⟩ := surjective_of_aquaesulian hf (-x)
  have hx : x + f w = 0 := by
    rw [hw]
    ring
  have key : f x + w = 0 := by
    rcases hf x w with h | h
    · rw [hx, h0] at h
      linarith
    · rw [hx] at h
      have h' : f (f x + w) = f 0 := by
        rw [h, h0]
      have := hinj h'
      linarith
  have hw' : w = -(f x) := by linarith
  rwa [hw'] at hw

/-- Fixed points of an aquaesulian function are closed under addition. -/
theorem fixed_add {f : ℚ → ℚ} (hf : Imo2024P6.Aquaesulian f) {s t : ℚ}
    (hs : f s = s) (ht : f t = t) : f (s + t) = s + t := by
  rcases hf s t with h | h
  · rw [ht, hs] at h
    exact h
  · rw [hs, ht] at h
    exact h

/-- `x + f x` is a fixed point of an aquaesulian function. -/
theorem self_add_fixed {f : ℚ → ℚ} (hf : Imo2024P6.Aquaesulian f) (x : ℚ) :
    f (x + f x) = x + f x := by
  rcases hf x x with h | h
  · rw [add_comm (f x) x] at h
    exact h
  · rw [add_comm (f x) x] at h
    exact h

/-- `f x + f (-x)` is a fixed point of an aquaesulian function. -/
theorem G_fixed {f : ℚ → ℚ} (hf : Imo2024P6.Aquaesulian f) (x : ℚ) :
    f (f x + f (-x)) = f x + f (-x) := by
  have h1 : f (x + f x) = x + f x := self_add_fixed hf x
  have h2 : f (-x + f (-x)) = -x + f (-x) := self_add_fixed hf (-x)
  have h3 : f ((x + f x) + (-x + f (-x))) = (x + f x) + (-x + f (-x)) :=
    fixed_add hf h1 h2
  have e : (x + f x) + (-x + f (-x)) = f x + f (-x) := by ring
  rwa [e] at h3

/-- For an injective aquaesulian `f`, `f (f x) = x + (f x + f (-x))`. -/
theorem apply_apply {f : ℚ → ℚ} (hf : Imo2024P6.Aquaesulian f)
    (hinj : Function.Injective f) (x : ℚ) :
    f (f x) = x + (f x + f (-x)) := by
  have hG : f (f x + f (-x)) = f x + f (-x) := G_fixed hf x
  rcases hf (f x) (-x) with h | h
  · rw [hG] at h
    linarith
  · rw [← hG] at h
    have := hinj h
    linarith

end Submission.Obl.p6_surj_inv

theorem Submission.p6_surj_inv : ∀ f : ℚ → ℚ, Imo2024P6.Aquaesulian f → Function.Injective f → f 0 = 0 → Function.Surjective f ∧ (∀ x : ℚ, f (-(f x)) = -x) ∧ (∀ x : ℚ, f (f x) = x + (f x + f (-x))) := by
  intro f hf hinj h0
  exact ⟨Submission.Obl.p6_surj_inv.surjective_of_aquaesulian hf,
    Submission.Obl.p6_surj_inv.neg_apply_of_aquaesulian hf hinj h0,
    Submission.Obl.p6_surj_inv.apply_apply hf hinj⟩
