import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p6_diff_shift`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.p6_diff_shift`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/p6_diff_shift/`
belong to this obligation.
-/

namespace Submission.Obl.p6_diff_shift

open Imo2024P6

variable {f : ℚ → ℚ}

/-- The difference lemma: for all `X Y`, either `f` is additive on the difference `X - Y`,
or it is an involution there.  Obtained from aquaesulianity at `(X, -(f Y))` together with
the involution identity `f (-(f Y)) = -Y`. -/
lemma diff_lemma (hf : Aquaesulian f) (h1 : ∀ x : ℚ, f (-(f x)) = -x) (X Y : ℚ) :
    f (X - Y) = f X - f Y ∨ f (f X - f Y) = X - Y := by
  have h := hf X (-(f Y))
  rw [h1 Y] at h
  simpa only [sub_eq_add_neg] using h

/-- If `f z + f (-z) ≠ 0` and `t` is a fixed point of `f`, then `z + t` shifts `z` by `t`. -/
lemma shift_one (hf : Aquaesulian f) (hinj : Function.Injective f)
    (h1 : ∀ x : ℚ, f (-(f x)) = -x)
    (h2 : ∀ x : ℚ, f (f x) = x + (f x + f (-x)))
    {z t : ℚ} (hz : f z + f (-z) ≠ 0) (ht : f t = t) :
    f (z + t) = f z + t := by
  by_contra hne
  -- aquaesulianity at `(z, t)`: the first alternative is the claim, so the second must hold
  have hbad : f (f z + t) = z + t := by
    rcases hf z t with h | h
    · rw [ht] at h
      exact absurd h hne
    · rw [ht] at h
      exact h
  -- the difference lemma at `(f z + t, f z)`
  have hd := diff_lemma hf h1 (f z + t) (f z)
  rw [hbad, h2 z] at hd
  have hzero : f z + f (-z) = 0 := by
    rcases hd with hd | hd
    · -- `f t = (z + t) - (z + (f z + f (-z)))`
      have hft : (f z + t) - f z = t := by ring
      rw [hft, ht] at hd
      linarith
    · -- `f ((z + t) - (z + (f z + f (-z)))) = t`, i.e. `f (t - G z) = f t`
      have hX : (f z + t) - f z = t := by ring
      rw [hX] at hd
      have harg : (z + t) - (z + (f z + f (-z))) = t - (f z + f (-z)) := by ring
      rw [harg] at hd
      have hinj' : t - (f z + f (-z)) = t := hinj (by rw [hd, ht])
      linarith
  exact hz hzero

/-- If `f z + f (-z) ≠ 0` and `t` is a fixed point of `f`, then `z + t` has the same
`f x + f (-x)` value as `z`.  Derived from `shift_one` applied at `(-z, -t)`. -/
lemma shift_two (hf : Aquaesulian f) (hinj : Function.Injective f)
    (h1 : ∀ x : ℚ, f (-(f x)) = -x)
    (h2 : ∀ x : ℚ, f (f x) = x + (f x + f (-x)))
    {z t : ℚ} (hz : f z + f (-z) ≠ 0) (ht : f t = t) :
    f (z + t) + f (-(z + t)) = f z + f (-z) := by
  have ht' : f (-t) = -t := by
    have h := h1 t
    rw [ht] at h
    exact h
  have hz' : f (-z) + f (-(-z)) ≠ 0 := by
    simpa [neg_neg, add_comm] using hz
  have hneg := shift_one hf hinj h1 h2 hz' ht'
  have hpos := shift_one hf hinj h1 h2 hz ht
  have harg : -(z + t) = -z + -t := by ring
  rw [harg]
  rw [hneg]
  linarith

end Submission.Obl.p6_diff_shift

theorem Submission.p6_diff_shift : ∀ f : ℚ → ℚ, Imo2024P6.Aquaesulian f → Function.Injective f → (∀ x : ℚ, f (-(f x)) = -x) → (∀ x : ℚ, f (f x) = x + (f x + f (-x))) → (∀ X Y : ℚ, f (X - Y) = f X - f Y ∨ f (f X - f Y) = X - Y) ∧ (∀ z t : ℚ, f z + f (-z) ≠ 0 → f t = t → f (z + t) = f z + t) ∧ (∀ z t : ℚ, f z + f (-z) ≠ 0 → f t = t → f (z + t) + f (-(z + t)) = f z + f (-z)) := by
  intro f hf hinj h1 h2
  exact ⟨Submission.Obl.p6_diff_shift.diff_lemma hf h1,
    fun z t hz ht => Submission.Obl.p6_diff_shift.shift_one hf hinj h1 h2 hz ht,
    fun z t hz ht => Submission.Obl.p6_diff_shift.shift_two hf hinj h1 h2 hz ht⟩
