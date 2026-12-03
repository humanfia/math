-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Reduction.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
import Mathlib

/-!
# Reduction of Newman rigidity to prime periods

The algebraic part does not use a manifold structure. A homeomorphism fixing an
open set has all its powers fixing the same set. Strong induction on a positive
period therefore reduces rigidity to prime periods.
-/

namespace Submission.Seed.HSPort.hs_newman

open Function Set

variable {X : Type*} [TopologicalSpace X]

lemma homeomorph_pow_apply (h : X ≃ₜ X) (n : ℕ) (x : X) :
    (h ^ n) x = (h : X → X)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Homeomorph.mul_apply, ih, Function.iterate_succ_apply]

/-- If prime-period homeomorphisms of a space cannot fix a nonempty open set
without fixing the entire space, the same is true for every positive period. -/
theorem periodic_rigidity_of_prime
    (hprime : ∀ (h : X ≃ₜ X) (p : ℕ), p.Prime → (h : X → X)^[p] = id →
      (∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, h x = x) → ∀ x, h x = x)
    (h : X ≃ₜ X) (n : ℕ) (hn : 0 < n) (hperiod : (h : X → X)^[n] = id)
    (hfixed : ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, h x = x) :
    ∀ x, h x = x := by
  induction n using Nat.strong_induction_on generalizing h with
  | h n ih =>
    by_cases hn1 : n = 1
    · simpa [hn1] using congrFun hperiod
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    have hpnle : p ≤ n := Nat.le_of_dvd hn hpn
    have hmpos : 0 < n / p := Nat.div_pos hpnle hp.pos
    have hmlt : n / p < n := Nat.div_lt_self hn hp.one_lt
    have hpowerperiod : ((h ^ (n / p) : X ≃ₜ X) : X → X)^[p] = id := by
      have heq : ((h ^ (n / p) : X ≃ₜ X) : X → X) = (h : X → X)^[n / p] :=
        funext (homeomorph_pow_apply h (n / p))
      rw [heq, ← Function.iterate_mul, Nat.div_mul_cancel hpn]
      exact hperiod
    have hpowerfixed : ∃ U : Set X,
        IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, (h ^ (n / p)) x = x := by
      obtain ⟨U, hUo, hUne, hU⟩ := hfixed
      exact ⟨U, hUo, hUne, fun x hx =>
        (homeomorph_pow_apply h (n / p) x).trans (Function.iterate_fixed (hU x hx) _)⟩
    have hmperiod : (h : X → X)^[n / p] = id := by
      funext x
      rw [← homeomorph_pow_apply]
      exact hprime (h ^ (n / p)) p hp hpowerperiod hpowerfixed x
    exact ih (n / p) hmlt h hmpos hmperiod hfixed

/-- The frozen Newman statement follows from its prime-period specialization. -/
theorem newman_of_prime_periods
    (hprime : ∀ (V : Set (EuclideanSpace ℝ (Fin 3))), IsOpen V → IsConnected V →
      ∀ (h : V ≃ₜ V) (p : ℕ), p.Prime → (h : V → V)^[p] = id →
        (∃ U : Set V, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, h x = x) → ∀ x, h x = x) :
    ∀ (V : Set (EuclideanSpace ℝ (Fin 3))), IsOpen V → IsConnected V →
      ∀ (h : V ≃ₜ V) (n : ℕ), 0 < n → (h : V → V)^[n] = id →
        (∃ U : Set V, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, h x = x) → ∀ x, h x = x := by
  intro V hVo hVc
  exact periodic_rigidity_of_prime (hprime V hVo hVc)

end Submission.Seed.HSPort.hs_newman
