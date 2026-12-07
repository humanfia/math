-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/Covering.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s o008 branch, commit ced747d, Covering.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.Topology

public section

open Set Function Topology

namespace Submission.Seed.HSPort.hs_newman.Cyclic

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homeomorphism powers agree with function iteration. -/
theorem homeomorph_pow_apply (g : X ≃ₜ X) (n : ℕ) (x : X) :
    (g ^ n) x = (g : X → X)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Homeomorph.mul_apply, ih, iterate_succ_apply']

/-- Finite period as an equality in the homeomorphism group. -/
theorem homeomorph_pow_eq_one (g : X ≃ₜ X) {n : ℕ}
    (hg : (g : X → X)^[n] = id) : g ^ n = 1 := by
  ext x
  rw [homeomorph_pow_apply, hg, Homeomorph.one_apply]
  rfl

/-- The cyclic subgroup of a finite-period homeomorphism is finite. -/
theorem finite_cyclic_group (g : X ≃ₜ X) {n : ℕ} (hn : 0 < n)
    (hg : (g : X → X)^[n] = id) : Finite (Subgroup.zpowers g) :=
  (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, homeomorph_pow_eq_one g hg⟩).finite_zpowers

/-- A fixed-point-free prime-period homeomorphism induces a free cyclic action. -/
theorem free_cyclic_action (g : X ≃ₜ X) {p : ℕ} (hp : Nat.Prime p)
    (hg : (g : X → X)^[p] = id) (hfree : ∀ x, g x ≠ x) :
    IsCancelSMul (Subgroup.zpowers g) X := by
  classical
  have hpow := homeomorph_pow_eq_one g hg
  have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, hpow⟩
  have hle : orderOf g ≤ p := Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hpow)
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro a x hax
  obtain ⟨i, rfl⟩ := (finEquivZPowers hfin).surjective a
  have hi : i.val < p := i.isLt.trans_le hle
  change (g ^ i.val) x = x at hax
  rw [homeomorph_pow_apply] at hax
  have heq : (⟨i.val, hi⟩ : Fin p) = ⟨0, hp.pos⟩ :=
    prime_orbit_injective hp hg (hfree x) hax
  have hi0 : i.val = 0 := congrArg Fin.val heq
  apply Subtype.ext
  change g ^ i.val = 1
  rw [hi0, pow_zero]

/-- The orbit projection of a free prime-period homeomorphism is a covering. -/
theorem cyclic_quotient_covering [LocallyCompactSpace X] [T2Space X]
    (g : X ≃ₜ X) {p : ℕ} (hp : Nat.Prime p)
    (hg : (g : X → X)^[p] = id) (hfree : ∀ x, g x ≠ x) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers g) X))
      (Subgroup.zpowers g) := by
  let := finite_cyclic_group g hp.pos hg
  let := free_cyclic_action g hp hg hfree
  let : ContinuousConstSMul (Subgroup.zpowers g) X := ⟨fun a => a.val.continuous⟩
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- On a nonempty free locus the cyclic group has exactly `p` elements. -/
theorem card_cyclic_group [Nonempty X] (g : X ≃ₜ X) {p : ℕ} (hp : Nat.Prime p)
    (hg : (g : X → X)^[p] = id) (hfree : ∀ x, g x ≠ x) :
    Nat.card (Subgroup.zpowers g) = p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_zpowers]
  refine orderOf_eq_prime (homeomorph_pow_eq_one g hg) ?_
  intro heq
  obtain ⟨x⟩ := ‹Nonempty X›
  exact hfree x (by rw [heq, Homeomorph.one_apply])

/-- Each fiber of the free cyclic quotient consists of exactly `p` points. -/
theorem card_cyclic_quotient_fiber [LocallyCompactSpace X] [T2Space X]
    (g : X ≃ₜ X) {p : ℕ} (hp : Nat.Prime p)
    (hg : (g : X → X)^[p] = id) (hfree : ∀ x, g x ≠ x)
    (q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) X)) :
    Nat.card ((Quotient.mk (MulAction.orbitRel (Subgroup.zpowers g) X)) ⁻¹' {q}) = p := by
  have hcov := cyclic_quotient_covering g hp hg hfree
  obtain ⟨x, hx⟩ := hcov.surjective q
  let : Nonempty X := ⟨x⟩
  exact (Nat.card_congr (hcov.fiberEquivGroup ⟨x, hx⟩)).trans
    (card_cyclic_group g hp hg hfree)

/-- A map invariant under the generator is invariant under its cyclic subgroup. -/
theorem invariant_cyclic_group (g : X ≃ₜ X) {n : ℕ} (hn : 0 < n)
    (hg : (g : X → X)^[n] = id) {f : X → Y} (hf : ∀ x, f (g x) = f x)
    (a : Subgroup.zpowers g) (x : X) : f (a • x) = f x := by
  classical
  have hfin : IsOfFinOrder g :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, homeomorph_pow_eq_one g hg⟩
  obtain ⟨i, rfl⟩ := (finEquivZPowers hfin).surjective a
  change f ((g ^ i.val) x) = f x
  rw [homeomorph_pow_apply]
  exact invariant_iterate hf i.val x

/-- An invariant continuous map descends continuously to the orbit quotient. -/
@[expose] def quotientMap (g : X ≃ₜ X) {n : ℕ} (hn : 0 < n)
    (hg : (g : X → X)^[n] = id) (f : C(X, Y)) (hf : ∀ x, f (g x) = f x) :
    C(Quotient (MulAction.orbitRel (Subgroup.zpowers g) X), Y) where
  toFun := Quotient.lift f (by
    intro x y hxy
    obtain ⟨a, ha⟩ := hxy
    rw [← ha]
    exact invariant_cyclic_group g hn hg hf a y)
  continuous_toFun := continuous_quot_lift _ f.continuous

/-- Evaluation of the descended map on an orbit. -/
theorem quotientMap_apply (g : X ≃ₜ X) {n : ℕ} (hn : 0 < n)
    (hg : (g : X → X)^[n] = id) (f : C(X, Y)) (hf : ∀ x, f (g x) = f x)
    (x : X) : quotientMap g hn hg f hf (Quotient.mk _ x) = f x := rfl

end Submission.Seed.HSPort.hs_newman.Cyclic
