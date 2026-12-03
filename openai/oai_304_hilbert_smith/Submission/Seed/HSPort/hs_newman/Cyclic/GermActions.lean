-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/GermActions.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from same-tree o008/x0017 commit 2618167, GermActions.lean. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.GermRestriction
public import Submission.Seed.HSPort.hs_newman.Cyclic.Covering

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Set Function

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

variable {X : Type} [TopologicalSpace X] {n : ℕ}

theorem pushLocalFamily_one (s : LocalFamily X n) : pushLocalFamily (1 : X ≃ₜ X) s = s := by
  apply (pushLocalFamily_eq_iff _ _).mpr
  intro x
  change homologyMap (ContinuousMap.id X) ({x}ᶜ) ({x}ᶜ) _ n (s x) = s x
  rw [homologyMap_id, LinearMap.id_apply]

theorem homeomorphPointEquiv_mul (g h : X ≃ₜ X) (x : X) (n : ℕ) :
    (homeomorphPointEquiv g (h x) n).toLinearMap.comp (homeomorphPointEquiv h x n).toLinearMap =
      (homeomorphPointEquiv (g * h) x n).toLinearMap := by
  change (homologyMap (g : C(X, X)) _ _ _ n).comp
    (homologyMap (h : C(X, X)) _ _ _ n) = homologyMap (g * h : X ≃ₜ X) _ _ _ n
  rw [homologyMap_comp]
  rfl

theorem pushLocalFamily_mul (s : LocalFamily X n) (g h : X ≃ₜ X)
    (hg : pushLocalFamily g s = s) (hh : pushLocalFamily h s = s) :
    pushLocalFamily (g * h) s = s := by
  apply (pushLocalFamily_eq_iff _ _).mpr
  intro x
  have hc := congrArg (fun k => k (s x)) (homeomorphPointEquiv_mul g h x n)
  change homeomorphPointEquiv g (h x) n (homeomorphPointEquiv h x n (s x)) =
    homeomorphPointEquiv (g * h) x n (s x) at hc
  rw [← hc, homeomorphPointEquiv_apply_of_push_eq h s hh,
    homeomorphPointEquiv_apply_of_push_eq g s hg]
  rfl

theorem pushLocalFamily_pow (s : LocalFamily X n) (g : X ≃ₜ X)
    (hg : pushLocalFamily g s = s) (k : ℕ) : pushLocalFamily (g ^ k) s = s := by
  induction k with
  | zero => simpa only [pow_zero] using pushLocalFamily_one s
  | succ k ih =>
    rw [pow_succ]
    exact pushLocalFamily_mul s _ _ ih hg

/-- Preservation by a finite-order generator implies preservation by its
whole cyclic group. -/
theorem pushLocalFamily_cyclic (s : LocalFamily X n) (g : X ≃ₜ X)
    (hg : pushLocalFamily g s = s) {p : ℕ} (hp : 0 < p)
    (hperiod : (g : X → X)^[p] = id) (a : Subgroup.zpowers g) :
    pushLocalFamily a.val s = s := by
  have hfin : IsOfFinOrder g :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp, homeomorph_pow_eq_one g hperiod⟩
  obtain ⟨i, rfl⟩ := (finEquivZPowers hfin).surjective a
  exact pushLocalFamily_pow s g hg i.val

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
