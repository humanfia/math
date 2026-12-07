-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, SublevelDescent.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, SublevelDescent.lean.
import Mathlib

/-! Uniform passage of compact supports below a regular action level. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseFiltration

open Set Function

variable {X : Type*} [TopologicalSpace X]

/-- For compact one-step survivors with no stationary point in the closed
band, every step that stays above the lower level loses a fixed positive
amount of action. -/
theorem uniform_loss (a : C(X,ℝ)) (f : C(X,X)) {D : Set X} (hc : IsCompact D)
    {l u : ℝ} (h : ∀ x ∈ D, l ≤ a (f x) → a x ≤ u → a (f x) < a x) :
    ∃ δ > 0, ∀ x ∈ D, l ≤ a (f x) → a x ≤ u → a (f x)+δ ≤ a x := by
  let S := D ∩ ((a.comp f) ⁻¹' Ici l ∩ a ⁻¹' Iic u)
  have hs : IsCompact S := hc.inter_right ((isClosed_Ici.preimage (a.comp f).continuous).inter
    (isClosed_Iic.preimage a.continuous))
  by_cases hn : S.Nonempty
  · let g (x : X) := a x - a (f x)
    obtain ⟨x,hx,hm⟩ := hs.exists_isMinOn hn (a.continuous.sub (a.comp f).continuous).continuousOn
    refine ⟨g x, sub_pos.mpr (h x hx.1 hx.2.1 hx.2.2),?_⟩
    intro y hy hl hu
    have hh : g x ≤ a y - a (f y) := hm (show y ∈ S from ⟨hy,hl,hu⟩)
    linarith
  · exact ⟨1,one_pos,fun x hx hl hu => (hn ⟨x,hx,hl,hu⟩).elim⟩

/-- A compact family of initial states below a critical level, disjoint
from the stationary set on that level, descends below a lower regular
level in a uniform number of steps whenever the steps survive. The
strict upper gap is needed only after the first step. -/
theorem compact_escape (a : C(X,ℝ)) (f : C(X,X)) {D L : Set X}
    (hD : IsCompact D) (hL : IsCompact L) {l c : ℝ}
    (hne : ∀ x ∈ L, a (f x) < c) (desc : ∀ x ∈ D, a (f x) ≤ a x)
    (strict : ∀ x ∈ D, l ≤ a (f x) → a x < c → a (f x) < a x) :
    ∃ n : ℕ, ∀ x ∈ L, (∀ j ≤ n, f^[j] x ∈ D) → a (f^[n+1] x) < l := by
  by_cases hnon : L.Nonempty
  · obtain ⟨y,hy,hmax⟩ := hL.exists_isMaxOn hnon (a.comp f).continuous.continuousOn
    let u := a (f y)
    have hu : u < c := hne y hy
    obtain ⟨δ,hδ,hloss⟩ := uniform_loss a f hD
      (fun x hx hl (hx' : a x ≤ u) => strict x hx hl (hx'.trans_lt hu))
    obtain ⟨n,hn⟩ := exists_nat_gt ((u-l)/δ)
    have hlarge := (div_lt_iff₀ hδ).mp hn
    refine ⟨n,?_⟩
    intro x hx hinside
    by_contra! hlo
    let v (j : ℕ) := a (f^[j] x)
    have step (j : ℕ) (hj : j ≤ n) : v (j+1) ≤ v j := by
      change a (f^[j+1] x) ≤ _
      rw [iterate_succ_apply']
      exact desc _ (hinside j hj)
    have ord (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n+1) : v j ≤ v i := by
      induction j, hij using Nat.le_induction with
      | base => rfl
      | succ j hi ih => exact (step _ (by omega)).trans (ih (by omega))
    have v₁ : v 1 ≤ u := by simpa [v,u] using (show a (f x) ≤ a (f y) from hmax hx)
    have drop (j : ℕ) (hj : j ≤ n) : v (j+1) + (j:ℝ)*δ ≤ u := by
      induction j with
      | zero => simpa using v₁
      | succ j ih =>
        have hmin : l ≤ v (j+2) := hlo.trans (ord _ _ (by omega) le_rfl)
        have hsup : v (j+1) ≤ u := (ord 1 _ (by omega) (by omega)).trans v₁
        have he : v (j+2)+δ ≤ v (j+1) := by
          rw [show v (j+2) = a (f (f^[j+1] x)) by simp [v,iterate_succ_apply']]
          apply hloss _ (hinside _ hj) _ hsup
          simpa only [v,iterate_succ_apply'] using hmin
        have hprev := ih (by omega)
        push_cast
        linarith
    have hlast := drop n le_rfl
    change l ≤ v (n+1) at hlo
    linarith
  · exact ⟨0,fun x hx => (hnon ⟨x,hx⟩).elim⟩

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseFiltration
