/-
Adapted from: here:o063
Exact invariance of stochastic root scores under zero-mass coordinate changes.
Written in this workspace by x0237.
-/

import Submission.Lib.BR3RootSupremum

namespace Submission.Lib.BR3ApertureCoherence

open Finset
open Submission.Lib.BR3RootSupremum

/-- Zero-marginal particles may use arbitrary coordinates. A root kernel
has no positive entry on those particles, so the same observation remains
compatible after restoring the unguarded physical coordinates. -/
def rootObservation_recoordinate {n : ℕ} {ρ γ L : ℝ}
    {μ : Fin n → ℝ} {V A₀ V' A₀' : Fin n → ℂ}
    (O : RootObservation ρ γ L μ V A₀)
    (hV : ∀ i, 0 < μ i → V i = V' i)
    (hA : ∀ i, 0 < μ i → A₀ i = A₀' i) :
    RootObservation ρ γ L μ V' A₀' where
  k := O.k
  q := O.q
  b := O.b
  a := O.a
  r := O.r
  z := O.z
  w := O.w
  nonneg := O.nonneg
  row := O.row
  shape := O.shape
  compat := fun i j hij => by
    have hμ : 0 < μ i := hij.trans_le (by
      rw [← O.row i]
      exact single_le_sum (fun k _ => O.nonneg i k) (mem_univ j))
    simpa only [hV i hμ, hA i hμ] using O.compat i j hij

theorem rootObservation_recoordinate_score {n : ℕ} {ρ γ L : ℝ}
    {μ : Fin n → ℝ} {V A₀ V' A₀' : Fin n → ℂ}
    (O : RootObservation ρ γ L μ V A₀)
    (hV : ∀ i, 0 < μ i → V i = V' i)
    (hA : ∀ i, 0 < μ i → A₀ i = A₀' i) :
    (rootObservation_recoordinate O hV hA).score = O.score := rfl


/-- Root upper bounds are unchanged when coordinates agree on positive
particle mass. -/
theorem rootBound_recoordinate {n : ℕ} {ρ γ L h : ℝ}
    {μ : Fin n → ℝ} {V A₀ V' A₀' : Fin n → ℂ}
    (Hroot : Submission.Lib.BR3Transport.RootBound ρ γ L μ V A₀ h)
    (hV : ∀ i, 0 < μ i → V i = V' i) (hA : ∀ i, 0 < μ i → A₀ i = A₀' i) :
    Submission.Lib.BR3Transport.RootBound ρ γ L μ V' A₀' h := by
  intro k q b a r z w hq hrow hshape hcompat
  let O : RootObservation ρ γ L μ V' A₀' := ⟨k,q,b,a,r,z,w,hq,hrow,hshape,hcompat⟩
  exact (rootObservation_recoordinate O (fun i hi => (hV i hi).symm)
    (fun i hi => (hA i hi).symm)).score_le Hroot

/-- The complete sets of attainable root scores agree, so the actual root
supremum is invariant even without a boundedness or attainment assumption. -/
theorem rootSupremum_recoordinate {n : ℕ} {ρ γ L : ℝ}
    {μ : Fin n → ℝ} {V A₀ V' A₀' : Fin n → ℂ}
    (hV : ∀ i, 0 < μ i → V i = V' i) (hA : ∀ i, 0 < μ i → A₀ i = A₀' i) :
    rootSupremum ρ γ L μ V A₀ = rootSupremum ρ γ L μ V' A₀' := by
  unfold rootSupremum
  congr 1
  ext s
  constructor
  · rintro ⟨O, rfl⟩
    exact ⟨rootObservation_recoordinate O hV hA, rfl⟩
  · rintro ⟨O, rfl⟩
    exact ⟨rootObservation_recoordinate O (fun i hi => (hV i hi).symm)
      (fun i hi => (hA i hi).symm), rfl⟩

end Submission.Lib.BR3ApertureCoherence
