/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/ColumnGroupProducts.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.NormalizedFiniteCore

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

private theorem fiberIn_unit_left {Ω S : Type*} [Fintype Ω] [DecidableEq S]
    (p : Ω → ℝ) (E : Finset Ω) (F : Ω → S) (a : S) :
    fiberIn p E (fun ω => ((), F ω)) ((), a) = fiberIn p E F a := by
  simp only [fiberIn, Prod.mk.injEq, true_and]

private theorem fiberIn_constant_unit {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) : fiberIn p univ (fun _ => ()) () = setMass p univ := by
  simp [fiberIn, setMass]

/-- Normalize one ORIGINAL column product. Its repeated label mass
cancels exactly, giving the named normalized reference law used at
both fixed labels of the paired point core. -/
theorem normalized_original_column_tuple_product {Ω S : Type*}
    [Fintype Ω] [DecidableEq S] {k : ℕ} (hk : 0 < k)
    (p : Ω → ℝ) (hM : 0 < setMass p univ) (G : Fin k → Ω → S) {K : ℝ}
    (hprod : ∀ a, fiberIn p univ (fun ω => fun j => G j ω) a * setMass p univ ^ (k - 1) ≤
      K * ∏ j, fiberIn p univ (G j) (a j)) (a : Fin k → S) :
    fiberIn (fun ω => p ω / setMass p univ) univ (fun ω => fun j => G j ω) a ≤
      K * ∏ j, fiberIn (fun ω => p ω / setMass p univ) univ (G j) (a j) := by
  have hprod' : ∀ (t : Unit) a,
      fiberIn p univ (fun ω => ((), fun j => G j ω)) (t, a) *
        fiberIn p univ (fun _ => ()) t ^ (k - 1) ≤
      K * ∏ j, fiberIn p univ (fun ω => ((), G j ω)) (t, a j) := by
    intro t a
    cases t
    simpa only [fiberIn_unit_left, fiberIn_constant_unit] using hprod a
  have h := finiteCoreNormalizedLaw_coord_product hk p univ hM (fun _ => ()) G hprod' () a
  have hq1 : setMass (finiteCoreNormalizedLaw p univ) univ = 1 :=
    finiteCoreNormalizedLaw_total p univ hM
  simp only [fiberIn_unit_left, fiberIn_constant_unit, hq1, one_pow, mul_one] at h
  have heq : finiteCoreNormalizedLaw p univ = fun ω => p ω / setMass p univ := by
    funext ω
    simp only [finiteCoreNormalizedLaw, mem_univ, ite_true]
  rw [heq] at h
  exact h

end Submission.Lib.BR3OriginalMiddle
