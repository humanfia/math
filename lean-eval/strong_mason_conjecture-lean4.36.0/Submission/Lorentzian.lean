import Submission.Core
import Submission.LocalToGlobal
import Submission.RankTwo

namespace Submission.Lorentzian

open MvPolynomial
open WeightedIndependence

/-- The weighted homogenized independence polynomial has a Hessian with one
positive direction at every strictly positive point. -/
theorem independencePoly_hyperbolic {α : Type*} [Fintype α]
    (N d : ℕ) (M : Matroid α)
    (hsize : Fintype.card (Core.Nonloops M) ≤ N)
    (hd : 2 ≤ d) (hdN : d ≤ N)
    (p : Option α → ℝ) (hp : ∀ i, 0 < p i) :
    Hyperbolic.IsHyperbolicAt
      (Polynomial.hessianForm (independencePoly N d M) p) p := by
  classical
  induction d using Nat.strong_induction_on generalizing α N with
  | ind d ih =>
      let K := Core.core M
      let q : Option (Core.Nonloops M) → ℝ := p ∘ Core.coordinateInclusion M
      have hq : ∀ i, 0 < q i := fun i ↦ hp (Core.coordinateInclusion M i)
      have hKground : K.E = Set.univ := Core.core_ground M
      have hKloopless : ∀ e, K.IsNonloop e := Core.core_isNonloop M
      have hKsize : Fintype.card (Core.Nonloops M) ≤ N := hsize
      let nonloopsEquiv : Core.Nonloops K ≃ Core.Nonloops M :=
        ⟨fun e ↦ e.1, fun e ↦ ⟨e, hKloopless e⟩,
          fun e ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
      have hKnonloopSize : Fintype.card (Core.Nonloops K) ≤ N := by
        rw [Fintype.card_congr nonloopsEquiv]
        exact hKsize
      have hcore : Hyperbolic.IsHyperbolicAt
          (Polynomial.hessianForm (independencePoly N d K) q) q := by
        by_cases hd2 : d = 2
        · subst d
          exact RankTwo.hessianForm_two_hyperbolic_at_pos hdN K hKground hKloopless
            (by exact_mod_cast hKsize) q hq
        · have hd3 : 3 ≤ d := by omega
          apply LocalToGlobal.hessianForm_hyperbolic
            (independencePoly_isHomogeneous N d K) hd3 q hq none
          · intro i
            cases i with
            | none => exact gradient_none_pos K (by omega) hdN q hq
            | some e => exact gradient_some_pos K e (hKloopless e) (by omega) hdN q hq
          · intro i j
            exact hessian_independencePoly_nonneg K (by omega) hdN q
              (fun z ↦ (hq z).le) i j
          · intro i
            cases i with
            | none => exact hessian_none_none_pos K (by omega) hdN q hq
            | some e => exact hessian_none_some_pos K e (hKloopless e) (by omega) hdN q hq
          · intro i
            cases i with
            | none =>
                rw [pderiv_none_independencePoly K (by omega) hdN,
                  Polynomial.hessianForm_C_mul]
                have hfactor : 0 < (N : ℝ) - (d : ℝ) + 1 := by
                  have hdNr : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
                  linarith
                exact (ih (d - 1) (by omega) N K hKnonloopSize
                  (by omega) (by omega) q hq).smul hfactor
            | some e =>
                rw [pderiv_some_independencePoly K e (hKloopless e) (by omega) (by omega)]
                have hene (x : Core.Nonloops (K.contract {e})) : x.1 ≠ e := by
                  have hx := x.2.mem_ground
                  simpa [Matroid.contract_ground, hKground] using hx
                let emb : Sum Unit (Core.Nonloops (K.contract {e})) ↪ Core.Nonloops M :=
                  ⟨fun z ↦ match z with
                    | Sum.inl _ => e
                    | Sum.inr x => x.1,
                    by
                      intro x y hxy
                      cases x with
                      | inl x =>
                          cases y with
                          | inl y => simp
                          | inr y => exact (hene y hxy.symm).elim
                      | inr x =>
                          cases y with
                          | inl y => exact (hene x hxy).elim
                          | inr y => simp only [Sum.inr.injEq]; exact Subtype.ext hxy⟩
                have hcardChild : Fintype.card (Core.Nonloops (K.contract {e})) ≤ N - 1 := by
                  have hc := Fintype.card_le_of_injective (f := emb) emb.injective
                  simp only [Fintype.card_sum, Fintype.card_unit] at hc
                  omega
                exact ih (d - 1) (by omega) (N - 1) (K.contract {e}) hcardChild
                  (by omega) (by omega) q hq
      apply Core.hessianForm_hyperbolic_of_core N d M p
      simpa only [K, q] using hcore

end Submission.Lorentzian
