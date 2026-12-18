import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordRound
import Submission.Obl.Clifford__roundProjection.System

/-!
# `Submission.Clifford.roundProjection`

The tensor moment map takes signed residuals to the same space as the
trial fields. In the interior, differentiating this identification gives
the full polynomial tests for the linearized equation.
-/

open Submission.Lib.CliffordRound Submission.Lib.CliffordRotations
open Submission.Obl.Clifford__roundProjection Filter
open scoped Topology

theorem Submission.Clifford.roundProjection : ∀ k : ℕ, 2 ≤ k → ∀ Q : Submission.Lib.CliffordRound.Operator k, Submission.Lib.CliffordRound.Regular Q → ∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ n : ℕ, ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D) (_ : FiniteDimensional ℝ D) (F : ℝ × D → D), F (0,0) = 0 ∧ (∀ b : ℝ, |b| ≤ a → ∀ x : D, ‖x‖ ≤ 1 → ContDiffAt ℝ 1 F (b,x)) ∧ ∀ b : ℝ, |b| ≤ a → ∀ x : D, ‖x‖ ≤ 1 → F (b,x) = 0 → ∃ u : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.Projected Q a b n u ∧ ((‖x‖ = 1 ∨ ∃ y : D, ‖y‖ = 1 ∧ fderiv ℝ F (b,x) (0,y) = 0) → ∃ v : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.Test Q a b n u v) := by
  intro k _ Q hQ
  obtain ⟨P⟩ := patch_exists hQ
  filter_upwards [hQ.signed, self_mem_nhdsWithin,
    (eventually_lt_nhds P.pos).filter_mono nhdsWithin_le_nhds] with a hs ha hsmall
  change 0 < a at ha
  intro n
  obtain ⟨D, hD, hnorm, hfin, ⟨S⟩⟩ := scheme_exists k n
  have hj (b : ℝ) (hb : |b| ≤ a) (x : D) (hx : ‖x‖ ≤ 1) :
      Joint (S.residual Q a) (b,x) :=
    S.residual_joint P ha hsmall.le hb hx
  refine ⟨D, hD, hnorm, hfin, S.system Q a, S.system_zero hQ a,
    fun b hb x hx => S.system_diff (hj b hb x hx), ?_⟩
  intro b hb x hx hz
  have he (z : D) (h : ‖z‖ ≤ 1) :
      S.read (S.system Q a (b,z)) = moments n (S.residual Q a (b,z)) :=
    S.recover _ (hj b hb z h).smooth (hs b hb (S.field z) (S.ball z h))
  have hm : moments n (S.residual Q a (b,x)) = 0 := by rw [← he x hx, hz, map_zero]
  refine ⟨S.field x, ⟨S.ball x hx, realize_trace (S.read x),
    orthogonal_of_moments (hj b hb x hx).smooth hm⟩, ?_⟩
  intro h
  by_cases hbd : ‖x‖ = 1
  · exact ⟨S.field x, S.edge x hbd, realize_trace (S.read x), Or.inl rfl⟩
  obtain ⟨y,hy,hy'⟩ := h.resolve_left hbd
  exact ⟨S.field y, S.edge y hy, realize_trace (S.read y),
    Or.inr (S.kernel ha (hx.lt_of_ne hbd) (hj b hb x hx) he hy')⟩
