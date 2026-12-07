import Submission.P2M.Sol_63a9684d68b04c1883682c79085d60aa
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Logic.Function.Iterate

open Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rescaled_iterates_quadratic_contraction {E : Type*} [NormedAddCommGroup E]
    (F : E → E) (S : Set E) (L μ C r : ℝ)
    (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hC : 0 ≤ C) (hr : 0 < r)
    (hcontract : L * μ ^ 2 < 1)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (f g : ℕ → ℂ → E)
    (hcontact : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r, ‖f n z - g n z‖ ≤ C * ‖z‖ ^ 2)
    (hpaths : ∀ n i : ℕ, i ≤ n → ∀ z ∈ ball (0 : ℂ) r,
      F^[i] (f n ((μ : ℂ) ^ n * z)) ∈ S ∧
      F^[i] (g n ((μ : ℂ) ^ n * z)) ∈ S) :
    (∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r,
      ‖F^[n] (f n ((μ : ℂ) ^ n * z)) - F^[n] (g n ((μ : ℂ) ^ n * z))‖ ≤
        C * (L * μ ^ 2) ^ n * ‖z‖ ^ 2) ∧
    TendstoUniformlyOn
      (fun n z => F^[n] (f n ((μ : ℂ) ^ n * z)) - F^[n] (g n ((μ : ℂ) ^ n * z)))
      (fun _ => 0) atTop (ball (0 : ℂ) r) := by
  first
    | (revert E F S L μ C r hL hμ hμ1 hC hr hcontract hlip f g hcontact hpaths; exact @_root_.P2M_Sol_63a9684d68b04c1883682c79085d60aa.solution)
    | (revert E F S L μ C r hL hμ hμ1 hC hr hcontract hlip f g hcontact hpaths; exact no_implicit_lambda% _root_.P2M_Sol_63a9684d68b04c1883682c79085d60aa.solution)
    | (revert E F S L μ C r hL hμ hμ1 hC hr hcontract hlip f g hcontact hpaths; exact _root_.P2M_Sol_63a9684d68b04c1883682c79085d60aa.solution)
    | (apply _root_.P2M_Sol_63a9684d68b04c1883682c79085d60aa.solution <;> assumption)
    | exact _root_.P2M_Sol_63a9684d68b04c1883682c79085d60aa.solution
    | (intros; apply _root_.P2M_Sol_63a9684d68b04c1883682c79085d60aa.solution <;> assumption)
