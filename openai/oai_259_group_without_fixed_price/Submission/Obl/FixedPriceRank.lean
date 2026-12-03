import Mathlib
import ChallengeDeps
import Submission.Obl.RankMinimalGraph
import Submission.Obl.RankCyclicSegment
import Submission.Obl.RankLinearSegment
import Submission.Obl.RankGraphShortening
import Submission.Obl.FixedPriceRank.WordGraphs
import Submission.Lib.FixedPriceRankInfrastructure.RowSystem

set_option linter.unusedVariables false

open Submission.Obl.FixedPriceRank
open Submission.Lib.FixedPriceRankInfrastructure
  (badRows badRows_card_eq_ncard IsBadRow exists_rank_saturated_alphabet)

/-!
Theorem 7.1 of the supplied paper, combining minimal marked graphs,
finite saturation, the cyclic planar word lemma, the seam conversion,
and graph shortening.
-/

theorem Submission.FixedPriceRank : ∀ (n : ℕ) (c : Fin n → Fin 100 → Fin n) (α : ℝ), 0 < α → α < 1 / 200 → 1 ≤ α * (n : ℝ) → 100 * (Set.ncard {v : Fin (n) | ¬ Function.Injective (fun i : Fin 100 => c v i) ∨ ∃ y : Fin (n), y ≠ v ∧ 2 ≤ Set.ncard (Set.range (fun i : Fin 100 => c v i) ∩ Set.range (fun i : Fin 100 => c y i))} : ℝ) ≤ α * (n : ℝ) → (∀ T : Finset (Fin (n)), 1 ≤ T.card → (T.card : ℝ) ≤ α * (n : ℝ) → 96 * T.card < Set.ncard {v : Fin (n) | ∃ z ∈ T, ∃ i : Fin 100, c z i = v}) → ∀ S : Finset (PresentedGroup (Set.range (fun v : Fin n => (List.ofFn (fun i : Fin 100 => FreeGroup.of (c v i))).prod))), Subgroup.closure (S : Set (PresentedGroup (Set.range (fun v : Fin n => (List.ofFn (fun i : Fin 100 => FreeGroup.of (c v i))).prod)))) = ⊤ → α * (n : ℝ) / 100 < (S.card : ℝ) := by
  classical
  intro n c α hα hαsmall hr hbad hexpand S hS
  by_contra h
  have hk : (S.card : ℝ) ≤ α * (n : ℝ) / 100 := le_of_not_gt h
  let x : Fin n → PresentedGroup (Set.range (fun v : Fin n =>
      (List.ofFn (fun i : Fin 100 => FreeGroup.of (c v i))).prod)) := PresentedGroup.of
  have hx : Subgroup.closure (Set.range x) = ⊤ := PresentedGroup.closure_range_of _
  obtain ⟨v, m, s, t, w, p, hw, hm, hadm, hmin⟩ :=
    Submission.RankMinimalGraph n _ inferInstance x hx S hS
  have hbad' : 100 * ((badRows c).card : ℝ) ≤ α * (n : ℝ) := by
    rw [badRows_card_eq_ncard]
    simpa only [IsBadRow] using hbad
  obtain ⟨A, _hseed, hproper, _hsize, harcs, _hrowclose, hrows⟩ :=
    exists_rank_saturated_alphabet c (k := S.card) (fun e => wordSupport (w e)) α
      hα hαsmall hr hbad' hexpand hm hk
  have hmix : mixedRowConditions c A := by
    constructor
    · intro r hrmix
      exact ⟨(hrows r hrmix).1, (hrows r hrmix).2.1⟩
    · intro r u hru hrmix _humix
      exact (hrows r hrmix).2.2 u hru.symm
  have hcyclic : cyclicSegmentProperty x A :=
    Submission.RankCyclicSegment n c A x rfl hmix
  have hlinear : shortSegmentProperty x A :=
    Submission.RankLinearSegment n _ inferInstance x A hcyclic
  exact Submission.RankGraphShortening n _ inferInstance x S.card v m s t w p A
    hw hadm hmin hproper harcs hlinear
