/-
Adapted from: here:o016

Finite coefficient/class preparation developed by session x0179.
Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/ClassPartition/GreedyBins.lean.
Accepted greedy, fiber subdivision, winner, and precision lemmas are imported.
-/

import Submission.Lib.BR3PacketClasses.MassBins
import Submission.Lib.BR3PacketScore.CapClass

namespace Submission.Lib.BR3PacketClasses

open Finset
open scoped BigOperators

/-- The accepted greedy assignment, retaining all its whole-fiber data. -/
structure GreedyData {I K : Type*} [DecidableEq I] [DecidableEq K]
    (ell : ℝ) (menu : Finset K) (cap : K → Finset I) (wt : K → ℝ) (pop : Finset I) where
  assign : I → K
  value : I → ℝ
  assigned : ∀ i ∈ pop, assign i ∈ menu ∧ i ∈ cap (assign i)
  cap_upper : ∀ g xi : ℝ, ∀ k ∈ menu,
    ((pop.filter (fun i => g-xi < value i ∧ value i ≤ g)) ∩ cap k).Nonempty →
    Real.log (((pop.filter (fun i => g-xi < value i ∧ value i ≤ g)) ∩ cap k).card : ℝ)/ell+
      wt k ≤ g
  fiber_lower : ∀ g xi : ℝ, ∀ i ∈ pop.filter (fun i => g-xi < value i ∧ value i ≤ g),
    pop.filter (fun j => assign j=assign i) ⊆ pop.filter (fun j => g-xi < value j ∧ value j ≤ g) ∧
      g-xi-wt (assign i) < Real.log ((pop.filter (fun j => assign j=assign i)).card : ℝ)/ell

theorem exists_greedy_data {I K : Type*} [DecidableEq I] [DecidableEq K] [Nonempty K]
    {ell : ℝ} (hell : 0 < ell) (menu : Finset K) (cap : K → Finset I) (wt : K → ℝ)
    (pop : Finset I) (hcover : ∀ i ∈ pop, ∃ k ∈ menu, i ∈ cap k) :
    Nonempty (GreedyData ell menu cap wt pop) := by
  obtain ⟨E,M,ha,hc⟩ := Submission.Lib.BR3PacketScore.greedy_cap_classes hell menu cap wt pop hcover
  exact ⟨⟨E,M,ha,fun g xi => (hc g xi).1,fun g xi => (hc g xi).2⟩⟩

/-- The maximum range follows from the accepted class properties alone.
Thus no second greedy construction or value-formula copy is needed. -/
theorem GreedyData.value_bounds {I K : Type*} [DecidableEq I] [DecidableEq K]
    {ell W : ℝ} {menu : Finset K} {cap : K → Finset I} {wt : K → ℝ} {pop : Finset I}
    (G : GreedyData ell menu cap wt pop) (hell : 0 < ell)
    (hwt : ∀ k ∈ menu, 0 ≤ wt k ∧ wt k ≤ W) (i : I) (hi : i ∈ pop) :
    0 ≤ G.value i ∧ G.value i ≤ Real.log (pop.card : ℝ)/ell+W := by
  classical
  have hE := G.assigned i hi
  have hclass : i ∈ pop.filter (fun j => G.value i-1 < G.value j ∧ G.value j ≤ G.value i) :=
    mem_filter.mpr ⟨hi,by constructor <;> linarith⟩
  have hne : ((pop.filter (fun j => G.value i-1 < G.value j ∧ G.value j ≤ G.value i)) ∩
      cap (G.assign i)).Nonempty := ⟨i,mem_inter.mpr ⟨hclass,hE.2⟩⟩
  have hnonneg : 0 ≤ Real.log
      (((pop.filter (fun j => G.value i-1 < G.value j ∧ G.value j ≤ G.value i)) ∩
        cap (G.assign i)).card : ℝ)/ell := by
    apply div_nonneg _ hell.le
    exact Real.log_nonneg (by exact_mod_cast hne.card_pos)
  have hlo := G.cap_upper (G.value i) 1 (G.assign i) hE.1 hne
  have hwtE := hwt (G.assign i) hE.1
  refine ⟨by linarith,?_⟩
  let fiber := pop.filter (fun j => G.assign j=G.assign i)
  have hfiber : fiber.Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  have hvalue : G.value i ≤ Real.log (fiber.card : ℝ)/ell+wt (G.assign i) := by
    by_contra hnot
    have hgap : 0 < G.value i-(Real.log (fiber.card : ℝ)/ell+wt (G.assign i)) := by linarith
    let xi := (G.value i-(Real.log (fiber.card : ℝ)/ell+wt (G.assign i)))/2
    have hxi : 0 < xi := by dsimp only [xi];linarith
    have hmem : i ∈ pop.filter (fun j => G.value i-xi < G.value j ∧ G.value j ≤ G.value i) :=
      mem_filter.mpr ⟨hi,by constructor <;> linarith⟩
    have hlower := (G.fiber_lower (G.value i) xi i hmem).2
    change G.value i-xi-wt (G.assign i) < Real.log (fiber.card : ℝ)/ell at hlower
    dsimp only [xi] at hlower
    linarith
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hfiber.card_pos)
    (show (fiber.card : ℝ) ≤ (pop.card : ℝ) by exact_mod_cast card_filter_le pop _)
  have hdiv := div_le_div_of_nonneg_right hlog hell.le
  linarith

end Submission.Lib.BR3PacketClasses
