-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/OriginalChartCounts.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.RobustChartAtoms
import Submission.Lib.BR3ABCTools.MixtureNC

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (IΩ unif)
open scoped Classical

/-- Restricting the original uniform incidence law is literal original
counting, including empty events. -/
theorem selected_incidence_event_mass {P : Finset Plane} {T : Plane → Finset Plane}
    (m : ℕ) (E : Finset (IΩ P T)) (A : IΩ P T → Prop) [DecidablePred A] :
    (∑ ω : IΩ P T, if A ω then selectedIncidenceWeight m E ω else 0) =
      ((E.filter A).card : ℝ) * unif P m := by
  calc
    _ = ∑ ω ∈ E.filter A, if A ω then selectedIncidenceWeight m E ω else 0 := by
      symm
      apply sum_subset (subset_univ _)
      intro ω _ hnot
      by_cases hA : A ω
      · have hE : ω ∉ E := fun hω => hnot (mem_filter.mpr ⟨hω, hA⟩)
        simp only [hA, ite_true, selectedIncidenceWeight, hE, ite_false]
      · simp only [hA, ite_false]
    _ = ∑ _ω ∈ E.filter A, unif P m := by
      apply sum_congr rfl
      intro ω hω
      obtain ⟨hE, hA⟩ := mem_filter.mp hω
      simp only [hA, ite_true, selectedIncidenceWeight, hE]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem selected_incidence_fiber_mass {P : Finset Plane} {T : Plane → Finset Plane}
    {B : Type*} [DecidableEq B] (m : ℕ) (E : Finset (IΩ P T))
    (f : IΩ P T → B) (b : B) :
    Submission.Lib.BR3Transport.fiberMass (selectedIncidenceWeight m E) f b =
      ((E.filter (fun ω => f ω = b)).card : ℝ) * unif P m :=
  selected_incidence_event_mass m E (fun ω => f ω = b)

/-- A heavy original conditional atom is precisely a heavy original
fiber COUNT. No retained measure or new denominator appears. -/
theorem selected_incidence_heavy_iff {P : Finset Plane} {T : Plane → Finset Plane}
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (m : ℕ) (E : Finset (IΩ P T)) (z : IΩ P T → X) (g : IΩ P T → Y)
    (ω : IΩ P T) (δ : ℝ) (hu : 0 < unif P m) :
    (δ * Submission.Lib.BR3Transport.fiberMass (selectedIncidenceWeight m E) g (g ω) ≤
      Submission.Lib.BR3Transport.fiberMass (selectedIncidenceWeight m E)
        (fun v => (z v, g v)) (z ω, g ω)) ↔
      δ * ((E.filter (fun v => g v = g ω)).card : ℝ) ≤
        ((E.filter (fun v => z v = z ω ∧ g v = g ω)).card : ℝ) := by
  rw [selected_incidence_fiber_mass, selected_incidence_fiber_mass, ← mul_assoc,
    mul_le_mul_iff_of_pos_right hu]
  simp only [Prod.mk.injEq]

/-- Remove heavy conditional atoms at every selected observation level,
then retain entire occupied cells with at least half their ORIGINAL
mass. All conditional count caps survive together, with factor two. -/
theorem exists_simultaneous_original_caps
    {Ω B C : Type*} [DecidableEq Ω] [DecidableEq B] [DecidableEq C]
    (E : Finset Ω) (g : Ω → B) (z : ℕ → Ω → C) (S : Finset ℕ) (δ : ℕ → ℝ)
    (hδ : ∀ j ∈ S, 0 ≤ δ j) :
    ∃ G ⊆ E,
      (1 / 2 : ℝ) * E.card -
          (∑ j ∈ S, ((E.filter (fun ω =>
            δ j * ((E.filter (fun v => g v = g ω)).card : ℝ) ≤
              ((E.filter (fun v => z j v = z j ω ∧ g v = g ω)).card : ℝ))).card : ℝ)) ≤
        G.card ∧
      (∀ b : B, (G.filter (fun ω => g ω = b)).Nonempty →
        (1 / 2 : ℝ) * (E.filter (fun ω => g ω = b)).card ≤
          (G.filter (fun ω => g ω = b)).card) ∧
      ∀ ω ∈ G, ∀ j ∈ S,
        ((G.filter (fun v => z j v = z j ω ∧ g v = g ω)).card : ℝ) ≤
          2 * δ j * (G.filter (fun v => g v = g ω)).card := by
  classical
  let heavy (j : ℕ) (ω : Ω) : Prop :=
    δ j * ((E.filter (fun v => g v = g ω)).card : ℝ) ≤
      ((E.filter (fun v => z j v = z j ω ∧ g v = g ω)).card : ℝ)
  let F := E.filter (fun ω => ∀ j ∈ S, ¬heavy j ω)
  have hFE : F ⊆ E := filter_subset _ _
  have hbad : E \ F = S.biUnion (fun j => E.filter (heavy j)) := by
    ext ω
    constructor
    · intro hω
      obtain ⟨hE, hnot⟩ := mem_sdiff.mp hω
      have hn : ¬∀ j ∈ S, ¬heavy j ω := by
        intro hh
        exact hnot (mem_filter.mpr ⟨hE, hh⟩)
      push Not at hn
      obtain ⟨j, hj, hheavy⟩ := hn
      exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hE, hheavy⟩⟩
    · intro hω
      obtain ⟨j, hj, hωE⟩ := mem_biUnion.mp hω
      obtain ⟨hE, hheavy⟩ := mem_filter.mp hωE
      exact mem_sdiff.mpr ⟨hE, fun hF => (mem_filter.mp hF).2 j hj hheavy⟩
  have hlose : ((E \ F).card : ℝ) ≤ ∑ j ∈ S, ((E.filter (heavy j)).card : ℝ) := by
    rw [hbad]
    exact_mod_cast card_biUnion_le
  have hsplit : ((E \ F).card : ℝ) + F.card = E.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hFE
  obtain ⟨G, hGF, hmass, hlocal⟩ := Submission.Lib.BR3ABCTools.retain_cells_with_reference_mass
    E F hFE (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) g
    (θ := 1 / 2) (by norm_num) (fun _ _ => zero_le_one)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hmass hlocal
  refine ⟨G, hGF.trans hFE, ?_, hlocal, ?_⟩
  · change (1 / 2 : ℝ) * E.card - (∑ j ∈ S, ((E.filter (heavy j)).card : ℝ)) ≤ G.card
    linarith only [hmass, hlose, hsplit]
  · intro ω hω j hj
    have hnot := (mem_filter.mp (hGF hω)).2 j hj
    have hstrict : ((E.filter (fun v => z j v = z j ω ∧ g v = g ω)).card : ℝ) <
        δ j * (E.filter (fun v => g v = g ω)).card := lt_of_not_ge hnot
    have hsub : ((G.filter (fun v => z j v = z j ω ∧ g v = g ω)).card : ℝ) ≤
        (E.filter (fun v => z j v = z j ω ∧ g v = g ω)).card :=
      Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hGF.trans hFE)))
    have hhalf := hlocal (g ω) ⟨ω, mem_filter.mpr ⟨hω, rfl⟩⟩
    have hmul := mul_le_mul_of_nonneg_left hhalf (hδ j hj)
    nlinarith only [hsub, hstrict, hmul]

end Submission.Obl.br3_ren_wang.WeightedChart
