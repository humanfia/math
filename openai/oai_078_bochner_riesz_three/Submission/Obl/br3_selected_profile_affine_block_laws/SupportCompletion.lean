/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/SupportCompletion.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/SupportCompletion.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.RootAdapters

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel
open Submission.Lib.BR3RootSupremum

/-- A conditional aperture before harmless values are filled in at unused
particle and endpoint indices. -/
structure SupportedApertureData (ρ t L : ℝ) where
  n : ℕ
  m : ℕ
  p : Fin n → Fin m → ℝ
  V : Fin n → ℂ
  A₀ : Fin n → ℂ
  b : Fin m → ℝ
  a : Fin m → ℝ
  c : Fin m → ℝ
  r : Fin m → ℂ
  z : Fin m → ℂ
  w : Fin m → ℂ
  nonneg : ∀ i j, 0 ≤ p i j
  prob : (∑ i, ∑ j, p i j) = 1
  norm : ∀ i, 0 < ∑ j, p i j → ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2
  shape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧ ‖r j‖ = 1
  time : ∀ j, 0 < ∑ i, p i j → c j ∈ Set.Icc (0 : ℝ) 1
  sep : ∀ j k, c j ≠ c k → ρ ^ t ≤ |c j - c k|
  compat : ∀ i j, 0 < p i j →
    InRectangle (V i) (z j) (r j) (ρ ^ b j) (ρ ^ a j) ∧
    InRectangle (A₀ i + c j • V i) (w j) (r j) (ρ ^ (b j + t)) (ρ ^ (a j + t))

/-- A local system may retain the full inherited horizon for root composition. -/
def SupportedApertureData.extendHorizon {ρ t L L' : ℝ}
    (F : SupportedApertureData ρ t L) (hL : L ≤ L') : SupportedApertureData ρ t L' :=
  { F with shape := fun j =>
    ⟨(F.shape j).1, (F.shape j).2.1, (F.shape j).2.2.1.trans hL, (F.shape j).2.2.2⟩ }

theorem SupportedApertureData.exists_positive_column {ρ t L : ℝ}
    (F : SupportedApertureData ρ t L) : ∃ j, 0 < ∑ i, F.p i j := by
  have hs : 0 < ∑ j, ∑ i, F.p i j := by rw [sum_comm, F.prob]; norm_num
  obtain ⟨j, _, hj⟩ := (sum_pos_iff_of_nonneg
    (fun j _ => sum_nonneg (fun i _ => F.nonneg i j))).mp hs
  exact ⟨j, hj⟩

/-- Fill unused particle coordinates by zero, and unused times by one
existing positive-column time. The probability table is unchanged. -/
noncomputable def SupportedApertureData.complete {ρ t L : ℝ}
    (F : SupportedApertureData ρ t L) : ApertureData ρ t L := by
  classical
  let j₀ := Classical.choose F.exists_positive_column
  have hj₀ : 0 < ∑ i, F.p i j₀ := Classical.choose_spec F.exists_positive_column
  let use : Fin F.m → Fin F.m := fun j => if 0 < ∑ i, F.p i j then j else j₀
  refine {
    n := F.n, m := F.m, p := F.p
    μ := fun i => ∑ j, F.p i j, ν := fun j => ∑ i, F.p i j
    V := fun i => if 0 < ∑ j, F.p i j then F.V i else 0
    A₀ := fun i => if 0 < ∑ j, F.p i j then F.A₀ i else 0
    b := F.b, a := F.a, c := fun j => F.c (use j)
    r := F.r, z := F.z, w := F.w
    nonneg := F.nonneg, prob := F.prob, row := fun _ => rfl, col := fun _ => rfl
    norm := ?_, shape := ?_, sep := ?_, compat := ?_
  }
  · intro i
    split_ifs with hi
    · exact F.norm i hi
    · simp
  · intro j
    refine ⟨(F.shape j).1, (F.shape j).2.1, (F.shape j).2.2.1, ?_, (F.shape j).2.2.2⟩
    dsimp [use]
    split_ifs with hj
    · exact F.time j hj
    · exact F.time j₀ hj₀
  · intro j k hne
    exact F.sep (use j) (use k) hne
  · intro i j hij
    have hi : 0 < ∑ k, F.p i k :=
      hij.trans_le (single_le_sum (fun k _ => F.nonneg i k) (mem_univ j))
    have hj : 0 < ∑ k, F.p k j :=
      hij.trans_le (single_le_sum (fun k _ => F.nonneg k j) (mem_univ i))
    simpa only [ite_eq_left hi, use, ite_eq_left hj] using F.compat i j hij

theorem SupportedApertureData.complete_V {ρ t L : ℝ}
    (F : SupportedApertureData ρ t L) (i : Fin F.n) (hi : 0 < ∑ j, F.p i j) :
    F.complete.V i = F.V i := by simp only [complete, ite_eq_left hi]

theorem SupportedApertureData.complete_A₀ {ρ t L : ℝ}
    (F : SupportedApertureData ρ t L) (i : Fin F.n) (hi : 0 < ∑ j, F.p i j) :
    F.complete.A₀ i = F.A₀ i := by simp only [complete, ite_eq_left hi]

theorem SupportedApertureData.complete_c {ρ t L : ℝ}
    (F : SupportedApertureData ρ t L) (j : Fin F.m) (hj : 0 < ∑ i, F.p i j) :
    F.complete.c j = F.c j := by simp only [complete, ite_eq_left hj]

/-- Zero-column time edits preserve every time-entropy contribution, including
when several positive columns have the same actual time. -/
theorem logTransport_eq_of_positive_columns {n m : ℕ}
    (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (c c' : Fin m → ℝ)
    (hc : ∀ j, 0 < ∑ i, p i j → c' j = c j) :
    logTransport p μ ν c' = logTransport p μ ν c := by
  classical
  unfold logTransport
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hz : p i j = 0
  · simp only [hz, zero_mul]
  have hij : 0 < p i j := lt_of_le_of_ne (hp i j) (Ne.symm hz)
  have hj := hc j (hij.trans_le (single_le_sum (fun k _ => hp k j) (mem_univ i)))
  have ht : (∑ k, if c' k = c' j then p i k else 0) =
      ∑ k, if c k = c j then p i k else 0 := by
    apply sum_congr rfl
    intro k _
    by_cases hk : p i k = 0
    · simp only [hk, ite_self]
    · have hik : 0 < p i k := lt_of_le_of_ne (hp i k) (Ne.symm hk)
      rw [hc k (hik.trans_le (single_le_sum (fun l _ => hp l k) (mem_univ i))), hj]
  rw [ht]

theorem SupportedApertureData.complete_score {ρ t L : ℝ}
    (F : SupportedApertureData ρ t L) (γ : ℝ) :
    F.complete.score γ = apertureTableScore γ ρ F.b F.a F.c F.p := by
  change apertureTableScore γ ρ F.b F.a F.complete.c F.p = _
  unfold apertureTableScore
  rw [logTransport_eq_of_positive_columns F.p _ _ F.nonneg F.c F.complete.c F.complete_c]

/-- Any accepted aperture estimate against a stochastic root bound applies
to support-bounded conditional systems without altering their score. -/
theorem SupportedApertureData.score_le_of_root_bound {ρ t L γ h B : ℝ}
    (F : SupportedApertureData ρ t L)
    (Hestimate : ∀ G : ApertureData ρ t L, ∀ h : ℝ,
      RootBound ρ γ L G.μ G.V G.A₀ h → G.score γ ≤ h + B)
    (Hroot : RootBound ρ γ L (fun i => ∑ j, F.p i j) F.V F.A₀ h) :
    apertureTableScore γ ρ F.b F.a F.c F.p ≤ h + B := by
  have hr := rootBound_of_coordinate_agreement F.complete_V F.complete_A₀ Hroot
  have hh := Hestimate F.complete h hr
  rwa [F.complete_score] at hh

end Submission.Obl.br3_selected_profile_affine_block_laws
