import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsWindows
import Submission.Obl.br3_isotropic_uniform_rate_gap.Tables

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset

/-- Revealing a nested child gives exactly the difference of the two
conditional point entropies. -/
theorem obs_nested_conditional_increment {Ω A B T : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B] [DecidableEq T]
    (P : Ω → ℝ) (child : Ω → A) (parent : Ω → B) (particle : Ω → T)
    (hfactor : ∀ ω ω', child ω' = child ω → parent ω' = parent ω) :
    Obs.condEnt P child (fun ω => (particle ω, parent ω)) =
      Obs.condEnt P child particle - Obs.condEnt P parent particle := by
  have he : Obs.ent P (fun ω => (child ω, (particle ω, parent ω))) =
      Obs.ent P (fun ω => (child ω, particle ω)) := by
    apply Obs.ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hfactor ω ω' h.1⟩⟩
  unfold Obs.condEnt
  rw [he, Obs.ent_pair_comm P particle parent]
  ring

/-- The unconditional nested increment, without normalization assumptions. -/
theorem obs_nested_increment {Ω A B : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B]
    (P : Ω → ℝ) (child : Ω → A) (parent : Ω → B)
    (hfactor : ∀ ω ω', child ω' = child ω → parent ω' = parent ω) :
    Obs.condEnt P child parent = Obs.ent P child - Obs.ent P parent := by
  unfold Obs.condEnt
  congr 1
  apply Obs.ent_congr
  intro ω ω'
  simp only [Prod.mk.injEq]
  exact ⟨And.left, fun h => ⟨h, hfactor ω ω' h⟩⟩

/-- Expansion deficits telescope exactly on a nested point filtration. -/
theorem obs_deficit_sum {Ω A T : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq T]
    (P : Ω → ℝ) (F : ℕ → Ω → A) (particle : Ω → T)
    (hnested : ∀ k ω ω', F (k + 1) ω' = F (k + 1) ω → F k ω' = F k ω)
    (N : ℕ) :
    (∑ k ∈ range N,
      (3 * Obs.condEnt P (F (k + 1)) (fun ω => (particle ω, F k ω)) -
        Obs.condEnt P (F (k + 1)) (F k))) =
      (3 * Obs.condEnt P (F N) particle - Obs.ent P (F N)) -
        (3 * Obs.condEnt P (F 0) particle - Obs.ent P (F 0)) := by
  have heq (k : ℕ) :
      3 * Obs.condEnt P (F (k + 1)) (fun ω => (particle ω, F k ω)) -
        Obs.condEnt P (F (k + 1)) (F k) =
      (3 * Obs.condEnt P (F (k + 1)) particle - Obs.ent P (F (k + 1))) -
        (3 * Obs.condEnt P (F k) particle - Obs.ent P (F k)) := by
    rw [obs_nested_conditional_increment P _ _ _ (hnested k),
      obs_nested_increment P _ _ (hnested k)]
    ring
  simp_rw [heq]
  simpa only [sum_range_one, Nat.zero_add] using
    moving_increment_sum (fun k => 3 * Obs.condEnt P (F k) particle - Obs.ent P (F k)) N 1

/-- Averaging the penalized deficit retains its full information coefficient. -/
theorem exists_penalized_deficit (e b : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    (lam L : ℝ) (hsum : (N : ℝ) * L ≤ ∑ k ∈ range N, (e k - lam * b k)) :
    ∃ k ∈ range N, L ≤ e k - lam * b k := by
  obtain ⟨k, hk, hmax⟩ := (range N).exists_max_image (fun k => e k - lam * b k)
    ⟨0, mem_range.mpr hN⟩
  have hhigh : (∑ j ∈ range N, (e j - lam * b j)) ≤ (N : ℝ) * (e k - lam * b k) := by
    calc
      _ ≤ ∑ _j ∈ range N, (e k - lam * b k) := sum_le_sum fun j hj => hmax j hj
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]
  refine ⟨k, hk, ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  nlinarith only [hsum, hhigh, hNr]

/-- Removing the final two scales costs only their uniform deficit capacity. -/
theorem penalized_deficit_before_last_two (e b : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N)
    (lam C B : ℝ) (hlam : 0 ≤ lam)
    (hb : ∀ k ∈ range N, 0 ≤ b k) (he : ∀ k ∈ range N, e k ≤ C)
    (hbsum : (∑ k ∈ range N, b k) ≤ B) :
    (∑ k ∈ range N, e k) - 2 * C - lam * B ≤
      ∑ k ∈ range (N - 2), (e k - lam * b k) := by
  have hn : N - 2 + 2 = N := Nat.sub_add_cancel hN
  have hesplit := sum_range_add e (N - 2) 2
  rw [hn, sum_range_succ, sum_range_one] at hesplit
  have hlast : (∑ k ∈ range N, e k) ≤ (∑ k ∈ range (N - 2), e k) + 2 * C := by
    have h₁ := he (N - 2) (mem_range.mpr (by omega))
    have h₂ := he (N - 2 + 1) (mem_range.mpr (by omega))
    simp only [Nat.add_zero] at hesplit
    linarith only [hesplit, h₁, h₂]
  have hbsmall : (∑ k ∈ range (N - 2), b k) ≤ B := by
    apply le_trans _ hbsum
    apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le N 2))
    exact fun k hk _ => hb k hk
  rw [sum_sub_distrib, ← mul_sum]
  have hh := mul_le_mul_of_nonneg_left hbsmall hlam
  linarith only [hlast, hh]

end Submission.Obl.br3_isotropic_uniform_rate_gap
