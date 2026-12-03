import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsEntropy
import Submission.Obl.br3_isotropic_uniform_rate_gap.RegularIncrements

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset

/-- Conditional information between nested observations is the increment of
mutual information, with no finiteness assumption on the label alphabets. -/
theorem obs_nested_information {Ω A B C : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (P : Ω → ℝ) (X : Ω → A) (Y : Ω → B) (Z : Ω → C)
    (hfactor : ∀ ω ω', Y ω' = Y ω → Z ω' = Z ω) :
    Obs.condMutInf P X Y Z = Obs.mutInf P X Y - Obs.mutInf P X Z := by
  have hYZ : Obs.ent P (fun ω => (Z ω, Y ω)) = Obs.ent P Y := by
    apply Obs.ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq]
    exact ⟨And.right, fun h => ⟨hfactor ω ω' h, h⟩⟩
  have hXYZ : Obs.ent P (fun ω => (X ω, (Z ω, Y ω))) =
      Obs.ent P (fun ω => (X ω, Y ω)) := by
    apply Obs.ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hfactor ω ω' h.2, h.2⟩⟩
  have he : Obs.mutInf P X (fun ω => (Z ω, Y ω)) = Obs.mutInf P X Y := by
    unfold Obs.mutInf
    rw [hYZ, hXYZ]
  have hc := Obs.mutInf_pair P X Z Y
  rw [he] at hc
  linarith

/-- Exact finite integrated-information bound in the raw observation-entropy
interface used by the cap transport proof. -/
theorem obs_information_window_sum_le {Ω A B : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (X : Ω → A) (F : ℕ → Ω → B)
    (hnested : ∀ i j : ℕ, i ≤ j → ∀ ω ω', F j ω' = F j ω → F i ω' = F i ω)
    (n m : ℕ) :
    (∑ k ∈ range n, Obs.condMutInf P X (F (k + m)) (F k)) ≤ m * Obs.ent P X := by
  let g : ℕ → ℝ := fun k => Obs.mutInf P X (F k)
  have hg : Monotone g := fun i j hij =>
    Obs.mutInf_le_of_factor hP hP1 X (F j) (F i) (hnested i j hij)
  have heq (k : ℕ) : Obs.condMutInf P X (F (k + m)) (F k) = g (k + m) - g k :=
    obs_nested_information P X _ _ (hnested k (k + m) (Nat.le_add_right _ _))
  have hlow : 0 ≤ g 0 := Obs.mutInf_nonneg hP hP1 X (F 0)
  have hupp : g (n + m) ≤ Obs.ent P X := by
    have hc := Obs.condEnt_nonneg hP X (F (n + m))
    unfold Obs.condEnt at hc
    dsimp [g, Obs.mutInf]
    linarith
  simp_rw [heq]
  exact (moving_increment_bound g hg n m).trans
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

/-- A nonempty candidate population contains one block with small information. -/
theorem exists_obs_information_window {Ω A B : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (X : Ω → A) (F : ℕ → Ω → B)
    (hnested : ∀ i j : ℕ, i ≤ j → ∀ ω ω', F j ω' = F j ω → F i ω' = F i ω)
    (n m : ℕ) (S : Finset ℕ) (hS : S.Nonempty) (hSn : S ⊆ range n) :
    ∃ k ∈ S, (S.card : ℝ) * Obs.condMutInf P X (F (k + m)) (F k) ≤ m * Obs.ent P X :=
  exists_small_cost_on_subset _ n S hS hSn
    (fun k _ => Obs.condMutInf_nonneg hP hP1 X (F (k + m)) (F k))
    (obs_information_window_sum_le P hP hP1 X F hnested n m)

/-- A single block can retain a positive deficit and a small information cost.
The parameters keep the budget tradeoff explicit for later scale choices. -/
theorem exists_deficit_low_information (e b : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    {lam C L B : ℝ} (hlam : 0 < lam)
    (hb : ∀ k ∈ range N, 0 ≤ b k) (he : ∀ k ∈ range N, e k ≤ C)
    (hbsum : (∑ k ∈ range N, b k) ≤ B)
    (hesum : (N : ℝ) * L + lam * B ≤ ∑ k ∈ range N, e k) :
    ∃ k ∈ range N, L ≤ e k ∧ b k ≤ (C - L) / lam := by
  obtain ⟨k, hk, hmax⟩ := (range N).exists_max_image (fun k => e k - lam * b k)
    ⟨0, mem_range.mpr hN⟩
  have hsumlow : (N : ℝ) * L ≤ ∑ k ∈ range N, (e k - lam * b k) := by
    rw [sum_sub_distrib, ← mul_sum]
    nlinarith only [hesum, mul_le_mul_of_nonneg_left hbsum hlam.le]
  have hsumhigh : (∑ j ∈ range N, (e j - lam * b j)) ≤ N * (e k - lam * b k) := by
    calc
      _ ≤ ∑ _j ∈ range N, (e k - lam * b k) := sum_le_sum fun j hj => hmax j hj
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hsel : L ≤ e k - lam * b k := by nlinarith only [hsumlow, hsumhigh, hn]
  refine ⟨k, hk, ?_, ?_⟩
  · nlinarith only [hsel, hb k hk, hlam]
  · apply (le_div_iff₀ hlam).mpr
    nlinarith only [hsel, he k hk]

end Submission.Obl.br3_isotropic_uniform_rate_gap
