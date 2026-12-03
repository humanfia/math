import Submission.Obl.br3_regular_common_graph_convolution.Chain
import Submission.Lib.BR3ABCEnergy

namespace Submission.Obl.br3_regular_common_graph_convolution

open Finset

namespace WeightedLaw

/-- A sum of independently chosen rounded dilates, before normalization. -/
noncomputable def value (Y : Finset ℝ) (δ : ℝ) (μ : ℕ → ℝ) (k : ℕ)
    (y : Fin k → ↥Y) : ℤ := ∑ i : Fin k, ChainApp.rd δ (μ i) (y i : ℝ)

noncomputable def support (Y : Finset ℝ) (δ : ℝ) (μ : ℕ → ℝ) (k : ℕ) : Finset ℤ :=
  Finset.univ.image (value Y δ μ k)

noncomputable def count (Y : Finset ℝ) (δ : ℝ) (μ : ℕ → ℝ) (k : ℕ) (z : ℤ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun y => value Y δ μ k y = z)).card : ℝ)

noncomputable def law (Y : Finset ℝ) (δ : ℝ) (μ : ℕ → ℝ) (k : ℕ) (z : ℤ) : ℝ :=
  count Y δ μ k z / (Y.card : ℝ)^k

noncomputable def pairCount (Y : Finset ℝ) (δ : ℝ) (μ : ℕ → ℝ) (k : ℕ) (d : ℤ) : ℝ := by
  classical
  exact ∑ y : Fin k → ↥Y, ∑ w : Fin k → ↥Y,
    if value Y δ μ k w - value Y δ μ k y = d then 1 else 0

private theorem sum_snoc {β : Type*} [Fintype β] (k : ℕ)
    (f : (Fin (k+1) → β) → ℝ) :
    ∑ y, f y = ∑ b : β, ∑ y : Fin k → β, f (Fin.snoc y b) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (k+1) => β)).sum_comp]
  exact Fintype.sum_prod_type _

private theorem value_snoc (Y : Finset ℝ) (δ : ℝ) (μ : ℕ → ℝ) (k : ℕ)
    (y : Fin k → ↥Y) (b : ↥Y) :
    value Y δ μ (k+1) (Fin.snoc y b) = value Y δ μ k y + ChainApp.rd δ (μ k) b := by
  simp [value, Fin.sum_univ_castSucc]

private theorem sum_autoc (Y : Finset ℝ) (δ μ : ℝ) (f : ℤ → ℝ) :
    ∑ e ∈ ChainApp.diffSet Y δ μ, ChainApp.autoc Y δ μ e * f e =
      ∑ b : ↥Y, ∑ b' : ↥Y, f (ChainApp.rd δ μ b' - ChainApp.rd δ μ b) := by
  classical
  have hs : (∑ b : ↥Y, ∑ b' : ↥Y, f (ChainApp.rd δ μ b' - ChainApp.rd δ μ b)) =
      ∑ b ∈ Y, ∑ b' ∈ Y, f (ChainApp.rd δ μ b' - ChainApp.rd δ μ b) := by
    calc
      _ = ∑ b ∈ Y, ∑ b' : ↥Y, f (ChainApp.rd δ μ b' - ChainApp.rd δ μ b) :=
        Finset.sum_coe_sort Y (fun b : ℝ => ∑ b' : ↥Y,
          f (ChainApp.rd δ μ b' - ChainApp.rd δ μ b))
      _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_coe_sort Y
        (fun b' : ℝ => f (ChainApp.rd δ μ b' - ChainApp.rd δ μ b))
  calc
    _ = ∑ q ∈ Y ×ˢ Y, f (ChainApp.rd δ μ q.2 - ChainApp.rd δ μ q.1) := by
      unfold ChainApp.diffSet ChainApp.autoc
      apply Finset.sum_image'
      intro q hq
      calc
        _ = ∑ _p ∈ (Y ×ˢ Y).filter (fun p =>
            ChainApp.rd δ μ p.2 - ChainApp.rd δ μ p.1 =
            ChainApp.rd δ μ q.2 - ChainApp.rd δ μ q.1),
            f (ChainApp.rd δ μ q.2 - ChainApp.rd δ μ q.1) := by simp
        _ = _ := Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ b ∈ Y, ∑ b' ∈ Y, f (ChainApp.rd δ μ b' - ChainApp.rd δ μ b) := by
      rw [Finset.sum_product]
    _ = _ := hs.symm

/-- The recursive autocorrelation used in the chain estimate counts ordered tuples exactly. -/
theorem pairCount_eq_convPow (Y : Finset ℝ) (δ : ℝ) (μ : ℕ → ℝ) :
    ∀ k d, pairCount Y δ μ k d = ChainApp.convPow Y δ μ k d
  | 0, d => by
    simp [pairCount, value, ChainApp.convPow, eq_comm]
  | k+1, d => by
    classical
    unfold pairCount
    rw [sum_snoc]
    simp_rw [sum_snoc k, value_snoc]
    calc
      _ = ∑ b : ↥Y, ∑ b' : ↥Y, pairCount Y δ μ k
          (d - (ChainApp.rd δ (μ k) b' - ChainApp.rd δ (μ k) b)) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b' hb'
        unfold pairCount
        apply Finset.sum_congr rfl
        intro y hy
        apply Finset.sum_congr rfl
        intro w hw
        congr 1
        apply propext
        omega
      _ = ∑ b : ↥Y, ∑ b' : ↥Y, ChainApp.convPow Y δ μ k
          (d - (ChainApp.rd δ (μ k) b' - ChainApp.rd δ (μ k) b)) := by
        simp_rw [pairCount_eq_convPow Y δ μ k]
      _ = ChainApp.convPow Y δ μ (k+1) d := by
        exact (sum_autoc Y δ (μ k) (fun e => ChainApp.convPow Y δ μ k (d-e))).symm

/-- Counting an ordered tuple pair by its two values gives its weighted law. -/
theorem pairCount_eq_fibers (Y : Finset ℝ) (δ : ℝ) (μ : ℕ → ℝ) (k : ℕ) (d : ℤ) :
    pairCount Y δ μ k d =
      ∑ z ∈ support Y δ μ k, ∑ w ∈ support Y δ μ k,
        if w-z=d then count Y δ μ k z * count Y δ μ k w else 0 := by
  classical
  have h := Submission.Lib.BR3ABCEnergy.pair_relation_card_eq_sum_fibers
    (Finset.univ : Finset (Fin k → ↥Y)) (value Y δ μ k) (fun z w => w-z=d)
  simpa only [pairCount, count, support, Finset.product_eq_sprod, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_product] using h

theorem law_nonneg (Y : Finset ℝ) (δ : ℝ) (μ : ℕ → ℝ) (k : ℕ) (z : ℤ) :
    0 ≤ law Y δ μ k z := by
  unfold law count
  positivity

theorem law_mass (Y : Finset ℝ) (hY : Y.Nonempty) (δ : ℝ) (μ : ℕ → ℝ) (k : ℕ) :
    (∑ z ∈ support Y δ μ k, law Y δ μ k z) = 1 := by
  classical
  have hpos : (0 : ℝ) < Y.card := Nat.cast_pos.mpr hY.card_pos
  have hcount : (∑ z ∈ support Y δ μ k, count Y δ μ k z) = (Y.card : ℝ)^k := by
    unfold support count
    have h := Finset.card_eq_sum_card_image (value Y δ μ k) (Finset.univ : Finset (Fin k → ↥Y))
    have h' : (∑ z ∈ Finset.univ.image (value Y δ μ k),
        ((Finset.univ.filter (fun y => value Y δ μ k y = z)).card : ℝ)) =
        (Fintype.card (Fin k → ↥Y) : ℝ) := by exact_mod_cast h.symm
    simpa using h'
  simp_rw [law]
  rw [← Finset.sum_div, hcount, div_self (pow_pos hpos k).ne']

/-- Exact normalization of the joint collision count as convolution energy. -/
theorem energy_eq (Y : Finset ℝ) (δ : ℝ) (μ : ℕ → ℝ) (k : ℕ) (X : Finset ℤ) :
    (∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ support Y δ μ k, ∑ w ∈ support Y δ μ k,
      if x+z=y+w then law Y δ μ k z * law Y δ μ k w else 0) =
    (∑ x ∈ X, ∑ y ∈ X, ChainApp.convPow Y δ μ k (x-y)) / (Y.card : ℝ)^(2*k) := by
  classical
  have hterm (x y z w : ℤ) :
      (if x+z=y+w then law Y δ μ k z * law Y δ μ k w else 0) =
      (if w-z=x-y then count Y δ μ k z * count Y δ μ k w else 0) /
        (Y.card : ℝ)^(2*k) := by
    have heq : x+z=y+w ↔ w-z=x-y := by omega
    simp only [heq]
    unfold law
    split_ifs
    · rw [div_mul_div_comm, show 2*k=k+k by omega, pow_add]
    · simp
  simp_rw [hterm, ← Finset.sum_div, ← pairCount_eq_fibers, pairCount_eq_convPow]

end WeightedLaw

end Submission.Obl.br3_regular_common_graph_convolution
