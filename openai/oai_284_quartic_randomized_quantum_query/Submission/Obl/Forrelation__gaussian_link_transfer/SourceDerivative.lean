/-
Original workspace proof by session x0041 on o012. The multilinear calculus
is adapted from x0077/bd0bc97 and 160bc13; the frozen comparison definitions
are from x0052. Shared accepted Gaussian results are imported directly.
-/

import Submission.Obl.Forrelation__gaussian_link_transfer.Amplitude
import Submission.Obl.Forrelation__gaussian_link_transfer.ChainContraction

namespace Submission.Obl.Forrelation__gaussian_link_transfer

open ProbabilityTheory Submission.Lib.GaussianStein

/-- The exact frozen interpolation agrees with the generic chain means. -/
theorem comparisonBias_eq_chainPoint (k t : ℕ) (s : ℝ)
    (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) :
    comparisonBias k t s G = chainPoint k (4 ^ t) (comparisonWalsh t) s G := rfl

/-- Updating a selected source Gaussian propagates the mixed derivative to the next block. -/
theorem hasDerivAt_comparisonDerivative_source {k t : ℕ}
    (f : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ)
    (s : ℝ) (G : Fin (k + 1) × Fin (4 ^ t) → ℝ)
    (h : Fin (k + 1)) (a : Fin (4 ^ t))
    (S : Finset (Fin ((k + 2) * (4 ^ t))))
    (hS : finProdFinEquiv (h.castSucc, a) ∈ S) :
    HasDerivAt (fun u => comparisonDerivative k t f
      (comparisonBias k t s (Function.update G (h, a) u)) S)
      (∑ b ∈ (Finset.univ : Finset (Fin (4 ^ t))).filter
          (fun b => finProdFinEquiv (h.succ, b) ∉ S),
        comparisonWalsh t a b *
          gaussianPDFReal 0 1 (chainRow (comparisonWalsh t) G h b) *
          (if h.val = k then 1 else comparisonCDF
            (G (Fin.ofNat (k + 1) (h.val + 1), b))) *
          comparisonDerivative k t f (comparisonBias k t s G)
            (insert (finProdFinEquiv (h.succ, b)) S)) (G (h, a)) := by
  classical
  let dy := fun i : Fin ((k + 2) * 4 ^ t) =>
    chainBiasDerivative k (4 ^ t) (comparisonWalsh t) s G (h, a) (finProdFinEquiv.symm i)
  let D := fun i : Fin ((k + 2) * 4 ^ t) => if i ∈ S then 0 else
    comparisonDerivative k t f (comparisonBias k t s G) (insert i S)
  have hcurve (i : Fin ((k + 2) * 4 ^ t)) :
      HasDerivAt (fun u => comparisonBias k t s (Function.update G (h, a) u) i)
        (dy i) (G (h, a)) := by
    change HasDerivAt
      (fun u => chainPoint k (4 ^ t) (comparisonWalsh t) s (Function.update G (h, a) u) i)
      _ _
    exact (hasDerivAt_pi.mp
      (hasDerivAt_chainPoint_update k (4 ^ t) (comparisonWalsh t) s G (h, a))) i
  have hd := hasDerivAt_comparisonDerivative f S
    (fun u => comparisonBias k t s (Function.update G (h, a) u)) dy (G (h, a)) hcurve
  simp only [Function.update_eq_self] at hd
  have hs : (∑ i ∈ Finset.univ \ S, dy i *
      comparisonDerivative k t f (comparisonBias k t s G) (insert i S)) =
      ∑ i : Fin ((k + 2) * 4 ^ t), dy i * D i := by
    rw [show (Finset.univ \ S) = Finset.univ.filter (fun i => i ∉ S) by ext; simp]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [D, hi]
  rw [hs] at hd
  have hsource : D (finProdFinEquiv (h.castSucc, a)) = 0 := by simp [D, hS]
  have hcontract := chain_gradient_contraction (comparisonWalsh t) s G h a D hsource
  change (∑ i : Fin ((k + 2) * 4 ^ t), dy i * D i) = _ at hcontract
  rw [hcontract] at hd
  convert! hd using 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : finProdFinEquiv (h.succ, b) ∈ S
  · simp [D, hb]
  · simp only [D, if_neg hb, hb, not_false_eq_true, if_true, comparisonCDF]
    ring

end Submission.Obl.Forrelation__gaussian_link_transfer
