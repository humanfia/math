/-
Original workspace proof by session x0041 on o012. The multilinear calculus
is adapted from x0077/bd0bc97 and 160bc13; the frozen comparison definitions
are from x0052. Shared accepted Gaussian results are imported directly.
-/

import Submission.Lib.GaussianStein

namespace Submission.Obl.Forrelation__gaussian_link_transfer

open ProbabilityTheory Submission.Lib.GaussianStein

/-- Contract the Gaussian mean derivative with a gradient vanishing at the source coordinate. -/
theorem chain_gradient_contraction {k m : ℕ} (H : Fin m → Fin m → ℝ) (s : ℝ)
    (G : Fin (k + 1) × Fin m → ℝ) (h : Fin (k + 1)) (a : Fin m)
    (D : Fin ((k + 2) * m) → ℝ)
    (hsource : D (finProdFinEquiv (h.castSucc, a)) = 0) :
    (∑ i : Fin ((k + 2) * m),
      chainBiasDerivative k m H s G (h, a) (finProdFinEquiv.symm i) * D i) =
    ∑ b : Fin m, gaussianPDFReal 0 1 (chainRow H G h b) * H a b *
      (if h.val = k then 1 else
        cdf (gaussianReal 0 1) (G (Fin.ofNat (k + 1) (h.val + 1), b)) - 1 / 2) *
      D (finProdFinEquiv (h.succ, b)) := by
  classical
  have hterm (hj : Fin (k + 2) × Fin m) :
      chainBiasDerivative k m H s G (h, a) hj * D (finProdFinEquiv hj) =
      if hj.1 = h.succ then
        gaussianPDFReal 0 1 (chainRow H G h hj.2) * H a hj.2 *
          (if h.val = k then 1 else
            cdf (gaussianReal 0 1) (G (Fin.ofNat (k + 1) (h.val + 1), hj.2)) - 1 / 2) *
          D (finProdFinEquiv (h.succ, hj.2)) else 0 := by
    obtain ⟨l, b⟩ := hj
    by_cases hn : l = h.succ
    · subst l
      simp only [chainBiasDerivative_next, if_true]
    · by_cases ho : (l, b) = (h.castSucc, a)
      · rw [ho, hsource, mul_zero]
        have hne : h.castSucc ≠ h.succ := by
          intro heq
          have hv := congrArg Fin.val heq
          simp only [Fin.val_succ, Fin.val_castSucc] at hv
          omega
        simp only [if_neg hne]
      · rw [chainBiasDerivative_zero_of_ne H s G h a (l, b) ho hn, zero_mul, if_neg hn]
  calc
    _ = ∑ hj : Fin (k + 2) × Fin m,
        chainBiasDerivative k m H s G (h, a) hj * D (finProdFinEquiv hj) := by
      simpa only [Equiv.symm_apply_apply] using
        (Equiv.sum_comp (finProdFinEquiv : Fin (k + 2) × Fin m ≃ Fin ((k + 2) * m))
          (fun i => chainBiasDerivative k m H s G (h, a) (finProdFinEquiv.symm i) * D i)).symm
    _ = _ := by
      simp_rw [hterm]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp

/-- A selected-coordinate derivative propagates only through the next Gaussian layer. -/
theorem hasDerivAt_chain_composition {k m : ℕ} (H : Fin m → Fin m → ℝ) (s : ℝ)
    (G : Fin (k + 1) × Fin m → ℝ) (h : Fin (k + 1)) (a : Fin m)
    {F : (Fin ((k + 2) * m) → ℝ) → ℝ} {D : Fin ((k + 2) * m) → ℝ}
    (hF : DifferentiableAt ℝ F (chainPoint k m H s G))
    (hD : ∀ i, HasDerivAt
      (fun u => F (Function.update (chainPoint k m H s G) i u)) (D i)
      (chainPoint k m H s G i))
    (hsource : D (finProdFinEquiv (h.castSucc, a)) = 0) :
    HasDerivAt (fun u => F (chainPoint k m H s (Function.update G (h, a) u)))
      (∑ b : Fin m, gaussianPDFReal 0 1 (chainRow H G h b) * H a b *
        (if h.val = k then 1 else
          cdf (gaussianReal 0 1) (G (Fin.ofNat (k + 1) (h.val + 1), b)) - 1 / 2) *
        D (finProdFinEquiv (h.succ, b))) (G (h, a)) := by
  have hd := hasDerivAt_finite_coordinate_chain
    (F := F) (p := D)
    (y := fun u => chainPoint k m H s (Function.update G (h, a) u))
    (x := G (h, a))
    (by simpa only [Function.update_eq_self] using hF)
    (by simpa only [Function.update_eq_self] using hD)
    (hasDerivAt_chainPoint_update k m H s G (h, a))
  rw [chain_gradient_contraction H s G h a D hsource] at hd
  exact hd

end Submission.Obl.Forrelation__gaussian_link_transfer
