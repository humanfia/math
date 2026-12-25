/-
Adapted from: here:o012
Original proofs by session x0041.
-/

import Submission.Lib.GaussianStein.GaussianBounded

set_option maxHeartbeats 2000000

namespace Submission.Lib.GaussianStein

open ProbabilityTheory MeasureTheory

/-- A row of the Walsh transform, written with an arbitrary real matrix. -/
noncomputable def chainRow {k m : ℕ} (H : Fin m → Fin m → ℝ)
    (G : Fin (k + 1) × Fin m → ℝ) (h : Fin (k + 1)) (b : Fin m) : ℝ :=
  ∑ a : Fin m, H a b * G (h, a)

/-- Scale the first block of the Gaussian chain by an amplitude parameter. -/
noncomputable def chainBias (k m : ℕ) (H : Fin m → Fin m → ℝ) (s : ℝ)
    (G : Fin (k + 1) × Fin m → ℝ) (hj : Fin (k + 2) × Fin m) : ℝ :=
  (if hj.1.val = 0 then s else 1) *
    ((if hj.1.val = k + 1 then 1 else
      cdf (gaussianReal 0 1) (G (Fin.ofNat (k + 1) hj.1.val, hj.2)) - 1 / 2) *
    (if hj.1.val = 0 then 1 else
      cdf (gaussianReal 0 1)
        (chainRow H G (Fin.ofNat (k + 1) (hj.1.val - 1)) hj.2) - 1 / 2))

/-- The interpolating means in the frozen single-index input convention. -/
noncomputable def chainPoint (k m : ℕ) (H : Fin m → Fin m → ℝ) (s : ℝ)
    (G : Fin (k + 1) × Fin m → ℝ) : Fin ((k + 2) * m) → ℝ :=
  fun i => chainBias k m H s G (finProdFinEquiv.symm i)

/-- Each scalar coordinate update has the corresponding Kronecker derivative. -/
theorem hasDerivAt_coordinate_update {I : Type*} [DecidableEq I]
    (G : I → ℝ) (i j : I) :
    HasDerivAt (fun y => (Function.update G i y) j)
      (if j = i then (1 : ℝ) else 0) (G i) := by
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    convert! hasDerivAt_id (G i)
  · simpa [Function.update_of_ne h, h] using hasDerivAt_const (G i) (G j)

/-- The derivative of a Gaussian row transform when one source coordinate changes. -/
theorem hasDerivAt_chainRow_update {k m : ℕ} (H : Fin m → Fin m → ℝ)
    (G : Fin (k + 1) × Fin m → ℝ) (h h' : Fin (k + 1)) (a b : Fin m) :
    HasDerivAt (fun y => chainRow H (Function.update G (h, a) y) h' b)
      (if h' = h then H a b else 0) (G (h, a)) := by
  classical
  have hd := HasDerivAt.sum (u := Finset.univ)
    (fun i _ => (hasDerivAt_coordinate_update G (h, a) (h', i)).const_mul (H i b))
  have heq : (∑ i : Fin m, H i b * (if (h', i) = (h, a) then (1 : ℝ) else 0)) =
      if h' = h then H a b else 0 := by
    by_cases hh : h' = h
    · subst h'
      simp
    · simp [hh]
  rw [heq] at hd
  convert! hd using 1
  funext y
  simp [chainRow]

/-- The explicit derivative of one chain mean under a source Gaussian update. -/
noncomputable def chainBiasDerivative (k m : ℕ) (H : Fin m → Fin m → ℝ) (s : ℝ)
    (G : Fin (k + 1) × Fin m → ℝ) (ha : Fin (k + 1) × Fin m)
    (hj : Fin (k + 2) × Fin m) : ℝ :=
  (if hj.1.val = 0 then s else 1) *
    (((if hj.1.val = k + 1 then 0 else
      gaussianPDFReal 0 1 (G (Fin.ofNat (k + 1) hj.1.val, hj.2)) *
        (if (Fin.ofNat (k + 1) hj.1.val, hj.2) = ha then 1 else 0)) *
      (if hj.1.val = 0 then 1 else cdf (gaussianReal 0 1)
        (chainRow H G (Fin.ofNat (k + 1) (hj.1.val - 1)) hj.2) - 1 / 2)) +
    ((if hj.1.val = k + 1 then 1 else
      cdf (gaussianReal 0 1) (G (Fin.ofNat (k + 1) hj.1.val, hj.2)) - 1 / 2) *
      (if hj.1.val = 0 then 0 else
        gaussianPDFReal 0 1 (chainRow H G (Fin.ofNat (k + 1) (hj.1.val - 1)) hj.2) *
          (if Fin.ofNat (k + 1) (hj.1.val - 1) = ha.1 then H ha.2 hj.2 else 0))))

/-- Chain-rule calculus for updating a single source Gaussian coordinate. -/
theorem hasDerivAt_chainBias_update (k m : ℕ) (H : Fin m → Fin m → ℝ) (s : ℝ)
    (G : Fin (k + 1) × Fin m → ℝ) (ha : Fin (k + 1) × Fin m)
    (hj : Fin (k + 2) × Fin m) :
    HasDerivAt (fun y => chainBias k m H s (Function.update G ha y) hj)
      (chainBiasDerivative k m H s G ha hj) (G ha) := by
  let u := fun y => if hj.1.val = k + 1 then (1 : ℝ) else
    cdf (gaussianReal 0 1) ((Function.update G ha y)
      (Fin.ofNat (k + 1) hj.1.val, hj.2)) - 1 / 2
  let v := fun y => if hj.1.val = 0 then (1 : ℝ) else
    cdf (gaussianReal 0 1)
      (chainRow H (Function.update G ha y) (Fin.ofNat (k + 1) (hj.1.val - 1)) hj.2) - 1 / 2
  have hu : HasDerivAt u
      (if hj.1.val = k + 1 then 0 else
        gaussianPDFReal 0 1 (G (Fin.ofNat (k + 1) hj.1.val, hj.2)) *
          (if (Fin.ofNat (k + 1) hj.1.val, hj.2) = ha then 1 else 0)) (G ha) := by
    by_cases h : hj.1.val = k + 1
    · simp only [u, if_pos h]
      exact hasDerivAt_const _ _
    · simp only [u, if_neg h]
      convert! ((hasDerivAt_standardGaussian_cdf _).comp (G ha)
        (hasDerivAt_coordinate_update G ha (Fin.ofNat (k + 1) hj.1.val, hj.2))).sub_const
          (1 / 2 : ℝ) using 1 <;> simp
  have hv : HasDerivAt v
      (if hj.1.val = 0 then 0 else
        gaussianPDFReal 0 1 (chainRow H G (Fin.ofNat (k + 1) (hj.1.val - 1)) hj.2) *
          (if Fin.ofNat (k + 1) (hj.1.val - 1) = ha.1 then H ha.2 hj.2 else 0)) (G ha) := by
    by_cases h : hj.1.val = 0
    · simp only [v, if_pos h]
      exact hasDerivAt_const _ _
    · simp only [v, if_neg h]
      convert! ((hasDerivAt_standardGaussian_cdf _).comp (G ha)
        (hasDerivAt_chainRow_update H G ha.1 (Fin.ofNat (k + 1) (hj.1.val - 1)) ha.2 hj.2)).sub_const
          (1 / 2 : ℝ) using 1 <;> simp
  convert! (hu.mul hv).const_mul (if hj.1.val = 0 then s else 1) using 1 <;>
    simp [chainBias, chainBiasDerivative, u, v, Function.update_eq_self]

/-- The modular source index is an ordinary block coordinate away from the last block. -/
theorem chain_source_index_iff {k m : ℕ} (h : Fin (k + 1)) (a b : Fin m)
    (l : Fin (k + 2)) (hl : l.val ≠ k + 1) :
    (Fin.ofNat (k + 1) l.val, b) = (h, a) ↔ (l, b) = (h.castSucc, a) := by
  have hlt : l.val < k + 1 := by have := l.isLt; omega
  simp only [Prod.mk.injEq, Fin.ext_iff]
  change (l.val % (k + 1) = h.val ∧ b.val = a.val) ↔
    (l.val = h.val ∧ b.val = a.val)
  rw [Nat.mod_eq_of_lt hlt]

/-- The preceding-row index matches exactly the successor output block. -/
theorem chain_preceding_index_iff {k : ℕ} (h : Fin (k + 1))
    (l : Fin (k + 2)) (hl : l.val ≠ 0) :
    Fin.ofNat (k + 1) (l.val - 1) = h ↔ l = h.succ := by
  have hlt : l.val - 1 < k + 1 := by have := l.isLt; omega
  simp only [Fin.ext_iff]
  change (l.val - 1) % (k + 1) = h.val ↔ l.val = h.val + 1
  rw [Nat.mod_eq_of_lt hlt]
  omega

/-- A source update only affects its own selected coordinate and the next block. -/
theorem chainBiasDerivative_zero_of_ne {k m : ℕ} (H : Fin m → Fin m → ℝ) (s : ℝ)
    (G : Fin (k + 1) × Fin m → ℝ) (h : Fin (k + 1)) (a : Fin m)
    (hj : Fin (k + 2) × Fin m)
    (hown : hj ≠ (h.castSucc, a)) (hnext : hj.1 ≠ h.succ) :
    chainBiasDerivative k m H s G (h, a) hj = 0 := by
  have h₁ : (if hj.1.val = k + 1 then 0 else
      gaussianPDFReal 0 1 (G (Fin.ofNat (k + 1) hj.1.val, hj.2)) *
        (if (Fin.ofNat (k + 1) hj.1.val, hj.2) = (h, a) then (1 : ℝ) else 0)) = 0 := by
    by_cases hl : hj.1.val = k + 1
    · simp only [if_pos hl]
    · have hne : (Fin.ofNat (k + 1) hj.1.val, hj.2) ≠ (h, a) := by
        intro heq
        exact hown ((chain_source_index_iff h a hj.2 hj.1 hl).mp heq)
      simp only [if_neg hl, if_neg hne, mul_zero]
  have h₂ : (if hj.1.val = 0 then 0 else
      gaussianPDFReal 0 1 (chainRow H G (Fin.ofNat (k + 1) (hj.1.val - 1)) hj.2) *
        (if Fin.ofNat (k + 1) (hj.1.val - 1) = h then H a hj.2 else 0)) = 0 := by
    by_cases hl : hj.1.val = 0
    · simp only [if_pos hl]
    · have hne : Fin.ofNat (k + 1) (hj.1.val - 1) ≠ h := by
        intro heq
        exact hnext ((chain_preceding_index_iff h hj.1 hl).mp heq)
      simp only [if_neg hl, if_neg hne, mul_zero]
  simp only [chainBiasDerivative, h₁, h₂, zero_mul, mul_zero, add_zero]

/-- The surviving next-block mean derivative has exactly one matrix entry. -/
theorem chainBiasDerivative_next {k m : ℕ} (H : Fin m → Fin m → ℝ) (s : ℝ)
    (G : Fin (k + 1) × Fin m → ℝ) (h : Fin (k + 1)) (a b : Fin m) :
    chainBiasDerivative k m H s G (h, a) (h.succ, b) =
      gaussianPDFReal 0 1 (chainRow H G h b) * H a b *
        (if h.val = k then 1 else
          cdf (gaussianReal 0 1) (G (Fin.ofNat (k + 1) (h.val + 1), b)) - 1 / 2) := by
  have hzero : h.succ.val ≠ 0 := by simp
  have hlast : h.succ.val = k + 1 ↔ h.val = k := by simp
  have hprev : Fin.ofNat (k + 1) (h.succ.val - 1) = h := by
    apply Fin.ext
    change (h.val + 1 - 1) % (k + 1) = h.val
    simpa using Nat.mod_eq_of_lt h.isLt
  have hown : (h.succ, b) ≠ (h.castSucc, a) := by
    intro heq
    have hv := congrArg (fun z : Fin (k + 2) × Fin m => z.1.val) heq
    simp only [Fin.val_succ, Fin.val_castSucc] at hv
    omega
  have hfirst : (if h.succ.val = k + 1 then 0 else
      gaussianPDFReal 0 1 (G (Fin.ofNat (k + 1) h.succ.val, b)) *
        (if (Fin.ofNat (k + 1) h.succ.val, b) = (h, a) then (1 : ℝ) else 0)) = 0 := by
    by_cases hl : h.succ.val = k + 1
    · simp only [if_pos hl]
    · have hne : (Fin.ofNat (k + 1) h.succ.val, b) ≠ (h, a) := by
        intro heq
        exact hown ((chain_source_index_iff h a b h.succ hl).mp heq)
      simp only [if_neg hl, if_neg hne, mul_zero]
  dsimp only [chainBiasDerivative]
  rw [hfirst]
  simp only [if_neg hzero, zero_mul, zero_add, one_mul, hprev, if_pos rfl, hlast]
  simp only [Fin.val_succ, if_true]
  ring

/-- The full interpolating mean vector is differentiable under a source update. -/
theorem hasDerivAt_chainPoint_update (k m : ℕ) (H : Fin m → Fin m → ℝ) (s : ℝ)
    (G : Fin (k + 1) × Fin m → ℝ) (ha : Fin (k + 1) × Fin m) :
    HasDerivAt (fun y => chainPoint k m H s (Function.update G ha y))
      (fun i => chainBiasDerivative k m H s G ha (finProdFinEquiv.symm i)) (G ha) := by
  apply hasDerivAt_pi.mpr
  intro i
  exact hasDerivAt_chainBias_update k m H s G ha (finProdFinEquiv.symm i)

end Submission.Lib.GaussianStein
