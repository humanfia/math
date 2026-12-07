-- Adapted from this LOT tree, o060/x0148 at 4242adb, LogPenalty.lean.
import Submission.Obl.Weinstein__finiteBorelCriticalCrossings.FinitePenaltyWindow

/-! Simultaneous choice of a filling ceiling and a logarithmic penalty. -/

noncomputable section

namespace Submission.Obl.Weinstein__finiteBorelCriticalCrossings.LogPenalty

open Set Filter MeasureTheory
open scoped Interval Topology

/-- The normalized log parameter runs from zero to one. The derivative divided
by L is the value of the confining term at a differentiable critical branch. -/
theorem slope_and_drop {L τ : ℝ} (hL : 0 < L) (f g : ℝ → ℝ)
    (hf : MonotoneOn f (uIcc 0 1)) (hg : MonotoneOn g (uIcc 0 1))
    (hbudget : (∫ x in (0:ℝ)..1, f x) - (∫ x in (0:ℝ)..1, g x) +
      (f 1-f 0)/L < τ) (P : ℝ → Prop) (hP : ∀ᵐ t : ℝ, t ∈ Icc (0:ℝ) 1 → P t) :
    ∃ t ∈ Icc (0:ℝ) 1, P t ∧ f t-g t + deriv f t/L < τ := by
  have h₀ : (0:ℝ) ≤ 1 := zero_le_one
  have hfi := hf.intervalIntegrable (μ := volume)
  have hgi := hg.intervalIntegrable (μ := volume)
  by_contra h
  have lower : (fun _ : ℝ => τ) ≤ᵐ[volume.restrict (Icc (0:ℝ) 1)]
      (fun t => f t - g t + deriv f t/L) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hP] with t ht hI
    exact le_of_not_gt fun hh => h ⟨t,hI,ht hI,hh⟩
  have hh := intervalIntegral.integral_mono_ae_restrict h₀ intervalIntegrable_const
    ((hfi.sub hgi).add (hf.intervalIntegrable_deriv.div_const L)) lower
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul,
    intervalIntegral.integral_add (hfi.sub hgi) (hf.intervalIntegrable_deriv.div_const L),
    intervalIntegral.integral_sub hfi hgi,intervalIntegral.integral_div] at hh
  have hd := hf.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.mpr (hf (by simp) (by simp) h₀))] at hd
  linarith [div_le_div_of_nonneg_right hd.2 hL.le]

/-- For finitely many sample fibers, both losses are small at the same regular
parameter and the same ceiling. The bounds determining J and L are independent
of the finite approximating family. -/
theorem select {Q : Type*} [Fintype Q] {L τ lo hi : ℝ} {J : ℕ}
    (hL : 0 < L) (hJ : 0 < J)
    (hbudget : (Fintype.card Q : ℝ)*(hi-lo)/J + (Fintype.card Q : ℝ)*(hi-lo)/L < τ)
    (c : ℕ → Q → ℝ → ℝ)
    (mono : ∀ j ≤ J, ∀ q, MonotoneOn (c j q) (uIcc 0 1))
    (lower : ∀ j ≤ J, ∀ q, lo ≤ c j q 0)
    (upper : ∀ j ≤ J, ∀ q, c j q 1 ≤ hi)
    (order : ∀ j < J, ∀ q t, t ∈ Icc (0:ℝ) 1 → c (j+1) q t ≤ c j q t)
    (P : ℕ → ℝ → Prop)
    (reg : ∀ j < J, ∀ᵐ t : ℝ, t ∈ Icc (0:ℝ) 1 →
      P j t ∧ ∀ q, DifferentiableAt ℝ (c j q) t ∧ 0 ≤ deriv (c j q) t) :
    ∃ j < J, ∃ t ∈ Icc (0:ℝ) 1, P j t ∧
      ∀ q, c j q t - c (j+1) q t < τ ∧ deriv (c j q) t/L < τ := by
  classical
  let f (j : ℕ) (x : ℝ) := ∑ q, c j q x
  let A (j : ℕ) := ∫ x in (0:ℝ)..1, f j x
  let C := (Fintype.card Q : ℝ)*(hi-lo)
  have h₀ : (0:ℝ) ≤ 1 := zero_le_one
  have mono' j (hj : j ≤ J) : MonotoneOn (f j) (uIcc 0 1) :=
    fun _ hx _ hy h => Finset.sum_le_sum fun q _ => mono j hj q hx hy h
  have ends j (hj : j ≤ J) : (Fintype.card Q:ℝ)*lo ≤ f j 0 ∧ f j 1 ≤ (Fintype.card Q:ℝ)*hi := by
    constructor
    · simpa [f] using Finset.sum_le_sum (s := Finset.univ) (fun q _ => lower j hj q)
    · simpa [f] using Finset.sum_le_sum (s := Finset.univ) (fun q _ => upper j hj q)
  have area j (hj : j ≤ J) : f j 0 ≤ A j ∧ A j ≤ f j 1 := by
    have h₁ := intervalIntegral.integral_mono_on h₀ intervalIntegrable_const
      ((mono' j hj).intervalIntegrable (μ := volume)) (fun x hx => mono' j hj (by simp) (by simpa using hx) hx.1)
    have h₂ := intervalIntegral.integral_mono_on h₀ ((mono' j hj).intervalIntegrable (μ := volume))
      intervalIntegrable_const (fun x hx => mono' j hj (by simpa using hx) (by simp) hx.2)
    simpa [A] using And.intro h₁ h₂
  have harea : A 0 - A J ≤ C := by
    dsimp [C]
    linarith [((area 0 (Nat.zero_le _)).2.trans (ends 0 (Nat.zero_le _)).2),
      ((ends J le_rfl).1.trans (area J le_rfl).1)]
  have hpos : 0 < (J:ℝ) := by exact_mod_cast hJ
  have exists_j : ∃ j < J, A j - A (j+1) ≤ C/J := by
    by_contra! h
    have telescope j (hj : j < J) : (j+1:ℝ)*(C/J) < A 0-A (j+1) := by
      induction j with
      | zero => simpa using h 0 hj
      | succ j ih =>
        have h₁ := ih (Nat.lt_of_succ_lt hj)
        have h₂ := h (j+1) hj
        push_cast
        linarith
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
    have hh := telescope j (Nat.lt_succ_self _)
    push_cast at hh hpos
    field_simp at hh
    nlinarith
  obtain ⟨j,hj,ha⟩ := exists_j
  have osc : f j 1 - f j 0 ≤ C := by
    dsimp [C]
    linarith [(ends j hj.le).1,(ends j hj.le).2]
  have budget' : A j - A (j+1) + (f j 1 - f j 0)/L < τ :=
    (add_le_add ha (div_le_div_of_nonneg_right osc hL.le)).trans_lt hbudget
  obtain ⟨t,ht,⟨hP,hd⟩,htotal⟩ := slope_and_drop hL (f j) (f (j+1))
    (mono' j hj.le) (mono' _ hj) budget' _ (reg j hj)
  have hder := (HasDerivAt.fun_sum (u := Finset.univ) (fun q _ => (hd q).1.hasDerivAt)).deriv
  change deriv (f j) t = ∑ q, deriv (c j q) t at hder
  rw [hder] at htotal
  dsimp [f] at htotal
  rw [← Finset.sum_sub_distrib] at htotal
  have hn (q : Q) : 0 ≤ c j q t - c (j+1) q t := sub_nonneg.mpr (order j hj q t ht)
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun q _ => hn q)
  have hd' := Finset.sum_nonneg (s := Finset.univ) (fun q _ => (hd q).2)
  refine ⟨j,hj,t,ht,hP,fun q => ⟨?_,?_⟩⟩
  · linarith [Finset.single_le_sum (fun r _ => hn r) (Finset.mem_univ q),div_nonneg hd' hL.le]
  · have hle := div_le_div_of_nonneg_right
      (Finset.single_le_sum (fun r _ => (hd r).2) (Finset.mem_univ q)) hL.le
    linarith

end Submission.Obl.Weinstein__finiteBorelCriticalCrossings.LogPenalty
