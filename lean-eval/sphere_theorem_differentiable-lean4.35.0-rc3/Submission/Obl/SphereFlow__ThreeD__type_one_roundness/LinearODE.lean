import Mathlib

/-!
# Linear ODEs with continuous coefficients on a compact interval

`exists_linear_ode_solution`: for `A : ℝ → F →L[ℝ] F` continuous on `[a, b]` and any initial
vector, `e' = A(t) e` has a solution on all of `[a, b]` (Picard–Lindelöf on steps of length
`1/(2(K+1))`, `K` a bound of `‖A‖`, glued together). Used for parallel transport along curves
(piece (M2) of the Myers backup inside o083).
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace ParallelTransport

open Set Filter Metric
open scoped Topology NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Glue two solutions of `e' = f t e` on adjacent closed intervals. -/
theorem glue_Icc {f : ℝ → F → F} {e₁ e₂ : ℝ → F} {a c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d)
    (h₁ : ∀ t ∈ Icc a c, HasDerivWithinAt e₁ (f t (e₁ t)) (Icc a c) t)
    (h₂ : ∀ t ∈ Icc c d, HasDerivWithinAt e₂ (f t (e₂ t)) (Icc c d) t)
    (hc : e₁ c = e₂ c) :
    ∃ e : ℝ → F, EqOn e e₁ (Icc a c) ∧ EqOn e e₂ (Icc c d) ∧
      ∀ t ∈ Icc a d, HasDerivWithinAt e (f t (e t)) (Icc a d) t := by
  set e : ℝ → F := fun s => if s ≤ c then e₁ s else e₂ s with hedef
  have he₁ : EqOn e e₁ (Icc a c) := fun s hs => by simp only [hedef, hs.2, ite_true]
  have he₂ : EqOn e e₂ (Icc c d) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h
      simp only [hedef, le_refl, ite_true]
      exact hc
    · simp only [hedef, not_le.mpr h, ite_false]
  refine ⟨e, he₁, he₂, ?_⟩
  intro t ht
  have hd₁ : t ∈ Icc a c → HasDerivWithinAt e (f t (e t)) (Icc a c) t := fun htc => by
    rw [he₁ htc]
    exact (h₁ t htc).congr (fun s hs => he₁ hs) (he₁ htc)
  have hd₂ : t ∈ Icc c d → HasDerivWithinAt e (f t (e t)) (Icc c d) t := fun htc => by
    rw [he₂ htc]
    exact (h₂ t htc).congr (fun s hs => he₂ hs) (he₂ htc)
  rw [← Icc_union_Icc_eq_Icc hac hcd]
  rcases lt_trichotomy t c with htc | htc | htc
  · apply (hd₁ ⟨ht.1, htc.le⟩).union
    apply HasFDerivWithinAt.of_notMem_closure
    rw [closure_Icc]
    exact fun h => absurd h.1 (not_le.mpr htc)
  · subst htc
    exact (hd₁ ⟨ht.1, le_rfl⟩).union (hd₂ ⟨le_rfl, ht.2⟩)
  · apply HasDerivWithinAt.union _ (hd₂ ⟨htc.le, ht.2⟩)
    apply HasFDerivWithinAt.of_notMem_closure
    rw [closure_Icc]
    exact fun h => absurd h.2 (not_le.mpr htc)

variable [CompleteSpace F]

/-- One step: on an interval of length at most `1/(2(K+1))`, where `‖A‖ ≤ K`, the linear ODE
`e' = A t e` has a solution with any initial value. -/
theorem exists_linear_ode_step {A : ℝ → F →L[ℝ] F} {c d K : ℝ} (hcd : c ≤ d)
    (hA : ContinuousOn A (Icc c d)) (hK : ∀ t ∈ Icc c d, ‖A t‖ ≤ K) (hK0 : 0 ≤ K)
    (hlen : d - c ≤ 1 / (2 * (K + 1))) (x : F) :
    ∃ e : ℝ → F, e c = x ∧ ∀ t ∈ Icc c d, HasDerivWithinAt e (A t (e t)) (Icc c d) t := by
  set K' : ℝ≥0 := ⟨K + 1, by linarith⟩ with hK'def
  set ρ : ℝ≥0 := ⟨‖x‖ + 1, by positivity⟩ with hρdef
  set L : ℝ≥0 := ⟨(K + 1) * (2 * ‖x‖ + 1), by positivity⟩ with hLdef
  have hρ : (ρ : ℝ) = ‖x‖ + 1 := rfl
  have hL : (L : ℝ) = (K + 1) * (2 * ‖x‖ + 1) := rfl
  have hPL : IsPicardLindelof (fun t (v : F) => A t v) (tmin := c) (tmax := d)
      ⟨c, le_rfl, hcd⟩ x ρ 0 L K' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro v w
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      calc ‖A t (v - w)‖ ≤ ‖A t‖ * ‖v - w‖ := (A t).le_opNorm _
        _ ≤ (K + 1) * ‖v - w‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          linarith [hK t ht]
    · intro v _
      exact hA.clm_apply continuousOn_const
    · intro t ht v hv
      have hv' : ‖v‖ ≤ 2 * ‖x‖ + 1 := by
        have := norm_le_of_mem_closedBall hv
        rw [hρ] at this
        linarith
      calc ‖A t v‖ ≤ ‖A t‖ * ‖v‖ := (A t).le_opNorm _
        _ ≤ (K + 1) * (2 * ‖x‖ + 1) := by
          apply mul_le_mul (by linarith [hK t ht]) hv' (norm_nonneg _) (by linarith)
    · rw [hL, hρ, NNReal.coe_zero, sub_zero]
      have hmax : max (d - c) (c - c) = d - c := by
        rw [sub_self]
        exact max_eq_left (by linarith)
      rw [hmax]
      have h1 : (K + 1) * (2 * ‖x‖ + 1) * (d - c) ≤
          (K + 1) * (2 * ‖x‖ + 1) * (1 / (2 * (K + 1))) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      have h2 : (K + 1) * (2 * ‖x‖ + 1) * (1 / (2 * (K + 1))) = (2 * ‖x‖ + 1) / 2 := by
        field_simp
      rw [h2] at h1
      linarith [norm_nonneg x]
  obtain ⟨e, he0, he⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨e, he0, he⟩

/-- Linear ODEs with continuous coefficients have solutions on the whole interval. -/
theorem exists_linear_ode_solution {A : ℝ → F →L[ℝ] F} {a b : ℝ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (e₀ : F) :
    ∃ e : ℝ → F, e a = e₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt e (A t (e t)) (Icc a b) t := by
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  set K := max K₀ 0 with hKdef
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K := fun t ht => (hK₀ t ht).trans (le_max_left _ _)
  set h := 1 / (2 * (K + 1)) with hhdef
  have hh : 0 < h := by positivity
  set c : ℕ → ℝ := fun n => min b (a + (n + 1) * h) with hcdef
  have hac : ∀ n, a ≤ c n := fun n => le_min hab (by
    have : 0 ≤ ((n : ℝ) + 1) * h := by positivity
    linarith)
  have hcb : ∀ n, c n ≤ b := fun n => min_le_left _ _
  have hcmono : ∀ n, c n ≤ c (n + 1) := fun n => by
    simp only [hcdef]
    apply min_le_min le_rfl
    push_cast
    nlinarith
  have hcstep : ∀ n, c (n + 1) - c n ≤ h := fun n => by
    simp only [hcdef]
    push_cast
    rcases le_total b (a + ((n : ℝ) + 1) * h) with h1 | h1
    · rw [min_eq_left h1, min_eq_left (by nlinarith)]
      simp only [sub_self]
      exact hh.le
    · rw [min_eq_right h1]
      have : min b (a + ((n : ℝ) + 1 + 1) * h) ≤ a + ((n : ℝ) + 1 + 1) * h := min_le_right _ _
      nlinarith
  have hA' : ∀ n, ContinuousOn A (Icc (c n) (c (n + 1))) := fun n =>
    hA.mono (Icc_subset_Icc (hac n) (hcb (n + 1)))
  have hK' : ∀ n, ∀ t ∈ Icc (c n) (c (n + 1)), ‖A t‖ ≤ K := fun n t ht =>
    hK t ⟨(hac n).trans ht.1, ht.2.trans (hcb (n + 1))⟩
  have key : ∀ n : ℕ, ∃ e : ℝ → F, e a = e₀ ∧ ∀ t ∈ Icc a (c n),
      HasDerivWithinAt e (A t (e t)) (Icc a (c n)) t := by
    intro n
    induction n with
    | zero =>
      apply exists_linear_ode_step (hac 0) (hA.mono (Icc_subset_Icc le_rfl (hcb 0)))
        (fun t ht => hK t ⟨ht.1, ht.2.trans (hcb 0)⟩) hK0
      simp only [hcdef, Nat.cast_zero, zero_add, one_mul]
      have : min b (a + h) ≤ a + h := min_le_right _ _
      linarith
    | succ n ih =>
      obtain ⟨e, he0, he⟩ := ih
      obtain ⟨e', he'0, he'⟩ := exists_linear_ode_step (hcmono n) (hA' n) (hK' n) hK0
        (hcstep n) (e (c n))
      obtain ⟨E, hE1, -, hE⟩ := glue_Icc (hac n) (hcmono n) he he' he'0.symm
      exact ⟨E, (hE1 ⟨le_rfl, hac n⟩).trans he0, hE⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / h)
  have hcn : c n = b := by
    apply min_eq_left
    have h1 : (b - a) / h * h = b - a := div_mul_cancel₀ _ hh.ne'
    have h2 : (b - a) / h * h ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_right hn hh.le
    nlinarith
  obtain ⟨e, he0, he⟩ := key n
  rw [hcn] at he
  exact ⟨e, he0, he⟩

end ParallelTransport

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
