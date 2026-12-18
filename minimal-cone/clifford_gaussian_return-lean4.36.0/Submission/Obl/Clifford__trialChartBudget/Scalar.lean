import Submission.Obl.Clifford__trialChartBudget.Tests

/-! Scalar derivatives in the radial variable, with bounds in ℚ. -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordEllipse.Ellipse (Plane)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordTrialChart (K X w range_band w_pos K_pos)
open Submission.Lib.CliffordHeightOrder
open Submission.Lib.CliffordHeightOrder.Order (Major)
open Submission.Lib.CliffordHeightOrder.Lift
noncomputable section

namespace Submission.Obl.Clifford__trialChartBudget

def vals (a : Jet) : Order.Seq := fun i => a i

theorem memorise_eq (a : Jet) : memorise a = a := by
  funext i
  unfold memorise
  split <;> rfl

theorem total_eq (f : Jet) (n : ℕ) :
    (total f n : ℝ) = ∑ i ∈ Finset.range n, (f i : ℝ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Finset.sum_range_succ, Rat.cast_add, ih]

theorem conv_eq (a b : Jet) : vals (conv a b) = Order.prod (vals a) (vals b) := by
  funext n
  simp only [conv, vals, Order.prod, total_eq, memorise_eq, Rat.cast_mul, Rat.cast_natCast]

theorem move_eq (a b : Jet) (n : ℕ) :
    (move a b n : ℝ) = Order.transfer (vals a) (vals b) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [move, ih, conv_eq, Order.transfer]; rfl

structure Scalar (a : Jet) (f : ℝ → ℝ) (x : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  bound : ∀ n ≤ 9, |iteratedDeriv n f x| ≤ (a n : ℝ)

namespace Scalar

variable {a b : Jet} {f g : ℝ → ℝ} {x : ℝ}

theorem congr (h : Scalar a f x) (he : g =ᶠ[𝓝 x] f) : Scalar a g x := by
  refine ⟨h.smooth.congr_of_eventuallyEq he, fun n hn => ?_⟩
  rw [he.iteratedDeriv_eq n]
  exact h.bound n hn

theorem mul (h : Scalar a f x) (h' : Scalar b g x) :
    Scalar (conv a b) (fun t => f t * g t) x := by
  have hf : Major 9 (vals a) f x := by
    intro n hn
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact h.bound n hn
  have hg : Major 9 (vals b) g x := by
    intro n hn
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact h'.bound n hn
  refine ⟨h.smooth.mul h'.smooth, fun n hn => ?_⟩
  have ht := Major.mul h.smooth h'.smooth hf hg n hn
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, ← conv_eq] at ht
  exact ht

theorem div (h : Scalar a f x) (c : ℝ) (d : ℚ) (hd : 0 < (d : ℝ)) (hc : (d : ℝ) ≤ |c|) :
    Scalar (fun j => a j / d) (fun t => f t / c) x := by
  refine ⟨h.smooth.div_const c, fun n hn => ?_⟩
  simp only [div_eq_mul_inv, iteratedDeriv_mul_const_field, abs_mul, abs_inv,
    Rat.cast_mul, Rat.cast_inv]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  exact div_le_div₀ ((abs_nonneg _).trans (h.bound n hn)) (h.bound n hn) hd hc

theorem fst {p : Plane} (h : Scalar a f p.1) :
    Major 9 (vals a) (fun t : Plane => f t.1) p := by
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun v => by rw [one_mul]; exact norm_fst_le v)
  intro n hn
  obtain ⟨s,hs,hf⟩ := h.smooth.contDiffOn (m := (n : WithTop ℕ∞)) (by simp) (by simp)
  have ht : L p ∈ interior s := mem_interior_iff_mem_nhds.mpr hs
  have ho : IsOpen (L ⁻¹' interior s) := isOpen_interior.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right (hf.mono interior_subset)
    isOpen_interior.uniqueDiffOn ho.uniqueDiffOn ht (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ ho (show p ∈ L ⁻¹' interior s from ht),
    iteratedFDerivWithin_of_isOpen _ isOpen_interior ht] at he
  change ‖iteratedFDeriv ℝ n (f ∘ L) p‖ ≤ _
  rw [he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (h.bound n hn)
  simpa using pow_le_one₀ (norm_nonneg L) hL (n := n)

end Scalar

theorem term_bound {s t u v : ℝ} (m : ℕ) (hs : |s| ≤ u) (ht : |t| ≤ v) :
    |(m : ℝ) * s * t| ≤ (m : ℝ) * u * v := by
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)) ht (abs_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans hs))

variable {f : ℝ → ℝ} {x : ℝ} {a : Jet}

theorem recip_bound {d : ℚ} (hd : 0 < (d : ℝ)) (hx : (d : ℝ) ≤ f x)
    (hf : ContDiffAt ℝ ∞ f x)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 9 → |iteratedDeriv n f x| ≤ (a n : ℝ)) :
    Scalar (recip d a 9) f⁻¹ x := by
  have hpos := hd.trans_le hx
  have hg := hf.inv hpos.ne'
  have he : f⁻¹ * f =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hf.continuousAt.eventually_ne hpos.ne'] with t ht
    exact inv_mul_cancel₀ ht
  have h0 : |iteratedDeriv 0 f⁻¹ x| ≤ ((1 / d : ℚ) : ℝ) := by
    simp only [iteratedDeriv_zero, Pi.inv_apply, abs_inv, abs_of_pos hpos,
      one_div, Rat.cast_inv]
    exact (inv_le_inv₀ hpos hd).mpr hx
  suffices ∀ k ≤ 9, ∀ n ≤ k, |iteratedDeriv n f⁻¹ x| ≤ (recip d a k n : ℝ) from
    ⟨hg, this 9 le_rfl⟩
  intro k
  induction k with
  | zero =>
    intro _ n hn
    obtain rfl : n = 0 := by omega
    exact h0
  | succ k ih =>
    intro hk n hn
    cases n with
    | zero => simpa only [recip, ite_true] using h0
    | succ n =>
      have heq := he.iteratedDeriv_eq (n+1)
      rw [iteratedDeriv_mul (hg.of_le (by simp)) (hf.of_le (by simp)),
        Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
        iteratedDeriv_zero, iteratedDeriv_const, ite_eq_right n.succ_ne_zero] at heq
      have ht := eq_neg_of_add_eq_zero_right heq
      simp only [recip, ite_eq_right n.succ_ne_zero, Rat.cast_div, total_eq,
        memorise_eq, Rat.cast_mul, Rat.cast_natCast]
      apply (le_div_iff₀ hd).mpr
      refine (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans ?_
      rw [← abs_of_pos hpos, ← abs_mul, ht, abs_neg]
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      exact term_bound _ (ih (by omega) i (by omega)) (ha _ (by omega) (by omega))

theorem root_bound (hx : 16 ≤ f x) (h : Scalar a f x) :
    Scalar (root a 9) (fun t => √(f t)) x := by
  let g := fun t => √(f t)
  have hpos : 0 < f x := by linarith
  have hg : ContDiffAt ℝ ∞ g x := h.smooth.sqrt hpos.ne'
  have he : g * g =ᶠ[𝓝 x] f := by
    filter_upwards [h.smooth.continuousAt.eventually (lt_mem_nhds hpos)] with t ht
    exact Real.mul_self_sqrt (le_of_lt ht)
  have hg4 : 4 ≤ g x := (Real.le_sqrt (by norm_num) hpos.le).mpr (by linarith)
  have h0 : |iteratedDeriv 0 g x| ≤ ((5/2 + a 0 / 10 : ℚ) : ℝ) := by
    have hf := h.bound 0 (by decide)
    rw [iteratedDeriv_zero, abs_of_pos hpos] at hf
    rw [iteratedDeriv_zero, abs_of_pos (show 0 < g x by linarith)]
    push_cast
    nlinarith [sq_nonneg (g x - 5), show g x * g x = f x from he.self_of_nhds]
  suffices ∀ k ≤ 9, ∀ n ≤ k, |iteratedDeriv n g x| ≤ (root a k n : ℝ) from
    ⟨hg, this 9 le_rfl⟩
  intro k
  induction k with
  | zero =>
    intro _ n hn
    obtain rfl : n = 0 := by omega
    exact h0
  | succ k ih =>
    intro hk n hn
    cases n with
    | zero => simpa only [root, ite_true] using h0
    | succ n =>
      have heq := he.iteratedDeriv_eq (n+1)
      rw [iteratedDeriv_mul (hg.of_le (by simp)) (hg.of_le (by simp)),
        Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self, Nat.choose_zero_right,
        Nat.cast_one, one_mul, one_mul, Nat.sub_self, Nat.sub_zero, iteratedDeriv_zero] at heq
      have ht : iteratedDeriv (n+1) g x * (2*g x) = iteratedDeriv (n+1) f x -
          ∑ i ∈ Finset.range n, ((n+1).choose (i+1) : ℝ) * iteratedDeriv (i+1) g x *
            iteratedDeriv (n+1-(i+1)) g x := by
        rw [← heq]
        ring
      simp only [root, ite_eq_right n.succ_ne_zero, Nat.add_sub_cancel, Rat.cast_div,
        Rat.cast_add, total_eq, memorise_eq, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr
      refine (mul_le_mul_of_nonneg_left (show 8 ≤ |2*g x| by
        apply le_trans _ (le_abs_self _); linarith) (abs_nonneg _)).trans ?_
      rw [← abs_mul, ht]
      refine (abs_sub _ _).trans (add_le_add (h.bound _ (by omega)) ?_)
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      exact term_bound _ (ih (by omega) _ (by omega)) (ih (by omega) _ (by omega))

end Submission.Obl.Clifford__trialChartBudget
