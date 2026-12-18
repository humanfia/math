import Submission.Lib.CliffordStripTrial.Bounds

/-! # Smooth localization on a triangle with explicit derivative bounds

Each averaging step controls one additional derivative. The seed of
the iteration needs only a bound in the uniform norm.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStripTrial

def avg (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..1, f (x+t)

theorem smooth_avg {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (avg f) :=
  (show ContDiff ℝ ∞ (fun p : ℝ × ℝ => f (p.1+p.2)) from
    h.comp (contDiff_fst.add contDiff_snd)).parametric_intervalIntegral

theorem deriv_avg {f : ℝ → ℝ} (h : Continuous f) :
    deriv (avg f) = (fun x => f (x+1)) - f := by
  let F (x : ℝ) := ∫ t in (0:ℝ)..x, f t
  have hd (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  have he : avg f = fun x => F (x+1) - F x := by
    funext x
    rw [avg,intervalIntegral.integral_comp_add_left,add_zero,eq_sub_iff_add_eq,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)
  funext x
  rw [he]
  simpa using (((hd (x+1)).comp x ((hasDerivAt_id' x).add_const 1)).fun_sub (hd x)).deriv

theorem avg_const {x c : ℝ} {f : ℝ → ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, f (x+t) = c) : avg f x = c := by
  have e : Set.EqOn (fun t : ℝ => f (x+t)) (fun _ => c) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact h
  rw [avg,intervalIntegral.integral_congr e]
  simp

theorem smooth_step (n : ℕ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, x ≤ -(n:ℝ)-1 → f x = 0) ∧
      (∀ x, 0 ≤ x → f x = 1) ∧
      (∀ j : ℕ, j ≤ n → ∀ x, ‖iteratedDeriv j f x‖ ≤ 2^j) := by
  induction n with
  | zero =>
    refine ⟨fun x => Real.smoothTransition (x+1),Real.smoothTransition.contDiff.comp
      (contDiff_id.add contDiff_const),fun x hx => Real.smoothTransition.zero_of_nonpos
      (by push_cast at hx; linarith),fun x hx => Real.smoothTransition.one_of_one_le
      (by linarith),?_⟩
    intro j hj x
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rw [iteratedDeriv_zero,pow_zero,Real.norm_eq_abs,abs_of_nonneg
      (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  | succ n ih =>
    obtain ⟨f,hf,hz,ho,hb⟩ := ih
    refine ⟨avg f,smooth_avg hf,?_,?_,?_⟩
    · intro x hx
      exact avg_const fun t ht => hz _ (by push_cast at hx; linarith [ht.2])
    · intro x hx
      exact avg_const fun t ht => ho _ (add_nonneg hx ht.1)
    · rintro (_|j) hj x
      · rw [iteratedDeriv_zero,pow_zero,avg]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
          (fun t _ => ?_)).trans (by norm_num)
        simpa using hb 0 (Nat.zero_le _) (x+t)
      · have h : ContDiff ℝ ∞ (fun x => f (x+1)) := hf.comp (contDiff_id.add contDiff_const)
        rw [iteratedDeriv_succ',deriv_avg hf.continuous,
          iteratedDeriv_sub (h.contDiffAt.of_le (by simp)) (hf.contDiffAt.of_le (by simp)),
          iteratedDeriv_comp_add_const]
        refine (norm_sub_le ..).trans ((add_le_add (hb j (by omega) _) (hb j (by omega) _)).trans_eq ?_)
        ring

abbrev Plane := ℝ × ℝ

def collar : Set Plane :=
  {p | |p.2| < p.1 + 1/2000 ∧ p.1 < 1 + 1/2000}

theorem linear_step {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ j : ℕ, j ≤ 8 → ∀ x, ‖iteratedDeriv j f x‖ ≤ 2^j)
    {T : Plane →L[ℝ] ℝ} {C : ℝ} (ht : ‖T‖ ≤ C) (c : ℝ) (p : Plane) :
    JBound 8 1 (2*C) (fun y => f (T y+c)) p := by
  intro j hj
  let g (x : ℝ) := f (x+c)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  change ‖iteratedFDeriv ℝ j (g ∘ T) p‖ ≤ _
  rw [T.iteratedFDeriv_comp_right hg p (by simp)]
  refine ((iteratedFDeriv ℝ j g (T p)).norm_compContinuousLinearMap_le _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    one_mul,mul_pow]
  dsimp only [g]
  rw [iteratedDeriv_comp_add_const]
  exact mul_le_mul (hb _ hj _) (pow_le_pow_left₀ (norm_nonneg _) ht _)
    (by positivity) (by positivity)


theorem collar_open : IsOpen collar :=
  (isOpen_lt continuous_snd.abs (continuous_fst.add continuous_const)).inter
    (isOpen_lt continuous_fst continuous_const)

theorem mask :
    ∃ b : Plane → ℝ, ContDiff ℝ ∞ b ∧ (∀ r q, b (r,-q) = b (r,q)) ∧
      (∀ p : Plane, |p.2| ≤ p.1 → p.1 ≤ 1 → b p = 1) ∧
      (∀ p ∉ collar, b =ᶠ[𝓝 p] fun _ => 0) ∧
      (∀ p, JBound 8 1 200000 b p) := by
  obtain ⟨f,hf,hz,ho,hb⟩ := smooth_step 8
  let u : Plane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let v : Plane →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let P := (20000 : ℝ) • (u+v)
  let Q := (20000 : ℝ) • (u-v)
  let R := (-20000 : ℝ) • u
  let b (x : Plane) := f (P x + 0) * f (Q x + 0) * f (R x + 20000)
  have hp : ContDiff ℝ ∞ (fun x => f (P x + 0)) := hf.comp (P.contDiff.add contDiff_const)
  have hq : ContDiff ℝ ∞ (fun x => f (Q x + 0)) := hf.comp (Q.contDiff.add contDiff_const)
  have hr : ContDiff ℝ ∞ (fun x => f (R x + 20000)) := hf.comp (R.contDiff.add contDiff_const)
  have eq (p : Plane) : b p =
      f (20000 * (p.1 + p.2)) * f (20000 * (p.1 - p.2)) * f (-20000 * p.1 + 20000) := by
    simp [b,P,Q,R,u,v,mul_add]
  refine ⟨b,(hp.mul hq).mul hr,?_,?_,?_,?_⟩
  · intro r q
    rw [eq,eq]; simp [sub_eq_add_neg,mul_comm]
  · intro p h₁ h₂
    obtain ⟨h₃,h₄⟩ := abs_le.mp h₁
    rw [eq,ho _ (by linarith),ho _ (by linarith),ho _ (by linarith),one_mul,one_mul]
  · intro p h
    have hv : {y : Plane | |y.2| > y.1+9/20000 ∨ y.1 > 1+9/20000} ∈ 𝓝 p := by
      apply IsOpen.mem_nhds ((isOpen_lt (f := fun y : Plane => y.1 + 9/20000) (continuous_fst.add continuous_const)
        continuous_snd.abs).union (isOpen_lt (f := fun _ : Plane => (1:ℝ)+9/20000) continuous_const continuous_fst))
      change |p.2| > p.1+9/20000 ∨ p.1 > 1+9/20000
      change ¬ (|p.2| < p.1 + 1/2000 ∧ p.1 < 1 + 1/2000) at h
      by_contra! h'
      exact h ⟨by linarith [h'.1],by linarith [h'.2]⟩
    filter_upwards [hv] with y hy
    rw [eq]
    norm_num at hz
    rcases hy with h|h
    · rcases lt_abs.mp h with h|h
      · rw [show f (20000*(y.1-y.2)) = 0 from hz _ (by linarith),mul_zero,zero_mul]
      · rw [show f (20000*(y.1+y.2)) = 0 from hz _ (by linarith),zero_mul,zero_mul]
    · rw [show f (-20000*y.1+20000) = 0 from hz _ (by linarith),mul_zero]
  · intro p
    have hu : ‖u‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
      (norm_fst_le x).trans (one_mul _).ge
    have hv : ‖v‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
      (norm_snd_le x).trans (one_mul _).ge
    have hp' : ‖P‖ ≤ 40000 := by
      change ‖(20000 : ℝ) • (u+v)‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<20000)]
      linarith [norm_add_le u v]
    have hq' : ‖Q‖ ≤ 40000 := by
      change ‖(20000 : ℝ) • (u-v)‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<20000)]
      linarith [norm_sub_le u v]
    have hr' : ‖R‖ ≤ 20000 := by
      change ‖(-20000 : ℝ) • u‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<20000)]
      linarith
    have h := JBound.mul (hp.mul hq).contDiffAt hr.contDiffAt
      (JBound.mul hp.contDiffAt hq.contDiffAt (linear_step hf hb hp' 0 p)
        (linear_step hf hb hq' 0 p)) (linear_step hf hb hr' 20000 p)
    norm_num at h
    simpa [b] using h

end Submission.Lib.CliffordStripTrial
