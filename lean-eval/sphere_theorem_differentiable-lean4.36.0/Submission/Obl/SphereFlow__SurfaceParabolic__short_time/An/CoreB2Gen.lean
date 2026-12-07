import Mathlib

/-!
# Generic lemmas for `CoreB2`

* `smooth_limit`: a pointwise limit of smooth functions on an open set, whose derivatives of every
  order converge uniformly, is smooth, with the limits as derivatives;
* the scales `εs n = 1/(n+1)` and Cauchy sequences with the explicit rate
  `ρ n p = (εs n + εs p)^{1/4}`;
* a Lipschitz bound for `exp` on half-lines.
-/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

namespace CoreB2

section SmoothLimit

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A pointwise limit of smooth functions on an open set, whose derivatives of every order
converge uniformly, is smooth, and its derivatives are the limits of the derivatives. -/
theorem smooth_limit {s : Set E} (hs : IsOpen s) {f : ℕ → E → F} {g : E → F}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) s) (G : E → FormalMultilinearSeries ℝ E F)
    (hG : ∀ m : ℕ, TendstoUniformlyOn (fun n x => iteratedFDeriv ℝ m (f n) x) (fun x => G x m)
      atTop s)
    (hg : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    ContDiffOn ℝ ∞ g s ∧ ∀ m : ℕ, ∀ x ∈ s, iteratedFDeriv ℝ m g x = G x m := by
  have hT : HasFTaylorSeriesUpToOn ∞ g G s := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have h1 := (hG 0).tendsto_at hx
      have hc : Continuous
          (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) F => L.curry0) := by
        simp only [ContinuousMultilinearMap.curry0_apply]
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) F 0).continuous
      have h2 := (hc.tendsto _).comp h1
      have h3 : ((fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) F => L.curry0) ∘
          fun n => iteratedFDeriv ℝ 0 (f n) x) = fun n => f n x := by
        funext n
        simp [ContinuousMultilinearMap.curry0_apply]
      rw [h3] at h2
      exact tendsto_nhds_unique h2 (hg x hx)
    · intro m _ x hx
      have hcl : Isometry (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F) :=
        LinearIsometryEquiv.isometry _
      refine (hasFDerivAt_of_tendstoUniformlyOn (l := atTop) hs
        (f := fun n => iteratedFDeriv ℝ m (f n))
        (f' := fun n y => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
          (iteratedFDeriv ℝ (m + 1) (f n) y))
        (g' := fun y => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
          (G y (m + 1))) ?_ ?_ ?_ hx).hasFDerivWithinAt
      · exact hcl.uniformContinuous.comp_tendstoUniformlyOn (hG (m + 1))
      · intro n y hy
        have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m (f n)) y :=
          ((hf n).contDiffAt (hs.mem_nhds hy)).differentiableAt_iteratedFDeriv
            (by exact_mod_cast WithTop.coe_lt_top _)
        have := hd.hasFDerivAt
        rw [fderiv_iteratedFDeriv] at this
        exact this
      · intro y hy
        exact (hG m).tendsto_at hy
    · intro m _
      refine (hG m).continuousOn (Frequently.of_forall fun n => ?_)
      have := (hf n).continuousOn_iteratedFDerivWithin (m := m)
        (by exact_mod_cast le_top) hs.uniqueDiffOn
      exact this.congr (fun x hx => (iteratedFDerivWithin_of_isOpen m hs hx).symm)
  refine ⟨hT.contDiffOn, fun m x hx => ?_⟩
  rw [hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast le_top) hs.uniqueDiffOn hx]
  exact (iteratedFDerivWithin_of_isOpen m hs hx).symm

end SmoothLimit

section Rate

/-- The scales. -/
noncomputable def εs (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma εs_pos (n : ℕ) : 0 < εs n := by unfold εs; positivity

lemma εs_le_one (n : ℕ) : εs n ≤ 1 := by
  unfold εs
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma εs_mem (n : ℕ) : εs n ∈ Ioc (0 : ℝ) 1 := ⟨εs_pos n, εs_le_one n⟩

lemma εs_anti {n p : ℕ} (h : n ≤ p) : εs p ≤ εs n := by
  unfold εs
  apply one_div_le_one_div_of_le (by positivity)
  have : (n : ℝ) ≤ p := by exact_mod_cast h
  linarith

lemma tendsto_εs : Tendsto εs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma tendsto_εs_within : Tendsto εs atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_εs, Eventually.of_forall fun n => εs_pos n⟩

/-- The rate of the Cauchy estimates. -/
noncomputable def ρ (n p : ℕ) : ℝ := Real.sqrt (Real.sqrt (εs n + εs p))

lemma ρ_nonneg (n p : ℕ) : 0 ≤ ρ n p := Real.sqrt_nonneg _

lemma tendsto_sqrt_sqrt {u : ℕ → ℝ} {a : ℝ} (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun n => Real.sqrt (Real.sqrt (u n))) atTop (𝓝 (Real.sqrt (Real.sqrt a))) :=
  (Real.continuous_sqrt.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp hu)

lemma ρ_le {N n p : ℕ} (hn : N ≤ n) (hp : N ≤ p) : ρ n p ≤ Real.sqrt (Real.sqrt (2 * εs N)) := by
  unfold ρ
  gcongr
  linarith [εs_anti hn, εs_anti hp]

variable {α E : Type*} [NormedAddCommGroup E]

lemma uniformCauchySeqOn_of_rate {F : ℕ → α → E} {s : Set α} {c : ℝ}
    (h : ∀ n p, ∀ x ∈ s, ‖F n x - F p x‖ ≤ c * ρ n p) : UniformCauchySeqOn F atTop s := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro η hη
  have ht : Tendsto (fun N => |c| * Real.sqrt (Real.sqrt (2 * εs N))) atTop (𝓝 0) := by
    have := tendsto_sqrt_sqrt (tendsto_εs.const_mul 2)
    simp only [mul_zero, Real.sqrt_zero] at this
    simpa using this.const_mul |c|
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hη)).exists_forall_of_atTop
  refine ⟨N, fun m hm n hn x hx => ?_⟩
  rw [dist_eq_norm]
  calc ‖F m x - F n x‖ ≤ c * ρ m n := h m n x hx
    _ ≤ |c| * ρ m n := mul_le_mul_of_nonneg_right (le_abs_self c) (ρ_nonneg m n)
    _ ≤ |c| * Real.sqrt (Real.sqrt (2 * εs N)) := by gcongr; exact ρ_le hm hn
    _ < η := hN N le_rfl

lemma tendstoUniformlyOn_of_rate [NormedSpace ℝ E] [CompleteSpace E] {F : ℕ → α → E}
    {s : Set α} {c : ℝ}
    (h : ∀ n p, ∀ x ∈ s, ‖F n x - F p x‖ ≤ c * ρ n p) :
    TendstoUniformlyOn F (fun x => limUnder atTop (fun n => F n x)) atTop s ∧
    (∀ x ∈ s, Tendsto (fun n => F n x) atTop (𝓝 (limUnder atTop (fun n => F n x)))) ∧
    (∀ n, ∀ x ∈ s, ‖F n x - limUnder atTop (fun n => F n x)‖ ≤ c * Real.sqrt (Real.sqrt (εs n))) := by
  have hU := uniformCauchySeqOn_of_rate h
  have hpt : ∀ x ∈ s, Tendsto (fun n => F n x) atTop (𝓝 (limUnder atTop (fun n => F n x))) :=
    fun x hx => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hU.cauchySeq hx))
  refine ⟨hU.tendstoUniformlyOn_of_tendsto hpt, hpt, fun n x hx => ?_⟩
  have h1 : Tendsto (fun p => ‖F n x - F p x‖) atTop
      (𝓝 ‖F n x - limUnder atTop (fun n => F n x)‖) :=
    ((hpt x hx).const_sub (F n x)).norm
  have h2 : Tendsto (fun p => c * ρ n p) atTop (𝓝 (c * Real.sqrt (Real.sqrt (εs n)))) := by
    have := tendsto_sqrt_sqrt (tendsto_εs.const_add (εs n))
    simp only [add_zero] at this
    exact this.const_mul c
  exact le_of_tendsto_of_tendsto' h1 h2 (fun p => h n p x hx)

end Rate

section Exp

lemma abs_exp_sub_exp_le {a b R : ℝ} (ha : a ≤ R) (hb : b ≤ R) :
    |Real.exp a - Real.exp b| ≤ Real.exp R * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp b * (a - b + 1) ≤ Real.exp a := by
    have := Real.add_one_le_exp (a - b)
    calc Real.exp b * (a - b + 1) ≤ Real.exp b * Real.exp (a - b) := by gcongr
      _ = Real.exp a := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have h3 : Real.exp b ≤ Real.exp R := Real.exp_le_exp.mpr hb
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  nlinarith [Real.exp_pos b]

end Exp

end CoreB2

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
