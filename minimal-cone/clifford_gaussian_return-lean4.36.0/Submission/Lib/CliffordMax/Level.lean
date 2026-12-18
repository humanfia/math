import Submission.Lib.CliffordMax.Contact

/-! # Controlling a probe by its trace on the exact zero set -/

open CliffordGaussianReturn hiding disk
open Submission.Lib.CliffordProfile Filter Set
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordJets
open Submission.Lib.CliffordPolynomial
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordMax

variable {n : ℕ} {P T : X → ℝ} {y : X}

theorem compact_disk : IsCompact disk := by
  apply (isCompact_closedBall (0 : X) 1).of_isClosed_subset
  · exact isClosed_le (by delta dot; fun_prop) continuous_const
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_sq_le x, show dot x x ≤ 1 from hx]

theorem zero_disk : (0 : X) ∈ disk := by
  change dot (0 : X) 0 ≤ 1
  simp [dot_def]

theorem signed_zero (h : SignedPoly n P) : P 0 = 0 := by
  have hz := h.2.2 0
  rw [show swap 0 = 0 by delta swap; ext i; fin_cases i <;> simp] at hz
  linarith

theorem norm_mem {q : Point} (hp : 0 < dot q.1 q.1 + q.2) (hs : 0 ≤ q.2) :
    normalize q ∈ disk := by
  change dot ((radius q)⁻¹ • q.1) ((radius q)⁻¹ • q.1) ≤ 1
  rw [dot_left, dot_right, ← mul_assoc, ← sq, inv_pow]
  delta radius
  rw [Real.sq_sqrt hp.le,
    inv_mul_le_iff₀ hp, mul_one]
  exact le_add_of_nonneg_right hs

theorem probe_value (h : Probe n T) (hy : y ∈ disk) : |T y| ≤ 1 := by
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
  exact h.2 0 (by decide) _ hy

theorem probe_deriv (h : Probe n T) (hy : y ∈ disk) : ‖fderiv ℝ T y‖ ≤ 1 := by
  rw [← norm_iteratedFDeriv_one]
  exact h.2 1 (by decide) _ hy

/-- The probe bound used in the normal direction is independent of degree. -/
theorem bound_probe :
    ∃ L : ℝ, 0 < L ∧ ∀ y ∈ disk, ∀ v : X,
      |dir (v,0) radius (embed y)| ≤ L * ‖v‖ ∧
      ∀ n T, Probe n T → |dir (v,0) (lift T) (embed y)| ≤ L * ‖v‖ := by
  obtain ⟨R,hR⟩ := compact_disk.exists_bound_of_continuousOn
    (f := fderiv ℝ radius ∘ embed) (fun y _ =>
      ((deriv_smooth (radius_smooth (pos_embed y))).continuousAt.comp cont_embed.continuousAt
        ).continuousWithinAt)
  obtain ⟨S,hS⟩ := compact_disk.exists_bound_of_continuousOn
    (f := fderiv ℝ normalize ∘ embed) (fun y _ =>
      ((deriv_smooth (normalize_smooth (pos_embed y))).continuousAt.comp cont_embed.continuousAt
        ).continuousWithinAt)
  have hr := (norm_nonneg _).trans (hR 0 zero_disk)
  have hs := (norm_nonneg _).trans (hS 0 zero_disk)
  refine ⟨R+S+1, by positivity, fun y hy v => ?_⟩
  have h₁ : |dir (v,0) radius (embed y)| ≤ R * ‖v‖ := by
    simpa [dir] using ((fderiv ℝ radius (embed y)).le_opNorm (v,(0 : ℝ))).trans
      (mul_le_mul_of_nonneg_right (hR y hy) (norm_nonneg _))
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)), ?_⟩
  intro m U h
  have h₂ : ‖fderiv ℝ normalize (embed y) (v,0)‖ ≤ S * ‖v‖ := by
    simpa using ((fderiv ℝ normalize (embed y)).le_opNorm (v,(0 : ℝ))).trans
      (mul_le_mul_of_nonneg_right (hS y hy) (norm_nonneg _))
  have ht := (signed_smooth h.1).differentiable (by simp)
  have hd := ((radius_smooth (pos_embed y)).differentiableAt (by simp)).hasFDerivAt.fun_mul
    ((ht _).hasFDerivAt.comp (embed y)
      ((normalize_smooth (pos_embed y)).differentiableAt (by simp)).hasFDerivAt)
  change |fderiv ℝ (fun q => radius q * (U ∘ normalize) q) (embed y) (v,0)| ≤ _
  rw [hd.fderiv]
  simp only [Function.comp_apply, radius_embed, normalize_embed, one_smul,
    add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h₃ := ((fderiv ℝ U y).le_opNorm (fderiv ℝ normalize (embed y) (v,0))).trans
    (mul_le_mul (probe_deriv h hy) h₂ (norm_nonneg _) zero_le_one)
  rw [Real.norm_eq_abs, one_mul] at h₃
  have h₄ := mul_le_mul (probe_value h hy) h₁ (abs_nonneg _) zero_le_one
  rw [one_mul,dir] at h₄
  linarith [norm_nonneg v]


private theorem abs_deriv {f : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivAt f a 0) (hn : f 0 ≠ 0) :
    ∃ b, HasDerivAt (fun t => |f t|) b 0 ∧ |b| = |a| := by
  rcases hn.lt_or_gt with h | h
  · exact ⟨-a, hf.neg.congr_of_eventuallyEq
      ((hf.continuousAt.eventually (gt_mem_nhds h)).mono fun _ h' => abs_of_neg h'), abs_neg a⟩
  · exact ⟨a, hf.congr_of_eventuallyEq
      ((hf.continuousAt.eventually (lt_mem_nhds h)).mono fun _ h' => abs_of_pos h'), rfl⟩

theorem penalty_grad (hp : SignedPoly n P) (ht : Probe n T) (hy : y ∈ disk)
    {K m : ℝ} (hk : 0 < K) (hm : 0 < m) (he : |T y| - K * |P y| = m)
    (hmax : ∀ z ∈ disk, |T z| - K * |P z| ≤ m) (hn : P y ≠ 0) (v : X) :
    K * |dir (v,0) (lift P) (embed y)| ≤
      |dir (v,0) (lift T) (embed y)| + m * |dir (v,0) radius (embed y)| := by
  let γ : ℝ → Point := fun t => embed y + t • (v,(0 : ℝ))
  have hγ : γ 0 = embed y := by simp [γ]
  have dγ : HasDerivAt γ (v,0) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const
      (v,(0 : ℝ))).const_add (embed y)
  have hd (F : Profile) (hf : ContDiffAt ℝ ∞ F (embed y)) :
      HasDerivAt (F ∘ γ) (dir (v,0) F (embed y)) 0 := by
    have hd' : DifferentiableAt ℝ F (γ 0) := by rw [hγ]; exact hf.differentiableAt (by simp)
    simpa only [hγ,dir] using hd'.hasFDerivAt.comp_hasDerivAt 0 dγ
  have ht' : T y ≠ 0 := by
    intro h
    rw [h, abs_zero] at he
    linarith [mul_nonneg hk.le (abs_nonneg (P y))]
  obtain ⟨a,ha,ha'⟩ := abs_deriv (hd _ (lift_near (signed_smooth hp) y).self_of_nhds)
    (by rwa [Function.comp_apply,hγ,lift_embed])
  obtain ⟨b,hb,hb'⟩ := abs_deriv (hd _ (lift_near (signed_smooth ht.1) y).self_of_nhds)
    (by rwa [Function.comp_apply,hγ,lift_embed])
  have hu : IsLocalMax (fun t => |(lift T ∘ γ) t| - K * |(lift P ∘ γ) t| -
      m * (radius ∘ γ) t) 0 := by
    have hc : ContinuousAt (fun t => dot (γ t).1 (γ t).1 + (γ t).2) 0 := by
      have h := dγ.continuousAt
      delta dot; fun_prop
    have hg : 0 < dot (γ 0).1 (γ 0).1 + (γ 0).2 := by rw [hγ]; exact pos_embed _
    filter_upwards [hc.eventually (lt_mem_nhds hg)] with t h
    simp only [Function.comp_apply,hγ,lift_embed,radius_embed,he,mul_one,sub_self]
    have hpos : 0 < radius (γ t) := Real.sqrt_pos.mpr h
    have hs : 0 ≤ (γ t).2 := by
      change 0 ≤ 1 - dot y y + t * 0
      rw [mul_zero, add_zero]
      exact sub_nonneg.mpr hy
    change |radius (γ t) * T (normalize (γ t))| - K * |radius (γ t) * P (normalize (γ t))| -
      m * radius (γ t) ≤ 0
    rw [abs_mul,abs_mul,abs_of_pos hpos]
    linarith only [mul_le_mul_of_nonneg_left (hmax _ (norm_mem h hs)) hpos.le]
  have h := hu.hasDerivAt_eq_zero ((hb.fun_sub (ha.const_mul K)).fun_sub
    ((hd radius (radius_smooth (pos_embed _))).const_mul m))
  have e : K*a = b - m * dir (v,0) radius (embed y) := by linarith only [h]
  rw [← ha', ← hb', ← abs_of_pos hk, ← abs_mul, e]
  simpa only [abs_mul,abs_of_pos hm] using abs_sub b (m * dir (v,0) radius (embed y))


/-- The same penalty works for all degrees and all signed polynomials with
the given gradient margin. No bound on their Hessians is required. -/
theorem level_control {δ C : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} {P T : X → ℝ}, SignedPoly n P → Probe n T →
      (∀ u ∈ disk, δ ≤ Q (lift P) (embed u) + C * |P u|) →
      ∀ y ∈ disk, ∃ z ∈ disk, P z = 0 ∧ |T y| ≤ K * |P y| + |T z| := by
  obtain ⟨L,hL,hl⟩ := bound_probe
  have hd : 0 < δ / 2 := by positivity
  have hr : 0 < Real.sqrt (δ/2) := Real.sqrt_pos.mpr hd
  obtain ⟨K,hk⟩ := exists_gt (max (C / (δ/2)) (2*L / Real.sqrt (δ/2)))
  obtain ⟨hk₁,hk₂⟩ := max_lt_iff.mp hk
  have hK := (div_pos (show 0 < 2*L by positivity) hr).trans hk₂
  refine ⟨K,hK,?_⟩
  intro n P T hp ht hQ u hu
  let f (x : X) := |T x| - K * |P x|
  have hc : Continuous f := (signed_smooth ht.1).continuous.abs.sub
    (continuous_const.mul (signed_smooth hp).continuous.abs)
  obtain ⟨y,hy,hm⟩ := compact_disk.exists_isMaxOn ⟨u,hu⟩ hc.continuousOn
  rcases le_or_gt (f y) 0 with h | h
  · exact ⟨0,zero_disk,signed_zero hp,by
      have h₁ : |T u| - K * |P u| ≤ 0 := (hm hu).trans h
      linarith [abs_nonneg (T 0)]⟩
  have he : |T y| - K * |P y| = f y := rfl
  have hm₁ : f y ≤ 1 := by
    linarith only [he,probe_value ht hy, mul_nonneg hK.le (abs_nonneg (P y))]
  refine ⟨y,hy,?_,by
    have h₁ : |T u| - K * |P u| ≤ f y := hm hu
    linarith only [h₁,he,mul_nonneg hK.le (abs_nonneg (P y))]⟩
  by_contra hn
  let g := gx (lift P) (embed y)
  have hq : δ / 2 ≤ dot g g := by
    have h₁ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hd).mp hk₁).le (abs_nonneg (P y))
    have h₂ : K * |P y| ≤ 1 := by linarith only [he,h,probe_value ht hy]
    have h₃ : δ ≤ dot g g + C * |P y| := hQ y hy
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_right h₂ hd.le]
  have hb := penalty_grad hp ht hy hK h he (fun _ hx => hm hx) hn g
  have heq : dir (g,0) (lift P) (embed y) = dot g g := fderiv_dot _ _ _
  rw [heq, abs_of_nonneg (dot_nonneg _)] at hb
  have h₃ : K * dot g g ≤ 2 * L * ‖g‖ := by
    obtain ⟨h₁,h₂⟩ := hl y hy g
    linarith only [hb,h₂ n T ht,mul_le_mul hm₁ h₁ (abs_nonneg _) zero_le_one]
  have hdg := hd.trans_le hq
  have hn' : ‖g‖ ≤ Real.sqrt (dot g g) := by
    rw [← Real.sqrt_sq (norm_nonneg g)]
    exact Real.sqrt_le_sqrt (norm_sq_le _)
  have h₄ := (div_lt_iff₀ hr).mp hk₂
  have h₅ := mul_lt_mul_of_pos_right
    (h₄.trans_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) hK.le))
    (Real.sqrt_pos.mpr hdg)
  rw [mul_assoc K, Real.mul_self_sqrt hdg.le] at h₅
  exact h₅.not_ge (h₃.trans (mul_le_mul_of_nonneg_left hn' (by positivity)))

end Submission.Lib.CliffordMax
