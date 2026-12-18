import Submission.Obl.Clifford__stripRegularity.Differences

/-! Telescoping difference quotients and a priori Hessian estimates. -/
open Filter Set Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordElliptic
noncomputable section
namespace Submission.Obl.Clifford__stripRegularity

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {A : E → Symb E} {K C M B : ℝ} {u : E → ℝ} {f : E → F} {n : ℕ}

def quot (v : E) (f : E → F) (t : ℝ) (x : E) := t⁻¹ • diff (t • v) f x

theorem quot_lim (hf : Differentiable ℝ f) (v x : E) :
    Tendsto (fun t => quot v f t x) (𝓝[>] 0) (𝓝 (fderiv ℝ f x v)) := by
  simpa only [quot,diff,zero_add,zero_smul,add_zero] using (line hf x v 0).tendsto_slope_zero_right

omit [NormedSpace ℝ F] in
theorem triangle {x y z w : F} {a b c : ℝ} (h : ‖x-y‖ ≤ a)
    (h' : ‖y-z‖ ≤ b) (h'' : ‖z-w‖ ≤ c) : ‖x-w‖ ≤ a+b+c :=
  (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub _ y _).trans (add_le_add h h')) h'')

theorem half {v : E} {t : ℝ} (ht : 0 < t) (x : E) :
    ‖quot v f t x - quot v f (1/2*t) x‖ =
      t⁻¹ * ‖diff ((1/2*t) • v) (diff ((1/2*t) • v) f) x‖ := by
  rw [show quot v f t x - quot v f (1/2*t) x =
    t⁻¹ • diff ((1/2*t) • v) (diff ((1/2*t) • v) f) x by
      unfold quot diff
      rw [add_assoc,← add_smul,show 1/2*t+1/2*t=t by ring,
        show (1/2*t)⁻¹ = t⁻¹+t⁻¹ by field_simp; ring]
      module, norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]

def Approx (n : ℕ) (C : ℝ) (f : E → F) :=
  ∀ s ∈ Ioc (0:ℝ) 1, ∀ x v : E, ‖v‖ = 1 →
    ‖fderiv ℝ f x v - quot v f (s^n) x‖ ≤ C*s

def Mixed (n : ℕ) (B : ℝ) (f : E → F) :=
  ∀ s ∈ Ioc (0:ℝ) 1, ∀ h j : E, ‖h‖ ≤ s^n → ‖j‖ ≤ s^n →
    ∀ x, ‖diff j (diff h f) x‖ ≤ B*s^n*s

theorem dyadic (n : ℕ) (hn : 0 < n) :
    ∃ D : ℝ, 0 < D ∧ ∀ (f : E → F) (B : ℝ), Differentiable ℝ f →
      Mixed n B f → Approx n (D*B) f := by
  let c := (1/2:ℝ)^((n:ℝ)⁻¹)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hc'' : c^n = 1/2 := Real.rpow_inv_natCast_pow (by norm_num) hn.ne'
  let D := (1-c)⁻¹
  have hp : 0 < D := inv_pos.mpr (by linarith)
  refine ⟨D,hp,fun f B hf hb s hs x v hv => ?_⟩
  let a := fun k : ℕ => c^k * s
  have hr (k) : a k ∈ Ioc (0:ℝ) 1 :=
    ⟨mul_pos (pow_pos hc _) hs.1,(mul_le_of_le_one_left hs.1.le
      (pow_le_one₀ hc.le hc'.le)).trans hs.2⟩
  let Q := fun k => quot v f ((a k)^n) x
  have step (k : ℕ) : ‖Q k - Q (k+1)‖ ≤ B*a k := by
    have h := pow_pos (hr k).1 n
    have hv' : ‖(1/2*(a k)^n) • v‖ ≤ (a k)^n := by
      rw [norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)]
      linarith
    have he : a (k+1) = c * a k := by unfold a; rw [pow_succ]; ring
    unfold Q
    rw [he,mul_pow c (a k),hc'',half h,inv_mul_le_iff₀ h]
    exact (hb _ (hr k) _ _ hv' hv' x).trans (le_of_eq (by ring))
  have bound (k : ℕ) : ‖Q 0 - Q k‖ ≤ D*B*s-D*B*a k := by
    induction k with
    | zero => simp [a]
    | succ k ih =>
      refine (norm_sub_le_norm_sub_add_norm_sub _ (Q k) _).trans
        ((add_le_add ih (step k)).trans ?_)
      unfold D a
      rw [pow_succ]
      field_simp [show 0 < 1-c by linarith]
      exact le_of_eq (by ring)
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a] using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').mul_const s
  have hq : Tendsto Q atTop (𝓝 (fderiv ℝ f x v)) := (quot_lim hf v x).comp
    (tendsto_nhdsWithin_iff.mpr ⟨by simpa [zero_pow hn.ne'] using ha.pow n,
      Eventually.of_forall fun k => pow_pos (hr k).1 n⟩)
  have := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hq).norm
    (tendsto_const_nhds.sub (ha.const_mul (D*B))) (Eventually.of_forall bound)
  rw [norm_sub_rev] at this
  simpa [Q,a] using this

theorem holder (hb : Mixed n B f) (ha : Approx n C f) (hp : 0 ≤ B) (hc : 0 ≤ C) :
    Osc n (C+B+C) (fderiv ℝ f) := by
  intro s hs x y hxy
  have hs' := pow_pos hs.1 n
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg (by positivity) hs.1.le)
  intro v hv
  rw [_root_.sub_apply,add_mul,add_mul]
  refine triangle (ha _ hs x v hv) ?_ (by rw [norm_sub_rev]; exact ha _ hs y v hv)
  have h := hb s hs (s^n • v) (x-y)
    (by rw [norm_smul,hv,Real.norm_eq_abs,abs_of_pos hs',mul_one]) hxy y
  unfold quot
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ hs']
  unfold diff at *
  rw [add_sub_cancel] at h
  exact h.trans (le_of_eq (by ring))

theorem apriori (ha : Coeff A K) (hn : 0 < n) (hc : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u → HasCompactSupport u →
    Osc n C (op A u) → ∀ M, 1 ≤ M → (∀ x, ‖dd u x‖ ≤ M) →
    Approx (2*n+1) (D*M) (fderiv ℝ u) ∧ Osc (2*n+1) (D*M+D*M+D*M) (dd u) := by
  obtain ⟨d,hd,hd'⟩ := dyadic (E := E) (F := Dual E) (2*n+1) (by omega)
  let B := (2+K*(4*C+12*K))
  have hp := ha.pos
  have hb : 0 < B := by have : 0 < K := one_pos.trans_le hp; unfold B; positivity
  refine ⟨(d+1)*B,by positivity,fun u hu hk h M hM hm => ?_⟩
  have hm0 : 0 < M := by linarith
  have hmix : Mixed (2*n+1) (B*M) (fderiv ℝ u) :=
    fun _ hs _ _ h1 h2 => grad_bd ha hu hk hm h hn hM hc hs h1 h2
  have h1 : Approx (2*n+1) ((d+1)*B*M) (fderiv ℝ u) := by
    intro s hs x v hv
    exact (hd' _ _ (sd hu) hmix s hs x v hv).trans (mul_le_mul_of_nonneg_right
      (by nlinarith only [mul_pos hb hm0]) hs.1.le)
  refine ⟨h1,?_⟩
  intro s hs x y hxy
  exact (holder hmix h1 (by positivity) (by positivity) s hs x y hxy).trans
    (mul_le_mul_of_nonneg_right (by linarith only [mul_pos (mul_pos hd hb) hm0]) hs.1.le)

theorem small_step (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Ioc (0:ℝ) 1, D*s < ε := by
  have h : Tendsto (fun s : ℝ => D*s) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul D)
  exact ((show ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioc (0:ℝ) 1 from Ioc_mem_nhdsGT zero_lt_one).and (h.eventually (gt_mem_nhds hε))).exists

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem max_point (hf : Continuous f) (hk : HasCompactSupport f) : ∃ x, ∀ y, ‖f y‖ ≤ ‖f x‖ := by
  obtain ⟨w,⟨x,rfl⟩,hw⟩ := (hk.isCompact_range hf).exists_isMaxOn (range_nonempty f) continuous_norm.continuousOn
  exact ⟨x,fun y => hw (mem_range_self y)⟩

theorem apriori' (ha : Coeff A K) (hn : 0 < n) (hc : 0 ≤ C) (hb : 0 ≤ B) :
    ∃ L : ℝ, 0 < L ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u → HasCompactSupport u →
    Osc n C (op A u) → (∀ x, ‖fderiv ℝ u x‖ ≤ B) →
    Approx (2*n+1) L (fderiv ℝ u) ∧ Osc (2*n+1) (L+L+L) (dd u) := by
  obtain ⟨D,hD,h⟩ := apriori ha hn hc
  obtain ⟨s,hs,hs'⟩ := small_step D (by norm_num : (0:ℝ) < 1/2)
  let t := s^(2*n+1)
  have ht : 0 < t := pow_pos hs.1 _
  let M := 1+2*(t⁻¹*(B+B))
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  refine ⟨D*M,mul_pos hD (one_pos.trans_le hM),fun u hu hk ho hB =>
    h _ hu hk ho M hM ?_⟩
  have hdc : Continuous (dd u) := (hu.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have hdk : HasCompactSupport (dd u) := (hk.fderiv ℝ).fderiv ℝ
  have hh := max_point (F := Hess E) (f := dd u) hdc hdk
  let x := hh.choose
  have hw' (y : E) : ‖dd u y‖ ≤ ‖dd u x‖ := hh.choose_spec y
  suffices ‖dd u x‖ ≤ M from fun y => (hw' y).trans this
  by_contra! hx
  have h1 := h _ hu hk ho _ (hM.trans hx.le) hw'
  have h2 : ‖dd u x‖ ≤ D*‖dd u x‖*s + t⁻¹*(B+B) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by have := hs.1; positivity)
    intro v hv
    refine (norm_le_norm_sub_add (dd u x v) (quot v (fderiv ℝ u) t x)).trans
      (add_le_add (h1.1 s hs x v hv) ?_)
    unfold quot
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (diff_bd hB _ _) (by positivity)
  unfold M at hx
  linarith only [hx,h2,mul_le_mul_of_nonneg_right hs'.le (norm_nonneg (dd u x))]

theorem conv [CompleteSpace F] {f : ℕ → E → F} {g : E → F}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hl : TendstoUniformly f g atTop)
    (hc : ∀ i, Approx n C (f i)) :
    ContDiff ℝ 1 g := by
  let d := fun i => fderiv ℝ (f i)
  have hcau : UniformCauchySeqOn d atTop univ := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨s,hs,hs'⟩ := small_step C (show 0 < ε/8 by positivity)
    have ht := pow_pos hs.1 n
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp
      (tendstoUniformlyOn_univ.mpr hl).uniformCauchySeqOn
        (ε*s^n/8) (by positivity)
    refine ⟨N,fun i hi j hj x _ => ?_⟩
    have hh (z) : ‖f i z - f j z‖ ≤ ε*s^n/8 := by
      simpa [dist_eq_norm] using (hN i hi j hj z (mem_univ _)).le
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ (show ε/2 < ε by linarith)
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    rw [_root_.sub_apply]
    refine (triangle (hc i s hs x v hv) (z := quot v (f j) (s^n) x) (b := ε/4) (c := C*s) ?_
      (by rw [norm_sub_rev]; exact hc j s hs x v hv)).trans (by linarith)
    unfold quot diff
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ ht,
      sub_sub_sub_comm]
    exact (norm_sub_le_of_le (hh _) (hh _)).trans (le_of_eq (by ring))
  choose D hD using fun x => cauchySeq_tendsto_of_complete (hcau.cauchySeq (mem_univ x))
  have hd := tendstoUniformlyOn_univ.mp
    (hcau.tendstoUniformlyOn_of_tendsto (f := D) fun x _ => hD x)
  have he := hasFDerivAt_of_tendstoUniformly hd
    (fun i x => ((hf i).differentiable one_ne_zero x).hasFDerivAt) hl.tendsto_at
  have hc' : Continuous D := hd.continuous
    (Eventually.frequently (Eventually.of_forall fun i => (hf i).continuous_fderiv one_ne_zero))
  exact contDiff_one_iff_fderiv.mpr ⟨fun x => (he x).differentiableAt,
    by rwa [funext fun x => (he x).fderiv]⟩

end Submission.Obl.Clifford__stripRegularity
