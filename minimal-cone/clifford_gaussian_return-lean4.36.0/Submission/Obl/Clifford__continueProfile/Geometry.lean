import Submission.Obl.Clifford__continueProfile.Smooth

-- Adapted from x0007 on o002, 7016b46, Submission/Lib/CliffordContinuation/Geometry.lean.
/-! # Stability of admissibility and transversality on the whole weighted section

We use signed radial coordinates (r d, 1 − r²) with ‖d‖ = 1. At r = 0 a
nonzero radial derivative excludes nearby zeros with nonzero r by the
implicit function theorem. In all other directions the limiting angular
derivative is nonzero.
-/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__continueProfile
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn Submission.Lib.CliffordGauge

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {A : B → Profile} {b : B} {H : Profile}

theorem variation_admissible (h : Admissible H) : Variation H :=
  ⟨h.smooth,h.homog,h.blocks,h.odd⟩

theorem variation_add_smul {V : Profile} (h : Variation H) (v : Variation V) (e : ℝ) :
    Variation (H + e • V) := by
  refine ⟨h.1.add (contDiffOn_const.smul v.1),?_,?_,?_⟩
  · intro x s hs a ha
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h.2.1 x s hs a ha, v.2.1 x s hs a ha]
    ring
  · intro x y s hs hxy
    simp only [Pi.add_apply, Pi.smul_apply,h.2.2.1 x y s hs hxy,v.2.2.1 x y s hs hxy]
  · intro x s hs
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,h.2.2.2 x s hs,v.2.2.2 x s hs]
    ring

theorem center (h : Variation H) : H (0,1) = 0 := by
  have sz : swap 0 = 0 := by delta swap; ext i; fin_cases i <;> simp
  have hh := h.2.2.2 0 1 zero_le_one
  rw [sz] at hh
  exact neg_eq_self.mp hh.symm

def polar (d : X) (r : ℝ) : Point := (r • d,1-r^2)

def Good (U : Profile) (d : X) (r : ℝ) : Prop :=
  U (polar d r) = 0 →
    ∃ v : X, (r = 0 ∨ dot d v = 0) ∧ fderiv ℝ U (polar d r) (v,0) ≠ 0

omit [CompleteSpace B] in
theorem tangent_stable {d : X} {r : ℝ} (ha : Smooth A) (hd : d ≠ 0)
    (hp : polar d r ≠ 0) {v : X} (hv : dot d v = 0)
    (hn : fderiv ℝ (A b) (polar d r) (v,0) ≠ 0) :
    ∀ᶠ z in 𝓝 (b,d,r), Good (A z.1) z.2.1 z.2.2 := by
  let proj (y : X) := v + (-(dot y v) / dot y y) • y
  have hdd : dot d d ≠ 0 := mt (dot_eq_zero d).mp hd
  have hproj : proj d = v := by simp [proj,hv]
  have cp : ContDiffAt ℝ ∞ proj d := by
    unfold proj
    have h₁ : ContDiffAt ℝ ∞ (fun y => dot y v) d := by delta dot; fun_prop
    have h₂ : ContDiffAt ℝ ∞ (fun y => dot y y) d := by delta dot; fun_prop
    exact contDiffAt_const.add ((h₁.neg.div h₂ hdd).smul contDiffAt_id)
  have hda := ha.reparam (f := @Prod.fst B (X × ℝ)) contDiff_fst
  let p (z : B × X × ℝ) := polar z.2.1 z.2.2
  have c : ContDiffAt ℝ ∞ p (b,d,r) := by unfold p; delta polar; fun_prop
  have c' := ContDiffAt.fderiv (f := fun z : B × X × ℝ => A z.1)
    (hda (b,d,r) _ hp) c (by simp)
  have cv := cp.comp (f := fun z : B × X × ℝ => z.2.1) (b,d,r) (by fun_prop)
  have dn := (c'.clm_apply (cv.prodMk (contDiffAt_const (c := (0:ℝ))))).continuousAt
  have ht : fderiv ℝ (A b) (p (b,d,r)) (proj d,0) ≠ 0 := by rw [hproj]; exact hn
  have dy : ContinuousAt (fun z : B × X × ℝ => z.2.1) (b,d,r) := by fun_prop
  filter_upwards [dn.eventually_ne ht,dy.eventually_ne hd] with z hz hne _
  refine ⟨proj z.2.1,Or.inr ?_,hz⟩
  have h₀ : dot z.2.1 z.2.1 ≠ 0 := mt (dot_eq_zero _).mp hne
  unfold proj
  rw [dot_add_right,dot_right,div_mul_cancel₀ _ h₀,add_neg_cancel]

theorem radial_stable {d : X} (ha : Smooth A) (hb : Variation (A b))
    (hn : fderiv ℝ (A b) (0,1) (d,0) ≠ 0) :
    ∀ᶠ z in 𝓝 (b,d,(0:ℝ)), Variation (A z.1) → Good (A z.1) z.2.1 z.2.2 := by
  let F (z : (B × X) × ℝ) := A z.1.1 (polar z.1.2 z.2)
  have hp : polar d 0 ≠ 0 := by simp [polar,Prod.mk_eq_zero]
  have cp : ContDiffAt ℝ ∞ F ((b,d),0) :=
    ha.eval (b := ((b,d),(0:ℝ))) (f := fun z => z.1.1) (q := fun z => polar z.1.2 z.2)
      (by fun_prop) (by delta polar; fun_prop) hp
  have h0 : polar d 0 = (0,1) := by simp [polar]
  have dr : HasDerivAt (polar d) (d,0) 0 := by
    have d₁ := hasDerivAt_id' (0:ℝ)
    change HasDerivAt (fun r : ℝ => (r • d,1-r^2)) (d,0) 0
    simpa [pow_two] using (d₁.smul_const d).prodMk ((d₁.fun_mul d₁).const_sub 1)
  have dd := ((ha.at_point b hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dr
  have der : deriv (fun s => F ((b,d),s)) 0 ≠ 0 := by
    change deriv (A b ∘ polar d) 0 ≠ 0
    rw [dd.deriv,h0]
    exact hn
  obtain ⟨g,_,_,_,he⟩ := implicit_scalar cp der
  have hf : F ((b,d),0) = 0 := by unfold F; simp only [h0,center hb]
  have t₁ : Tendsto (fun z : B × X × ℝ => ((z.1,z.2.1),z.2.2))
      (𝓝 (b,d,0)) (𝓝 ((b,d),0)) := by exact (show ContinuousAt _ (b,d,(0:ℝ)) from by fun_prop)
  have t₂ : Tendsto (fun z : B × X × ℝ => ((z.1,z.2.1),(0:ℝ)))
      (𝓝 (b,d,0)) (𝓝 ((b,d),0)) := by exact (show ContinuousAt _ (b,d,(0:ℝ)) from by fun_prop)
  have df := ContDiffAt.fderiv (f := A) (ha b (0,1) (by simp [Prod.mk_eq_zero]))
    (contDiffAt_const (c := ((0,1) : Point))) (m := ∞) (by simp)
  have ev := (df.clm_apply (contDiffAt_const (c := (d,(0:ℝ))))).continuousAt.eventually_ne hn
  filter_upwards [t₁.eventually he, t₂.eventually he,ev.prod_inl_nhds (d,(0:ℝ))]
    with z hz hz' hd hv hzero
  have h₁ := hz.mp (hzero.trans hf.symm)
  have h₂ := hz'.mp (show F ((z.1,z.2.1),0) = F ((b,d),0) by
    rw [hf]; simpa [F,polar] using center hv)
  have hr : z.2.2 = 0 := h₁.symm.trans h₂
  refine ⟨d,Or.inl hr,?_⟩
  rw [hr]
  simpa [polar] using hd


theorem polar_good (ha : Smooth A) (hb : Admissible (A b)) (ht : Transverse (A b)) :
    ∀ᶠ a in 𝓝 b, Variation (A a) → ∀ d ∈ Metric.sphere (0:X) 1,
      ∀ r ∈ Icc (0:ℝ) 1, Good (A a) d r := by
  suffices ∀ᶠ a in 𝓝 b, ∀ z ∈ Metric.sphere (0:X) 1 ×ˢ Icc (0:ℝ) 1,
      Variation (A a) → Good (A a) z.1 z.2 by
    filter_upwards [this] with a he hv d hd r hr
    exact he (d,r) ⟨hd,hr⟩ hv
  apply uniform ((isCompact_sphere _ _).prod isCompact_Icc)
  rintro ⟨d,r⟩ ⟨hd,hr⟩
  rw [Metric.mem_sphere, dist_zero_right] at hd
  have hd' : d ≠ 0 := norm_ne_zero_iff.mp (hd ▸ one_ne_zero)
  change r ∈ Icc (0:ℝ) 1 at hr
  have hs : 0 ≤ 1-r^2 := sub_nonneg.mpr (pow_le_one₀ hr.1 hr.2)
  have hp : polar d r ≠ 0 := by
    by_cases h : r = 0
    · simp [polar,h,Prod.mk_eq_zero]
    · exact fun e => (smul_ne_zero h hd') (congrArg Prod.fst e)
  by_cases hz : A b (polar d r) = 0
  · by_cases hr' : r = 0
    · subst r
      by_cases hv : fderiv ℝ (A b) (0,1) (d,0) = 0
      · have he : polar d 0 = (0,1) := by simp [polar]
        rw [he] at hz
        have h₁ := hb.regular _ zero_le_one (he ▸ hp) hz
        rw [fderiv_dot] at hv
        have h₂ : fderiv ℝ (A b) (polar d 0) (gx (A b) (0,1),0) ≠ 0 := by
          rw [he,fderiv_dot]
          exact h₁.ne'
        exact (tangent_stable ha hd' hp hv h₂).mono fun _ h _ => h
      · exact radial_stable ha (variation_admissible hb) hv
    · obtain ⟨v,hv,hn⟩ := ht (r • d) _ hs (smul_ne_zero hr' hd') hz
      rw [dot_left] at hv
      exact (tangent_stable ha hd' hp (eq_zero_of_ne_zero_of_mul_left_eq_zero hr' hv) hn).mono
        fun _ h _ => h
  · have c := ha.eval (b := (b,d,r)) (f := Prod.fst)
      (q := fun z => polar z.2.1 z.2.2) contDiffAt_fst (by delta polar; fun_prop) hp
    filter_upwards [c.continuousAt.eventually_ne hz] with z he _ h
    exact (he h).elim

theorem scale_gradient (hv : Variation H) {x : X} {s a : ℝ} (hs : 0 ≤ s)
    (hp : (x,s) ≠ (0 : Point)) (ha : 0 < a) (hq : (a • x,a^2*s) ≠ (0 : Point)) (v : X) :
    fderiv ℝ H (a • x,a^2*s) (v,0) = fderiv ℝ H (x,s) (v,0) := by
  have df (u : X) (b : ℝ) (hn : (u,b) ≠ (0:Point)) (w : X) :
      HasDerivAt (fun t : ℝ => H (u + t • w,b)) (fderiv ℝ H (u,b) (w,0)) 0 := by
    have c := hv.1.contDiffAt (isOpen_compl_singleton.mem_nhds hn)
    have h₁ : HasFDerivAt H (fderiv ℝ H (u,b)) (u + (0:ℝ) • w,b) := by
      simpa using (c.differentiableAt (by simp)).hasFDerivAt
    have h₂ := (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add u).prodMk (hasDerivAt_const 0 b)
    simpa [Function.comp_def] using h₁.comp_hasDerivAt 0 h₂
  have d := (df x s hp v).const_mul a
  have he := (df _ _ hq (a • v)).unique (d.congr_of_eventuallyEq
    (Eventually.of_forall fun t => by
      simp only [smul_comm t a v,← smul_add,hv.2.1 _ _ hs a ha]))
  rw [show (a • v,(0:ℝ)) = a • ((v,0):Point) by simp, map_smul, smul_eq_mul] at he
  exact mul_left_cancel₀ ha.ne' he

theorem unscale (hv : Variation H)
    (hg : ∀ d ∈ Metric.sphere (0:X) 1, ∀ r ∈ Icc (0:ℝ) 1, Good H d r)
    {x : X} {s : ℝ} (hs : 0 ≤ s) (hp : (x,s) ≠ (0:Point)) (hz : H (x,s) = 0) :
    ∃ v : X, dot x v = 0 ∧ fderiv ℝ H (x,s) (v,0) ≠ 0 := by
  have hpos : 0 < ‖x‖^2 + s := by
    rcases hs.eq_or_lt with h|h
    · subst s
      have hx : x ≠ 0 := fun he => hp (Prod.ext he rfl)
      simpa using sq_pos_of_pos (norm_pos_iff.mpr hx)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) h
  let a := (Real.sqrt (‖x‖^2 + s))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have he : a^2 * (‖x‖^2+s) = 1 := by
    dsimp only [a]
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  let r := a * ‖x‖
  have hr : 0 ≤ r := mul_nonneg ha.le (norm_nonneg _)
  have hsr : a^2*s = 1-r^2 := by unfold r; rw [mul_pow]; linarith
  have hr' : r ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg a) hs]
  obtain ⟨d,hd,dx⟩ : ∃ d ∈ Metric.sphere (0:X) 1, r • d = a • x := by
    by_cases hx : x = 0
    · obtain ⟨d,hd⟩ := exists_norm_eq X (show (0:ℝ) ≤ 1 by norm_num)
      exact ⟨d,by simpa using hd,by simp [r,hx]⟩
    have hn := norm_pos_iff.mpr hx
    refine ⟨‖x‖⁻¹ • x,?_,?_⟩
    · rw [Metric.mem_sphere,dist_zero_right,norm_smul_of_nonneg (inv_pos.mpr hn).le,
        inv_mul_cancel₀ hn.ne']
    · simp [r,smul_smul,hn.ne']
  have eq : polar d r = (a • x, a^2*s) := Prod.ext dx hsr.symm
  have hq : (a • x, a^2*s) ≠ (0:Point) := by
    intro hh
    have hx : x = 0 := (smul_eq_zero.mp (show a • x = 0 from congrArg Prod.fst hh)).resolve_left ha.ne'
    have hs' := (mul_eq_zero.mp (show a^2*s = 0 from congrArg Prod.snd hh)).resolve_left
      (pow_ne_zero _ ha.ne')
    exact hp (Prod.ext hx hs')
  obtain ⟨v,hv',hdv⟩ := hg d hd r ⟨hr,hr'⟩ (by rw [eq,hv.2.1 x s hs a ha,hz,mul_zero])
  rw [eq,scale_gradient hv hs hp ha hq] at hdv
  refine ⟨v,?_,hdv⟩
  have h : dot (a • x) v = 0 := by
    rw [← dx, dot_left]
    exact mul_eq_zero.mpr hv'
  rw [dot_left] at h
  exact (mul_eq_zero.mp h).resolve_left ha.ne'


/-- Both regularity and radial transversality persist in a smooth family.
Here the parameters are restricted only by the linear symmetries. -/
theorem stable_at (ha : Smooth A) (hb : Admissible (A b)) (ht : Transverse (A b)) :
    ∀ᶠ a in 𝓝 b, Variation (A a) → Admissible (A a) ∧ Transverse (A a) := by
  obtain ⟨x,hx,hx'⟩ := hb.nonflat
  have hp : (x,(1:ℝ)) ≠ (0:Point) := by simp [Prod.mk_eq_zero]
  have hg := hb.regular _ zero_le_one hp hx
  let g := gx (A b) (x,1)
  have dg : fderiv ℝ (A b) (x,1) (g,0) ≠ 0 := by rw [fderiv_dot]; exact hg.ne'
  obtain ⟨r,r0,cr,he⟩ := follow_zero ha hp hx dg
  have cx : ContinuousAt (fun a => (x + r a • g) 4) b := by fun_prop
  have ev := cx.eventually_ne (show (x + r b • g) 4 ≠ 0 by simpa [r0])
  filter_upwards [polar_good ha hb ht,he,ev] with a ha' ea na hv
  refine ⟨⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,⟨x + r a • g,?_,na⟩,?_⟩,?_⟩
  · delta slice
    simpa [Prod.smul_mk,Prod.mk_add_mk] using ea
  · rintro ⟨y,s⟩ hs hp' hz
    obtain ⟨v,_,hd⟩ := unscale hv (ha' hv) hs hp' hz
    refine (dot_nonneg _).lt_of_ne fun e => hd ?_
    rw [fderiv_dot, (dot_eq_zero _).mp e.symm]
    simp [dot_def]
  · intro y s hs hy hz
    exact unscale hv (ha' hv) hs (fun e => hy (congrArg Prod.fst e)) hz

variable {K : Set B}

def perturb (H : Profile) (A : B → Profile) (z : ℝ × B) :=
  H + z.1 • A z.2

omit [CompleteSpace B] in
theorem smooth_perturb (h : Admissible H) (ha : Smooth A) : Smooth (perturb H A) :=
  (smooth_const h).add ((ha.reparam contDiff_snd).smul contDiff_fst)

theorem stable_nearby (h : Admissible H) (ht : Transverse H)
    (ha : Smooth A) (hk : IsCompact K) (hv : ∀ a ∈ K, Variation (A a)) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ a ∈ K, Admissible (H + e • A a) ∧ Transverse (H + e • A a) := by
  have u := smooth_perturb h ha
  suffices ∀ᶠ e in 𝓝 (0:ℝ), ∀ a ∈ K, Variation (perturb H A (e,a)) →
      Admissible (perturb H A (e,a)) ∧ Transverse (perturb H A (e,a)) by
    filter_upwards [this] with e he a ha'
    exact he a ha' (variation_add_smul (variation_admissible h) (hv _ ha') e)
  apply uniform hk
  intro a _
  have ho : perturb H A (0,a) = H := by simp [perturb]
  exact stable_at (b := (0,a)) u (ho.symm ▸ h) (ho.symm ▸ ht)

omit [CompleteSpace B] in
theorem slice_jets (ha : Smooth A) (j : ℕ) :
    ContDiff ℝ ∞ (fun z : B × X => iteratedFDeriv ℝ j (slice (A z.1)) z.2) := by
  induction j with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    apply (continuousMultilinearCurryFin0 ℝ X ℝ).symm.contDiff.comp
    rw [contDiff_iff_contDiffAt]
    intro z
    exact ha.eval (b := z) (f := Prod.fst) (q := fun z => (z.2,1))
      contDiffAt_fst (by fun_prop) (by simp [Prod.mk_eq_zero])
  | succ j ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    rw [contDiff_iff_contDiffAt]
    intro z
    have dg := ContDiffAt.fderiv (f := fun z : B × X => iteratedFDeriv ℝ j (slice (A z.1)))
      (g := Prod.snd) (x₀ := z) (n := ∞) (m := ∞)
      (ih.contDiffAt.comp (f := fun w : (B × X) × X => (w.1.1,w.2))
        (z,z.2) (by fun_prop)) contDiffAt_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => X) ℝ).symm.contDiff
      |>.contDiffAt.comp z dg

omit [CompleteSpace B] in
theorem slice_converges (h : Admissible H) (ha : Smooth A) (hk : IsCompact K)
    {a : ℕ → B} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, a n ∈ K) :
    Submission.Lib.CliffordChart.SliceConvergence (fun n => H + e n • A (a n)) H := by
  intro C hc j ε hε
  have c := (slice_jets (smooth_perturb h ha) j).continuous
  have cH : Continuous (fun x => iteratedFDeriv ℝ j (slice H) x) := by
    have c' := (slice_jets (smooth_const (B := ℝ) h) j).continuous
    exact c'.comp (continuous_const (y := (0:ℝ)) |>.prodMk continuous_id)
  have ev : ∀ᶠ r in 𝓝 (0:ℝ), ∀ z ∈ K ×ˢ C,
      ‖iteratedFDeriv ℝ j (slice (H + r • A z.1)) z.2 -
        iteratedFDeriv ℝ j (slice H) z.2‖ < ε := by
    apply uniform (hk.prod hc)
    rintro ⟨b,x⟩ _
    have cc := ((c.comp (show Continuous (fun z : ℝ × B × X => ((z.1,z.2.1),z.2.2))
      by fun_prop)).sub (cH.comp (show Continuous (fun z : ℝ × B × X => z.2.2) by fun_prop))).norm
    exact (cc.continuousAt (x := ((0:ℝ),b,x))).eventually (gt_mem_nhds
      (by simpa [Function.comp_def,perturb]))
  apply eventually_atTop.1
  filter_upwards [he.eventually ev,hm] with k h₁ h₂ x hx
  exact h₁ (a k,x) ⟨h₂,hx⟩

end Submission.Obl.Clifford__continueProfile
