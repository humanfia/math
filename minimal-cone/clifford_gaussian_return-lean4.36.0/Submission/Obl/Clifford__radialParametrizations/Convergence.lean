import Submission.Obl.Clifford__radialParametrizations.Ball

/-! Convergence of the coefficients in the radial factorization of the slices. -/
open CliffordGaussianReturn Filter Set Submission.Lib.CliffordProfile
  Submission.Lib.CliffordLift Submission.Lib.CliffordChart Submission.Lib.CliffordReturn
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__radialParametrizations

variable {P : ℕ → Profile} {H : Profile}

theorem iterLimit (hc : SliceConvergence P H) (hs : Admissible H) (n : ℕ) (x : X) :
    Tendsto (fun p : ℕ × X => iteratedFDeriv ℝ n (slice (P p.1)) p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (iteratedFDeriv ℝ n (slice H) x)) := by
  have he := (slice_smooth hs).continuous_iteratedFDeriv (m := n) (by simp)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K,hK⟩ := hc _ (isCompact_closedBall x 1) n _ (half_pos hε)
  have ht := (he.tendsto x).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [(eventually_ge_atTop K).prod_mk
    (ht.and (show ∀ᶠ y in 𝓝 x, y ∈ Metric.closedBall x 1 from
      Metric.closedBall_mem_nhds _ zero_lt_one))] with p hp
  have h := hK _ hp.1 _ hp.2.2
  rw [← dist_eq_norm] at h
  exact lt_of_le_of_lt (dist_triangle _ (iteratedFDeriv ℝ n (slice H) p.2) _)
    ((add_lt_add h hp.2.1).trans_eq (add_halves ε))

theorem firstEq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (x : X) :
    (continuousMultilinearCurryFin1 ℝ X V) (iteratedFDeriv ℝ 1 f x) = fderiv ℝ f x := by
  apply (continuousMultilinearCurryFin1 ℝ X V).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  ext v
  simp [iteratedFDeriv_one_apply]

theorem secondEq (f : X → ℝ) (x : X) :
    (continuousMultilinearCurryFin1 ℝ X (X →L[ℝ] ℝ))
      ((continuousMultilinearCurryRightEquiv' ℝ 1 X ℝ) (iteratedFDeriv ℝ 2 f x)) =
        fderiv ℝ (fderiv ℝ f) x := by
  rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
    LinearIsometryEquiv.apply_symm_apply,firstEq]

theorem nearGrad (hc : SliceConvergence P H) (hs : Admissible H)
    (hp : ∀ᶠ i in atTop, Admissible (P i)) (x : X) :
    Near atTop (fun i => grad (slice (P i))) (grad (slice H)) x := by
  have h : Near atTop (fun i => fderiv ℝ (slice (P i))) (fderiv ℝ (slice H)) x := by
    refine ⟨(tendsto_fst.eventually hp).mono fun _ hi =>
      deriv_smooth (slice_smooth hi).contDiffAt,deriv_smooth (slice_smooth hs).contDiffAt,?_,?_⟩
    · have ht := ((continuousMultilinearCurryFin1 ℝ X ℝ).continuous.tendsto _).comp
        (iterLimit hc hs 1 x)
      simpa only [Function.comp_def,firstEq] using ht
    · have ht := ((continuousMultilinearCurryFin1 ℝ X (X →L[ℝ] ℝ)).continuous.tendsto _).comp
        (((continuousMultilinearCurryRightEquiv' ℝ 1 X ℝ).continuous.tendsto _).comp
        (iterLimit hc hs 2 x))
      simpa only [Function.comp_def,secondEq] using ht
  let L := fun d : X →L[ℝ] ℝ => fun j : Fin 5 => d (axis j)
  have hL : ContDiff ℝ ∞ L := by unfold L; fun_prop
  exact (Near.fixed _ hL _).comp (f := fderiv ℝ (slice H)) h

theorem integralLimit {I V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter I} {p : I → ℝ → V} {f : ℝ → V}
    (hf : Continuous f) (hp : ∀ᶠ i in l, Continuous (p i))
    (ht : ∀ t, Tendsto (fun z : I × ℝ => p z.1 z.2) (l ×ˢ 𝓝 t) (𝓝 (f t))) :
    Tendsto (fun i => ∫ t in (0:ℝ)..1, p i t) l (𝓝 (∫ t in (0:ℝ)..1, f t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hu : ∀ᶠ i in l, ∀ t ∈ Icc (0:ℝ) 1, ‖p i t - f t‖ ≤ ε/2 := by
    apply tube isCompact_Icc
    intro t _
    have h := ((ht t).sub ((hf.tendsto t).comp tendsto_snd)).norm
    exact (h.eventually (gt_mem_nhds (show ‖f t - f t‖ < ε/2 by
      simpa using half_pos hε))).mono fun _ ha => ha.le
  filter_upwards [hu,hp] with i hi h'
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (h'.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]
  have hl : ∀ t ∈ uIoc (0:ℝ) 1, ‖p i t - f t‖ ≤ ε/2 := by
    rw [uIoc_of_le zero_le_one]
    exact fun _ h => hi _ (Ioc_subset_Icc_self h)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hl).trans_lt
    (by simpa using half_lt_self hε)

def intFun (f : X × ℝ → X) (x : X) := ∫ t in (0:ℝ)..1, f (x,t)

def intD (f : X × ℝ → X) (p : X × ℝ) :=
  (fderiv ℝ f p).comp (.inl ℝ X ℝ)

theorem intDeriv {f : X × ℝ → X} (hf : ContDiff ℝ ∞ f) (x : X) :
    fderiv ℝ (intFun f) x = ∫ t in (0:ℝ)..1, intD f (x,t) := by
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (a := 0) (b := 1) (f := fun x t => f (x,t)) (univ_mem (f := 𝓝 x))
    (hf.of_le (by simp)).contDiffOn
  rw [show fderiv ℝ (intFun f) x = _ from h.fderiv]
  congr 1
  funext t
  have he := (hf.differentiable (by simp) (x,t)).hasFDerivAt.comp
    (f := fun y => (y,t)) x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
  exact he.fderiv

theorem intDCont {f : X × ℝ → X} (hf : ContDiff ℝ ∞ f) (x : X) :
    Continuous (fun t => intD f (x,t)) := by
  have h : Continuous (fderiv ℝ f) := (hf.fderiv_right (m := ∞) (by simp)).continuous
  exact (h.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const


theorem nearInt {p : ℕ → X × ℝ → X} {f : X × ℝ → X}
    (hp : ∀ᶠ i in atTop, ContDiff ℝ ∞ (p i)) (hf : ContDiff ℝ ∞ f)
    (hn : ∀ y, Near atTop p f y) (x : X) :
    Near atTop (fun i => intFun (p i)) (intFun f) x := by
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 x
  have h (t : ℝ) : Tendsto (fun z : (ℕ × X) × ℝ => (z.1.1,z.1.2,z.2))
      (l ×ˢ 𝓝 t) (atTop ×ˢ 𝓝 (x,t)) :=
    (tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)
  have hs : ∀ᶠ z : ℕ × X in l, ContDiff ℝ ∞ (p z.1) := tendsto_fst.eventually hp
  refine ⟨hs.mono fun z hz => hz.parametric_intervalIntegral.contDiffAt,
    hf.parametric_intervalIntegral.contDiffAt,?_,?_⟩
  · apply integralLimit (p := fun z : ℕ × X => fun t => p z.1 (z.2,t)) (f := fun t => f (x,t))
    · exact hf.continuous.comp (continuous_const.prodMk continuous_id)
    · exact hs.mono fun _ hz => hz.continuous.comp (continuous_const.prodMk continuous_id)
    · exact fun t => (hn _).val.comp (h t)
  · rw [intDeriv hf]
    have hd : Continuous (fun d : X × ℝ →L[ℝ] X => d.comp (.inl ℝ X ℝ)) :=
      continuous_id.clm_comp continuous_const
    have ht := integralLimit (l := l)
      (p := fun z : ℕ × X => fun t => intD (p z.1) (z.2,t)) (intDCont hf x)
      (hs.mono fun _ hz => intDCont hz _) (fun t => (hd.tendsto _).comp ((hn _).der.comp (h t)))
    exact ht.congr' (hs.mono fun _ hz => (intDeriv hz _).symm)

theorem nearFactor (hc : SliceConvergence P H) (hs : Admissible H)
    (hp : ∀ᶠ i in atTop, Admissible (P i)) (x : X) :
    Near atTop (fun i => factor (slice (P i))) (factor (slice H)) x := by
  let c := fun p : X × ℝ => p.2 • p.1
  have h : ContDiff ℝ ∞ c := by unfold c; fun_prop
  have he (f : X → ℝ) : factor f = intFun (grad f ∘ c) := by
    funext y
    simp [factor,avg,c,intFun]
  simp_rw [he]
  exact nearInt (hp.mono fun _ hi => (gradSmooth (slice_smooth hi)).comp h)
    ((gradSmooth (slice_smooth hs)).comp h)
    (fun y => (nearGrad hc hs hp (c y)).comp (f := c) (Near.fixed _ h y)) x

/-- The compact section of a weighted profile. -/
def sec (H : Profile) (x : X) := H (x,1-dot x x)

def expand (x : X) := (Real.sqrt (1-dot x x))⁻¹ • x

theorem expandSmooth {x : X} (hx : dot x x < 1) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ expand y := by
  filter_upwards [dotSmooth.continuous.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  have h := sub_pos.mpr hy
  exact (((contDiffAt_const.sub dotSmooth.contDiffAt).sqrt h.ne').inv
    (Real.sqrt_pos.mpr h).ne').smul contDiffAt_id

theorem zeroProfile (h : Admissible H) (s : ℝ) (hs : 0 ≤ s) : H (0,s) = 0 := by
  have he : swap 0 = 0 := by ext i; fin_cases i <;> simp [swap]
  have e := h.odd 0 s hs
  rw [he] at e
  linarith

theorem secFactor (h : Admissible H) {x : X} (hx : dot x x < 1) :
    dot x (factor (slice H) (expand x)) = sec H x := by
  let a := Real.sqrt (1-dot x x)
  have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hx)
  have he := h.homog (expand x) 1 zero_le_one a ha
  have hm : a • expand x = x := smul_inv_smul₀ ha.ne' x
  rw [hm,mul_one,show a^2 = _ from Real.sq_sqrt (sub_nonneg.mpr hx.le)] at he
  have hz : slice H 0 = 0 := zeroProfile h 1 zero_le_one
  change dot _ _ = H _
  rw [he,show H (expand x,1) = slice H (expand x) from rfl,
    ← factorEq (slice_smooth h) hz,← dot_left,hm]

theorem secApprox {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hc : SliceConvergence P H) (hs : Admissible H) (hp : ∀ᶠ i in atTop, Admissible (P i))
    (hf : Regular (sec H) (ball r)) :
    ∃ U W : ℕ → X → X, (∀ x, dot x x < r → Near atTop W id x) ∧
      ∀ᶠ i in atTop, Pair r (U i) (W i) ∧
        ∀ x ∈ ball r, sec H (U i x) = 0 ↔ sec (P i) x = 0 := by
  let z := fun (i : ℕ) (x : X) =>
    factor (slice (P i)) (expand x) - factor (slice H) (expand x)
  have hn (x : X) (hx : x ∈ ball r) : Near atTop z (fun _ => 0) x := by
    have he := Near.const (atTop : Filter ℕ) (expandSmooth (lt_of_le_of_lt hx hr'))
    have h1 := (nearFactor hc hs hp (expand x)).comp (f := expand) he
    have h2 := (Near.fixed atTop (factorSmooth (slice_smooth hs)) (expand x)).comp (f := expand) he
    have h3 : ContDiff ℝ ∞ (fun p : X × X => p.1 - p.2) := by fun_prop
    have h4 := Near.comp (Near.fixed _ h3 _) (h1.prod h2)
    exact h4.congr (Eventually.of_forall fun _ => (sub_self _).symm)
  obtain ⟨U,W,hW,h⟩ := stable hr hf hn
  refine ⟨U,W,hW,?_⟩
  filter_upwards [hp,h] with i hi hu
  refine ⟨hu.1, fun x hx => ?_⟩
  have hx' := lt_of_le_of_lt hx hr'
  rw [(hu.2 x hx).2]
  unfold z
  rw [dsub,secFactor hi hx',secFactor hs hx',add_sub_cancel]

end Submission.Obl.Clifford__radialParametrizations
