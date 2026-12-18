import Submission.Obl.Clifford__stripRegularity.Symbol

/-! A smooth germ vanishing on both diagonals can be divided by the
difference of squares, including at the intersection. -/
open Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Submission.Obl.Clifford__stripRegularity

private theorem step_divide {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f q : E → ℝ} (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q) (v : E) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ z, f z - f (z - q z • v) = q z * g z := by
  let line (p : E × ℝ) := p.1 - q p.1 • v + p.2 • (q p.1 • v)
  let D (p : E × ℝ) := fderiv ℝ f (line p) v
  have hD : ContDiff ℝ ∞ D := ((hf.fderiv_right (m := ∞) (by simp)).comp
    (show ContDiff ℝ ∞ line by unfold line; fun_prop)).clm_apply contDiff_const
  refine ⟨fun z => ∫ t in (0:ℝ)..1, D (z,t), hD.parametric_intervalIntegral, fun z => ?_⟩
  have hd (t : ℝ) :
      HasDerivAt (fun s => f (line (z,s))) (q z * D (z,t)) t := by
    have h := (hf.differentiable (by simp) (line (z,t))).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id' t).smul_const (q z • v)).const_add (z - q z • v))
    rw [one_smul,map_smul] at h
    exact h
  have hc : Continuous (fun t : ℝ => q z * D (z,t)) :=
    continuous_const.mul (hD.continuous.comp (continuous_const.prodMk continuous_id))
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  simp [line]

theorem divide {p : ℝ × ℝ × ℝ} {a : ℝ} {f : (ℝ × ℝ × ℝ) × ℝ → ℝ}
    (hf : ∀ᶠ z in 𝓝 (p,a), ContDiffAt ℝ ∞ f z)
    (hz : ∀ᶠ z in 𝓝 (p,a), z.1.1^2 - z.1.2.1^2 = 0 → f z = 0) :
    ∃ g : (ℝ × ℝ × ℝ) × ℝ → ℝ, ContDiffAt ℝ ∞ g (p,a) ∧
      ∀ᶠ z in 𝓝 (p,a), f z = (z.1.1^2 - z.1.2.1^2) * g z := by
  obtain ⟨φ,hφ,_,_,h1,hk⟩ := cut (hf.and hz)
  let F := φ * f
  have hs : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hm : z ∈ tsupport φ
    · exact hφ.contDiffAt.mul (hk z hm).1
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hm] with y hy
    simp [F,hy]
  have zero (z : (ℝ × ℝ × ℝ) × ℝ) (h : z.1.1^2 - z.1.2.1^2 = 0) : F z = 0 := by
    by_cases hm : z ∈ tsupport φ
    · exact mul_eq_zero_of_right _ ((hk z hm).2 h)
    exact mul_eq_zero_of_left (notMem_tsupport_iff_eventuallyEq.mp hm).eq_of_nhds _
  let L (z : (ℝ × ℝ × ℝ) × ℝ) := z.1.1 - z.1.2.1
  let R (z : (ℝ × ℝ × ℝ) × ℝ) := z.1.1 + z.1.2.1
  let v : (ℝ × ℝ × ℝ) × ℝ := ((1/2,1/2,0),0)
  obtain ⟨u,hu,eu⟩ := step_divide hs (show ContDiff ℝ ∞ L by unfold L; fun_prop) ((1,0,0),0)
  have hU (z) : F z = L z * u z := by
    have h := eu z
    rw [zero (z - L z • ((1,0,0),0)) (by simp [L]),sub_zero] at h
    exact h
  obtain ⟨g,hg,eg⟩ := step_divide hu (show ContDiff ℝ ∞ R by unfold R; fun_prop) v
  refine ⟨g,hg.contDiffAt,?_⟩
  filter_upwards [h1] with z hz
  have e : f z = F z := by simp [F,hz]
  have h := hU (z - R z • v)
  rw [zero _ (by simp [R,v]; ring),
    show L (z - R z • v) = L z by simp [L,v]] at h
  rw [e,hU,show z.1.1^2 - z.1.2.1^2 = L z * R z by unfold L R; ring,
    mul_assoc,← eg,mul_sub,← h,sub_zero]

private theorem zero_of_mul_sq {p : ℝ × ℝ × ℝ} {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ContinuousAt g p)
    (hz : ∀ᶠ x in 𝓝 p, (x.1^2 - x.2.1^2) * g x = 0) : g p = 0 := by
  by_contra hn
  have h : ∀ᶠ x in 𝓝 p, x.1^2 - x.2.1^2 = 0 := by
    filter_upwards [hz,hg.eventually_ne hn] with x hx hx' using (mul_eq_zero.mp hx).resolve_right hx'
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, (p.1+t)^2 - p.2.1^2 = 0 := by
    have hc : Tendsto (fun t => (p.1+t,p.2)) (𝓝 0) (𝓝 p) := by
      simpa using (show Continuous (fun t : ℝ => (p.1+t,p.2)) by fun_prop).tendsto 0
    exact hc.eventually h
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, (p.1+ -t)^2 - p.2.1^2 = 0 :=
    (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by simpa using continuous_neg.tendsto (0:ℝ)).eventually h1
  obtain ⟨t,⟨ht,ht'⟩,ht0⟩ :=
    (((h1.and h2).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and self_mem_nhdsWithin).exists
  linarith only [ht,ht',h.self_of_nhds,sq_pos_of_pos (show 0 < t from ht0)]

/-- The divided zero has nonzero vertical derivative, also at the crossing. -/
theorem implicit_divide {p : ℝ × ℝ × ℝ} {a c d : ℝ × ℝ × ℝ → ℝ}
    {f : (ℝ × ℝ × ℝ) × ℝ → ℝ}
    (ha : ∀ᶠ x in 𝓝 p, ContinuousAt a x) (hc : ContinuousAt c p) (hd : ContinuousAt d p)
    (hn : d p ≠ 0) (hf : ∀ᶠ z in 𝓝 (p,a p), ContDiffAt ℝ ∞ f z)
    (hz : ∀ᶠ z in 𝓝 (p,a p), z.1.1^2 - z.1.2.1^2 = 0 → f z = 0)
    (hs : ∀ᶠ x in 𝓝 p, f (x,a x) = 0)
    (he : ∀ᶠ x in 𝓝 p, c x * deriv (fun t => f (x,t)) (a x) = (x.1^2 - x.2.1^2) * d x) :
    ContDiffAt ℝ ∞ a p := by
  obtain ⟨g,hg,eg⟩ := divide hf hz
  have hq : ContinuousAt (fun x => (x,a x)) p := continuousAt_id.prodMk_nhds ha.self_of_nhds
  have ht := (hg.of_le (show (1:WithTop ENat) ≤ ∞ by simp)).eventually (by decide)
  have h0 : ∀ᶠ x in 𝓝 p, (x.1^2 - x.2.1^2) * g (x,a x) = 0 := by
    filter_upwards [hs,hq.eventually eg] with x hx he' using he'.symm.trans hx
  have h1 : ∀ᶠ x in 𝓝 p, g (x,a x) = 0 := by
    filter_upwards [ha,hq.eventually ht,h0.eventually_nhds] with x hx htg hh
    exact zero_of_mul_sq (g := fun y => g (y,a y))
      (htg.continuousAt.comp (f := fun y => (y, a y)) (continuousAt_id.prodMk_nhds hx)) hh
  have h2 (x) (h : ContDiffAt ℝ 1 g (x,a x)) :
      HasDerivAt (fun t => g (x,t)) (fderiv ℝ g (x,a x) (0,1)) (a x) :=
    (h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const _ x).prodMk (hasDerivAt_id' _))
  have hd' : c p * fderiv ℝ g (p,a p) (0,1) - d p = 0 := by
    apply zero_of_mul_sq (g := fun x => c x * fderiv ℝ g (x,a x) (0,1) - d x)
      ((hc.mul (((hg.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
        (g := fun _ => (0,1)) continuousAt_const).comp (f := fun y => (y,a y)) hq)).sub hd)
    filter_upwards [he,hq.eventually ht,hq.eventually eg.eventually_nhds] with x he' hx hge
    have heq : (fun t => f (x,t)) =ᶠ[𝓝 (a x)]
        fun t => (x.1^2 - x.2.1^2) * g (x,t) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hge
    rw [heq.deriv_eq,((h2 x hx).const_mul _).deriv] at he'
    linear_combination he'
  have hn' : deriv (fun t => g (p,t)) (a p) ≠ 0 := by
    rw [(h2 p ht.self_of_nhds).deriv]
    intro h
    rw [h,mul_zero,zero_sub,neg_eq_zero] at hd'
    exact hn hd'
  obtain ⟨b,_,hb,_,eb⟩ := implicit hg (by simp) hn'
  apply hb.congr_of_eventuallyEq
  filter_upwards [h1,hq.eventually eb] with x hx hbx
  exact (hbx.mp (hx.trans h1.self_of_nhds.symm)).symm

end Submission.Obl.Clifford__stripRegularity
