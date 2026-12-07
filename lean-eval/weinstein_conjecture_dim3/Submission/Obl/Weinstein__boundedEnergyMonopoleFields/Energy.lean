import Submission.Lib.MonopoleVortices

/-! # Selecting bounded energies from a min-max action

We allow changes of smooth branch at a set that meets compact parameter intervals
in finite sets. All estimates on the derivative concern regular parameters only.
-/

namespace Submission.Obl.Weinstein__boundedEnergyMonopoleFields

open Filter Set
open scoped Topology
open Submission.Lib.MonopoleVortices

/-- Comparison on a compact interval whose interior may contain finitely many branch changes. -/
private theorem endpoint_le (s : Finset ℝ) {f : ℝ → ℝ} :
    ∀ {a b : ℝ}, a ≤ b → ContinuousOn f (Icc a b) →
      (∀ r ∈ Ioo a b, r ∉ s → ∃ d ≤ (0 : ℝ), HasDerivAt f d r) → f b ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a b hab hc hd
    have h (r) (hr : r ∈ interior (Icc a b)) := hd r (by simpa only [interior_Icc] using hr) (Finset.notMem_empty r)
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
      (fun r hr ↦ (h r hr).choose_spec.2.differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (h r hr).choose_spec.2.deriv ▸ (h r hr).choose_spec.1)
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  | insert c s _ ih =>
    intro a b hab hc hd
    by_cases hc' : c ∈ Ioo a b
    · have hpart {u v : ℝ} (huv : u ≤ v) (hu : a ≤ u) (hv : v ≤ b) (hno : c ∉ Ioo u v) :
          f v ≤ f u := by
        apply ih huv (hc.mono (Icc_subset_Icc hu hv))
        intro r hr hrs
        exact hd r (Ioo_subset_Ioo hu hv hr) (fun h ↦ (Finset.mem_insert.mp h).elim
          (fun he ↦ hno (he ▸ hr)) hrs)
      exact (hpart hc'.2.le hc'.1.le le_rfl (by simp)).trans
        (hpart hc'.1.le le_rfl hc'.2.le (by simp))
    · apply ih hab hc
      exact fun r hr hrs ↦ hd _ hr (fun h ↦ (Finset.mem_insert.mp h).elim (fun he ↦ hc' (he ▸ hr)) hrs)

variable {S : Set ℝ}

/-- An eventually nonpositive derivative off the branch changes gives monotonicity
on an entire tail, including the parameters at which the branch changes. -/
private theorem antitone_tail {f : ℝ → ℝ} (hS : ∀ a b, (S ∩ Icc a b).Finite)
    (hc : ∀ᶠ r in atTop, ContinuousAt f r)
    (hd : ∀ᶠ r in atTop ⊓ 𝓟 Sᶜ, ∃ d ≤ (0 : ℝ), HasDerivAt f d r) :
    ∃ T, AntitoneOn f (Ici T) := by
  classical
  rw [eventually_inf_principal] at hd
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hc.and hd)
  refine ⟨T, fun a ha b _ hab ↦ endpoint_le (hS a b).toFinset hab ?_ ?_⟩
  · exact fun r hr ↦ (hT r (ha.trans hr.1)).1.continuousWithinAt
  · intro r hr hs
    apply (hT r (ha.trans hr.1.le)).2
    exact fun hbad ↦ hs ((hS a b).mem_toFinset.mpr ⟨hbad, hr.1.le, hr.2.le⟩)

/-- Integrating a constant upper bound on the slope costs an additive constant. -/
private theorem affine_bound_tail {f d : ℝ → ℝ} (hS : ∀ a b, (S ∩ Icc a b).Finite)
    (hc : ∀ᶠ r in atTop, ContinuousAt f r)
    (hd : ∀ᶠ r in atTop ⊓ 𝓟 Sᶜ, HasDerivAt f (d r) r)
    {c : ℝ} (hle : ∀ᶠ r in atTop ⊓ 𝓟 Sᶜ, d r ≤ c) :
    ∃ B, ∀ᶠ r in atTop, f r ≤ B + c * r := by
  let g (r : ℝ) := f r - c * r
  have hgc : ∀ᶠ r in atTop, ContinuousAt g r :=
    hc.mono fun _ h ↦ h.sub (continuousAt_const.mul continuousAt_id)
  obtain ⟨T, hT⟩ := antitone_tail (f := g) hS hgc (by
    filter_upwards [hd, hle] with r hr h
    exact ⟨_, sub_nonpos.mpr h, by simpa [g, Pi.sub_def] using hr.sub ((hasDerivAt_id r).const_mul c)⟩)
  refine ⟨g T, ?_⟩
  filter_upwards [eventually_ge_atTop T] with r hr
  exact sub_le_iff_le_add.mp (hT (mem_Ici.mpr le_rfl) hr hr)

/-- A function with eventually arbitrarily small upper slopes grows sublinearly.
Only the upper bound is needed here. -/
private theorem sublinear_upper {f d : ℝ → ℝ} (hS : ∀ a b, (S ∩ Icc a b).Finite)
    (hc : ∀ᶠ r in atTop, ContinuousAt f r)
    (hd : ∀ᶠ r in atTop ⊓ 𝓟 Sᶜ, HasDerivAt f (d r) r)
    (hlim : Tendsto d (atTop ⊓ 𝓟 Sᶜ) (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ r in atTop, f r / r ≤ ε := by
  intro ε hε
  obtain ⟨B, hB⟩ := affine_bound_tail hS hc hd
    ((hlim.eventually_lt_const (half_pos hε)).mono fun _ h ↦ h.le)
  filter_upwards [hB, eventually_ge_atTop (B / (ε / 2)), eventually_gt_atTop (0 : ℝ)]
    with r hr hBr hr₀
  apply (div_le_iff₀ hr₀).mpr
  linarith [(div_le_iff₀ (half_pos hε)).mp hBr]

/-- For a normalized action `y`, the energy is `y + r y'`. Subquadratic spectral
flow gives `y' → 0`. The curvature estimate gives `y' ≤ C (energy/r)^(4/3)`.
These two bounds force bounded energy along an unbounded set of regular scales. -/
private theorem frequent_bounded_energy {y d energy : ℝ → ℝ} {C : ℝ}
    (hS : ∀ a b, (S ∩ Icc a b).Finite) (hC : 0 ≤ C)
    (hc : ∀ᶠ r in atTop, ContinuousAt y r)
    (hd : ∀ᶠ r in atTop ⊓ 𝓟 Sᶜ, HasDerivAt y (d r) r)
    (he : ∀ᶠ r in atTop ⊓ 𝓟 Sᶜ, energy r = y r + r * d r)
    (hspec : Tendsto d (atTop ⊓ 𝓟 Sᶜ) (𝓝 0))
    (hcurv : ∀ᶠ r in atTop ⊓ 𝓟 Sᶜ, 1 ≤ energy r →
      d r ≤ C * (energy r / r) ^ (4 / 3 : ℝ)) :
    ∃ K : ℝ, ∃ᶠ r in atTop ⊓ 𝓟 Sᶜ, energy r ≤ K := by
  by_contra! hfail
  let l := atTop ⊓ 𝓟 Sᶜ
  have hl : l ≤ atTop := inf_le_left
  have hE (k : ℝ) : ∀ᶠ r in l, k < energy r := by
    exact hfail k
  replace hcurv : ∀ᶠ r in l, d r ≤ C * (energy r / r) ^ (4 / 3 : ℝ) :=
    ((hE 1).mono fun _ h ↦ h.le).mp hcurv
  have hrpos : ∀ᶠ r : ℝ in atTop, 0 < r := eventually_gt_atTop 0
  -- If all energies escape, integrating (r y)' = energy forces y to escape as well.
  have hyInf : Tendsto y atTop atTop := by
    refine tendsto_atTop.mpr fun b ↦ ?_
    have hd' : ∀ᶠ r in l, HasDerivAt (fun t ↦ -(t * y t)) (-(energy r)) r := by
      filter_upwards [hd, he] with r hdy her
      simpa only [her, Pi.neg_def, Pi.mul_def, id_eq, one_mul, mul_comm (d r) r] using ((hasDerivAt_id r).mul hdy).neg
    obtain ⟨B, hB⟩ := affine_bound_tail hS
      (hc.mono fun _ hy ↦ (continuousAt_id.mul hy).neg) hd'
      ((hE (b + 1)).mono fun _ h ↦ neg_le_neg h.le)
    filter_upwards [hB, eventually_ge_atTop B, hrpos] with r hr hBr hrpos'
    change -(r * y r) ≤ B + -(b + 1) * r at hr
    apply le_of_mul_le_mul_left (a := r) _ hrpos'
    linarith
  have hypos := hyInf.eventually_gt_atTop 0
  have hySmall : Tendsto (fun r ↦ y r / r) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro b hb
      filter_upwards [hypos, hrpos] with r h1 h2 using hb.trans (div_pos h1 h2)
    · intro b hb
      exact (sublinear_upper hS hc hd hspec (b / 2) (half_pos hb)).mono
        fun _ h ↦ h.trans_lt (half_lt_self hb)
  have hESmall : Tendsto (fun r ↦ energy r / r) l (𝓝 0) := by
    have ht := (hySmall.mono_left hl).add hspec
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [he, hrpos.filter_mono hl] with r her hr
    rw [her, add_div, mul_div_cancel_left₀ _ hr.ne']
  let q : ℝ := 1 / 3
  have hq : 0 < q := by norm_num [q]
  have hCsmall : ∀ᶠ r in l, C * (energy r / r) ^ q < 1 / 2 := by
    have ht := (hESmall.rpow_const (p := q) (.inr hq.le)).const_mul C
    rw [Real.zero_rpow hq.ne', mul_zero] at ht
    exact ht.eventually_lt_const (by norm_num)
  have hcmp : ∀ᶠ r in l, energy r ≤ 2 * y r := by
    filter_upwards [hCsmall, hcurv, he, hE 0, hrpos.filter_mono hl] with r hsmall hb hrel hEr hr
    have hfrac := div_pos hEr hr
    rw [show (4 / 3 : ℝ) = q + 1 by norm_num [q], Real.rpow_add_one hfrac.ne', ← mul_assoc] at hb
    have hrd := hb.trans (mul_le_mul_of_nonneg_right hsmall.le hfrac.le)
    have hrd' : d r ≤ (energy r / 2) / r := by linarith [show (1/2 : ℝ) * (energy r / r) = (energy r / 2) / r by ring]
    linarith [(le_div_iff₀ hr).mp hrd']
  -- For D = C 2^(4/3), the derivative of D r^(-1/3) - y^(-1/3) is nonpositive.
  let D := C * (2 : ℝ) ^ (4 / 3 : ℝ)
  let g (r : ℝ) := D * r ^ (-q) - (y r) ^ (-q)
  have hdBound : ∀ᶠ r in l,
      d r ≤ D * ((y r) ^ (4 / 3 : ℝ) / r ^ (4 / 3 : ℝ)) := by
    filter_upwards [hcurv, hcmp, hE 0, hrpos.filter_mono hl, hypos.filter_mono hl]
      with r hcur hcmp' hepos' hr hy
    have hpow := Real.rpow_le_rpow (div_nonneg hepos'.le hr.le)
      (div_le_div_of_nonneg_right hcmp' hr.le) (show (0 : ℝ) ≤ 4 / 3 by norm_num)
    apply hcur.trans
    calc
      _ ≤ C * ((2 * y r) / r) ^ (4 / 3 : ℝ) := mul_le_mul_of_nonneg_left hpow hC
      _ = _ := by rw [Real.div_rpow (by positivity) hr.le, Real.mul_rpow (by norm_num) hy.le]; dsimp [D]; ring
  have hgc : ∀ᶠ r in atTop, ContinuousAt g r := by
    filter_upwards [hc, hypos, hrpos] with r hyc hyr hr
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inl hr.ne'))).sub
      (hyc.rpow_const (.inl hyr.ne'))
  obtain ⟨T, hT⟩ := antitone_tail (f := g) hS hgc (by
    filter_upwards [hdBound, hd, hypos.filter_mono hl, hrpos.filter_mono hl] with r hb hdy hy hr
    have ht := ((Real.hasDerivAt_rpow_const (p := -q) (.inl hr.ne')).const_mul D).sub
      (hdy.rpow_const (p := -q) (.inl hy.ne'))
    refine ⟨_, ?_, ht⟩
    rw [show -q - 1 = -(4 / 3 : ℝ) by norm_num [q],
      Real.rpow_neg hr.le, Real.rpow_neg hy.le]
    have hpos := Real.rpow_pos_of_pos hy (4 / 3)
    have hh : d r / (y r) ^ (4 / 3 : ℝ) ≤ D / r ^ (4 / 3 : ℝ) := by
      apply (div_le_iff₀ hpos).mpr
      convert hb using 1
      ring
    have hh' := mul_le_mul_of_nonneg_left hh hq.le
    linarith only [show q * (d r * ((y r) ^ (4 / 3 : ℝ))⁻¹) ≤
        q * (D * (r ^ (4 / 3 : ℝ))⁻¹) by simpa only [div_eq_mul_inv] using hh'])
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have hz := tendsto_rpow_neg_atTop hq
    simpa only [g, Function.comp_apply, mul_zero, sub_zero] using (hz.const_mul D).sub (hz.comp hyInf)
  have hgpos : ∀ᶠ r in atTop, 0 ≤ g r := by
    filter_upwards [eventually_ge_atTop T] with r hr
    apply le_of_tendsto hg0
    filter_upwards [eventually_ge_atTop r] with t ht using hT hr (hr.trans ht) ht
  have hg1 : ∀ᶠ r in atTop, 1 ≤ D * (y r / r) ^ q := by
    filter_upwards [hgpos, hrpos, hypos] with r hg' hr hy
    change 0 ≤ D * r ^ (-q) - (y r) ^ (-q) at hg'
    rw [Real.rpow_neg hr.le, Real.rpow_neg hy.le] at hg'
    rw [Real.div_rpow hy.le hr.le]
    have hh := mul_le_mul_of_nonneg_right (sub_nonneg.mp hg') (Real.rpow_nonneg hy.le q)
    rwa [inv_mul_cancel₀ (Real.rpow_pos_of_pos hy q).ne', mul_right_comm, ← div_eq_mul_inv,
      mul_div_assoc] at hh
  have hz := (hySmall.rpow_const (p := q) (.inr hq.le)).const_mul D
  rw [Real.zero_rpow hq.ne', mul_zero] at hz
  exact not_le_of_gt zero_lt_one (ge_of_tendsto hz hg1)


/-- Suppose the derivative of the action is the energy on regular branches and its
adjusted Chern–Simons term is subquadratic. The Taubes curvature versus energy bound
then yields regular parameters escaping to infinity along which the energies stay bounded
above. The action here is minus twice the critical value. -/
theorem boundedEnergy_scales {action energy cs : ℝ → ℝ} {C : ℝ}
    (hS : ∀ a b, (S ∩ Icc a b).Finite) (hC : 0 ≤ C)
    (hc : ∀ᶠ r in atTop, ContinuousAt action r)
    (hd : ∀ᶠ r in atTop ⊓ 𝓟 Sᶜ, HasDerivAt action (energy r) r)
    (hcs : ∀ᶠ r in atTop ⊓ 𝓟 Sᶜ, cs r = r * energy r - action r)
    (hspec : Tendsto (fun r ↦ cs r / r ^ 2) (atTop ⊓ 𝓟 Sᶜ) (𝓝 0))
    (hcurv : ∀ᶠ r in atTop ⊓ 𝓟 Sᶜ,
      cs r ≤ C * r ^ (2 / 3 : ℝ) * (1 + |energy r|) ^ (4 / 3 : ℝ)) (r₀ : ℝ) :
    ∃ (K : ℝ) (r : ℕ → ℝ), LargeScale r ∧ ∀ n, r₀ ≤ r n ∧ r n ∉ S ∧ energy (r n) ≤ K := by
  let y (r : ℝ) := action r / r
  let d (r : ℝ) := cs r / r ^ 2
  let l := atTop ⊓ 𝓟 Sᶜ
  have hr : ∀ᶠ r : ℝ in atTop, 0 < r := eventually_gt_atTop 0
  have hl : l ≤ atTop := inf_le_left
  have hyc : ∀ᶠ r in atTop, ContinuousAt y r := by
    filter_upwards [hc, hr] with r hac hr' using hac.div continuousAt_id hr'.ne'
  have hyd : ∀ᶠ r in l, HasDerivAt y (d r) r := by
    filter_upwards [hd, hcs, hr.filter_mono hl] with r hac heq hr'
    simpa [y, d, heq, Pi.div_def, mul_comm] using hac.div (hasDerivAt_id r) hr'.ne'
  have he : ∀ᶠ r in l, energy r = y r + r * d r := by
    filter_upwards [hcs, hr.filter_mono hl] with r heq hr'
    dsimp [y, d]
    rw [heq]
    field_simp
    ring
  let A := C * (2 : ℝ) ^ (4 / 3 : ℝ)
  have hb : ∀ᶠ r in l, 1 ≤ energy r → d r ≤ A * (energy r / r) ^ (4 / 3 : ℝ) := by
    filter_upwards [hcurv, hr.filter_mono hl] with r hb hr'
    intro he'
    have h₀ : 0 ≤ energy r := by linarith
    rw [abs_of_nonneg h₀] at hb
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + energy r)
      (show 1 + energy r ≤ 2 * energy r by linarith) (by norm_num : (0 : ℝ) ≤ 4/3)
    have hbound := hb.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    apply (div_le_div_of_nonneg_right hbound (sq_nonneg r)).trans_eq
    dsimp [A]
    rw [Real.mul_rpow (by norm_num) h₀, Real.div_rpow h₀ hr'.le]
    have hrpow : r ^ (2/3 : ℝ) * r ^ (4/3 : ℝ) = r ^ 2 := by
      rw [← Real.rpow_add hr']
      norm_num
    rw [← hrpow]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hr' (2/3)), ne_of_gt (Real.rpow_pos_of_pos hr' (4/3))]
  obtain ⟨K, hK⟩ := frequent_bounded_energy (C := A) hS (by dsimp [A]; positivity) hyc hyd he hspec hb
  rw [frequently_inf_principal, frequently_atTop] at hK
  choose r hr using fun n : ℕ ↦ hK (max 1 (max r₀ (n : ℝ)))
  refine ⟨K, r, ⟨fun n ↦ (le_max_left ..).trans (hr n).1, ?_⟩, fun n ↦ ?_⟩
  · exact tendsto_atTop_mono' atTop (Eventually.of_forall fun n ↦
      ((le_max_right r₀ (n : ℝ)).trans (le_max_right 1 _)).trans (hr n).1) tendsto_natCast_atTop_atTop
  · exact ⟨((le_max_left r₀ (n : ℝ)).trans (le_max_right 1 _)).trans (hr n).1, (hr n).2⟩

end Submission.Obl.Weinstein__boundedEnergyMonopoleFields
