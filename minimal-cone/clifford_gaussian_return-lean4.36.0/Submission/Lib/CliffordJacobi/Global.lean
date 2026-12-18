import Submission.Lib.CliffordJacobi.Comparison

/-! # Comparison on the full compactified zero section -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordJacobi

/-- Unit section in the ambient variables, including the limiting face. -/
def unitSection := {p : Point | 0 ≤ p.2 ∧ ‖p.1‖^2 + p.2 = 1}

theorem section_compact : IsCompact unitSection := by
  apply ((isCompact_closedBall (0 : X) 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    ).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_snd).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · rintro p ⟨hs,he⟩
    refine ⟨?_, hs, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith
    · linarith [sq_nonneg ‖p.1‖]

variable {p : Point} {H K : Profile}

theorem section_ne (hp : p ∈ unitSection) : p ≠ 0 := by
  rintro rfl
  simpa using hp.2

def zeroSection (H : Profile) := {p | p ∈ unitSection ∧ H p = 0}

theorem zero_compact (hh : ContDiffOn ℝ ∞ H {0}ᶜ) : IsCompact (zeroSection H) :=
  section_compact.of_isClosed_subset
    (section_compact.isClosed.isClosed_eq
      (hh.continuousOn.mono fun _ hp => section_ne hp) continuousOn_const)
    (fun _ hp => hp.1)

theorem point_ne (hs : 0 < p.2) : p ≠ 0 := fun e => hs.ne' (congrArg Prod.snd e)

def rescale (a : ℝ) : Point →L[ℝ] Point :=
  (a • ContinuousLinearMap.fst ℝ X ℝ).prod ((a^2) • ContinuousLinearMap.snd ℝ X ℝ)

theorem rescale_snd (a : ℝ) (p : Point) : (rescale a p).2 = a^2 * p.2 := rfl

theorem section_meets (hs : 0 < p.2) :
    ∃ a : ℝ, 0 < a ∧ rescale a p ∈ unitSection := by
  let a := (Real.sqrt (‖p.1‖^2 + p.2))⁻¹
  have h := add_pos_of_nonneg_of_pos (sq_nonneg ‖p.1‖) hs
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr h)
  refine ⟨a, ha, mul_nonneg (sq_nonneg _) hs.le, ?_⟩
  change ‖a • p.1‖^2 + a^2 * p.2 = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow, ← mul_add]
  exact (show a^2 = (‖p.1‖^2 + p.2)⁻¹ by
    rw [show a = _ from rfl, inv_pow, Real.sq_sqrt h.le]) ▸ inv_mul_cancel₀ h.ne'

theorem rescale_derivative (hh : ContDiffOn ℝ ∞ H {0}ᶜ) (hw : Weighted H)
    (hs : 0 < p.2) {a : ℝ} (ha : 0 < a) (w : Point) :
    dir (rescale a w) H (rescale a p) = a * dir w H p := by
  have hq : 0 < (rescale a p).2 := mul_pos (sq_pos_of_pos ha) hs
  have h₁ := (regular_near hh (point_ne hs)).self_of_nhds.differentiableAt (by simp)
  have h₂ := (regular_near hh (point_ne hq)).self_of_nhds.differentiableAt (by simp)
  have he : H ∘ rescale a =ᶠ[𝓝 p] a • H := by
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hs)] with q hq
    exact hw q.1 q.2 hq.le a ha
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p h₂ (rescale a).differentiableAt, (rescale a).fderiv,
    (h₁.hasFDerivAt.const_smul a).fderiv] at hd
  exact DFunLike.congr_fun hd w

theorem rescale_space (hh : ContDiffOn ℝ ∞ H {0}ᶜ) (hw : Weighted H)
    (hs : 0 < p.2) {a : ℝ} (ha : 0 < a) (v : X) :
    dir (v,0) H (rescale a p) = dir (v,0) H p := by
  have he := rescale_derivative hh hw hs ha (v,0)
  have hw' : rescale a (v,0) = a • ((v,0) : Point) := by
    refine Prod.ext rfl ?_
    simp [rescale_snd]
  rw [hw', dir, map_smul, smul_eq_mul] at he
  exact mul_left_cancel₀ ha.ne' he

theorem rescale_time (hh : ContDiffOn ℝ ∞ H {0}ᶜ) (hw : Weighted H)
    (hs : 0 < p.2) {a : ℝ} (ha : 0 < a) :
    Real.sqrt (rescale a p).2 * ds H (rescale a p) = Real.sqrt p.2 * ds H p := by
  have he := rescale_derivative hh hw hs ha timeDir
  have hw' : rescale a timeDir = a^2 • timeDir := by
    apply Prod.ext
    · change a • (0 : X) = a^2 • (0 : X)
      simp
    · rfl
  rw [hw', dir, map_smul, smul_eq_mul] at he
  change a^2 * ds H (rescale a p) = a * ds H p at he
  rw [rescale_snd, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  apply mul_left_cancel₀ ha.ne'
  linear_combination Real.sqrt p.2 * he

/-- A lower bound on the first function on the nonpositive set of the
second gives uniform strict positivity for a small positive perturbation. -/
theorem compact_perturb {C : Set Point} (hc : IsCompact C)
    {A B : Point → ℝ} (ha : ContinuousOn A C) (hb : ContinuousOn B C)
    (hp : ∀ q ∈ C, 0 ≤ A q) (hz : ∀ q ∈ C, A q = 0 → 0 < B q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ C, 0 < A q + ε * B q := by
  let D := {q | q ∈ C ∧ B q ≤ 0}
  by_cases hd : D.Nonempty
  · have hk : IsCompact D := hc.of_isClosed_subset
      (hc.isClosed.isClosed_le hb continuousOn_const) (fun _ h => h.1)
    have hsub : D ⊆ C := fun _ h => h.1
    obtain ⟨u,hu,hmin⟩ := hk.exists_isMinOn hd (ha.mono hsub)
    obtain ⟨v,hv,hlow⟩ := hk.exists_isMinOn hd (hb.mono hsub)
    have hau : 0 < A u := (hp u hu.1).lt_of_ne fun e => (hz u hu.1 e.symm).not_ge hu.2
    have hvb : 0 < 1 - B v := sub_pos.mpr (lt_of_le_of_lt hv.2 zero_lt_one)
    refine ⟨A u / (1 - B v), div_pos hau hvb, fun q hq => ?_⟩
    rcases le_or_gt (B q) 0 with h | h
    · have hqd : q ∈ D := ⟨hq, h⟩
      have h₁ : A u ≤ A q := hmin hqd
      have h₂ : B v ≤ B q := hlow hqd
      rw [div_mul_eq_mul_div, add_div' _ _ _ hvb.ne', lt_div_iff₀ hvb, zero_mul]
      nlinarith [mul_le_mul_of_nonneg_right h₁ hvb.le, mul_le_mul_of_nonneg_left h₂ hau.le]
    · exact add_pos_of_nonneg_of_pos (hp q hq) (mul_pos (div_pos hau hvb) h)
  · refine ⟨1, zero_lt_one, fun q hq => ?_⟩
    have hbq : 0 < B q := lt_of_not_ge fun h => hd ⟨q, hq, h⟩
    exact add_pos_of_nonneg_of_pos (hp q hq) (mul_pos zero_lt_one hbq)

def quotient (H K : Profile) (v : X) (ε : ℝ) (q : Point) :=
  |Real.sqrt q.2 * ds K q| / (|dir (v,0) H q| + ε)

theorem quotient_extremum (hh : ContDiffOn ℝ ∞ H {0}ᶜ) (hw : Weighted H)
    (hk : ContDiffOn ℝ ∞ K {0}ᶜ) (hwk : Weighted K)
    (hs : 0 < p.2) (hz : H p = 0) (hds : ds K p ≠ 0)
    (v : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ zeroSection H, 0 < q.2 ∧ ds K q ≠ 0 ∧
      ∀ x : Point, 0 < x.2 → H x = 0 → quotient H K v ε x ≤ quotient H K v ε q := by
  have hpos (q : Point) := add_pos_of_nonneg_of_pos (abs_nonneg (dir (v,0) H q)) hε
  have hc : ContinuousOn (quotient H K v ε) (zeroSection H) := by
    intro q hq
    have h := section_ne hq.1
    have h₁ := (dir_smooth (regular_near hh h).self_of_nhds (v,0)).continuousAt
    have h₂ : ContinuousAt (ds K) q :=
      (dir_smooth (regular_near hk h).self_of_nhds timeDir).continuousAt
    exact (((continuousAt_snd.sqrt.mul h₂).abs).div
      (h₁.abs.add continuousAt_const) (hpos q).ne').continuousWithinAt
  have hscale (x : Point) (hx : 0 < x.2) (hzx : H x = 0) :
      ∃ y ∈ zeroSection H, quotient H K v ε x = quotient H K v ε y := by
    obtain ⟨a,ha,hay⟩ := section_meets hx
    have he : H (rescale a x) = a * H x := hw x.1 x.2 hx.le a ha
    refine ⟨rescale a x, ⟨hay, by rw [he,hzx,mul_zero]⟩, ?_⟩
    rw [quotient, quotient, rescale_time hk hwk hx ha, rescale_space hh hw hx ha]
  obtain ⟨y,hy,ey⟩ := hscale p hs hz
  obtain ⟨q,hq,hmax⟩ := (zero_compact hh).exists_isMaxOn ⟨y,hy⟩ hc
  have hp : 0 < quotient H K v ε p := div_pos
    (abs_pos.mpr (mul_ne_zero (Real.sqrt_pos.mpr hs).ne' hds)) (hpos p)
  have hn := (hp.trans_le (ey.le.trans (hmax hy))).ne'
  refine ⟨q,hq,?_,?_,fun x hx hzx => ?_⟩
  · exact lt_of_le_of_ne hq.1.1 fun e => hn (by simp [quotient, ← e])
  · exact fun e => hn (by simp [quotient,e])
  · obtain ⟨w,hw,ew⟩ := hscale x hx hzx
    exact ew.le.trans (hmax hw)

theorem modulus_shift {f : Point → ℝ} (hf : ContinuousAt f p) (hp : f p ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b, |b| = ε ∧ ∀ᶠ q in 𝓝 p, |f q + b| = |f q| + ε := by
  rcases lt_or_gt_of_ne hp with h | h
  · refine ⟨-ε, by rw [abs_neg, abs_of_pos hε], ?_⟩
    filter_upwards [hf.eventually (gt_mem_nhds h)] with q hq
    rw [abs_of_neg (add_neg hq (neg_neg_of_pos hε)), abs_of_neg hq]
    ring
  · refine ⟨ε, abs_of_pos hε, ?_⟩
    filter_upwards [hf.eventually (lt_mem_nhds h)] with q hq
    rw [abs_of_pos (add_pos hq hε), abs_of_pos hq]

theorem linear_shift (H : Profile) (hk : ContDiffAt ℝ ∞ K p) (b : ℝ) :
    linear H (fun q => K q + b) p = linear H K p := by
  have hd (w : Point) : dir w (fun q => K q + b) =ᶠ[𝓝 p] dir w K :=
    (near_diff hk).mono fun q h => DFunLike.congr_fun (h.hasFDerivAt.add_const b).fderiv w
  have hg : gx (fun q => K q + b) p = gx K p := funext fun i => (hd (space i)).eq_of_nhds
  have hs : ds (fun q => K q + b) p = ds K p := (hd timeDir).eq_of_nhds
  have h₂ : dxx (fun q => K q + b) p = dxx K p := funext fun i => funext fun j =>
    DFunLike.congr_fun (hd (space j)).fderiv_eq (space i)
  simp only [linear, trilinear, hg, hs, h₂]

theorem compare_algebra {Q R v f b ε s l k : ℝ} (hQ : 0 < Q) (hv : v ≠ 0) (hε : 0 < ε)
    (hb : |b| = ε) (he : |f + b| = |f| + ε)
    (hl : Q * l = v * R) (hk : Q * k = f * R)
    (hi : Q * v ^ 2 + s * v * (l - v / (f + b) * k) ≤ 0) :
    Q ^ 2 * |f| + ε * (Q ^ 2 + s * R) ≤ 0 := by
  have hn := (he.symm ▸ add_pos_of_nonneg_of_pos (abs_nonneg f) hε :
    0 < |f+b|)
  have hfb := abs_pos.mp hn
  have h : b / (f+b) = ε / (|f| + ε) := by
    rcases le_total 0 (f+b) with h | h
    · rw [abs_of_nonneg h] at he
      have hp : 0 ≤ b := by linarith [le_abs_self f]
      rw [abs_of_nonneg hp] at hb
      rw [he,hb]
    · rw [abs_of_nonpos h] at he
      have hp : b ≤ 0 := by linarith [neg_le_abs f]
      rw [abs_of_nonpos hp] at hb
      rw [← he, ← hb, neg_div_neg_eq]
  have hk' : Q * v^2 + s*v*(l - v/(f+b)*k) =
      v^2/Q * (Q^2 + s*R*(b/(f+b))) := by
    field_simp
    linear_combination s*(f+b)*hl - s*v*hk
  rw [hk', h] at hi
  have hi' := nonpos_of_mul_nonpos_right hi (div_pos (sq_pos_of_ne_zero hv) hQ)
  apply le_trans (le_of_eq _) (mul_nonpos_of_nonpos_of_nonneg hi'
    (add_pos_of_nonneg_of_pos (abs_nonneg f) hε).le)
  field_simp
  ring

def Q (H : Profile) (q : Point) := dot (gx H q) (gx H q)
def R (H : Profile) (q : Point) := dir (gx H q,0) (equation 0 H) q

def Regular (H : Profile) := ∀ q : Point, 0 ≤ q.2 → q ≠ 0 → H q = 0 → 0 < Q H q
def InteriorKernel (H V : Profile) := ∀ q : Point, 0 < q.2 → H q = 0 →
  Q H q * linear H V q = V q * R H q

theorem trans_kernel (hh : ContDiffOn ℝ ∞ H {0}ᶜ) (hr : Regular H)
    (he : Solves 0 H) (v : Point) : InteriorKernel H (dir v H) :=
  fun _ hs hz => translation hh he (point_ne hs) hs hz (hr _ hs.le (point_ne hs) hz)

theorem positive_shift (hh : ContDiffOn ℝ ∞ H {0}ᶜ) (hr : Regular H)
    {v : X} (hn : ∀ q : Point, 0 < q.2 → H q = 0 → dir (v,0) H q ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ zeroSection H,
      0 < Q H q ^ 2 * |dir (v,0) H q| + ε * (Q H q ^ 2 + q.2 * R H q) := by
  have hg (q) (hq : q ∈ zeroSection H) : ContinuousAt (gx H) q :=
    (gx_diff (regular_near hh (section_ne hq.1)).self_of_nhds).continuousAt
  have hq : ContinuousOn (Q H) (zeroSection H) := by
    intro q h
    have hdot : Continuous (fun u : X => dot u u) := by delta dot; fun_prop
    exact (hdot.continuousAt.comp (hg q h)).continuousWithinAt
  have hR : ContinuousOn (R H) (zeroSection H) := by
    intro q h
    have hE := deriv_smooth (smooth_eqn (regular_near hh (section_ne h.1)))
    exact (hE.continuousAt.clm_apply ((hg q h).prodMk_nhds
      continuousAt_const)).continuousWithinAt
  have hd : ContinuousOn (dir (v,0) H) (zeroSection H) := by
    intro q h
    exact (dir_smooth (regular_near hh (section_ne h.1)).self_of_nhds
      _).continuousAt.continuousWithinAt
  apply compact_perturb (zero_compact hh) ((hq.pow 2).mul hd.abs)
    ((hq.pow 2).add (continuousOn_snd.mul hR))
  · exact fun _ _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  · intro q h hzero
    have hp := sq_pos_of_pos (hr q h.1.1 (section_ne h.1) h.2)
    have hz := abs_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hp.ne')
    have he : q.2 = 0 := h.1.1.eq_or_lt.resolve_right (fun hs => hn q hs h.2 hz) |>.symm
    change 0 < Q H q ^ 2 + q.2 * R H q
    rwa [he, zero_mul, add_zero]

/-- A nonzero interior Jacobi field of weight −1 of the form ∂ₛK rules out
an everywhere transverse fixed translation. This requires no bound on the
inverse angle at infinity. -/
theorem obstruction (hh : ContDiffOn ℝ ∞ H {0}ᶜ) (hw : Weighted H)
    (hr : Regular H) (he : Solves 0 H)
    (hk : ContDiffOn ℝ ∞ K {0}ᶜ) (hwk : Weighted K) (hj : InteriorKernel H (ds K))
    (hs : 0 < p.2) (hz : H p = 0) (hds : ds K p ≠ 0) (v : X) :
    ∃ q : Point, 0 < q.2 ∧ H q = 0 ∧ dir (v,0) H q = 0 := by
  by_contra! hn
  obtain ⟨ε,hε,hpos⟩ := positive_shift hh hr hn
  obtain ⟨q,hq,hqs,hkq,hmax⟩ := quotient_extremum hh hw hk hwk hs hz hds v hε
  have hne := section_ne hq.1
  have h := (regular_near hh hne).self_of_nhds
  have hF := dir_smooth h (v,0)
  obtain ⟨b,hb,habs⟩ := modulus_shift hF.continuousAt (hn q hqs hq.2) hε
  let F : Profile := fun x => dir (v,0) H x + b
  have hf : F q ≠ 0 := abs_pos.mp
    (habs.self_of_nhds.symm ▸ add_pos_of_nonneg_of_pos (abs_nonneg _) hε)
  have hnear : ∀ᶠ x in 𝓝 q, H x = 0 → |Real.sqrt x.2 * ds K x / F x| ≤
      |Real.sqrt q.2 * ds K q / F q| := by
    filter_upwards [habs, continuousAt_snd.eventually (lt_mem_nhds hqs)] with x hx hxs
    intro hzx
    dsimp only [F]
    rw [abs_div, abs_div, hx, habs.self_of_nhds]
    exact hmax x hxs hzx
  have hQ := hr q hqs.le hne hq.2
  have hV : ContDiffAt ℝ ∞ (ds K) q :=
    dir_smooth (regular_near hk hne).self_of_nhds timeDir
  have hff : ContDiffAt ℝ ∞ F q := hF.add contDiffAt_const
  have hi := compare_at_max h hq.2 hQ (he q hqs.le hne hq.2) hff hV hqs hf hnear
  dsimp only [F] at hi
  rw [linear_shift H hF b] at hi
  exact (hpos q hq).not_ge (compare_algebra hQ hkq hε hb habs.self_of_nhds
    (hj q hqs hq.2) (trans_kernel hh hr he (v,0) q hqs hq.2) hi)

end Submission.Lib.CliffordJacobi
